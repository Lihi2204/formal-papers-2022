/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyun Li, Ping Li, "Analysis of Error
   Feedback in Federated Non-Convex Optimization with Biased Compression", arXiv:2211.14292
   (v1), https://arxiv.org/abs/2211.14292. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14292.ConvergencePartial

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Partial-Participation Theorem 4 Step-Size Counterexample

This module establishes the concrete partial-participation erratum counterexample for Xiaoyun Li
and Ping Li (*Analysis of Error Feedback in Federated Non-Convex Optimization with Biased
Compression*, `arXiv:2211.14292v1`):

- **Erratum counterexample for Theorem 4**:
  `exists_fedEfPartial_missing_ratio_counterexample`, showing that without the $m^2 / n^2$ factor in
  the step-size bound `128 * C₁ * n ^ 2 * K * L * η * η_l ≤ m ^ 2`, all five literal step-size
  conditions of `arxiv.tex:443` can hold on the uniform without-replacement client-sampling
  probability space while the ratio of expected squared gradient norm to the un-repaired Theorem 4
  right-hand side diverges past every $M \in \mathbb{R}$.

## Main declarations

- **Theorem 4 step-size counterexample**: `exists_fedEfPartial_missing_ratio_counterexample`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2211.14292v1`):
- Theorem 4 (`\label{theo:partial-simple}`, `arxiv.tex:443`):
  `exists_fedEfPartial_missing_ratio_counterexample`.

## Formalization Notes

- **Omitted $m^2 / n^2$ factor in Theorem 4 step-size condition**: In `arxiv.tex:443`, replacing
  `128 * C₁ * n ^ 2 * K * L * η * η_l ≤ m ^ 2` by `32 * C₁ * K * L * η * η_l ≤ 1` allows
  step sizes $\eta \eta_l = 1/(53760 C_1)$ with $n = N^2$, $m = N \gg T$, $1 - q = O(1/M)$ where
  charging the error accumulators takes $n/m \gg T$ rounds, causing $\mathbb{E}[\theta_t] \ge 1/2$
  for $T = \lfloor 1 / (3 (1 - q) \eta \eta_l)\rfloor$ rounds and violating the un-repaired
  $O(1/(\eta\eta_l T))$ bound (`exists_fedEfPartial_missing_ratio_counterexample`).
-/

public section

open Filter Finset MeasureTheory Optimization ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2211_14292

section FiniteProductHelpers

private lemma isProbabilityMeasure_uniformOfFinset_univ {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset α)) := by
  refine ⟨?_⟩
  rw [Measure.uniformOfFinset_apply]
  have hcard : ((Fintype.card α : ℝ≥0∞)) ≠ 0 := by
    exact_mod_cast Fintype.card_pos (α := α).ne'
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ]
  exact ENNReal.div_self hcard (ENNReal.natCast_ne_top _)

private lemma measurable_pi_coordSubset {ι : Type*} [Finite ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    [∀ i, Finite (α i)] [∀ i, Nonempty (α i)]
    {β : Type*} [MeasurableSpace β] (S : Finset ι) {f : (∀ i, α i) → β}
    (hdep : ∀ ω₁ ω₂ : ∀ i, α i, (∀ i ∈ S, ω₁ i = ω₂ i) → f ω₁ = f ω₂) :
    Measurable[⨆ i ∈ S, MeasurableSpace.comap (fun ω : ∀ i, α i ↦ ω i) inferInstance] f := by
  classical
  let ω₀ : ∀ i, α i := fun i ↦ Classical.arbitrary (α i)
  let proj : (∀ i, α i) → (∀ i : ↥(S : Set ι), α i.1) := fun ω i ↦ ω i.1
  let lift : (∀ i : ↥(S : Set ι), α i.1) → (∀ i, α i) :=
    fun x i ↦ if hi : i ∈ S then x ⟨i, hi⟩ else ω₀ i
  have hcomp : f = (fun x ↦ f (lift x)) ∘ proj := by
    ext ω
    exact hdep ω (lift (proj ω)) fun i hi ↦ by simp [lift, proj, hi]
  rw [hcomp]
  refine (measurable_of_finite _).comp ?_
  refine (@measurable_pi_iff _ _ _
    (⨆ i ∈ S, MeasurableSpace.comap (fun ω : ∀ i, α i ↦ ω i) inferInstance) _ _).mpr
    fun i ↦ ?_
  exact @measurable_iff_comap_le _ _
    (⨆ i ∈ S, MeasurableSpace.comap (fun ω : ∀ i, α i ↦ ω i) inferInstance) _ _ |>.mpr
    (le_iSup_of_le i.1 (le_iSup_of_le i.2 le_rfl))

private lemma memLp_of_finite_norm {Ω E : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (f : Ω → E) : MemLp f 2 P := by
  have _hf : Fintype Ω := Fintype.ofFinite Ω
  exact MemLp.of_bound (measurable_of_finite f).stronglyMeasurable.aestronglyMeasurable
    (∑ ω : Ω, ‖f ω‖)
    (ae_of_all P fun ω ↦ Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ ω))

private lemma sq_integral_le_integral_sq {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) :
    (∫ ω, X ω ∂P) ^ 2 ≤ ∫ ω, X ω ^ 2 ∂P := by
  let c : ℝ := ∫ ω, X ω ∂P
  have hX_int : Integrable X P := hX.integrable one_le_two
  have hX2_int : Integrable (fun ω ↦ X ω ^ 2) P := hX.integrable_sq
  have hXc_int : Integrable (fun ω ↦ 2 * c * X ω) P := hX_int.const_mul (2 * c)
  have hc2_int : Integrable (fun _ : Ω ↦ c ^ 2) P := integrable_const (c ^ 2)
  have hpt : ∀ ω, 0 ≤ (X ω - c) ^ 2 := fun ω ↦ sq_nonneg _
  have hsq_nonneg : 0 ≤ ∫ ω, (X ω - c) ^ 2 ∂P := integral_nonneg hpt
  have hexp : (fun ω ↦ (X ω - c) ^ 2) = fun ω ↦ (X ω ^ 2 - 2 * c * X ω) + c ^ 2 := by
    ext ω; ring
  have hid : ∫ ω, (X ω - c) ^ 2 ∂P = (∫ ω, X ω ^ 2 ∂P) - 2 * c * (∫ ω, X ω ∂P) + c ^ 2 := by
    rw [hexp]
    rw [integral_add (f := fun ω ↦ X ω ^ 2 - 2 * c * X ω) (g := fun _ ↦ c ^ 2)
      (hX2_int.sub hXc_int) hc2_int,
      integral_sub hX2_int hXc_int, integral_const_mul, integral_const]
    simp [c]
  dsimp only [c] at hid
  linarith

end FiniteProductHelpers

section PartialCounterexample

/-- Uniform finite-product measure space for $T$ independent rounds of without-replacement
sampling of $m$-element subsets of `Fin n`, realized via `Measure.pi` over
`Fin T → ↥(Finset.powersetCard m Finset.univ)`. -/
private noncomputable def partialSampleMeasure (n m T : ℕ) (hmn : m ≤ n) :
    Measure (Fin T → ↥(Finset.powersetCard m (Finset.univ : Finset (Fin n)))) :=
  have _hn : Nonempty ↥(Finset.powersetCard m (Finset.univ : Finset (Fin n))) := by
    have hpos : 0 < (Finset.powersetCard m (Finset.univ : Finset (Fin n))).card := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact Nat.choose_pos hmn
    obtain ⟨S, hS⟩ := Finset.card_pos.mp hpos
    exact ⟨⟨S, hS⟩⟩
  have _hp : IsProbabilityMeasure (Measure.uniformOfFinset
      (Finset.univ : Finset ↥(Finset.powersetCard m (Finset.univ : Finset (Fin n))))) :=
    isProbabilityMeasure_uniformOfFinset_univ
  Measure.pi fun _ : Fin T ↦
    Measure.uniformOfFinset
      (Finset.univ : Finset ↥(Finset.powersetCard m (Finset.univ : Finset (Fin n))))

private lemma partialSampleMeasure_prob {n m T : ℕ} (hmn : m ≤ n) :
    IsProbabilityMeasure (partialSampleMeasure n m T hmn) := by
  dsimp only [partialSampleMeasure]
  have hpos : 0 < (Finset.powersetCard m (Finset.univ : Finset (Fin n))).card := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos hmn
  obtain ⟨S, hS⟩ := Finset.card_pos.mp hpos
  let _hn : Nonempty ↥(Finset.powersetCard m (Finset.univ : Finset (Fin n))) := ⟨⟨S, hS⟩⟩
  have _hp : IsProbabilityMeasure (Measure.uniformOfFinset
      (Finset.univ : Finset ↥(Finset.powersetCard m (Finset.univ : Finset (Fin n))))) :=
    isProbabilityMeasure_uniformOfFinset_univ
  infer_instance

private lemma partialSampleMeasure_apply_finset {n m T : ℕ} (hmn : m ≤ n)
    (t : Fin T) (S : Finset (Fin n))
    (hS : S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n))) :
    partialSampleMeasure n m T hmn
        ((fun ω : Fin T → ↥(Finset.powersetCard m (Finset.univ : Finset (Fin n))) ↦
          (ω t).1) ⁻¹' {S}) =
      ((Nat.choose n m : ℝ≥0∞))⁻¹ := by
  let Sm := Finset.powersetCard m (Finset.univ : Finset (Fin n))
  have hpos : 0 < Sm.card := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos hmn
  obtain ⟨S₀, hS₀⟩ := Finset.card_pos.mp hpos
  let _hn : Nonempty ↥Sm := ⟨⟨S₀, hS₀⟩⟩
  let μ₀ := Measure.uniformOfFinset (Finset.univ : Finset ↥Sm)
  have _hp : IsProbabilityMeasure μ₀ := isProbabilityMeasure_uniformOfFinset_univ
  have hmp : MeasurePreserving (Function.eval t)
      (Measure.pi fun _ : Fin T ↦ μ₀) μ₀ :=
    measurePreserving_eval (fun _ : Fin T ↦ μ₀) t
  have hpre : (fun ω : Fin T → ↥Sm ↦ (ω t).1) ⁻¹' {S} =
      (Function.eval t) ⁻¹' {⟨S, hS⟩} := by
    ext ω
    simp [Subtype.ext_iff]
  change (Measure.pi fun _ : Fin T ↦ μ₀) ((fun ω : Fin T → ↥Sm ↦ (ω t).1) ⁻¹' {S}) = _
  rw [hpre, hmp.measure_preimage (MeasurableSet.singleton _).nullMeasurableSet]
  dsimp only [μ₀]
  rw [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_coe]
  simp [Sm, Finset.card_powersetCard]

private lemma partialSampleMeasure_indep {n m T : ℕ} (hmn : m ≤ n) (t : Fin T) :
    Indep
      (MeasurableSpace.comap
        (fun ω : Fin T → ↥(Finset.powersetCard m (Finset.univ : Finset (Fin n))) ↦
          (ω t).1) inferInstance)
      (⨆ s ∈ (Finset.univ.erase t : Finset (Fin T)),
        MeasurableSpace.comap
          (fun ω : Fin T → ↥(Finset.powersetCard m (Finset.univ : Finset (Fin n))) ↦
            ω s) inferInstance)
      (partialSampleMeasure n m T hmn) := by
  let Sm := Finset.powersetCard m (Finset.univ : Finset (Fin n))
  have hpos : 0 < Sm.card := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos hmn
  obtain ⟨S₀, hS₀⟩ := Finset.card_pos.mp hpos
  let _hn : Nonempty ↥Sm := ⟨⟨S₀, hS₀⟩⟩
  let μ₀ := Measure.uniformOfFinset (Finset.univ : Finset ↥Sm)
  have _hp : IsProbabilityMeasure μ₀ := isProbabilityMeasure_uniformOfFinset_univ
  have hi : iIndep (fun (s : Fin T) ↦
      MeasurableSpace.comap (fun ω : Fin T → ↥Sm ↦ ω s) inferInstance)
      (Measure.pi fun _ : Fin T ↦ μ₀) :=
    (iIndepFun_pi fun _ : Fin T ↦ measurable_id.aemeasurable).iIndep
  have hdisj : Disjoint ({t} : Set (Fin T))
      ((Finset.univ.erase t : Finset (Fin T)) : Set (Fin T)) :=
    Set.disjoint_singleton_left.mpr (by simp)
  have hind := indep_iSup_of_disjoint
    (fun s ↦ (measurable_pi_apply s).comap_le) hi hdisj
  have hlhs : MeasurableSpace.comap (fun ω : Fin T → ↥Sm ↦ (ω t).1) inferInstance ≤
      ⨆ s ∈ ({t} : Set (Fin T)),
        MeasurableSpace.comap (fun ω : Fin T → ↥Sm ↦ ω s) inferInstance := by
    have hcomp : (fun ω : Fin T → ↥Sm ↦ (ω t).1) = Subtype.val ∘ (fun ω : Fin T → ↥Sm ↦ ω t) :=
      rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    refine (MeasurableSpace.comap_mono measurable_subtype_coe.comap_le).trans ?_
    exact le_iSup_of_le t (le_iSup_of_le (Set.mem_singleton t) le_rfl)
  have hrhs : (⨆ s ∈ (Finset.univ.erase t : Finset (Fin T)),
        MeasurableSpace.comap (fun ω : Fin T → ↥Sm ↦ ω s) inferInstance) ≤
      ⨆ s ∈ ((Finset.univ.erase t : Finset (Fin T)) : Set (Fin T)),
        MeasurableSpace.comap (fun ω : Fin T → ↥Sm ↦ ω s) inferInstance := by
    refine iSup₂_le fun s hs ↦ ?_
    exact le_iSup_of_le s (le_iSup_of_le hs le_rfl)
  exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hind hrhs) hlhs

private noncomputable def ceAlpha (R : ℕ) : ℝ := ((24 * R : ℕ) : ℝ)⁻¹

private noncomputable def ceQ (R : ℕ) : ℝ := 1 - ceAlpha R

private noncomputable def ceC1 (R : ℕ) : ℝ := ceQ R ^ 2 / (1 - ceQ R ^ 2) ^ 3

private noncomputable def ceEtaL (R : ℕ) : ℝ := 1 / (53760 * ceC1 R)

private noncomputable def ceTReal (R : ℕ) : ℝ := 1 / (3 * ceAlpha R * ceEtaL R)

private noncomputable def ceT (R : ℕ) : ℕ := Nat.floor (ceTReal R)

private noncomputable def ceN (R : ℕ) : ℕ := 16 * ceT R

private lemma ceParams_bounds {R : ℕ} (hR : 1 ≤ R) :
    0 < ceAlpha R ∧ ceAlpha R ≤ 1 / 24 ∧
    0 ≤ ceQ R ∧ ceQ R < 1 ∧ 1 ≤ ceC1 R ∧
    0 < ceEtaL R ∧ ceEtaL R ≤ 1 / 53760 ∧
    2 ≤ ceT (R) ∧ (ceT R : ℝ) ≤ ceTReal R ∧ ceTReal R / 2 < (ceT R : ℝ) := by
  have hKq_ge : 24 ≤ 24 * R := by omega
  have hKq_pos : (0 : ℝ) < ((24 * R : ℕ) : ℝ) := by positivity
  have hα_pos : 0 < ceAlpha R := inv_pos.mpr hKq_pos
  have hα_le : ceAlpha R ≤ 1 / 24 := by
    dsimp only [ceAlpha]
    rw [inv_le_iff_one_le_mul₀' hKq_pos]
    have : (24 : ℝ) ≤ ((24 * R : ℕ) : ℝ) := by exact_mod_cast hKq_ge
    linarith only [this]
  have hq0 : 0 ≤ ceQ R := by dsimp only [ceQ]; linarith only [hα_le]
  have hq_ge : (23 / 24 : ℝ) ≤ ceQ R := by dsimp only [ceQ]; linarith only [hα_le]
  have hq1 : ceQ R < 1 := by dsimp only [ceQ]; linarith only [hα_pos]
  have h1q2_pos : 0 < 1 - ceQ R ^ 2 := sub_pos.mpr (by nlinarith only [hq0, hq1])
  have h1q2_le : 1 - ceQ R ^ 2 ≤ 1 / 12 := by
    have h1q : 1 - ceQ R = ceAlpha R := by dsimp only [ceQ]; ring
    have hplus : 1 + ceQ R ≤ 2 := by linarith only [hq1]
    nlinarith only [hα_pos, hα_le, hq0, h1q, hplus]
  have hC1_ge1 : 1 ≤ ceC1 R := by
    have hnum : (1 / 2 : ℝ) ≤ ceQ R ^ 2 := by nlinarith only [hq_ge]
    have hden : (1 - ceQ R ^ 2) ^ 3 ≤ (1 / 12 : ℝ) ^ 3 := pow_le_pow_left₀ h1q2_pos.le h1q2_le 3
    have hden_pos : 0 < (1 - ceQ R ^ 2) ^ 3 := pow_pos h1q2_pos 3
    dsimp only [ceC1]
    rw [le_div_iff₀ hden_pos]
    nlinarith only [hnum, hden]
  have hη_l_pos : 0 < ceEtaL R := by dsimp only [ceEtaL]; positivity
  have hη_l_le : ceEtaL R ≤ 1 / 53760 := by
    dsimp only [ceEtaL]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hC1_ge1])
  have hT_real_ge : 2 ≤ ceTReal R := by
    have h1 : 3 * ceAlpha R * ceEtaL R ≤ 3 * (1 / 24 : ℝ) * (1 / 53760 : ℝ) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hα_le (by norm_num)) hη_l_le hη_l_pos.le
        (by norm_num)
    have hprod : 3 * ceAlpha R * ceEtaL R ≤ 1 / 2 := by linarith only [h1]
    dsimp only [ceTReal]
    rw [le_div_iff₀ (by positivity)]
    linarith only [hprod]
  have hT_ge2 : 2 ≤ ceT R := Nat.le_floor hT_real_ge
  have hT_le_real : (ceT R : ℝ) ≤ ceTReal R := Nat.floor_le (by positivity)
  have hT_gt_half : ceTReal R / 2 < (ceT R : ℝ) := by
    have hlt := Nat.lt_floor_add_one (ceTReal R)
    change ceTReal R < (ceT R : ℝ) + 1 at hlt
    linarith only [hT_real_ge, hlt]
  exact ⟨hα_pos, hα_le, hq0, hq1, hC1_ge1, hη_l_pos, hη_l_le, hT_ge2, hT_le_real, hT_gt_half⟩

private lemma partial_counterexample_coord_rec
    {n m T : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) {q η_l : ℝ}
    (P : Measure (Fin T → ↥(Finset.powersetCard m (Finset.univ : Finset (Fin n)))))
    [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ inferInstance}
    (θ₀ : (Fin T → ↥(Finset.powersetCard m (Finset.univ : Finset (Fin n)))) →
      EuclideanSpace ℝ (Fin 1))
    (M_samp : ℕ → (Fin T → ↥(Finset.powersetCard m (Finset.univ : Finset (Fin n)))) →
      Finset (Fin n))
    (hsamp : IsUniformClientSampling P ℱ (fun _ _ _ _ θ ↦ θ)
      (fun t ω ↦ (fedEfPartialSeq θ₀ (fun x ↦ (1 - q) • x)
        (fun _ _ _ _ θ ↦ θ) M_samp 1 m 1 η_l t ω).theta) M_samp T 1 m η_l)
    (hsm : ∀ t : ℕ,
      StronglyMeasurable[ℱ (t * 1)]
        (fun ω ↦ (fedEfPartialSeq θ₀ (fun x ↦ (1 - q) • x)
          (fun _ _ _ _ θ ↦ θ) M_samp 1 m 1 η_l t ω).theta) ∧
      ∀ i : Fin n, StronglyMeasurable[ℱ (t * 1)]
        (fun ω ↦ (fedEfPartialSeq θ₀ (fun x ↦ (1 - q) • x)
          (fun _ _ _ _ θ ↦ θ) M_samp 1 m 1 η_l t ω).err i)) :
    let α := 1 - q
    let C := fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 - q) • x
    let g := fun (_ : ℕ) (_ : Fin n) (_ : ℕ)
      (_ : Fin T → ↥(Finset.powersetCard m (Finset.univ : Finset (Fin n))))
      (θ : EuclideanSpace ℝ (Fin 1)) ↦ θ
    let θ := fun t ω ↦ (fedEfPartialSeq θ₀ C g M_samp 1 m 1 η_l t ω).theta
    let e := fun t i ω ↦ (fedEfPartialSeq θ₀ C g M_samp 1 m 1 η_l t ω).err i
    let μ_seq := fun t ↦ ∫ ω, (θ t ω).ofLp 0 ∂P
    let ν_seq := fun t ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, (e t i ω).ofLp 0 ∂P
    ∀ t < T,
      μ_seq (t + 1) = (1 - α * η_l) * μ_seq t - α * ν_seq t ∧
      ν_seq (t + 1) = (1 - α * ((m : ℝ) / (n : ℝ))) * ν_seq t +
        ((m : ℝ) / (n : ℝ)) * q * η_l * μ_seq t := by
  intro α C g θ e μ_seq ν_seq t ht
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hm1.trans hmn)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hch_pos : (0 : ℝ) < Nat.choose n m := Nat.cast_pos.mpr (Nat.choose_pos hmn)
  have hC_meas : Measurable C := measurable_const_smul (1 - q)
  let Sm := Finset.powersetCard m (Finset.univ : Finset (Fin n))
  have hF_θ_sm : ∀ S ∈ Sm, StronglyMeasurable[roundPreSamplingSigma ℱ g θ 1 η_l t]
      (fun ω ↦ (θ t ω - (1 : ℝ) • ((m : ℝ)⁻¹ • ∑ i ∈ S,
        C (η_l • θ t ω + e t i ω))).ofLp 0) := by
    intro S _
    have hth_pre : StronglyMeasurable[roundPreSamplingSigma ℱ g θ 1 η_l t] (θ t) :=
      (hsm t).1.mono (by rw [roundPreSamplingSigma_def]; exact le_sup_left)
    have he_pre : ∀ i : Fin n, StronglyMeasurable[roundPreSamplingSigma ℱ g θ 1 η_l t] (e t i) :=
      fun i ↦ ((hsm t).2 i).mono (by rw [roundPreSamplingSigma_def]; exact le_sup_left)
    have hvec : StronglyMeasurable[roundPreSamplingSigma ℱ g θ 1 η_l t]
        (fun ω ↦ θ t ω - (1 : ℝ) • ((m : ℝ)⁻¹ • ∑ i ∈ S, C (η_l • θ t ω + e t i ω))) := by
      have hsum_sm : StronglyMeasurable[roundPreSamplingSigma ℱ g θ 1 η_l t]
          (fun ω ↦ ∑ i ∈ S, C (η_l • θ t ω + e t i ω)) :=
        stronglyMeasurable_fun_sum S fun i _ ↦
          (hC_meas.comp ((hth_pre.const_smul η_l).add (he_pre i)).measurable).stronglyMeasurable
      have hsm1 : StronglyMeasurable[roundPreSamplingSigma ℱ g θ 1 η_l t]
          (fun ω ↦ (1 : ℝ) • ((m : ℝ)⁻¹ • ∑ i ∈ S, C (η_l • θ t ω + e t i ω))) := by
        simpa only [Pi.smul_def] using (hsum_sm.const_smul (m : ℝ)⁻¹).const_smul (1 : ℝ)
      exact hth_pre.sub hsm1
    exact (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp_stronglyMeasurable hvec
  have hθ_unif := integral_uniformClientSampling_eq hsamp ht
    (fun S ω ↦ (θ t ω - (1 : ℝ) • ((m : ℝ)⁻¹ • ∑ i ∈ S, C (η_l • θ t ω + e t i ω))).ofLp 0)
    hF_θ_sm (fun _ _ ↦ Integrable.of_finite)
  have hΔ_eq' : ∀ i ω,
      localDelta (fun ω' ↦ (fedEfPartialSeq θ₀ C g M_samp 1 m 1 η_l t ω').theta) g t η_l 1 i ω =
        η_l • θ t ω := fun i ω ↦ by
    simp [localDelta_def, localTheta_zero, g, θ]
  have hθ_pt : (fun ω ↦ (θ (t + 1) ω).ofLp 0) = fun ω ↦
      (θ t ω - (1 : ℝ) • ((m : ℝ)⁻¹ • ∑ i ∈ M_samp t ω, C (η_l • θ t ω + e t i ω))).ofLp 0 := by
    ext ω; dsimp only [θ, e]; rw [fedEfPartialSeq_succ]; dsimp only
    simp_rw [hΔ_eq']; rfl
  have hsum_coord : ∀ T_s : Finset (Fin n), ∀ F_v : Fin n → EuclideanSpace ℝ (Fin 1),
      (∑ i ∈ T_s, F_v i).ofLp 0 = ∑ i ∈ T_s, (F_v i).ofLp 0 := by
    intro T_s F_v
    induction T_s using Finset.induction with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hμ_succ : μ_seq (t + 1) = (1 - α * η_l) * μ_seq t - α * ν_seq t := by
    dsimp only [μ_seq]
    rw [hθ_pt, hθ_unif.2]
    have hcoord : ∀ S : Finset (Fin n), ∀ ω,
        (θ t ω - (1 : ℝ) • ((m : ℝ)⁻¹ • ∑ i ∈ S, C (η_l • θ t ω + e t i ω))).ofLp 0 =
        (θ t ω).ofLp 0 - (m : ℝ)⁻¹ * ∑ i ∈ S,
          (α * (η_l * (θ t ω).ofLp 0 + (e t i ω).ofLp 0)) := by
      intro S ω
      simp only [PiLp.sub_apply, PiLp.smul_apply, one_smul, smul_eq_mul, C]
      rw [hsum_coord]
      congr 2
    have hS_int : ∀ S ∈ Sm,
        ∫ ω, (θ t ω - (1 : ℝ) • ((m : ℝ)⁻¹ • ∑ i ∈ S, C (η_l • θ t ω + e t i ω))).ofLp 0 ∂P =
        μ_seq t - α * (m : ℝ)⁻¹ * ∑ i ∈ S, (η_l * μ_seq t + ∫ ω, (e t i ω).ofLp 0 ∂P) := by
      intro S _
      simp_rw [hcoord S]
      have hterm_i : ∀ i ∈ S,
          ∫ ω, α * (η_l * (θ t ω).ofLp 0 + (e t i ω).ofLp 0) ∂P =
          α * (η_l * μ_seq t + ∫ ω, (e t i ω).ofLp 0 ∂P) := fun i _ ↦ by
        rw [integral_const_mul, integral_add (Integrable.of_finite) (Integrable.of_finite),
          integral_const_mul]
      rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul,
        integral_finsetSum S fun i _ ↦ Integrable.of_finite, Finset.sum_congr rfl hterm_i,
        ← Finset.mul_sum]
      dsimp only [μ_seq]; ring
    rw [Finset.sum_congr rfl hS_int]
    have hswap_S : ∑ S ∈ Sm, ∑ i ∈ S, (η_l * μ_seq t + ∫ ω, (e t i ω).ofLp 0 ∂P) =
        ∑ i : Fin n, ((Sm.filter (fun S ↦ i ∈ S)).card : ℝ) *
          (η_l * μ_seq t + ∫ ω, (e t i ω).ofLp 0 ∂P) := by
      have h1 : ∀ S ∈ Sm, ∑ i ∈ S, (η_l * μ_seq t + ∫ ω, (e t i ω).ofLp 0 ∂P) =
          ∑ i : Fin n, if i ∈ S then (η_l * μ_seq t + ∫ ω, (e t i ω).ofLp 0 ∂P) else 0 :=
        fun S _ ↦ by rw [← Finset.sum_filter, Finset.filter_univ_mem]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcnt : ∀ i : Fin n, ((Sm.filter (fun S ↦ i ∈ S)).card : ℝ) =
        (m : ℝ) * (Nat.choose n m : ℝ) / (n : ℝ) := fun i ↦ by
      rw [eq_div_iff hn_pos.ne']
      exact_mod_cast card_powersetCard_filter_mem_mul hm1 hmn i
    have hcard_Sm : (Sm.card : ℝ) = Nat.choose n m := by simp [Sm]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard_Sm, ← Finset.mul_sum,
      hswap_S]
    simp_rw [hcnt, ← Finset.mul_sum]
    have havg_sum : ∑ i : Fin n, (η_l * μ_seq t + ∫ ω, (e t i ω).ofLp 0 ∂P) =
        (n : ℝ) * η_l * μ_seq t + (n : ℝ) * ν_seq t := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      dsimp only [ν_seq]
      field_simp [hn_pos.ne']
    rw [havg_sum]
    field_simp [hch_pos.ne', hm_pos.ne', hn_pos.ne']
    ring
  have he_client : ∀ i : Fin n,
      ∫ ω, (e (t + 1) i ω).ofLp 0 ∂P =
      (1 - α * ((m : ℝ) / (n : ℝ))) * ∫ ω, (e t i ω).ofLp 0 ∂P +
        ((m : ℝ) / (n : ℝ)) * q * η_l * μ_seq t := by
    intro i
    let Fe : Finset (Fin n) → _ → ℝ := fun S ω ↦
      if i ∈ S then (e t i ω + η_l • θ t ω - C (η_l • θ t ω + e t i ω)).ofLp 0
      else (e t i ω).ofLp 0
    have hFe_sm : ∀ S ∈ Sm, StronglyMeasurable[roundPreSamplingSigma ℱ g θ 1 η_l t] (Fe S) := by
      intro S _
      have hth_pre : StronglyMeasurable[roundPreSamplingSigma ℱ g θ 1 η_l t] (θ t) :=
        (hsm t).1.mono (by rw [roundPreSamplingSigma_def]; exact le_sup_left)
      have he_pre : StronglyMeasurable[roundPreSamplingSigma ℱ g θ 1 η_l t] (e t i) :=
        ((hsm t).2 i).mono (by rw [roundPreSamplingSigma_def]; exact le_sup_left)
      by_cases hi : i ∈ S
      · simp only [Fe, hi, ↓reduceIte]
        have hvec := ((he_pre.add (hth_pre.const_smul η_l)).sub
          ((hC_meas.comp ((hth_pre.const_smul η_l).add
            he_pre).measurable).stronglyMeasurable))
        exact (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp_stronglyMeasurable hvec
      · simp only [Fe, hi, ↓reduceIte]
        exact (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp_stronglyMeasurable he_pre
    have he_pt : (fun ω ↦ (e (t + 1) i ω).ofLp 0) = fun ω ↦ Fe (M_samp t ω) ω := by
      ext ω; dsimp only [e, Fe]; rw [fedEfPartialSeq_succ]; dsimp only
      simp_rw [hΔ_eq']
      by_cases hi : i ∈ M_samp t ω <;> simp [hi]
    have hunif_e := (integral_uniformClientSampling_eq hsamp ht Fe hFe_sm
      (fun _ _ ↦ Integrable.of_finite)).2
    have hFe_val : ∀ S ∈ Sm, ∫ ω, Fe S ω ∂P =
        if i ∈ S then q * ∫ ω, (e t i ω).ofLp 0 ∂P + q * η_l * μ_seq t
        else ∫ ω, (e t i ω).ofLp 0 ∂P := by
      intro S _
      by_cases hi : i ∈ S
      · simp only [Fe, hi, ↓reduceIte]
        have hpt : ∀ ω, (e t i ω + η_l • θ t ω - C (η_l • θ t ω + e t i ω)).ofLp 0 =
            q * (e t i ω).ofLp 0 + q * η_l * (θ t ω).ofLp 0 := fun ω ↦ by
          simp only [C, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        simp_rw [hpt]
        rw [integral_add Integrable.of_finite Integrable.of_finite,
          integral_const_mul, integral_const_mul]
      · simp only [Fe, hi, ↓reduceIte]
    change ∫ ω, (e (t + 1) i ω).ofLp 0 ∂P = _
    rw [he_pt, hunif_e]
    have hsplit : ∑ S ∈ Sm, ∫ ω, Fe S ω ∂P =
        ((Sm.filter (fun S ↦ i ∈ S)).card : ℝ) *
          (q * ∫ ω, (e t i ω).ofLp 0 ∂P + q * η_l * μ_seq t) +
        ((Sm.filter (fun S ↦ i ∉ S)).card : ℝ) * ∫ ω, (e t i ω).ofLp 0 ∂P := by
      have h1 : ∀ S ∈ Sm, ∫ ω, Fe S ω ∂P =
          (if i ∈ S then (q * ∫ ω, (e t i ω).ofLp 0 ∂P + q * η_l * μ_seq t) else 0) +
          (if i ∉ S then ∫ ω, (e t i ω).ofLp 0 ∂P else 0) := fun S hS ↦ by
        rw [hFe_val S hS]; by_cases hi : i ∈ S <;> simp [hi]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_filter,
        ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hc_in : (Nat.choose n m : ℝ)⁻¹ * ((Sm.filter (fun S ↦ i ∈ S)).card : ℝ) =
        (m : ℝ) / (n : ℝ) := by
      have hm' : ((Sm.filter (fun S ↦ i ∈ S)).card : ℝ) * n = m * Nat.choose n m := by
        exact_mod_cast card_powersetCard_filter_mem_mul hm1 hmn i
      field_simp [hn_pos.ne', hch_pos.ne']; linarith
    have hc_out : (Nat.choose n m : ℝ)⁻¹ * ((Sm.filter (fun S ↦ i ∉ S)).card : ℝ) =
        1 - (m : ℝ) / (n : ℝ) := by
      have hp_nat : (Sm.filter (fun S ↦ i ∈ S)).card + (Sm.filter (fun S ↦ i ∉ S)).card =
          Sm.card := Finset.card_filter_add_card_filter_not (fun S ↦ i ∈ S)
      have hSm_card : Sm.card = Nat.choose n m := by simp [Sm]
      rw [hSm_card] at hp_nat
      have hp' : ((Sm.filter (fun S ↦ i ∈ S)).card : ℝ) +
          ((Sm.filter (fun S ↦ i ∉ S)).card : ℝ) = Nat.choose n m := by exact_mod_cast hp_nat
      have h1 := congrArg (fun r ↦ r * (Nat.choose n m : ℝ)) hc_in
      field_simp [hch_pos.ne', hn_pos.ne'] at h1
      have h_diff : ((Sm.filter (fun S ↦ i ∉ S)).card : ℝ) * (n : ℝ) =
          (Nat.choose n m : ℝ) * ((n : ℝ) - (m : ℝ)) := by nlinarith
      field_simp [hch_pos.ne', hn_pos.ne']; linarith
    rw [hsplit, mul_add, ← mul_assoc, ← mul_assoc, hc_in, hc_out]
    dsimp only [α]
    ring
  refine ⟨hμ_succ, ?_⟩
  dsimp only [ν_seq]
  simp_rw [he_client, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn_pos.ne']

private lemma partial_counterexample_ind_bound
    {T m n : ℕ} (hT : 1 ≤ T) (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (hn_eq : n = (16 * T) * (16 * T)) (hm_eq : m = 16 * T)
    {α q η_l : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1 / 24)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hα_eq : 1 - q = α)
    (hη_l_pos : 0 < η_l) (hη_l_le : η_l ≤ 1 / 53760)
    (hT_le : (T : ℝ) * α * η_l ≤ 1 / 3)
    {μ_seq ν_seq : ℕ → ℝ} (hμ0 : μ_seq 0 = 1) (hν0 : ν_seq 0 = 0)
    (hrec : ∀ t < T,
      μ_seq (t + 1) = (1 - α * η_l) * μ_seq t - α * ν_seq t ∧
      ν_seq (t + 1) = (1 - α * ((m : ℝ) / (n : ℝ))) * ν_seq t +
        ((m : ℝ) / (n : ℝ)) * q * η_l * μ_seq t) :
    ∀ t ≤ T,
      0 ≤ ν_seq t ∧ ν_seq t ≤ (t : ℝ) * ((m : ℝ) / (n : ℝ)) * η_l ∧
      1 - (3 / 2 : ℝ) * (t : ℝ) * α * η_l ≤ μ_seq t ∧ μ_seq t ≤ 1 := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hm1.trans hmn)
  have h_dummy : 1 - q = α := hα_eq
  intro t ht
  induction t with
  | zero => rw [hμ0, hν0]; norm_num
  | succ t ih =>
    have ht_lt : t < T := Nat.lt_of_succ_le ht
    obtain ⟨hν0_t, hν_le_t, hμ_lb_t, hμ_ub_t⟩ := ih ht_lt.le
    obtain ⟨hμ_rec, hν_rec⟩ := hrec t ht_lt
    have ht_le_T : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht_lt.le
    have hαη_nn : 0 ≤ α * η_l := mul_nonneg hα_pos.le hη_l_pos.le
    have htαη : (t : ℝ) * α * η_l ≤ (T : ℝ) * α * η_l := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right ht_le_T hαη_nn
    have hμ_ge_half : (1 / 2 : ℝ) ≤ μ_seq t := by linarith only [hμ_lb_t, htαη, hT_le]
    have hmn_eq : (m : ℝ) / (n : ℝ) = ((16 * (T : ℝ)))⁻¹ := by
      rw [hm_eq, hn_eq]; push_cast; field_simp [hT_pos.ne']
    have ht_mn : (t : ℝ) * ((m : ℝ) / (n : ℝ)) ≤ 1 / 16 := by
      rw [hmn_eq]
      calc (t : ℝ) * ((16 * (T : ℝ)))⁻¹
          ≤ (T : ℝ) * ((16 * (T : ℝ)))⁻¹ := mul_le_mul_of_nonneg_right ht_le_T (by positivity)
        _ = 1 / 16 := by field_simp [hT_pos.ne']
    have hν_le_16 : ν_seq t ≤ (1 / 16 : ℝ) * η_l := by
      exact hν_le_t.trans (mul_le_mul_of_nonneg_right ht_mn hη_l_pos.le)
    have hν_le_half_μ : ν_seq t ≤ (1 / 2 : ℝ) * η_l * μ_seq t := by
      have h1 : (1 / 16 : ℝ) * η_l ≤ (1 / 4 : ℝ) * η_l := by linarith only [hη_l_pos]
      have h2 : (1 / 4 : ℝ) * η_l = (1 / 2 : ℝ) * η_l * (1 / 2 : ℝ) := by ring
      have h3 : (1 / 2 : ℝ) * η_l * (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * η_l * μ_seq t :=
        mul_le_mul_of_nonneg_left hμ_ge_half (by positivity)
      linarith only [hν_le_16, h1, h2, h3]
    have hmn_le1 : (m : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hmn)
    have h1_αmn_nn : 0 ≤ 1 - α * ((m : ℝ) / (n : ℝ)) := by
      have h1 : α * ((m : ℝ) / (n : ℝ)) ≤ α * 1 := mul_le_mul_of_nonneg_left hmn_le1 hα_pos.le
      linarith only [h1, hα_le]
    have hν_succ_nn : 0 ≤ ν_seq (t + 1) := by
      rw [hν_rec]
      have h1 : 0 ≤ (1 - α * ((m : ℝ) / (n : ℝ))) * ν_seq t := mul_nonneg h1_αmn_nn hν0_t
      have h2 : 0 ≤ ((m : ℝ) / (n : ℝ)) * q * η_l * μ_seq t :=
        mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hq0) hη_l_pos.le)
          (by linarith only [hμ_ge_half])
      linarith only [h1, h2]
    have hν_succ_le : ν_seq (t + 1) ≤ ((t + 1 : ℕ) : ℝ) * ((m : ℝ) / (n : ℝ)) * η_l := by
      rw [hν_rec]
      have h1 : (1 - α * ((m : ℝ) / (n : ℝ))) * ν_seq t ≤ 1 * ν_seq t := by
        refine mul_le_mul_of_nonneg_right ?_ hν0_t
        have : 0 ≤ α * ((m : ℝ) / (n : ℝ)) := by positivity
        linarith only [this]
      have hq_le1 : q * μ_seq t ≤ 1 :=
        (mul_le_mul hq1.le hμ_ub_t (by linarith only [hμ_ge_half]) zero_le_one).trans_eq (one_mul 1)
      have h2 : ((m : ℝ) / (n : ℝ)) * q * η_l * μ_seq t ≤ ((m : ℝ) / (n : ℝ)) * η_l := by
        have h3 : ((m : ℝ) / (n : ℝ)) * η_l * (q * μ_seq t) ≤ ((m : ℝ) / (n : ℝ)) * η_l * 1 :=
          mul_le_mul_of_nonneg_left hq_le1 (by positivity)
        linarith only [h3]
      push_cast
      linarith only [h1, h2, hν_le_t]
    have hμ_succ_ub : μ_seq (t + 1) ≤ 1 := by
      rw [hμ_rec]
      have h1_αη_nn : 0 ≤ 1 - α * η_l := by
        have h1 : α * η_l ≤ (1 / 24 : ℝ) * (1 / 53760) :=
          mul_le_mul hα_le hη_l_le hη_l_pos.le (by norm_num)
        linarith only [h1]
      have h1 : (1 - α * η_l) * μ_seq t ≤ 1 * 1 :=
        mul_le_mul (by linarith only [hαη_nn]) hμ_ub_t (by linarith only [hμ_ge_half]) zero_le_one
      have h2 : 0 ≤ α * ν_seq t := mul_nonneg hα_pos.le hν0_t
      linarith only [h1, h2]
    have hμ_succ_lb : 1 - (3 / 2 : ℝ) * ((t + 1 : ℕ) : ℝ) * α * η_l ≤ μ_seq (t + 1) := by
      rw [hμ_rec]
      have hαν : α * ν_seq t ≤ α * ((1 / 2 : ℝ) * η_l * μ_seq t) :=
        mul_le_mul_of_nonneg_left hν_le_half_μ hα_pos.le
      have hprod1 : (1 - (3 / 2 : ℝ) * α * η_l) * μ_seq t ≤
          (1 - α * η_l) * μ_seq t - α * ν_seq t := by
        linarith only [hαν]
      have hfac_nn : 0 ≤ 1 - (3 / 2 : ℝ) * α * η_l := by
        have h1 : α * η_l ≤ (1 / 24 : ℝ) * (1 / 53760) :=
          mul_le_mul hα_le hη_l_le hη_l_pos.le (by norm_num)
        linarith only [h1]
      have hprod2 : (1 - (3 / 2 : ℝ) * α * η_l) * (1 - (3 / 2 : ℝ) * (t : ℝ) * α * η_l) ≤
          (1 - (3 / 2 : ℝ) * α * η_l) * μ_seq t :=
        mul_le_mul_of_nonneg_left hμ_lb_t hfac_nn
      have hsq_nn : 0 ≤ ((3 / 2 : ℝ) * α * η_l) * ((3 / 2 : ℝ) * (t : ℝ) * α * η_l) := by positivity
      have hprod_quad : 1 - (3 / 2 : ℝ) * ((t : ℝ) + 1) * α * η_l ≤
          (1 - (3 / 2 : ℝ) * α * η_l) * (1 - (3 / 2 : ℝ) * (t : ℝ) * α * η_l) := by
        linarith only [hsq_nn]
      push_cast
      linarith only [hprod1, hprod2, hprod_quad]
    exact ⟨hν_succ_nn, hν_succ_le, hμ_succ_lb, hμ_succ_ub⟩

/-- **Erratum 6 counterexample (`arxiv.tex:443`)**: Under the un-repaired step-size condition
`32 * C₁ * K * L * η * η_l ≤ 1` in Theorem 4 (`\label{theo:partial-simple}`, `arxiv.tex:443`),
there is no universal constant $M \in \mathbb{R}$ validating the Theorem 4 bound across all
without-replacement partial-participation parameters $(n, m, T, q, \eta, \eta_l)$. Specifically, for
any $M \in \mathbb{R}$, choosing $1 - q = \frac{1}{24(\lfloor \max(M, 0) \rfloor + 1)}$,
$\eta = 1$, $\eta_l = \frac{1}{53760 C_1}$, $T = \lfloor \frac{1}{3(1 - q)\eta_l}\rfloor$,
$N = 16 T$, $n = N^2$, $m = N$, $d = 1$, $K = 1$, $L = 1$, $\sigma = \sigma_g = 0$,
$f_i(\theta) = \frac{1}{2}\|\theta\|^2$, $\theta_0 = e_0$, and $\mathcal{C}(x) = (1 - q) x$
satisfies all standing assumptions, `IsUniformClientSampling`, and all five literal step-size
bounds of `arxiv.tex:443`, while $M$ times the Theorem 4 right-hand side is strictly smaller than
the expected squared gradient norm. -/
theorem exists_fedEfPartial_missing_ratio_counterexample (M : ℝ) :
    ∃ (n d T K m : ℕ) (Ω : Type) (m₀ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (ℱ : Filtration ℕ m₀) (L q η η_l σ σ_g : ℝ)
      (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
      (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
      (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (M_samp : ℕ → Ω → Finset (Fin n))
      (θStar : EuclideanSpace ℝ (Fin d)),
      let C' : ℝ := ((n - m : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)
      let C₁ : ℝ := q ^ 2 / (1 - q ^ 2) ^ 3
      1 ≤ T ∧ 1 ≤ K ∧ 1 ≤ n ∧ Measurable C ∧ IsDeviateCompressor C q ∧
      IsSmoothClients L f gradF ∧
      HasBoundedVariance P ℱ gradF g
        (fun t ω ↦ (fedEfPartialSeq θ₀ C g M_samp K m η η_l t ω).theta) T K η_l σ σ_g ∧
      0 < η ∧ 0 < η_l ∧
      HasCompressionDiscrepancy P C
        (fun t i ω ↦ localDelta
          (fun ω' ↦ (fedEfPartialSeq θ₀ C g M_samp K m η η_l t ω').theta) g t η_l K i ω)
        (fun t i ω ↦ (fedEfPartialSeq θ₀ C g M_samp K m η η_l t ω).err i) T q ∧
      IsUniformClientSampling P ℱ g
        (fun t ω ↦ (fedEfPartialSeq θ₀ C g M_samp K m η η_l t ω).theta) M_samp T K m η_l ∧
      6 * (K : ℝ) * L * η_l ≤ 1 ∧
      96 * C' * (K : ℝ) * L * η * η_l ≤ (m : ℝ) ∧
      53760 * ((n - m : ℕ) : ℝ) * C₁ * (K : ℝ) * L * η * η_l ≤ (m : ℝ) ^ 2 ∧
      4 * (K : ℝ) * L * η * η_l ≤ 1 ∧
      32 * C₁ * (K : ℝ) * L * η * η_l ≤ 1 ∧
      IsMinOn (clientAvgObj f) Set.univ θStar ∧
      M * ((∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar) /
          (η * η_l * (T : ℝ) * (K : ℝ)) +
        (η * η_l * L / (m : ℝ) + 8 * η * η_l * C₁ * L * (n : ℝ) / (m : ℝ) ^ 2) * σ ^ 2 +
        (3 * η * η_l * C' * (K : ℝ) * L / (m : ℝ)) * σ_g ^ 2 +
        ((5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 +
          15 * η * η_l ^ 3 * C' * (K : ℝ) ^ 2 * L ^ 3 / (m : ℝ) +
          560 * η * η_l * C₁ * ((n - m : ℕ) : ℝ) * L / (m : ℝ) ^ 2) *
          (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2)) <
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          ∫ ω,
            ‖clientAvgGrad gradF ((fedEfPartialSeq θ₀ C g M_samp K m η η_l t ω).theta)‖ ^ 2 ∂P := by
  let M' : ℝ := max M 0
  let R : ℕ := Nat.floor M' + 1
  have hR : 1 ≤ R := Nat.le_add_left 1 _
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hM'_lt_R : M' < (R : ℝ) := by exact_mod_cast Nat.lt_floor_add_one M'
  obtain ⟨hα_pos, hα_le, hq0, hq1, hC1_ge1, hη_l_pos, hη_l_le, hT_ge2, hT_le_real, hT_gt_half⟩ :=
    ceParams_bounds hR
  let α := ceAlpha R
  let q := ceQ R
  let C₁ := ceC1 R
  let η : ℝ := 1
  let η_l := ceEtaL R
  let T := ceT R
  have hT : 1 ≤ T := le_trans (by decide) hT_ge2
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  let N : ℕ := 16 * T
  let n : ℕ := N * N
  let m : ℕ := N
  have hN_ge32 : 32 ≤ N := by omega
  have hm1 : 1 ≤ m := by omega
  have hmn : m ≤ n := Nat.le_mul_self N
  have hn1 : 1 ≤ n := hm1.trans hmn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  let Sm := Finset.powersetCard m (Finset.univ : Finset (Fin n))
  have hSm_pos : 0 < Sm.card := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos hmn
  let S₀ : ↥Sm := ⟨(Finset.card_pos.mp hSm_pos).choose, (Finset.card_pos.mp hSm_pos).choose_spec⟩
  let _hn_Sm : Nonempty ↥Sm := ⟨S₀⟩
  let Ω := Fin T → ↥Sm
  let m₀ : MeasurableSpace Ω := inferInstance
  let P : Measure Ω := partialSampleMeasure n m T hmn
  have _hp_P : IsProbabilityMeasure P := partialSampleMeasure_prob hmn
  let M_samp : ℕ → Ω → Finset (Fin n) := fun t ω ↦ if h : t < T then (ω ⟨t, h⟩).1 else S₀.1
  let ℱ : Filtration ℕ m₀ :=
    { seq := fun k ↦ ⨆ (s : Fin T) (_ : s.1 + 1 ≤ k),
        MeasurableSpace.comap (fun ω : Ω ↦ ω s) inferInstance
      mono' := fun _ _ hab ↦ iSup_mono fun _ ↦ iSup_mono' fun hs ↦ ⟨le_trans hs hab, le_rfl⟩
      le' := fun _ ↦ iSup_le fun s ↦ iSup_le fun _ ↦ (measurable_pi_apply s).comap_le }
  let C : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ (1 - q) • x
  have hC_meas : Measurable C := measurable_const_smul (1 - q)
  have hC_comp : ∀ x : EuclideanSpace ℝ (Fin 1), ‖C x - x‖ ^ 2 = q ^ 2 * ‖x‖ ^ 2 := fun x ↦ by
    have hsub : C x - x = (-q) • x := by dsimp only [C]; rw [sub_smul, one_smul]; module
    rw [hsub, norm_smul, norm_neg, Real.norm_of_nonneg hq0, mul_pow]
  have hC : IsDeviateCompressor C q :=
    isDeviateCompressor_iff.mpr ⟨hq0, hq1, fun x ↦ (hC_comp x).le⟩
  let f : Fin n → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ θ ↦ ‖θ‖ ^ 2 / 2
  let gradF : Fin n → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ θ ↦ θ
  let g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ _ _ _ θ ↦ θ
  let θ₀ : Ω → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 1
  let θStar : EuclideanSpace ℝ (Fin 1) := 0
  let θ : ℕ → Ω → EuclideanSpace ℝ (Fin 1) :=
    fun t ω ↦ (fedEfPartialSeq θ₀ C g M_samp 1 m η η_l t ω).theta
  let e : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin 1) :=
    fun t i ω ↦ (fedEfPartialSeq θ₀ C g M_samp 1 m η η_l t ω).err i
  have havg_grad : ∀ v : EuclideanSpace ℝ (Fin 1), clientAvgGrad gradF v = v := fun v ↦ by
    simp only [clientAvgGrad_def, gradF, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul]
  have hsmooth : IsSmoothClients 1 f gradF :=
    ⟨zero_le_one, fun _ ↦ TauCeti.hasLipschitzGrad_half_norm_sq⟩
  have hmin : IsMinOn (clientAvgObj f) Set.univ θStar := fun x _ ↦ by
    change clientAvgObj f θStar ≤ clientAvgObj f x
    have h0 : clientAvgObj f θStar = 0 := by simp [clientAvgObj_def, f, θStar]
    have hx : clientAvgObj f x = ‖x‖ ^ 2 / 2 := by
      simp only [clientAvgObj_def, f, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hn_pos.ne']
    rw [h0, hx]; positivity
  have hdep_seq : ∀ t : ℕ,
      (∀ ω₁ ω₂ : Ω, (∀ s : Fin T, s.1 < t → ω₁ s = ω₂ s) → θ t ω₁ = θ t ω₂) ∧
      (∀ i : Fin n, ∀ ω₁ ω₂ : Ω, (∀ s : Fin T, s.1 < t → ω₁ s = ω₂ s) → e t i ω₁ = e t i ω₂) := by
    intro t
    induction t with
    | zero => refine ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
    | succ t ih =>
      have hM : ∀ ω₁ ω₂ : Ω, (∀ s : Fin T, s.1 < t + 1 → ω₁ s = ω₂ s) →
          M_samp t ω₁ = M_samp t ω₂ := fun ω₁ ω₂ hω ↦ by
        dsimp only [M_samp]; split_ifs with ht
        · exact congrArg Subtype.val (hω ⟨t, ht⟩ (Nat.lt_succ_self t))
        · rfl
      refine ⟨fun ω₁ ω₂ hω ↦ ?_, fun i ω₁ ω₂ hω ↦ ?_⟩
      · have hlt : ∀ s : Fin T, s.1 < t → ω₁ s = ω₂ s := fun s hs ↦ hω s (Nat.lt_succ_of_lt hs)
        have hth := ih.1 ω₁ ω₂ hlt
        have herr : ∀ j, e t j ω₁ = e t j ω₂ := fun j ↦ ih.2 j ω₁ ω₂ hlt
        have hMt := hM ω₁ ω₂ hω
        have hΔ : ∀ j, localDelta (fun ω' ↦ θ t ω') g t η_l 1 j ω₁ =
            localDelta (fun ω' ↦ θ t ω') g t η_l 1 j ω₂ := fun j ↦ by
          simp [localDelta_def, localTheta_zero, g, hth]
        dsimp only [θ, e] at hth herr hΔ ⊢
        rw [fedEfPartialSeq_succ, fedEfPartialSeq_succ]; dsimp only
        rw [hth, hMt]
        congr 3; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hΔ j, herr j]
      · have hlt : ∀ s : Fin T, s.1 < t → ω₁ s = ω₂ s := fun s hs ↦ hω s (Nat.lt_succ_of_lt hs)
        have hth := ih.1 ω₁ ω₂ hlt
        have herr := ih.2 i ω₁ ω₂ hlt
        have hMt := hM ω₁ ω₂ hω
        have hΔ : localDelta (fun ω' ↦ θ t ω') g t η_l 1 i ω₁ =
            localDelta (fun ω' ↦ θ t ω') g t η_l 1 i ω₂ := by
          simp [localDelta_def, localTheta_zero, g, hth]
        dsimp only [e] at herr hΔ ⊢
        rw [fedEfPartialSeq_succ, fedEfPartialSeq_succ]; dsimp only
        rw [hMt, herr, hΔ]
  have hsm_ℱ : ∀ t : ℕ,
      StronglyMeasurable[ℱ (t * 1)] (θ t) ∧
      ∀ i : Fin n, StronglyMeasurable[ℱ (t * 1)] (e t i) := by
    intro t
    let S_t : Finset (Fin T) := Finset.univ.filter (fun s : Fin T ↦ s.1 < t)
    have hm_le : (⨆ s ∈ S_t, MeasurableSpace.comap (fun ω : Ω ↦ ω s) inferInstance) ≤
        ℱ (t * 1) := by
      refine iSup₂_le fun s hs ↦ ?_
      have hst : s.1 + 1 ≤ t * 1 := by have := (Finset.mem_filter.mp hs).2; omega
      exact le_iSup_of_le s (le_iSup_of_le hst le_rfl)
    refine ⟨((measurable_pi_coordSubset S_t fun ω₁ ω₂ hω ↦
        (hdep_seq t).1 ω₁ ω₂ fun s hs ↦
          hω s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)).mono hm_le
            le_rfl).stronglyMeasurable,
      fun i ↦ ((measurable_pi_coordSubset S_t fun ω₁ ω₂ hω ↦
        (hdep_seq t).2 i ω₁ ω₂ fun s hs ↦
          hω s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)).mono hm_le
            le_rfl).stronglyMeasurable⟩
  have hvar : HasBoundedVariance P ℱ gradF g θ T 1 η_l 0 0 := by
    refine ⟨le_rfl, le_rfl, fun t _ ↦ ⟨(hsm_ℱ t).1, memLp_of_finite_norm _⟩,
      fun t _ i k hk ↦ ?_, fun t _ k _ i j _ ↦ ?_, fun t _ ↦ ?_⟩
    · have hk0 : k = 0 := Nat.lt_one_iff.mp hk; subst hk0
      have hfun : localGrad (θ t) g t η_l i 0 = θ t := rfl
      have hsm_t := (hsm_ℱ t).1.mono (ℱ.mono (by omega : t * 1 ≤ t * 1 + 0))
      have hsm_t1 := hsm_t.mono (ℱ.mono (by omega : t * 1 + 0 ≤ t * 1 + 0 + 1))
      have hce := condExp_of_stronglyMeasurable (ℱ.le (t * 1 + 0)) hsm_t
        ((memLp_of_finite_norm (P := P) (θ t)).integrable one_le_two)
      refine ⟨hsm_t1, memLp_of_finite_norm (P := P) _, ?_, ?_⟩
      · rw [hfun, hce]; exact ae_of_all P fun _ ↦ rfl
      · simp [localTheta_zero, g, gradF]
    · have hzero : ∀ ω, localGrad (θ t) g t η_l i k ω -
          gradF i (localTheta (θ t) g t η_l i k ω) = 0 := fun ω ↦ by
        simp [localGrad_def, g, gradF]
      have hzero' : ∀ ω, localGrad (θ t) g t η_l j k ω -
          gradF j (localTheta (θ t) g t η_l j k ω) = 0 := fun ω ↦ by
        simp [localGrad_def, g, gradF]
      simp [localGrad_def, g, gradF]
    · simp [gradF, havg_grad]
  have hdisc : HasCompressionDiscrepancy P C
      (fun t i ω ↦ localDelta (fun ω' ↦ θ t ω') g t η_l 1 i ω) e T q := by
    refine ⟨hq0, hq1, fun t _ ↦ ?_⟩
    have hpt : ∀ ω, ‖(n : ℝ)⁻¹ • ∑ i : Fin n,
          C (localDelta (fun ω' ↦ θ t ω') g t η_l 1 i ω + e t i ω) -
        (n : ℝ)⁻¹ • ∑ i : Fin n,
          (localDelta (fun ω' ↦ θ t ω') g t η_l 1 i ω + e t i ω)‖ ^ 2 =
        q ^ 2 * ‖(n : ℝ)⁻¹ • ∑ i : Fin n,
          (localDelta (fun ω' ↦ θ t ω') g t η_l 1 i ω + e t i ω)‖ ^ 2 := fun ω ↦ by
      have hC_lin : (n : ℝ)⁻¹ • ∑ i : Fin n,
            C (localDelta (fun ω' ↦ θ t ω') g t η_l 1 i ω + e t i ω) =
          C ((n : ℝ)⁻¹ • ∑ i : Fin n,
            (localDelta (fun ω' ↦ θ t ω') g t η_l 1 i ω + e t i ω)) := by
        dsimp only [C]; rw [← Finset.smul_sum, smul_comm]
      rw [hC_lin, hC_comp]
    simp_rw [hpt, integral_const_mul, le_refl]
  have hsamp : IsUniformClientSampling P ℱ g θ M_samp T 1 m η_l := by
    refine ⟨hm1, hmn, fun t ht ↦ ⟨fun ω ↦ ?_, ?_, fun S hS ↦ ?_, ?_⟩⟩
    · dsimp only [M_samp]; rw [dite_eq_left ht]; exact (ω ⟨t, ht⟩).2
    · have hfn : M_samp t = fun ω ↦ (ω ⟨t, ht⟩).1 := by ext ω i; simp [M_samp, ht]
      rw [hfn]
      refine measurable_subtype_coe.comp (measurable_iff_comap_le.mpr ?_)
      have hle : (⟨t, ht⟩ : Fin T).1 + 1 ≤ (t + 1) * 1 := by simp
      exact le_iSup_of_le (⟨t, ht⟩ : Fin T) (le_iSup_of_le hle le_rfl)
    · have hfn : M_samp t = fun ω ↦ (ω ⟨t, ht⟩).1 := by ext ω i; simp [M_samp, ht]
      rw [hfn]
      exact partialSampleMeasure_apply_finset hmn ⟨t, ht⟩ S hS
    · have hfn : M_samp t = fun ω ↦ (ω ⟨t, ht⟩).1 := by ext ω i; simp [M_samp, ht]
      rw [hfn]
      have hpre_le : roundPreSamplingSigma ℱ g θ 1 η_l t ≤
          ⨆ s ∈ (Finset.univ.erase ⟨t, ht⟩ : Finset (Fin T)),
            MeasurableSpace.comap (fun ω : Ω ↦ ω s) inferInstance := by
        rw [roundPreSamplingSigma_def]
        refine sup_le ?_ (iSup_le fun i ↦ iSup_le fun k ↦ ?_)
        · refine iSup₂_le fun s hs ↦ ?_
          have hne : s ≠ ⟨t, ht⟩ := fun h ↦ by have : s.1 = t := congrArg Fin.val h; omega
          exact le_iSup_of_le s
            (le_iSup_of_le (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ s⟩) le_rfl)
        · have hk0 : k = 0 := Fin.eq_zero k
          have hcomp : localGrad (θ t) g t η_l i k.1 = θ t := by rw [hk0]; rfl
          rw [hcomp]
          have hsm := measurable_pi_coordSubset
            (Finset.univ.filter (fun s : Fin T ↦ s.1 < t)) fun ω₁ ω₂ hω ↦
              (hdep_seq t).1 ω₁ ω₂ fun s hs ↦
                hω s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
          refine hsm.comap_le.trans (iSup₂_le fun s hs ↦ ?_)
          have hne : s ≠ ⟨t, ht⟩ := fun h ↦ by
            have hlt := (Finset.mem_filter.mp hs).2
            have heq : s.1 = t := congrArg Fin.val h
            omega
          exact le_iSup_of_le s
            (le_iSup_of_le (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ s⟩) le_rfl)
      exact indep_of_indep_of_le_right (partialSampleMeasure_indep hmn ⟨t, ht⟩) hpre_le
  have hstep1 : 6 * ((1 : ℕ) : ℝ) * 1 * η_l ≤ 1 := by
    push_cast; linarith only [hη_l_pos, hη_l_le]
  have hC'_le1 : (((n - m : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) ≤ 1 := by
    have hn2 : 2 ≤ n := by dsimp only [n]; nlinarith only [hN_ge32]
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_one hn1_pos]; exact_mod_cast show n - m ≤ n - 1 by omega
  have hstep2 : 96 * (((n - m : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) * ((1 : ℕ) : ℝ) * 1 * η * η_l ≤
      (m : ℝ) := by
    push_cast
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have h96 : 96 * η_l ≤ 1 := by linarith only [hη_l_pos, hη_l_le]
    have hC'_nn : 0 ≤ ((n - m : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) := by positivity
    nlinarith only [hC'_nn, hC'_le1, h96, hm_ge1, show η = 1 from rfl]
  have hmul_53760 : 53760 * C₁ * η * η_l = 1 := by
    dsimp only [η, η_l, C₁, ceEtaL]
    have hC1_pos : 0 < ceC1 R := by linarith only [hC1_ge1]
    field_simp [hC1_pos.ne']
  have hstep3 : 53760 * ((n - m : ℕ) : ℝ) * C₁ * ((1 : ℕ) : ℝ) * 1 * η * η_l ≤ (m : ℝ) ^ 2 := by
    push_cast
    have hnm_le : ((n - m : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n m
    have hn_eq_m2 : (n : ℝ) = (m : ℝ) ^ 2 := by dsimp only [n, m]; push_cast; ring
    nlinarith only [hnm_le, hn_eq_m2, hmul_53760, show 0 ≤ (m : ℝ) ^ 2 by positivity]
  have hstep4 : 4 * ((1 : ℕ) : ℝ) * 1 * η * η_l ≤ 1 := by
    push_cast; dsimp only [η]; linarith only [hη_l_pos, hη_l_le]
  have hstep5 : 32 * C₁ * ((1 : ℕ) : ℝ) * 1 * η * η_l ≤ 1 := by
    push_cast; linarith only [hmul_53760]
  have hrec := partial_counterexample_coord_rec hm1 hmn P θ₀ M_samp hsamp hsm_ℱ
  dsimp only at hrec
  have hα_eq : 1 - q = α := by dsimp only [q, α, ceQ]; ring
  let μ_seq : ℕ → ℝ := fun t ↦ ∫ ω, (θ t ω).ofLp 0 ∂P
  let ν_seq : ℕ → ℝ := fun t ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, (e t i ω).ofLp 0 ∂P
  have hμ0 : μ_seq 0 = 1 := by
    have hpt : ∀ ω, (θ 0 ω).ofLp 0 = 1 := fun ω ↦ by simp [θ, fedEfPartialSeq_zero, θ₀]
    simp [μ_seq, hpt]
  have hν0 : ν_seq 0 = 0 := by
    have hpt : ∀ i ω, (e 0 i ω).ofLp 0 = 0 := fun i ω ↦ by simp [e, fedEfPartialSeq_zero]
    simp [ν_seq, hpt]
  have hT_α_ηl : (T : ℝ) * α * η_l ≤ 1 / 3 := by
    have h1 : (T : ℝ) ≤ 1 / (3 * α * η_l) := hT_le_real
    rw [le_div_iff₀ (by positivity)] at h1
    linarith only [h1]
  have hrec_α : ∀ t < T,
      μ_seq (t + 1) = (1 - α * η_l) * μ_seq t - α * ν_seq t ∧
      ν_seq (t + 1) = (1 - α * ((m : ℝ) / (n : ℝ))) * ν_seq t +
        ((m : ℝ) / (n : ℝ)) * q * η_l * μ_seq t := by
    intro t ht
    obtain ⟨h1, h2⟩ := hrec t ht
    change μ_seq (t + 1) = (1 - (1 - q) * η_l) * μ_seq t - (1 - q) * ν_seq t at h1
    change ν_seq (t + 1) = (1 - (1 - q) * ((m : ℝ) / (n : ℝ))) * ν_seq t +
      ((m : ℝ) / (n : ℝ)) * q * η_l * μ_seq t at h2
    rw [hα_eq] at h1 h2
    exact ⟨h1, h2⟩
  have hind := partial_counterexample_ind_bound hT hm1 hmn (rfl : n = (16 * T) * (16 * T))
    (rfl : m = 16 * T) hα_pos hα_le hq0 hq1 hα_eq hη_l_pos hη_l_le hT_α_ηl hμ0 hν0
    hrec_α
  refine ⟨n, 1, T, 1, m, Ω, m₀, P, _hp_P, ℱ, 1, q, η, η_l, 0, 0, f, gradF, θ₀, C, g,
    M_samp, θStar, hT, le_rfl, hn1, hC_meas, hC, hsmooth, hvar, one_pos, hη_l_pos, hdisc,
    hsamp, hstep1, hstep2, hstep3, hstep4, hstep5, hmin, ?_⟩
  have hlhs_ge : (1 / 4 : ℝ) ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      ∫ ω,
        ‖clientAvgGrad gradF ((fedEfPartialSeq θ₀ C g M_samp 1 m η η_l t ω).theta)‖ ^ 2 ∂P := by
    have hterm : ∀ t ∈ Finset.range T,
        (1 / 4 : ℝ) ≤
          ∫ ω,
            ‖clientAvgGrad gradF ((fedEfPartialSeq θ₀ C g M_samp 1 m η η_l t ω).theta)‖ ^ 2 ∂P := by
      intro t ht
      have ht_lt : t < T := Finset.mem_range.mp ht
      have hμ_lb := (hind t ht_lt.le).2.2.1
      have ht_le_T : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht_lt.le
      have htαη : (t : ℝ) * α * η_l ≤ (T : ℝ) * α * η_l := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right ht_le_T (mul_nonneg hα_pos.le hη_l_pos.le)
      have hμ_ge_half : (1 / 2 : ℝ) ≤ μ_seq t := by linarith only [hμ_lb, htαη, hT_α_ηl]
      have hnorm_eq : ∀ ω,
          ‖clientAvgGrad gradF ((fedEfPartialSeq θ₀ C g M_samp 1 m η η_l t ω).theta)‖ ^ 2 =
          ((θ t ω).ofLp 0) ^ 2 := fun ω ↦ by
        change ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 = ((θ t ω).ofLp 0) ^ 2
        rw [havg_grad, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      simp_rw [hnorm_eq]
      have hsq : (1 / 4 : ℝ) ≤ (μ_seq t) ^ 2 := by nlinarith only [hμ_ge_half]
      exact hsq.trans (sq_integral_le_integral_sq (memLp_of_finite_norm _))
    have hsum : (T : ℝ) * (1 / 4 : ℝ) ≤ ∑ t ∈ Finset.range T,
        ∫ ω,
          ‖clientAvgGrad gradF ((fedEfPartialSeq θ₀ C g M_samp 1 m η η_l t ω).theta)‖ ^ 2 ∂P := by
      calc (T : ℝ) * (1 / 4 : ℝ) = ∑ _t ∈ Finset.range T, (1 / 4 : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum hterm
    rw [← div_eq_inv_mul, le_div_iff₀ hT_pos]
    linarith only [hsum]
  have hobj_gap : ∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar = 1 / 2 := by
    have h0 : clientAvgObj f θStar = 0 := by simp [clientAvgObj_def, f, θStar]
    have hθ0_norm : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; simp
    have h1 : ∀ ω, clientAvgObj f (θ₀ ω) = 1 / 2 := fun ω ↦ by
      simp only [clientAvgObj_def, f, θ₀, hθ0_norm, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne']
    simp [h0, h1]
  have hrhs_simpl :
      ((∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar) /
          (η * η_l * (T : ℝ) * ((1 : ℕ) : ℝ)) +
        (η * η_l * 1 / (m : ℝ) + 8 * η * η_l * (q ^ 2 / (1 - q ^ 2) ^ 3) * 1 * (n : ℝ) /
          (m : ℝ) ^ 2) * (0 : ℝ) ^ 2 +
        (3 * η * η_l * (((n - m : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) * ((1 : ℕ) : ℝ) * 1 / (m : ℝ)) *
          (0 : ℝ) ^ 2 +
        ((5 / 2 : ℝ) * η_l ^ 2 * ((1 : ℕ) : ℝ) * 1 ^ 2 +
          15 * η * η_l ^ 3 * (((n - m : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) *
            ((1 : ℕ) : ℝ) ^ 2 * 1 ^ 3 / (m : ℝ) +
          560 * η * η_l * (q ^ 2 / (1 - q ^ 2) ^ 3) * ((n - m : ℕ) : ℝ) * 1 / (m : ℝ) ^ 2) *
          ((0 : ℝ) ^ 2 + 6 * ((1 : ℕ) : ℝ) * (0 : ℝ) ^ 2)) =
      (1 / 2 : ℝ) / (η_l * (T : ℝ)) := by
    rw [hobj_gap]; dsimp only [η]; push_cast; ring
  have hrhs_lt : (1 / 2 : ℝ) / (η_l * (T : ℝ)) < 1 / (8 * (R : ℝ)) := by
    have hT_gt : 1 / (6 * α * η_l) < (T : ℝ) := by
      have h1 : ceTReal R / 2 = 1 / (6 * α * η_l) := by dsimp only [ceTReal, α, η_l]; ring
      linarith only [hT_gt_half, h1]
    have hprod_gt : 1 / (6 * α) < η_l * (T : ℝ) := by
      have h1 : η_l * (1 / (6 * α * η_l)) = 1 / (6 * α) := by
        rw [mul_one_div, div_eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) hα_pos.ne')
          hη_l_pos.ne') (mul_ne_zero (by norm_num) hα_pos.ne')]
        ring
      have h2 := mul_lt_mul_of_pos_left hT_gt hη_l_pos
      linarith only [h1, h2]
    have h_inv_lt : ((η_l * (T : ℝ)))⁻¹ < 6 * α := by
      rw [inv_lt_iff_one_lt_mul₀ (mul_pos hη_l_pos hT_pos)]
      have h1 : (1 / (6 * α)) * (6 * α) = 1 :=
        div_mul_cancel₀ 1 (mul_ne_zero (by norm_num) hα_pos.ne')
      have h2 := mul_lt_mul_of_pos_right hprod_gt (by positivity : 0 < 6 * α)
      linarith only [h1, h2]
    have h3α : 3 * α = 1 / (8 * (R : ℝ)) := by
      dsimp only [α, ceAlpha]; push_cast; field_simp [hR_pos.ne']; ring
    calc (1 / 2 : ℝ) / (η_l * (T : ℝ))
        = (1 / 2 : ℝ) * ((η_l * (T : ℝ)))⁻¹ := div_eq_mul_inv _ _
      _ < (1 / 2 : ℝ) * (6 * α) := mul_lt_mul_of_pos_left h_inv_lt (by norm_num)
      _ = 1 / (8 * (R : ℝ)) := by linarith only [h3α]
  have hrhs_nn : 0 ≤ (1 / 2 : ℝ) / (η_l * (T : ℝ)) := by positivity
  have hM_lt : M * ((1 / 2 : ℝ) / (η_l * (T : ℝ))) < 1 / 8 := by
    calc M * ((1 / 2 : ℝ) / (η_l * (T : ℝ)))
        ≤ M' * ((1 / 2 : ℝ) / (η_l * (T : ℝ))) :=
          mul_le_mul_of_nonneg_right (le_max_left M 0) hrhs_nn
      _ ≤ M' * (1 / (8 * (R : ℝ))) :=
          mul_le_mul_of_nonneg_left hrhs_lt.le (le_max_right M 0)
      _ < (R : ℝ) * (1 / (8 * (R : ℝ))) :=
          mul_lt_mul_of_pos_right hM'_lt_R (by positivity)
      _ = 1 / 8 := by field_simp [hR_pos.ne']
  rw [hrhs_simpl]
  linarith only [hM_lt, hlhs_ge]

end PartialCounterexample

end Papers.arxiv_2211_14292
