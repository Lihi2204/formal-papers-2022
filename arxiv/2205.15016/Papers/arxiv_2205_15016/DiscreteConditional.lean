module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Saki, Usef Faghihi, "A Fundamental
   Probabilistic Fuzzy Logic Framework Suitable for Causal Reasoning", arXiv:2205.15016 (v1),
   https://arxiv.org/abs/2205.15016. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15016.DiscretePFL
import TauCeti.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete Probabilistic Fuzzy Logic Framework (Section 7: Bullets 5–8 & Counterexamples)

This module continues `Papers.«arxiv-2205.15016».DiscretePFL` and formalizes Bullets 5–8 of
Section 7 (`frame`, lines 618–799) of Amir Saki and Usef Faghihi, *"A Fundamental Probabilistic
Fuzzy Logic Framework Suitable for Causal Reasoning"* (`arXiv:2205.15016v1`), together with
concrete finite probability-space counterexamples witnessing the Section 7 statement
discrepancies.

## Main declarations

* `Papers.«arxiv-2205.15016».condProb_Y_given_xiRV_of_ne_base`,
  `Papers.«arxiv-2205.15016».condProb_Y_given_xiRV_base_of_cond_X_Y`,
  `Papers.«arxiv-2205.15016».condProb_Y_given_xiRV_base`,
  `Papers.«arxiv-2205.15016».condExp_Y_given_xiRV_of_ne_base`,
  `Papers.«arxiv-2205.15016».condExp_Y_given_xiRV_base` — Bullet 5 conditional laws and
  expectations of $Y$ given $\xi_{X,A} = \alpha$.
* `Papers.«arxiv-2205.15016».condProb_X_given_xiRV_of_ne_base`,
  `Papers.«arxiv-2205.15016».condExp_X_given_xiRV_of_ne_base`,
  `Papers.«arxiv-2205.15016».condProb_X_given_xiRV_base`,
  `Papers.«arxiv-2205.15016».condExp_X_given_xiRV_base` — Bullet 6 conditional laws and
  expectations of $X$ given $\xi_{X,A} = \alpha$.
* `Papers.«arxiv-2205.15016».condProb_xiRV_given_xiElem_of_ne_base`,
  `Papers.«arxiv-2205.15016».condExp_xiRV_given_xiElem`,
  `Papers.«arxiv-2205.15016».condProb_xiRV_given_xiElem_of_indep`,
  `Papers.«arxiv-2205.15016».condExp_xiRV_given_xiElem_of_indep` — Bullet 7 conditional laws and
  expectations of $\xi_{Y,B}$ given $\xi_{x,A} = \alpha$.
* `Papers.«arxiv-2205.15016».bullet8Weight`,
  `Papers.«arxiv-2205.15016».condProb_xiElem_given_xiRV`,
  `Papers.«arxiv-2205.15016».condProb_xiElem_self_given_xiRV`,
  `Papers.«arxiv-2205.15016».condExp_xiElem_given_xiRV_of_ne_base`,
  `Papers.«arxiv-2205.15016».condExp_xiElem_given_xiRV_base`,
  `Papers.«arxiv-2205.15016».condProb_xiRV_given_xiRV_eq_sum`,
  `Papers.«arxiv-2205.15016».condProb_xiRV_given_xiRV_of_ne_base_eq_mul`,
  `Papers.«arxiv-2205.15016».condProb_xiRV_given_xiRV_of_ne_base`,
  `Papers.«arxiv-2205.15016».condExp_xiRV_given_xiRV_of_ne_base`,
  `Papers.«arxiv-2205.15016».condExp_xiRV_given_xiRV_base` — Bullet 8 conditional laws and
  expectations of $\xi_{y,B}$ and $\xi_{Y,B}$ given $\xi_{X,A} = \alpha$.
* `Papers.«arxiv-2205.15016».ceMeasure`, `Papers.«arxiv-2205.15016».ceX`,
  `Papers.«arxiv-2205.15016».ceY`, `Papers.«arxiv-2205.15016».ceE`,
  `Papers.«arxiv-2205.15016».ceF`,
  `Papers.«arxiv-2205.15016».counterexample_xiElem_base_const_one`,
  `Papers.«arxiv-2205.15016».counterexample_bullet2_unscaled_bayes`,
  `Papers.«arxiv-2205.15016».counterexample_bullet2_unscaled_condExp`,
  `Papers.«arxiv-2205.15016».counterexample_bullet7_quadratic_condExp`,
  `Papers.«arxiv-2205.15016».counterexample_bullet7_indep_quadratic_condExp`,
  `Papers.«arxiv-2205.15016».counterexample_bullet7_alpha_base_event`,
  `Papers.«arxiv-2205.15016».counterexample_bullet8_unconditioned_Y_ne_base`,
  `Papers.«arxiv-2205.15016».counterexample_bullet8_unconditioned_Y_base` — formal counterexamples
  on a genuine finite probability space witnessing the Section 7 statement discrepancies.

## Source correspondence

* Section 7, Bullet 5 (lines 618–656): `condProb_Y_given_xiRV_of_ne_base`,
  `condProb_Y_given_xiRV_base_of_cond_X_Y`, `condProb_Y_given_xiRV_base`,
  `condExp_Y_given_xiRV_of_ne_base`, `condExp_Y_given_xiRV_base`.
* Section 7, Bullet 6 (lines 657–692): `condProb_X_given_xiRV_of_ne_base`,
  `condExp_X_given_xiRV_of_ne_base`, `condProb_X_given_xiRV_base`, `condExp_X_given_xiRV_base`.
* Section 7, Bullet 7 (lines 693–729): `condProb_xiRV_given_xiElem_of_ne_base`,
  `condExp_xiRV_given_xiElem`, `condProb_xiRV_given_xiElem_of_indep`,
  `condExp_xiRV_given_xiElem_of_indep`.
* Section 7, Bullet 8 (lines 730–799): `bullet8Weight`, `condProb_xiElem_given_xiRV`,
  `condProb_xiElem_self_given_xiRV`, `condExp_xiElem_given_xiRV_of_ne_base`,
  `condExp_xiElem_given_xiRV_base`, `condProb_xiRV_given_xiRV_eq_sum`,
  `condProb_xiRV_given_xiRV_of_ne_base_eq_mul`, `condProb_xiRV_given_xiRV_of_ne_base`,
  `condExp_xiRV_given_xiRV_of_ne_base`, `condExp_xiRV_given_xiRV_base`.

See `README.md` (`## Formalization Notes`) for details on the Section 7 discrepancies and their
companion counterexamples and repaired theorems.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2205_15016

section Helpers

private lemma measureReal_pos_iff_ne_zero {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    [IsFiniteMeasure μ] {s : Set Ω₀} : 0 < μ.real s ↔ μ s ≠ 0 := by
  rw [measureReal_def, ENNReal.toReal_pos_iff, pos_iff_ne_zero]
  exact and_iff_left (measure_lt_top μ s)

private lemma isProbabilityMeasure_cond_of_real_pos {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] {s : Set Ω₀} (hs : 0 < P.real s) :
    IsProbabilityMeasure (P[|s]) :=
  cond_isProbabilityMeasure (measureReal_pos_iff_ne_zero.mp hs)

private lemma cond_real_apply {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {s : Set Ω₀} (hs : MeasurableSet s) (t : Set Ω₀) :
    (P[|s]).real t = (P.real s)⁻¹ * P.real (s ∩ t) := by
  rw [measureReal_def, cond_apply hs, ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def,
    ← measureReal_def]

private lemma cond_real_div {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {s : Set Ω₀} (hs : MeasurableSet s) (t : Set Ω₀) :
    (P[|s]).real t = P.real (s ∩ t) / P.real s := by
  rw [cond_real_apply hs t, div_eq_inv_mul]

private lemma cond_real_inter_mul {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsFiniteMeasure P] {s : Set Ω₀} (hs : MeasurableSet s) (t : Set Ω₀) :
    (P[|s]).real t * P.real s = P.real (s ∩ t) := by
  have h := congrArg ENNReal.toReal (cond_mul_eq_inter hs t P)
  simpa only [ENNReal.toReal_mul, ← measureReal_def] using h

private lemma condProb_inter_of_cond_indep {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsFiniteMeasure P] {A B C : Set Ω₀} (hA : MeasurableSet A)
    (h1 : P.real (C ∩ (A ∩ B)) = (P[|A]).real C * P.real (A ∩ B))
    (h2 : P.real (A ∩ B) = P.real A * P.real B) :
    (P[|A]).real (C ∩ B) = (P[|A]).real C * P.real B := by
  by_cases hA0 : P.real A = 0
  · have h0 : P.real (A ∩ (C ∩ B)) = 0 :=
      le_antisymm ((measureReal_mono Set.inter_subset_left).trans hA0.le) measureReal_nonneg
    rw [cond_real_apply hA, cond_real_apply hA, hA0, h0]; simp
  · have hA_pos : 0 < P.real A := lt_of_le_of_ne measureReal_nonneg (Ne.symm hA0)
    have hset : A ∩ (C ∩ B) = C ∩ (A ∩ B) := by ext ω; simp only [mem_inter_iff]; tauto
    rw [cond_real_div hA, hset, h1, h2]; field_simp [hA_pos.ne']

private lemma probReal_inter_add_inter_compl {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P : Measure Ω₀) [IsFiniteMeasure P] {s : Set Ω₀} (hs : MeasurableSet s) (A : Set Ω₀) :
    P.real (A ∩ s) + P.real (A ∩ sᶜ) = P.real A := by
  rw [measureReal_def, measureReal_def, measureReal_def,
    ← ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _),
    ← sdiff_eq, measure_inter_add_sdiff A hs]

private lemma probReal_compl_inter_fiber_of_indep {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] {X : Ω₀ → ℝ} {E : ℝ → Set Ω₀}
    (hE : ∀ x, MeasurableSet (E x)) (x : ℝ)
    (hind : P.real (E x ∩ X ⁻¹' {x}) = P.real (E x) * P.real (X ⁻¹' {x})) :
    P.real ((E x)ᶜ ∩ X ⁻¹' {x}) = P.real (E x)ᶜ * P.real (X ⁻¹' {x}) := by
  have hpart := probReal_inter_add_inter_compl P (hE x) (X ⁻¹' {x})
  rw [Set.inter_comm (X ⁻¹' {x}) (E x), Set.inter_comm (X ⁻¹' {x}) (E x)ᶜ] at hpart
  rw [probReal_compl_eq_one_sub (hE x)]; linarith

private lemma cond_real_chain_two {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsFiniteMeasure P] {A B : Set Ω₀} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (C : Set Ω₀) : (P[|A ∩ B]).real C * (P[|A]).real B = (P[|A]).real (C ∩ B) := by
  by_cases hAB : P.real (A ∩ B) = 0
  · have hACB : P.real (A ∩ (C ∩ B)) = 0 :=
      le_antisymm
        ((measureReal_mono (s₁ := A ∩ (C ∩ B)) (s₂ := A ∩ B) fun ω hω ↦ ⟨hω.1, hω.2.2⟩).trans
          hAB.le) measureReal_nonneg
    rw [cond_real_apply (hA.inter hB), cond_real_apply hA, cond_real_apply hA, hAB, hACB]; simp
  · have hAB_pos : 0 < P.real (A ∩ B) := lt_of_le_of_ne measureReal_nonneg (Ne.symm hAB)
    have hA_pos : 0 < P.real A := lt_of_lt_of_le hAB_pos (measureReal_mono Set.inter_subset_left)
    have hset : (A ∩ B) ∩ C = A ∩ (C ∩ B) := by ext ω; simp only [mem_inter_iff]; tauto
    rw [cond_real_div (hA.inter hB), cond_real_div hA, cond_real_div hA, hset]
    field_simp [hAB_pos.ne', hA_pos.ne']

private lemma cond_real_chain_four {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsFiniteMeasure P] {A B C D : Set Ω₀} (hDC : D ⊆ C) (hCB : C ⊆ B) (hBA : B ⊆ A)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C) :
    (P[|C]).real D * (P[|B]).real C * (P[|A]).real B * P.real A = P.real D := by
  by_cases hC0 : P.real C = 0
  · have hD0 : P.real D = 0 :=
      le_antisymm ((measureReal_mono hDC).trans hC0.le) measureReal_nonneg
    rw [cond_real_apply hC, hC0, hD0]; simp
  · have hC_pos : 0 < P.real C := lt_of_le_of_ne measureReal_nonneg (Ne.symm hC0)
    have hB_pos : 0 < P.real B := lt_of_lt_of_le hC_pos (measureReal_mono hCB)
    have hA_pos : 0 < P.real A := lt_of_lt_of_le hB_pos (measureReal_mono hBA)
    rw [cond_real_div hC, cond_real_div hB, cond_real_div hA,
      Set.inter_eq_right.mpr hDC, Set.inter_eq_right.mpr hCB, Set.inter_eq_right.mpr hBA]
    field_simp [hC_pos.ne', hB_pos.ne', hA_pos.ne']

private lemma setIntegral_eq_probReal_mul_condExp {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P : Measure Ω₀) [IsProbabilityMeasure P] (s : Set Ω₀) (f : Ω₀ → ℝ) :
    ∫ ω in s, f ω ∂P = P.real s * ∫ ω, f ω ∂(P[|s]) := by
  have h := P.toNNReal_smul_integral_cond_eq_setIntegral s f (measure_ne_top P s)
  rw [NNReal.smul_def, smul_eq_mul, ENNReal.coe_toNNReal_eq_toReal, ← measureReal_def] at h
  exact h.symm

private lemma integrable_of_mem_finset {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    [IsFiniteMeasure μ] {Z : Ω₀ → ℝ} {S : Finset ℝ} (hZ : Measurable Z)
    (hZ_mem : ∀ ω, Z ω ∈ S) : Integrable Z μ := by
  refine Integrable.of_bound hZ.aestronglyMeasurable (∑ z ∈ S, ‖z‖) ?_
  filter_upwards with ω
  exact Finset.single_le_sum (f := fun z : ℝ ↦ ‖z‖) (fun _ _ ↦ norm_nonneg _) (hZ_mem ω)

private lemma indicator_fiber_sum {Ω₀ : Type*} {Z : Ω₀ → ℝ} {S : Finset ℝ}
    (hZ_mem : ∀ ω, Z ω ∈ S) (z₀ : ℝ) (ω : Ω₀) :
    Z ω = z₀ + ∑ z ∈ S, (z - z₀) * (Z ⁻¹' {z}).indicator (fun _ ↦ (1 : ℝ)) ω := by
  have hsum : ∑ z ∈ S, (z - z₀) * (Z ⁻¹' {z}).indicator (fun _ ↦ (1 : ℝ)) ω = Z ω - z₀ := by
    rw [Finset.sum_eq_single (Z ω)]
    · simp
    · intro z _ hne; have hnot : ω ∉ Z ⁻¹' {z} := fun h ↦ hne h.symm; simp [hnot]
    · intro hnot; exact absurd (hZ_mem ω) hnot
  linarith

private lemma integral_eq_add_sum_sub_mul_probReal {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] {Z : Ω₀ → ℝ} {S : Finset ℝ}
    (hZ : Measurable Z) (hZ_mem : ∀ ω, Z ω ∈ S) (z₀ : ℝ) :
    ∫ ω, Z ω ∂μ = z₀ + ∑ z ∈ S, (z - z₀) * μ.real (Z ⁻¹' {z}) := by
  have hint : ∀ z ∈ S, Integrable (fun ω ↦ (z - z₀) *
      (Z ⁻¹' {z}).indicator (fun _ ↦ (1 : ℝ)) ω) μ := fun z _ ↦
    ((integrable_const (1 : ℝ)).indicator (hZ (measurableSet_singleton z))).const_mul _
  have hfun : Z = fun ω ↦ z₀ + ∑ z ∈ S, (z - z₀) *
      (Z ⁻¹' {z}).indicator (fun _ ↦ (1 : ℝ)) ω := funext (indicator_fiber_sum hZ_mem z₀)
  calc
    ∫ ω, Z ω ∂μ
        = ∫ ω, (z₀ + ∑ z ∈ S, (z - z₀) * (Z ⁻¹' {z}).indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ := by
          conv_lhs => rw [hfun]
    _ = z₀ + ∑ z ∈ S, (z - z₀) * μ.real (Z ⁻¹' {z}) := by
          rw [integral_add (integrable_const z₀) (integrable_finsetSum S hint),
            integral_const, probReal_univ, one_smul, integral_finsetSum S hint]
          congr 1; refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [integral_const_mul,
            integral_indicator (hZ (measurableSet_singleton z)),
            setIntegral_const, smul_eq_mul, mul_one, measureReal_def]

private lemma measureReal_biUnion_fiber {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    [IsFiniteMeasure μ] {X : Ω₀ → ℝ} (hX : Measurable X) (S : Finset ℝ) (B : ℝ → Set Ω₀)
    (hB : ∀ x ∈ S, MeasurableSet (B x)) :
    μ.real (⋃ x ∈ S, (B x ∩ X ⁻¹' {x})) = ∑ x ∈ S, μ.real (B x ∩ X ⁻¹' {x}) := by
  have hdisj : (S : Set ℝ).PairwiseDisjoint (fun x ↦ B x ∩ X ⁻¹' {x}) :=
    fun _ _ _ _ hxy ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hxy (h1.2.symm.trans h2.2)
  have hmeas : ∀ x ∈ S, MeasurableSet (B x ∩ X ⁻¹' {x}) :=
    fun x hx ↦ (hB x hx).inter (hX (measurableSet_singleton x))
  rw [measureReal_def, measure_biUnion_finset hdisj hmeas,
    ENNReal.toReal_sum fun x _ ↦ measure_ne_top μ _]
  rfl

private lemma set_inter_biUnion_fiber {Ω₀ : Type*} {X : Ω₀ → ℝ} (S : Finset ℝ)
    (B : ℝ → Set Ω₀) (A : Set Ω₀) :
    A ∩ (⋃ x ∈ S, (B x ∩ X ⁻¹' {x})) = ⋃ x ∈ S, ((B x ∩ A) ∩ X ⁻¹' {x}) := by
  ext ω; simp only [mem_inter_iff, mem_iUnion]
  exact ⟨fun h ↦ let ⟨x, hx, hB, hX⟩ := h.2; ⟨x, hx, ⟨hB, h.1⟩, hX⟩,
    fun ⟨x, hx, hBA, hX⟩ ↦ ⟨hBA.2, x, hx, hBA.1, hX⟩⟩

private lemma cond_xiRV_base_real {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {X : Ω₀ → ℝ} {S : Finset ℝ} (hX : Measurable X)
    (hX_mem : ∀ ω, X ω ∈ S) (xA : ℝ) {E : ℝ → Set Ω₀} (hE : ∀ x, MeasurableSet (E x))
    (hE_base : P (E xA) = 0) {G : Set Ω₀} (hG : MeasurableSet G) :
    (P[|xiRV X xA E ⁻¹' {xA}]).real G =
      (∑ x ∈ S, P.real (((E x)ᶜ ∩ G) ∩ X ⁻¹' {x})) / (1 - P.real (omegaIsA X E)) := by
  have hmeas_omega := measurableSet_omegaIsA hX hX_mem hE
  rw [cond_xiRV_base_eq_cond_compl_omegaIsA X xA hE_base,
    cond_real_div hmeas_omega.compl, probReal_compl_eq_one_sub hmeas_omega]
  congr 1
  have hinter : (omegaIsA X E)ᶜ ∩ G = ⋃ x ∈ S, (((E x)ᶜ ∩ G) ∩ X ⁻¹' {x}) := by
    rw [Set.inter_comm, compl_omegaIsA_eq_biUnion hX_mem E, set_inter_biUnion_fiber]
  rw [hinter, measureReal_biUnion_fiber hX S (fun x ↦ (E x)ᶜ ∩ G)
    (fun x _ ↦ (hE x).compl.inter hG)]

private lemma sum_compl_inter_fiber_indep {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {X : Ω₀ → ℝ} (hX : Measurable X) (S : Finset ℝ)
    {E : ℝ → Set Ω₀} (hE : ∀ x, MeasurableSet (E x))
    (hind : ∀ x ∈ S, P.real (E x ∩ X ⁻¹' {x}) = P.real (E x) * P.real (X ⁻¹' {x}))
    (G : Set Ω₀) :
    ∑ x ∈ S, P.real (((E x)ᶜ ∩ G) ∩ X ⁻¹' {x}) =
      ∑ x ∈ S, (P[|(E x)ᶜ ∩ X ⁻¹' {x}]).real G * P.real (E x)ᶜ * P.real (X ⁻¹' {x}) := by
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hset : ((E x)ᶜ ∩ G) ∩ X ⁻¹' {x} = ((E x)ᶜ ∩ X ⁻¹' {x}) ∩ G := by
    ext ω; simp only [mem_inter_iff]; tauto
  rw [hset, ← cond_real_inter_mul ((hE x).compl.inter (hX (measurableSet_singleton x))) G,
    probReal_compl_inter_fiber_of_indep hE x (hind x hx), mul_assoc]

end Helpers

/-! ### Conditional Distribution and Expectation Families (Bullets 5–8) -/

section Bullet5

variable {Ω₀ : Type*} [MeasurableSpace Ω₀]

/-- **Bullet 5 (conditional distribution for $\alpha \neq x_A$)**:
$\mathbb{P}(Y = \beta \mid \xi_{X,A} = \alpha) =
\mathbb{P}(Y = \beta \mid (\alpha \text{ is } A) \cap (X = \alpha))$. -/
theorem condProb_Y_given_xiRV_of_ne_base (P : Measure Ω₀) (X Y : Ω₀ → ℝ) {xA α : ℝ}
    (hα : α ≠ xA) (β : ℝ) (E : ℝ → Set Ω₀) :
    (P[|xiRV X xA E ⁻¹' {α}]).real (Y ⁻¹' {β}) =
      (P[|E α ∩ X ⁻¹' {α}]).real (Y ⁻¹' {β}) := by
  rw [xiRV_preimage_eq_of_ne_base X hα E]

variable {P : Measure Ω₀} [IsProbabilityMeasure P]

/-- **Bullet 5 (intermediate conditional distribution for $\alpha = x_A$)**:
$\mathbb{P}(Y = \beta \mid \xi_{X,A} = x_A)$ expressed via
$\mathbb{P}(x \text{ is } A \mid X = x, Y = \beta)$ and $\mathbb{P}(Y = \beta \mid X = x)$. -/
theorem condProb_Y_given_xiRV_base_of_cond_X_Y {X Y : Ω₀ → ℝ} {S : Finset ℝ}
    (hX : Measurable X) (hX_mem : ∀ ω, X ω ∈ S) (hY : Measurable Y) (xA β : ℝ)
    {E : ℝ → Set Ω₀} (hE : ∀ x, MeasurableSet (E x)) (hE_base : P (E xA) = 0) :
    (P[|xiRV X xA E ⁻¹' {xA}]).real (Y ⁻¹' {β}) =
      (P.real (Y ⁻¹' {β}) - ∑ x ∈ S,
        (P[|X ⁻¹' {x} ∩ Y ⁻¹' {β}]).real (E x) *
          (P[|X ⁻¹' {x}]).real (Y ⁻¹' {β}) * P.real (X ⁻¹' {x})) /
        (1 - P.real (omegaIsA X E)) := by
  rw [cond_xiRV_base_real hX hX_mem xA hE hE_base (hY (measurableSet_singleton β))]
  congr 1
  have hpart := probReal_inter_add_inter_compl P (measurableSet_omegaIsA hX hX_mem hE) (Y ⁻¹' {β})
  have hinter1 : Y ⁻¹' {β} ∩ (omegaIsA X E)ᶜ =
      ⋃ x ∈ S, (((E x)ᶜ ∩ Y ⁻¹' {β}) ∩ X ⁻¹' {x}) := by
    rw [compl_omegaIsA_eq_biUnion hX_mem E, set_inter_biUnion_fiber]
  have hinter2 : Y ⁻¹' {β} ∩ omegaIsA X E = ⋃ x ∈ S, ((E x ∩ Y ⁻¹' {β}) ∩ X ⁻¹' {x}) := by
    rw [omegaIsA_eq_biUnion hX_mem E, set_inter_biUnion_fiber]
  have hsum : P.real (Y ⁻¹' {β} ∩ omegaIsA X E) =
      ∑ x ∈ S, (P[|X ⁻¹' {x} ∩ Y ⁻¹' {β}]).real (E x) *
        (P[|X ⁻¹' {x}]).real (Y ⁻¹' {β}) * P.real (X ⁻¹' {x}) := by
    rw [hinter2, measureReal_biUnion_fiber hX S (fun x ↦ E x ∩ Y ⁻¹' {β})
      (fun x _ ↦ (hE x).inter (hY (measurableSet_singleton β)))]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [cond_real_chain_two (hX (measurableSet_singleton x))
      (hY (measurableSet_singleton β)) (E x),
      cond_real_inter_mul (hX (measurableSet_singleton x))]
    congr 1; ext ω; simp only [mem_inter_iff]; tauto
  rw [hinter1, measureReal_biUnion_fiber hX S (fun x ↦ (E x)ᶜ ∩ Y ⁻¹' {β})
    (fun x _ ↦ (hE x).compl.inter (hY (measurableSet_singleton β)))] at hpart
  linarith

/-- **Bullet 5 (conditional distribution for $\alpha = x_A$)**:
$\mathbb{P}(Y = \beta \mid \xi_{X,A} = x_A) =
\frac{\mathbb{P}(Y = \beta) - \sum_{x \in S} \mathbb{P}(Y = \beta \mid (x \text{ is } A) \cap
(X = x))\mathbb{P}(x \text{ is } A)\mathbb{P}(X = x)}{1 - \mathbb{P}(\Omega \text{ is } A)}$. -/
theorem condProb_Y_given_xiRV_base {X Y : Ω₀ → ℝ} {S : Finset ℝ}
    (hX : Measurable X) (hX_mem : ∀ ω, X ω ∈ S) (hY : Measurable Y) (xA β : ℝ)
    {E : ℝ → Set Ω₀} (hE : ∀ x, MeasurableSet (E x)) (hE_base : P (E xA) = 0)
    (hind : ∀ x ∈ S, P.real (E x ∩ X ⁻¹' {x}) = P.real (E x) * P.real (X ⁻¹' {x})) :
    (P[|xiRV X xA E ⁻¹' {xA}]).real (Y ⁻¹' {β}) =
      (P.real (Y ⁻¹' {β}) - ∑ x ∈ S,
        (P[|E x ∩ X ⁻¹' {x}]).real (Y ⁻¹' {β}) * P.real (E x) * P.real (X ⁻¹' {x})) /
        (1 - P.real (omegaIsA X E)) := by
  rw [condProb_Y_given_xiRV_base_of_cond_X_Y hX hX_mem hY xA β hE hE_base]
  congr 2; refine Finset.sum_congr rfl fun x hx ↦ ?_
  have h1 : (P[|X ⁻¹' {x} ∩ Y ⁻¹' {β}]).real (E x) *
      (P[|X ⁻¹' {x}]).real (Y ⁻¹' {β}) * P.real (X ⁻¹' {x}) =
      P.real ((E x ∩ X ⁻¹' {x}) ∩ Y ⁻¹' {β}) := by
    rw [cond_real_chain_two (hX (measurableSet_singleton x))
      (hY (measurableSet_singleton β)) (E x),
      cond_real_inter_mul (hX (measurableSet_singleton x))]
    congr 1; ext ω; simp only [mem_inter_iff]; tauto
  have h2 : (P[|E x ∩ X ⁻¹' {x}]).real (Y ⁻¹' {β}) * P.real (E x) * P.real (X ⁻¹' {x}) =
      P.real ((E x ∩ X ⁻¹' {x}) ∩ Y ⁻¹' {β}) := by
    rw [mul_assoc, ← hind x hx,
      cond_real_inter_mul ((hE x).inter (hX (measurableSet_singleton x)))]
  rw [h1, h2]

/-- **Bullet 5 (conditional expectation for $\alpha \neq x_A$)**:
$\mathbb{E}(Y \mid \xi_{X,A} = \alpha) =
\sum_{\beta \in T} \beta\,\mathbb{P}(Y = \beta \mid (\alpha \text{ is } A) \cap (X = \alpha))$. -/
theorem condExp_Y_given_xiRV_of_ne_base {X Y : Ω₀ → ℝ} {T : Finset ℝ}
    (hY : Measurable Y) (hY_mem : ∀ ω, Y ω ∈ T) {xA α : ℝ} (hα : α ≠ xA)
    (E : ℝ → Set Ω₀) (h_pos : 0 < P.real (E α ∩ X ⁻¹' {α})) :
    ∫ ω, Y ω ∂(P[|xiRV X xA E ⁻¹' {α}]) =
      ∑ β ∈ T, β * (P[|E α ∩ X ⁻¹' {α}]).real (Y ⁻¹' {β}) := by
  rw [xiRV_preimage_eq_of_ne_base X hα E]
  exact condExp_eq_sum_mul_condProb hY hY_mem h_pos

/-- **Bullet 5 (conditional expectation for $\alpha = x_A$)**:
$\mathbb{E}(Y \mid \xi_{X,A} = x_A) = \frac{\mathbb{E}(Y) - \sum_{\beta \in T}\sum_{x \in S}
\beta\,\mathbb{P}(Y = \beta \mid (x \text{ is } A) \cap (X = x))
\mathbb{P}(x \text{ is } A)\mathbb{P}(X = x)}{1 - \mathbb{P}(\Omega \text{ is } A)}$. -/
theorem condExp_Y_given_xiRV_base {X Y : Ω₀ → ℝ} {S T : Finset ℝ}
    (hX : Measurable X) (hX_mem : ∀ ω, X ω ∈ S) (hY : Measurable Y)
    (hY_mem : ∀ ω, Y ω ∈ T) (xA : ℝ) {E : ℝ → Set Ω₀} (hE : ∀ x, MeasurableSet (E x))
    (hE_base : P (E xA) = 0) (h_lt : P.real (omegaIsA X E) < 1)
    (hind : ∀ x ∈ S, P.real (E x ∩ X ⁻¹' {x}) = P.real (E x) * P.real (X ⁻¹' {x})) :
    ∫ ω, Y ω ∂(P[|xiRV X xA E ⁻¹' {xA}]) =
      (∫ ω, Y ω ∂P - ∑ β ∈ T, ∑ x ∈ S,
        β * (P[|E x ∩ X ⁻¹' {x}]).real (Y ⁻¹' {β}) * P.real (E x) * P.real (X ⁻¹' {x})) /
        (1 - P.real (omegaIsA X E)) := by
  have hpos : 0 < P.real (xiRV X xA E ⁻¹' {xA}) := by
    rw [prob_xiRV_eq_base hX hX_mem xA hE hE_base]; linarith
  rw [condExp_eq_sum_mul_condProb hY hY_mem hpos]
  have hEY : ∫ ω, Y ω ∂P = ∑ β ∈ T, β * P.real (Y ⁻¹' {β}) := by
    rw [integral_eq_add_sum_sub_mul_probReal hY hY_mem 0]; simp
  rw [hEY, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [condProb_Y_given_xiRV_base hX hX_mem hY xA β hE hE_base hind,
    ← mul_div_assoc, mul_sub, Finset.mul_sum]
  congr 2; refine Finset.sum_congr rfl fun x _ ↦ ?_; ring

end Bullet5

section Bullet6

variable {Ω₀ : Type*} [MeasurableSpace Ω₀]

/-- **Bullet 6 (conditional distribution for $\alpha \neq x_A$)**:
$\mathbb{P}(X = x \mid \xi_{X,A} = \alpha) = 1$ if $\alpha = x$ and $0$ otherwise. -/
theorem condProb_X_given_xiRV_of_ne_base (P : Measure Ω₀) {X : Ω₀ → ℝ} (hX : Measurable X)
    {xA α : ℝ} (hα : α ≠ xA) (x : ℝ) {E : ℝ → Set Ω₀} (hEα : MeasurableSet (E α))
    (h_pos : 0 < P.real (E α ∩ X ⁻¹' {α})) :
    (P[|xiRV X xA E ⁻¹' {α}]).real (X ⁻¹' {x}) = if α = x then 1 else 0 := by
  rw [xiRV_preimage_eq_of_ne_base X hα E]
  have hmeas : MeasurableSet (E α ∩ X ⁻¹' {α}) := hEα.inter (hX (measurableSet_singleton α))
  split_ifs with hax
  · subst hax
    rw [cond_real_div hmeas, Set.inter_eq_left.mpr Set.inter_subset_right, div_self h_pos.ne']
  · rw [cond_real_apply hmeas]
    have hempty : (E α ∩ X ⁻¹' {α}) ∩ X ⁻¹' {x} = ∅ := by
      ext ω; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false,
        iff_false]
      rintro ⟨⟨_, rfl⟩, h⟩; exact hax h
    rw [hempty, measureReal_empty, mul_zero]

variable {P : Measure Ω₀} [IsProbabilityMeasure P]

/-- **Bullet 6 (conditional expectation for $\alpha \neq x_A$)**:
$\mathbb{E}(X \mid \xi_{X,A} = \alpha) = \alpha$. -/
theorem condExp_X_given_xiRV_of_ne_base {X : Ω₀ → ℝ} (hX : Measurable X)
    {xA α : ℝ} (hα : α ≠ xA) {E : ℝ → Set Ω₀} (hEα : MeasurableSet (E α))
    (h_pos : 0 < P.real (E α ∩ X ⁻¹' {α})) :
    ∫ ω, X ω ∂(P[|xiRV X xA E ⁻¹' {α}]) = α := by
  rw [xiRV_preimage_eq_of_ne_base X hα E]
  have hmeas : MeasurableSet (E α ∩ X ⁻¹' {α}) := hEα.inter (hX (measurableSet_singleton α))
  have hprob : IsProbabilityMeasure (P[|E α ∩ X ⁻¹' {α}]) :=
    isProbabilityMeasure_cond_of_real_pos h_pos
  have hae : X =ᵐ[P[|E α ∩ X ⁻¹' {α}]] fun _ ↦ α := by
    filter_upwards [ae_cond_mem hmeas] with ω hω; exact hω.2
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- **Bullet 6 (conditional distribution for $\alpha = x_A$)**:
$\mathbb{P}(X = x \mid \xi_{X,A} = x_A) =
\frac{(1 - \mathbb{P}(x \text{ is } A))\mathbb{P}(X = x)}{1 - \mathbb{P}(\Omega \text{ is } A)}$. -/
theorem condProb_X_given_xiRV_base {X : Ω₀ → ℝ} {S : Finset ℝ}
    (hX : Measurable X) (hX_mem : ∀ ω, X ω ∈ S) (xA x : ℝ) {E : ℝ → Set Ω₀}
    (hE : ∀ z, MeasurableSet (E z)) (hE_base : P (E xA) = 0)
    (hind : P.real (E x ∩ X ⁻¹' {x}) = P.real (E x) * P.real (X ⁻¹' {x})) :
    (P[|xiRV X xA E ⁻¹' {xA}]).real (X ⁻¹' {x}) =
      (1 - P.real (E x)) * P.real (X ⁻¹' {x}) / (1 - P.real (omegaIsA X E)) := by
  rw [cond_xiRV_base_real hX hX_mem xA hE hE_base (hX (measurableSet_singleton x))]; congr 1
  by_cases hxS : x ∈ S
  · rw [Finset.sum_eq_single x]
    · have hset : ((E x)ᶜ ∩ X ⁻¹' {x}) ∩ X ⁻¹' {x} = X ⁻¹' {x} ∩ (E x)ᶜ := by
        ext ω; simp only [mem_inter_iff]; tauto
      have hpart := probReal_inter_add_inter_compl P (hE x) (X ⁻¹' {x})
      rw [Set.inter_comm (X ⁻¹' {x}) (E x)] at hpart
      rw [hset]; linarith
    · intro z _ hzx
      have hempty : ((E z)ᶜ ∩ X ⁻¹' {x}) ∩ X ⁻¹' {z} = ∅ := by
        ext ω; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false,
          iff_false]
        rintro ⟨⟨_, rfl⟩, h⟩; exact hzx h.symm
      rw [hempty, measureReal_empty]
    · intro hnot; exact absurd hxS hnot
  · have hx0 : X ⁻¹' {x} = ∅ := by
      ext ω; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      rintro rfl; exact hxS (hX_mem ω)
    simp [hx0]

/-- **Bullet 6 (conditional expectation for $\alpha = x_A$)**:
$\mathbb{E}(X \mid \xi_{X,A} = x_A) =
x_A + \frac{\mathbb{E}(X) - \mathbb{E}(\xi_{X,A})}{1 - \mathbb{P}(\Omega \text{ is } A)}$. -/
theorem condExp_X_given_xiRV_base {X : Ω₀ → ℝ} {S : Finset ℝ}
    (hX : Measurable X) (hX_mem : ∀ ω, X ω ∈ S) (xA : ℝ) {E : ℝ → Set Ω₀}
    (hE : ∀ z, MeasurableSet (E z)) (hE_base : P (E xA) = 0)
    (h_lt : P.real (omegaIsA X E) < 1) :
    ∫ ω, X ω ∂(P[|xiRV X xA E ⁻¹' {xA}]) =
      xA + (∫ ω, X ω ∂P - ∫ ω, xiRV X xA E ω ∂P) / (1 - P.real (omegaIsA X E)) := by
  have hmeas_omega := measurableSet_omegaIsA hX hX_mem hE
  have hint_X : Integrable X P := integrable_of_mem_finset hX hX_mem
  have hint_xi : Integrable (xiRV X xA E) P := by
    refine integrable_of_mem_finset (measurable_xiRV hX hX_mem xA hE)
      (S := insert xA S) fun ω ↦ ?_
    rw [xiRV_apply]; split_ifs
    · exact Finset.mem_insert_of_mem (hX_mem ω)
    · exact Finset.mem_insert_self xA S
  have hdiff_fun : (fun ω ↦ X ω - xiRV X xA E ω) =
      (omegaIsA X E)ᶜ.indicator (fun ω ↦ X ω - xA) := by
    ext ω; by_cases hω : ω ∈ omegaIsA X E
    · have h1 : xiRV X xA E ω = X ω := by rw [xiRV_eq_ite_omegaIsA, ite_eq_left hω]
      rw [Set.indicator_of_notMem (not_not.mpr hω), h1, sub_self]
    · have h1 : xiRV X xA E ω = xA := by rw [xiRV_eq_ite_omegaIsA, ite_eq_right hω]
      rw [Set.indicator_of_mem hω, h1]
  have hcompl_pos : 0 < P.real (omegaIsA X E)ᶜ := by
    rw [probReal_compl_eq_one_sub hmeas_omega]; linarith
  have hprob : IsProbabilityMeasure (P[|(omegaIsA X E)ᶜ]) :=
    isProbabilityMeasure_cond_of_real_pos hcompl_pos
  have hint_Xc : Integrable X (P[|(omegaIsA X E)ᶜ]) := integrable_of_mem_finset hX hX_mem
  have hdiff_int : ∫ ω, X ω ∂P - ∫ ω, xiRV X xA E ω ∂P =
      P.real (omegaIsA X E)ᶜ * (∫ ω, X ω ∂(P[|(omegaIsA X E)ᶜ]) - xA) := by
    rw [← integral_sub hint_X hint_xi, hdiff_fun, integral_indicator hmeas_omega.compl,
      setIntegral_eq_probReal_mul_condExp P (omegaIsA X E)ᶜ (fun ω ↦ X ω - xA),
      integral_sub hint_Xc (integrable_const xA), integral_const, probReal_univ, one_smul]
  rw [cond_xiRV_base_eq_cond_compl_omegaIsA X xA hE_base]
  rw [probReal_compl_eq_one_sub hmeas_omega] at hdiff_int
  have hne : 1 - P.real (omegaIsA X E) ≠ 0 := sub_ne_zero.mpr h_lt.ne'
  field_simp [hne]; linarith

end Bullet6

section Bullet7

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]

private lemma condExp_xiRV_given_xiElem_aux {Y : Ω₀ → ℝ} {T : Finset ℝ}
    (hY : Measurable Y) (hY_mem : ∀ ω, Y ω ∈ T) (x xA yB α : ℝ) (hyB : yB ∈ T)
    {Ex : Set Ω₀} (hEx : MeasurableSet Ex) {F : ℝ → Set Ω₀}
    (hF : ∀ y, MeasurableSet (F y))
    (h_pos : α = x ∧ x ≠ xA → 0 < P.real Ex) (h_lt : α = xA → P.real Ex < 1)
    (h_base_x : x = xA → P Ex = 0) (w1 w2 : ℝ → ℝ)
    (hw1 : α = x ∧ x ≠ xA → ∀ β ∈ T, β ≠ yB →
      (P[|xiElem x xA Ex ⁻¹' {α}]).real (xiRV Y yB F ⁻¹' {β}) = w1 β)
    (hw2 : α = xA → ∀ β ∈ T, β ≠ yB →
      (P[|xiElem x xA Ex ⁻¹' {α}]).real (xiRV Y yB F ⁻¹' {β}) = w2 β) :
    ∫ ω, xiRV Y yB F ω ∂(P[|xiElem x xA Ex ⁻¹' {α}]) =
      if α = x ∧ x ≠ xA then yB + ∑ β ∈ T, (β - yB) * w1 β
      else if α = xA then yB + ∑ β ∈ T, (β - yB) * w2 β
      else 0 := by
  have hxi_meas := measurable_xiRV hY hY_mem yB hF
  have hxi_mem := xiRV_mem_of_mem hY_mem hyB F
  split_ifs with h1 h2
  · have hcond_pos : 0 < P.real (xiElem x xA Ex ⁻¹' {α}) := by
      rw [h1.1, xiElem_preimage_eq_of_ne_base h1.2]; exact h_pos h1
    rw [condExp_eq_add_sum_sub_mul_condProb hxi_meas hxi_mem hcond_pos yB]; congr 1
    refine Finset.sum_congr rfl fun β hβT ↦ ?_
    by_cases hβ : β = yB
    · subst hβ; simp
    · rw [hw1 h1 β hβT hβ]
  · have hcond_pos : 0 < P.real (xiElem x xA Ex ⁻¹' {α}) := by
      rw [h2, measureReal_def, measure_congr (xiElem_preimage_base_ae_eq h_base_x),
        ← measureReal_def, probReal_compl_eq_one_sub hEx]
      linarith [h_lt h2]
    rw [condExp_eq_add_sum_sub_mul_condProb hxi_meas hxi_mem hcond_pos yB]; congr 1
    refine Finset.sum_congr rfl fun β hβT ↦ ?_
    by_cases hβ : β = yB
    · subst hβ; simp
    · rw [hw2 h2 β hβT hβ]
  · have hαx : α ≠ x := fun h ↦ h1 ⟨h, fun hx ↦ h2 (h.trans hx)⟩
    rw [xiElem_preimage_eq_empty hαx h2 Ex, cond_empty, integral_zero_measure]

/-- **Bullet 7 (conditional distribution for $\beta \neq y_B$)**:
3-branch formula for $\mathbb{P}(\xi_{Y,B} = \beta \mid \xi_{x,A} = \alpha)$. -/
theorem condProb_xiRV_given_xiElem_of_ne_base {Y : Ω₀ → ℝ} (hY : Measurable Y)
    (x xA yB α β : ℝ) (hβ : β ≠ yB) {Ex : Set Ω₀} (hEx : MeasurableSet Ex)
    (F : ℝ → Set Ω₀) (h_base_x : x = xA → P Ex = 0) :
    (P[|xiElem x xA Ex ⁻¹' {α}]).real (xiRV Y yB F ⁻¹' {β}) =
      if α = x ∧ x ≠ xA then
        (P[|Ex ∩ Y ⁻¹' {β}]).real (F β) * (P[|Ex]).real (Y ⁻¹' {β})
      else if α = xA then
        (P[|Exᶜ ∩ Y ⁻¹' {β}]).real (F β) * (P[|Exᶜ]).real (Y ⁻¹' {β})
      else 0 := by
  rw [xiRV_preimage_eq_of_ne_base Y hβ F]
  split_ifs with h1 h2
  · rw [h1.1, xiElem_preimage_eq_of_ne_base h1.2]
    exact (cond_real_chain_two hEx (hY (measurableSet_singleton β)) (F β)).symm
  · rw [h2, cond_congr_ae (xiElem_preimage_base_ae_eq h_base_x)]
    exact (cond_real_chain_two hEx.compl (hY (measurableSet_singleton β)) (F β)).symm
  · have hαx : α ≠ x := fun h ↦ h1 ⟨h, fun hx ↦ h2 (h.trans hx)⟩
    rw [xiElem_preimage_eq_empty hαx h2 Ex, cond_empty]; simp

/-- **Bullet 7 (repaired conditional expectation)**: conditional expectation of $\xi_{Y,B}$
given $\xi_{x,A} = \alpha$, using the linear factor $(\beta - y_B)$. -/
theorem condExp_xiRV_given_xiElem {Y : Ω₀ → ℝ} {T : Finset ℝ} (hY : Measurable Y)
    (hY_mem : ∀ ω, Y ω ∈ T) (x xA yB α : ℝ) (hyB : yB ∈ T) {Ex : Set Ω₀}
    (hEx : MeasurableSet Ex) {F : ℝ → Set Ω₀} (hF : ∀ y, MeasurableSet (F y))
    (h_pos : α = x ∧ x ≠ xA → 0 < P.real Ex) (h_lt : α = xA → P.real Ex < 1)
    (h_base_x : x = xA → P Ex = 0) :
    ∫ ω, xiRV Y yB F ω ∂(P[|xiElem x xA Ex ⁻¹' {α}]) =
      if α = x ∧ x ≠ xA then
        yB + ∑ β ∈ T, (β - yB) * (P[|Ex ∩ Y ⁻¹' {β}]).real (F β) *
          (P[|Ex]).real (Y ⁻¹' {β})
      else if α = xA then
        yB + ∑ β ∈ T, (β - yB) * (P[|Exᶜ ∩ Y ⁻¹' {β}]).real (F β) *
          (P[|Exᶜ]).real (Y ⁻¹' {β})
      else 0 := by
  have heq := condExp_xiRV_given_xiElem_aux hY hY_mem x xA yB α hyB hEx hF h_pos h_lt h_base_x
    (fun β ↦ (P[|Ex ∩ Y ⁻¹' {β}]).real (F β) * (P[|Ex]).real (Y ⁻¹' {β}))
    (fun β ↦ (P[|Exᶜ ∩ Y ⁻¹' {β}]).real (F β) * (P[|Exᶜ]).real (Y ⁻¹' {β}))
    (fun h1 β _ hβ ↦ by
      rw [condProb_xiRV_given_xiElem_of_ne_base hY x xA yB α β hβ hEx F h_base_x, ite_eq_left h1])
    (fun h2 β _ hβ ↦ by
      rw [condProb_xiRV_given_xiElem_of_ne_base hY x xA yB α β hβ hEx F h_base_x,
        ite_eq_right (fun h ↦ h.2 (h2 ▸ h.1).symm), ite_eq_left h2])
  simpa only [mul_assoc] using heq

/-- **Bullet 7 (conditional independence specialization for distribution)**:
under conditional independence of `F β` and `Y = β` given `Ex` and `Exᶜ` and independence of `Ex`
and `Y = β`, for $\beta \neq y_B$, $\mathbb{P}(\xi_{Y,B} = \beta \mid \xi_{x,A} = \alpha)$
factorizes into $\mathbb{P}(\beta \text{ is } B \mid \dots)\mathbb{P}(Y = \beta)$. -/
theorem condProb_xiRV_given_xiElem_of_indep (Y : Ω₀ → ℝ)
    (x xA yB α β : ℝ) (hβ : β ≠ yB) {Ex : Set Ω₀} (hEx : MeasurableSet Ex)
    (F : ℝ → Set Ω₀) (h_base_x : x = xA → P Ex = 0)
    (h_ind_Ex : P.real (F β ∩ (Ex ∩ Y ⁻¹' {β})) =
      (P[|Ex]).real (F β) * P.real (Ex ∩ Y ⁻¹' {β}))
    (h_ind_Ex_compl : P.real (F β ∩ (Exᶜ ∩ Y ⁻¹' {β})) =
      (P[|Exᶜ]).real (F β) * P.real (Exᶜ ∩ Y ⁻¹' {β}))
    (h_ind_Y : P.real (Ex ∩ Y ⁻¹' {β}) = P.real Ex * P.real (Y ⁻¹' {β})) :
    (P[|xiElem x xA Ex ⁻¹' {α}]).real (xiRV Y yB F ⁻¹' {β}) =
      if α = x ∧ x ≠ xA then (P[|Ex]).real (F β) * P.real (Y ⁻¹' {β})
      else if α = xA then (P[|Exᶜ]).real (F β) * P.real (Y ⁻¹' {β})
      else 0 := by
  rw [xiRV_preimage_eq_of_ne_base Y hβ F]
  split_ifs with h1 h2
  · rw [h1.1, xiElem_preimage_eq_of_ne_base h1.2]
    exact condProb_inter_of_cond_indep hEx h_ind_Ex h_ind_Y
  · rw [h2, cond_congr_ae (xiElem_preimage_base_ae_eq h_base_x)]
    have h_ind_Y_compl : P.real (Exᶜ ∩ Y ⁻¹' {β}) = P.real Exᶜ * P.real (Y ⁻¹' {β}) := by
      have hpart := probReal_inter_add_inter_compl P hEx (Y ⁻¹' {β})
      rw [Set.inter_comm (Y ⁻¹' {β}) Ex, Set.inter_comm (Y ⁻¹' {β}) Exᶜ] at hpart
      rw [probReal_compl_eq_one_sub hEx]; linarith
    exact condProb_inter_of_cond_indep hEx.compl h_ind_Ex_compl h_ind_Y_compl
  · have hαx : α ≠ x := fun h ↦ h1 ⟨h, fun hx ↦ h2 (h.trans hx)⟩
    rw [xiElem_preimage_eq_empty hαx h2 Ex, cond_empty]; simp

/-- **Bullet 7 (repaired conditional independence specialization for expectation)**:
under the independence hypotheses of `condProb_xiRV_given_xiElem_of_indep`, conditional
expectation of $\xi_{Y,B}$ given $\xi_{x,A} = \alpha$ with linear factor $(\beta - y_B)$. -/
theorem condExp_xiRV_given_xiElem_of_indep {Y : Ω₀ → ℝ} {T : Finset ℝ}
    (hY : Measurable Y) (hY_mem : ∀ ω, Y ω ∈ T) (x xA yB α : ℝ) (hyB : yB ∈ T)
    {Ex : Set Ω₀} (hEx : MeasurableSet Ex) {F : ℝ → Set Ω₀}
    (hF : ∀ y, MeasurableSet (F y))
    (h_pos : α = x ∧ x ≠ xA → 0 < P.real Ex) (h_lt : α = xA → P.real Ex < 1)
    (h_base_x : x = xA → P Ex = 0)
    (h_ind_Ex : ∀ β ∈ T, P.real (F β ∩ (Ex ∩ Y ⁻¹' {β})) =
      (P[|Ex]).real (F β) * P.real (Ex ∩ Y ⁻¹' {β}))
    (h_ind_Ex_compl : ∀ β ∈ T, P.real (F β ∩ (Exᶜ ∩ Y ⁻¹' {β})) =
      (P[|Exᶜ]).real (F β) * P.real (Exᶜ ∩ Y ⁻¹' {β}))
    (h_ind_Y : ∀ β ∈ T, P.real (Ex ∩ Y ⁻¹' {β}) = P.real Ex * P.real (Y ⁻¹' {β})) :
    ∫ ω, xiRV Y yB F ω ∂(P[|xiElem x xA Ex ⁻¹' {α}]) =
      if α = x ∧ x ≠ xA then
        yB + ∑ β ∈ T, (β - yB) * (P[|Ex]).real (F β) * P.real (Y ⁻¹' {β})
      else if α = xA then
        yB + ∑ β ∈ T, (β - yB) * (P[|Exᶜ]).real (F β) * P.real (Y ⁻¹' {β})
      else 0 := by
  have heq := condExp_xiRV_given_xiElem_aux hY hY_mem x xA yB α hyB hEx hF h_pos h_lt h_base_x
    (fun β ↦ (P[|Ex]).real (F β) * P.real (Y ⁻¹' {β}))
    (fun β ↦ (P[|Exᶜ]).real (F β) * P.real (Y ⁻¹' {β}))
    (fun h1 β hβT hβ ↦ by
      rw [condProb_xiRV_given_xiElem_of_indep Y x xA yB α β hβ hEx F h_base_x
        (h_ind_Ex β hβT) (h_ind_Ex_compl β hβT) (h_ind_Y β hβT), ite_eq_left h1])
    (fun h2 β hβT hβ ↦ by
      rw [condProb_xiRV_given_xiElem_of_indep Y x xA yB α β hβ hEx F h_base_x
        (h_ind_Ex β hβT) (h_ind_Ex_compl β hβT) (h_ind_Y β hβT),
        ite_eq_right (fun h ↦ h.2 (h2 ▸ h.1).symm), ite_eq_left h2])
  simpa only [mul_assoc] using heq

end Bullet7

section Bullet8

variable {Ω₀ : Type*} [MeasurableSpace Ω₀]

/-- Auxiliary weight $g_\beta(x)$ in the conditional distribution of $\xi_{Y,B}$ given
$\xi_{X,A} = x_A$. -/
def bullet8Weight (P : Measure Ω₀) (X Y : Ω₀ → ℝ) (E F : ℝ → Set Ω₀) (x β : ℝ) : ℝ :=
  (P[|(E x)ᶜ ∩ X ⁻¹' {x} ∩ Y ⁻¹' {β}]).real (F β) *
    (P[|X ⁻¹' {x} ∩ Y ⁻¹' {β}]).real (E x)ᶜ *
    (P[|X ⁻¹' {x}]).real (Y ⁻¹' {β}) * P.real (X ⁻¹' {x})

/-- Definitional unfolding of `bullet8Weight`. -/
theorem bullet8Weight_def (P : Measure Ω₀) (X Y : Ω₀ → ℝ) (E F : ℝ → Set Ω₀) (x β : ℝ) :
    bullet8Weight P X Y E F x β =
      (P[|(E x)ᶜ ∩ X ⁻¹' {x} ∩ Y ⁻¹' {β}]).real (F β) *
        (P[|X ⁻¹' {x} ∩ Y ⁻¹' {β}]).real (E x)ᶜ *
        (P[|X ⁻¹' {x}]).real (Y ⁻¹' {β}) * P.real (X ⁻¹' {x}) := rfl

private lemma bullet8Weight_eq_probReal {P : Measure Ω₀} [IsFiniteMeasure P]
    {X Y : Ω₀ → ℝ} (hX : Measurable X) (hY : Measurable Y)
    {E F : ℝ → Set Ω₀} (hE : ∀ x, MeasurableSet (E x)) (x β : ℝ) :
    bullet8Weight P X Y E F x β =
      P.real (F β ∩ (E x)ᶜ ∩ X ⁻¹' {x} ∩ Y ⁻¹' {β}) := by
  rw [bullet8Weight_def]
  have hA : MeasurableSet (X ⁻¹' {x}) := hX (measurableSet_singleton x)
  have hB : MeasurableSet (X ⁻¹' {x} ∩ Y ⁻¹' {β}) := hA.inter (hY (measurableSet_singleton β))
  have hC : MeasurableSet ((E x)ᶜ ∩ X ⁻¹' {x} ∩ Y ⁻¹' {β}) :=
    ((hE x).compl.inter hA).inter (hY (measurableSet_singleton β))
  have h1 : F β ∩ (E x)ᶜ ∩ X ⁻¹' {x} ∩ Y ⁻¹' {β} ⊆ (E x)ᶜ ∩ X ⁻¹' {x} ∩ Y ⁻¹' {β} :=
    fun ω hω ↦ ⟨⟨hω.1.1.2, hω.1.2⟩, hω.2⟩
  have h2 : (E x)ᶜ ∩ X ⁻¹' {x} ∩ Y ⁻¹' {β} ⊆ X ⁻¹' {x} ∩ Y ⁻¹' {β} :=
    fun ω hω ↦ ⟨hω.1.2, hω.2⟩
  have hc1 : (P[|(E x)ᶜ ∩ X ⁻¹' {x} ∩ Y ⁻¹' {β}]).real (F β) =
      (P[|(E x)ᶜ ∩ X ⁻¹' {x} ∩ Y ⁻¹' {β}]).real (F β ∩ (E x)ᶜ ∩ X ⁻¹' {x} ∩ Y ⁻¹' {β}) := by
    rw [cond_real_apply hC, cond_real_apply hC]; congr 2; ext ω; simp only [mem_inter_iff]; tauto
  have hc2 : (P[|X ⁻¹' {x} ∩ Y ⁻¹' {β}]).real (E x)ᶜ =
      (P[|X ⁻¹' {x} ∩ Y ⁻¹' {β}]).real ((E x)ᶜ ∩ X ⁻¹' {x} ∩ Y ⁻¹' {β}) := by
    rw [cond_real_apply hB, cond_real_apply hB]; congr 2; ext ω; simp only [mem_inter_iff]; tauto
  have hc3 : (P[|X ⁻¹' {x}]).real (Y ⁻¹' {β}) =
      (P[|X ⁻¹' {x}]).real (X ⁻¹' {x} ∩ Y ⁻¹' {β}) := by
    rw [cond_real_apply hA, cond_real_apply hA]; congr 2; ext ω; simp only [mem_inter_iff]; tauto
  rw [hc1, hc2, hc3]
  exact cond_real_chain_four (P := P) h1 h2 Set.inter_subset_left hA hB hC

variable {P : Measure Ω₀} [IsProbabilityMeasure P]

/-- **Bullet 8a (conditional distribution)**: conditional law of $\xi_{y,B}$ given
$\xi_{X,A} = \alpha$. -/
theorem condProb_xiElem_given_xiRV {X : Ω₀ → ℝ} {S : Finset ℝ} (hX : Measurable X)
    (hX_mem : ∀ ω, X ω ∈ S) (xA y yB α β : ℝ) {E : ℝ → Set Ω₀}
    (hE : ∀ x, MeasurableSet (E x)) (hE_base : P (E xA) = 0) {EyB : Set Ω₀}
    (hEyB : MeasurableSet EyB)
    (hind : ∀ x ∈ S, P.real (E x ∩ X ⁻¹' {x}) = P.real (E x) * P.real (X ⁻¹' {x})) :
    (P[|xiRV X xA E ⁻¹' {α}]).real (xiElem y yB EyB ⁻¹' {β}) =
      if α ≠ xA then (P[|xiElem α xA (E α) ⁻¹' {α} ∩ X ⁻¹' {α}]).real (xiElem y yB EyB ⁻¹' {β})
      else (∑ x ∈ S,
        (P[|(E x)ᶜ ∩ X ⁻¹' {x}]).real (xiElem y yB EyB ⁻¹' {β}) *
          P.real (E x)ᶜ * P.real (X ⁻¹' {x})) / (1 - P.real (omegaIsA X E)) := by
  split_ifs with hα
  · rw [xiRV_preimage_eq_of_ne_base X hα E, xiElem_preimage_eq_of_ne_base hα (E α)]
  · push Not at hα; subst hα
    let G := xiElem y yB EyB ⁻¹' {β}
    have hG : MeasurableSet G := (measurable_xiElem hEyB) (measurableSet_singleton β)
    rw [cond_xiRV_base_real hX hX_mem α hE hE_base hG,
      sum_compl_inter_fiber_indep hX S hE hind G]

/-- **Bullet 8a (self-event specialization)**: for $y \neq y_B$, conditional probability
$\mathbb{P}(\xi_{y,B} = y \mid \xi_{X,A} = \alpha)$. -/
theorem condProb_xiElem_self_given_xiRV {X : Ω₀ → ℝ} {S : Finset ℝ} (hX : Measurable X)
    (hX_mem : ∀ ω, X ω ∈ S) (xA y yB α : ℝ) (hy : y ≠ yB) {E : ℝ → Set Ω₀}
    (hE : ∀ x, MeasurableSet (E x)) (hE_base : P (E xA) = 0) {EyB : Set Ω₀}
    (hEyB : MeasurableSet EyB)
    (hind : ∀ x ∈ S, P.real (E x ∩ X ⁻¹' {x}) = P.real (E x) * P.real (X ⁻¹' {x})) :
    (P[|xiRV X xA E ⁻¹' {α}]).real (xiElem y yB EyB ⁻¹' {y}) =
      if α ≠ xA then (P[|E α ∩ X ⁻¹' {α}]).real EyB
      else (∑ x ∈ S,
        (P[|(E x)ᶜ ∩ X ⁻¹' {x}]).real EyB *
          P.real (E x)ᶜ * P.real (X ⁻¹' {x})) / (1 - P.real (omegaIsA X E)) := by
  rw [condProb_xiElem_given_xiRV hX hX_mem xA y yB α y hE hE_base hEyB hind]
  split_ifs with hα
  · rw [xiElem_preimage_eq_of_ne_base hα (E α), xiElem_preimage_eq_of_ne_base hy EyB]
  · rw [xiElem_preimage_eq_of_ne_base hy EyB]

/-- **Bullet 8a (conditional expectation for $\alpha \neq x_A$)**:
$\mathbb{E}(\xi_{y,B} \mid \xi_{X,A} = \alpha) =
y_B + (y - y_B)\mathbb{P}(y \text{ is } B \mid (\alpha \text{ is } A) \cap (X = \alpha))$. -/
theorem condExp_xiElem_given_xiRV_of_ne_base (X : Ω₀ → ℝ) {xA α : ℝ}
    (hα : α ≠ xA) (y yB : ℝ) (E : ℝ → Set Ω₀) {EyB : Set Ω₀}
    (hEyB : MeasurableSet EyB) (h_pos : 0 < P.real (E α ∩ X ⁻¹' {α})) :
    ∫ ω, xiElem y yB EyB ω ∂(P[|xiRV X xA E ⁻¹' {α}]) =
      yB + (y - yB) * (P[|E α ∩ X ⁻¹' {α}]).real EyB := by
  rw [xiRV_preimage_eq_of_ne_base X hα E]
  have hprob : IsProbabilityMeasure (P[|E α ∩ X ⁻¹' {α}]) :=
    isProbabilityMeasure_cond_of_real_pos h_pos
  exact integral_xiElem y yB hEyB

/-- **Bullet 8a (repaired conditional expectation for $\alpha = x_A$)**:
$\mathbb{E}(\xi_{y,B} \mid \xi_{X,A} = x_A) = y_B + (y - y_B)
\frac{\sum_{x \in S} \mathbb{P}(y \text{ is } B \mid \neg(x \text{ is } A) \cap (X = x))
\mathbb{P}(\neg(x \text{ is } A))\mathbb{P}(X = x)}{1 - \mathbb{P}(\Omega \text{ is } A)}$. -/
theorem condExp_xiElem_given_xiRV_base {X : Ω₀ → ℝ} {S : Finset ℝ} (hX : Measurable X)
    (hX_mem : ∀ ω, X ω ∈ S) (xA y yB : ℝ) {E : ℝ → Set Ω₀} (hE : ∀ x, MeasurableSet (E x))
    (hE_base : P (E xA) = 0) {EyB : Set Ω₀} (hEyB : MeasurableSet EyB)
    (h_lt : P.real (omegaIsA X E) < 1)
    (hind : ∀ x ∈ S, P.real (E x ∩ X ⁻¹' {x}) = P.real (E x) * P.real (X ⁻¹' {x})) :
    ∫ ω, xiElem y yB EyB ω ∂(P[|xiRV X xA E ⁻¹' {xA}]) =
      yB + (y - yB) * (∑ x ∈ S,
        (P[|(E x)ᶜ ∩ X ⁻¹' {x}]).real EyB *
          P.real (E x)ᶜ * P.real (X ⁻¹' {x})) / (1 - P.real (omegaIsA X E)) := by
  have hpos : 0 < P.real (xiRV X xA E ⁻¹' {xA}) := by
    rw [prob_xiRV_eq_base hX hX_mem xA hE hE_base]; linarith
  have hprob : IsProbabilityMeasure (P[|xiRV X xA E ⁻¹' {xA}]) :=
    isProbabilityMeasure_cond_of_real_pos hpos
  rw [integral_xiElem y yB hEyB, mul_div_assoc,
    cond_xiRV_base_real hX hX_mem xA hE hE_base hEyB,
    sum_compl_inter_fiber_indep hX S hE hind EyB]

/-- **Bullet 8b (repaired law of total probability over $Y$ given $\xi_{X,A} = \alpha$)**:
$\mathbb{P}(\xi_{Y,B} = \beta \mid \xi_{X,A} = \alpha) =
\sum_{y \in T} \mathbb{P}(\xi_{y,B} = \beta \mid (Y = y) \cap (\xi_{X,A} = \alpha))
\mathbb{P}(Y = y \mid \xi_{X,A} = \alpha)$. -/
theorem condProb_xiRV_given_xiRV_eq_sum {X Y : Ω₀ → ℝ} {S T : Finset ℝ}
    (hX : Measurable X) (hX_mem : ∀ ω, X ω ∈ S) (hY : Measurable Y)
    (hY_mem : ∀ ω, Y ω ∈ T) (xA yB α β : ℝ) {E F : ℝ → Set Ω₀}
    (hE : ∀ x, MeasurableSet (E x)) (hF : ∀ y, MeasurableSet (F y)) :
    (P[|xiRV X xA E ⁻¹' {α}]).real (xiRV Y yB F ⁻¹' {β}) =
      ∑ y ∈ T, (P[|Y ⁻¹' {y} ∩ xiRV X xA E ⁻¹' {α}]).real (xiElem y yB (F y) ⁻¹' {β}) *
        (P[|xiRV X xA E ⁻¹' {α}]).real (Y ⁻¹' {y}) := by
  have hxiX := measurable_xiRV hX hX_mem xA hE
  have hinter : xiRV Y yB F ⁻¹' {β} =
      ⋃ y ∈ T, ((xiElem y yB (F y) ⁻¹' {β}) ∩ Y ⁻¹' {y}) := by
    ext ω; simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_inter_iff]
    exact ⟨fun hω ↦ ⟨Y ω, hY_mem ω, hω, rfl⟩, fun ⟨_, _, h1, rfl⟩ ↦ h1⟩
  rw [hinter, measureReal_biUnion_fiber hY T (fun y ↦ xiElem y yB (F y) ⁻¹' {β})
    (fun y _ ↦ (measurable_xiElem (hF y)) (measurableSet_singleton β))]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Set.inter_comm (Y ⁻¹' {y}) _,
    cond_real_chain_two (hxiX (measurableSet_singleton α))
      (hY (measurableSet_singleton y)) (xiElem y yB (F y) ⁻¹' {β})]

/-- **Bullet 8b (repaired single-term factorization for $\beta \neq y_B$)**:
$\mathbb{P}(\xi_{Y,B} = \beta \mid \xi_{X,A} = \alpha) =
\mathbb{P}(\xi_{\beta,B} = \beta \mid (Y = \beta) \cap (\xi_{X,A} = \alpha))
\mathbb{P}(Y = \beta \mid \xi_{X,A} = \alpha)$. -/
theorem condProb_xiRV_given_xiRV_of_ne_base_eq_mul {X Y : Ω₀ → ℝ} {S T : Finset ℝ}
    (hX : Measurable X) (hX_mem : ∀ ω, X ω ∈ S) (hY : Measurable Y)
    (hY_mem : ∀ ω, Y ω ∈ T) (xA yB α β : ℝ) (hβ : β ≠ yB) {E F : ℝ → Set Ω₀}
    (hE : ∀ x, MeasurableSet (E x)) (hF : ∀ y, MeasurableSet (F y)) :
    (P[|xiRV X xA E ⁻¹' {α}]).real (xiRV Y yB F ⁻¹' {β}) =
      (P[|Y ⁻¹' {β} ∩ xiRV X xA E ⁻¹' {α}]).real (xiElem β yB (F β) ⁻¹' {β}) *
        (P[|xiRV X xA E ⁻¹' {α}]).real (Y ⁻¹' {β}) := by
  by_cases hβT : β ∈ T
  · rw [condProb_xiRV_given_xiRV_eq_sum hX hX_mem hY hY_mem xA yB α β hE hF,
      Finset.sum_eq_single β]
    · intro y _ hy
      rw [xiElem_preimage_eq_empty hy.symm hβ (F y), measureReal_empty, zero_mul]
    · exact fun h ↦ absurd hβT h
  · have h1 : xiRV Y yB F ⁻¹' {β} = ∅ := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, xiRV_apply, mem_empty_iff_false, iff_false]
      split_ifs
      · exact fun h ↦ hβT (h ▸ hY_mem ω)
      · exact hβ.symm
    have h2 : Y ⁻¹' {β} = ∅ := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      exact fun h ↦ hβT (h ▸ hY_mem ω)
    rw [h1, h2, measureReal_empty, mul_zero]

/-- **Bullet 8b (repaired conditional distribution for $\beta \neq y_B$)**:
for $\alpha \neq x_A$, $\mathbb{P}(\xi_{Y,B} = \beta \mid \xi_{X,A} = \alpha) =
\mathbb{P}(\beta \text{ is } B \mid (\alpha \text{ is } A) \cap (X = \alpha) \cap (Y = \beta))
\mathbb{P}(Y = \beta \mid (\alpha \text{ is } A) \cap (X = \alpha))$;
for $\alpha = x_A$, $\mathbb{P}(\xi_{Y,B} = \beta \mid \xi_{X,A} = x_A) =
\frac{\sum_{x \in S} g_\beta(x)}{1 - \mathbb{P}(\Omega \text{ is } A)}$. -/
theorem condProb_xiRV_given_xiRV_of_ne_base {X Y : Ω₀ → ℝ} {S : Finset ℝ}
    (hX : Measurable X) (hX_mem : ∀ ω, X ω ∈ S) (hY : Measurable Y)
    (xA yB α β : ℝ) (hβ : β ≠ yB) {E F : ℝ → Set Ω₀}
    (hE : ∀ x, MeasurableSet (E x)) (hF : ∀ y, MeasurableSet (F y))
    (hE_base : P (E xA) = 0) :
    (P[|xiRV X xA E ⁻¹' {α}]).real (xiRV Y yB F ⁻¹' {β}) =
      if α ≠ xA then
        (P[|E α ∩ X ⁻¹' {α} ∩ Y ⁻¹' {β}]).real (F β) *
          (P[|E α ∩ X ⁻¹' {α}]).real (Y ⁻¹' {β})
      else (∑ x ∈ S, bullet8Weight P X Y E F x β) / (1 - P.real (omegaIsA X E)) := by
  rw [xiRV_preimage_eq_of_ne_base Y hβ F]
  split_ifs with hα
  · rw [xiRV_preimage_eq_of_ne_base X hα E]
    exact (cond_real_chain_two ((hE α).inter (hX (measurableSet_singleton α)))
      (hY (measurableSet_singleton β)) (F β)).symm
  · push Not at hα; subst hα
    rw [cond_xiRV_base_real hX hX_mem α hE hE_base
      ((hF β).inter (hY (measurableSet_singleton β)))]
    congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [bullet8Weight_eq_probReal hX hY hE x β]
    congr 1; ext ω; simp only [mem_inter_iff]; tauto

/-- **Bullet 8b (repaired conditional expectation for $\alpha \neq x_A$)**:
$\mathbb{E}(\xi_{Y,B} \mid \xi_{X,A} = \alpha) = y_B + \sum_{y \in T} (y - y_B)
\mathbb{P}(y \text{ is } B \mid (\alpha \text{ is } A) \cap (X = \alpha) \cap (Y = y))
\mathbb{P}(Y = y \mid (\alpha \text{ is } A) \cap (X = \alpha))$. -/
theorem condExp_xiRV_given_xiRV_of_ne_base {X Y : Ω₀ → ℝ} {S T : Finset ℝ}
    (hX : Measurable X) (hX_mem : ∀ ω, X ω ∈ S) (hY : Measurable Y)
    (hY_mem : ∀ ω, Y ω ∈ T) {xA α : ℝ} (hα : α ≠ xA) (yB : ℝ) (hyB : yB ∈ T)
    {E F : ℝ → Set Ω₀} (hE : ∀ x, MeasurableSet (E x)) (hF : ∀ y, MeasurableSet (F y))
    (hE_base : P (E xA) = 0) (h_pos : 0 < P.real (E α ∩ X ⁻¹' {α})) :
    ∫ ω, xiRV Y yB F ω ∂(P[|xiRV X xA E ⁻¹' {α}]) =
      yB + ∑ y ∈ T, (y - yB) *
        (P[|E α ∩ X ⁻¹' {α} ∩ Y ⁻¹' {y}]).real (F y) *
        (P[|E α ∩ X ⁻¹' {α}]).real (Y ⁻¹' {y}) := by
  have hcond_pos : 0 < P.real (xiRV X xA E ⁻¹' {α}) := by
    rwa [xiRV_preimage_eq_of_ne_base X hα E]
  rw [condExp_eq_add_sum_sub_mul_condProb (measurable_xiRV hY hY_mem yB hF)
    (xiRV_mem_of_mem hY_mem hyB F) hcond_pos yB]
  congr 1; refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : y = yB
  · subst hy; simp
  · rw [condProb_xiRV_given_xiRV_of_ne_base hX hX_mem hY xA yB α y hy hE hF hE_base,
      ite_eq_left hα]; ring

/-- **Bullet 8b (repaired conditional expectation for $\alpha = x_A$)**:
$\mathbb{E}(\xi_{Y,B} \mid \xi_{X,A} = x_A) = y_B +
\sum_{y \in T} \frac{(y - y_B)\sum_{x \in S} g_y(x)}{1 - \mathbb{P}(\Omega \text{ is } A)}$. -/
theorem condExp_xiRV_given_xiRV_base {X Y : Ω₀ → ℝ} {S T : Finset ℝ}
    (hX : Measurable X) (hX_mem : ∀ ω, X ω ∈ S) (hY : Measurable Y)
    (hY_mem : ∀ ω, Y ω ∈ T) (xA yB : ℝ) (hyB : yB ∈ T)
    {E F : ℝ → Set Ω₀} (hE : ∀ x, MeasurableSet (E x)) (hF : ∀ y, MeasurableSet (F y))
    (hE_base : P (E xA) = 0) (h_lt : P.real (omegaIsA X E) < 1) :
    ∫ ω, xiRV Y yB F ω ∂(P[|xiRV X xA E ⁻¹' {xA}]) =
      yB + ∑ y ∈ T, (y - yB) * (∑ x ∈ S, bullet8Weight P X Y E F x y) /
        (1 - P.real (omegaIsA X E)) := by
  have hcond_pos : 0 < P.real (xiRV X xA E ⁻¹' {xA}) := by
    rw [prob_xiRV_eq_base hX hX_mem xA hE hE_base]; linarith
  rw [condExp_eq_add_sum_sub_mul_condProb (measurable_xiRV hY hY_mem yB hF)
    (xiRV_mem_of_mem hY_mem hyB F) hcond_pos yB]
  congr 1; refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : y = yB
  · subst hy; simp
  · rw [condProb_xiRV_given_xiRV_of_ne_base hX hX_mem hY xA yB xA y hy hE hF hE_base,
      ite_eq_right (not_not.mpr rfl), mul_div_assoc]

end Bullet8

/-! ### Counterexamples for Source Statement Discrepancies -/

section Counterexamples

/-- Normalization of the uniform weight `(4 : ℝ≥0∞)⁻¹` on `Bool × Bool`. -/
theorem ce_four_inv_sum : ∑ _ : Bool × Bool, (4 : ℝ≥0∞)⁻¹ = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
  norm_num only [Nat.cast_mul, Nat.cast_ofNat]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

/-- Uniform probability measure on `Bool × Bool`, used to instantiate a concrete non-degenerate
Experiment ($\star$) space disproving the four source statement discrepancies. -/
def ceMeasure : Measure (Bool × Bool) :=
  (PMF.ofFintype (fun _ : Bool × Bool ↦ (4 : ℝ≥0∞)⁻¹) ce_four_inv_sum).toMeasure

/-- `ceMeasure` is a probability measure on `Bool × Bool`. -/
instance ceMeasure_isProbabilityMeasure : IsProbabilityMeasure ceMeasure :=
  PMF.toMeasure.isProbabilityMeasure _

/-- First-coordinate binary random variable `ceX (a, b) ∈ {0, 1}` with base element `xA = 0`. -/
def ceX (q : Bool × Bool) : ℝ := if q.1 = true then 1 else 0

/-- Correlated second random variable `ceY (a, b) = 2 * ceX (a, b) ∈ {0, 2}` with base `yB = 0`. -/
def ceY (q : Bool × Bool) : ℝ := if q.1 = true then 2 else 0

/-- Attribute-selection family `ceE` for `ceX`: `ceE 0 = ∅` and `ceE 1 = {(a, b) | b = true}`. -/
def ceE (x : ℝ) : Set (Bool × Bool) := if x = 1 then {q | q.2 = true} else ∅

/-- Attribute-selection family `ceF` for `ceY`: `ceF 0 = ∅` and `ceF 2 = Set.univ`. -/
def ceF (y : ℝ) : Set (Bool × Bool) := if y = 2 then Set.univ else ∅

private lemma ceMeasure_real_eq (A : Set (Bool × Bool)) :
    ceMeasure.real A =
      (A.indicator (fun _ ↦ (1 : ℝ)) (false, false) +
        A.indicator (fun _ ↦ (1 : ℝ)) (false, true) +
        A.indicator (fun _ ↦ (1 : ℝ)) (true, false) +
        A.indicator (fun _ ↦ (1 : ℝ)) (true, true)) / 4 := by
  let p := PMF.ofFintype (fun _ : Bool × Bool ↦ (4 : ℝ≥0∞)⁻¹) ce_four_inv_sum
  have hmeas : MeasurableSet A := (Set.toFinite A).measurableSet
  have hne : ∀ q ∈ Finset.univ, A.indicator (⇑p) q ≠ ⊤ := fun q _ ↦ by
    by_cases hq : q ∈ A <;> simp [hq, PMF.apply_ne_top]
  rw [ceMeasure, measureReal_def, PMF.toMeasure_apply (p := p) hmeas, tsum_fintype,
    ENNReal.toReal_sum hne, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  have hterm : ∀ q : Bool × Bool, (A.indicator (⇑p) q).toReal =
      A.indicator (fun _ ↦ (1 : ℝ)) q / 4 := by
    intro q; by_cases hq : q ∈ A
    · simp [hq, p, PMF.ofFintype_apply]
    · simp [hq]
  simp_rw [hterm]; ring

private lemma ceMeasure_cond_real (s t : Set (Bool × Bool)) :
    (ceMeasure[|s]).real t = (ceMeasure.real s)⁻¹ * ceMeasure.real (s ∩ t) :=
  cond_real_apply (Set.toFinite s).measurableSet t

private lemma ceX_mem (q : Bool × Bool) : ceX q ∈ ({0, 1} : Finset ℝ) := by
  simp only [ceX, Finset.mem_insert, Finset.mem_singleton]; split_ifs <;> simp

private lemma ceY_mem (q : Bool × Bool) : ceY q ∈ ({0, 2} : Finset ℝ) := by
  simp only [ceY, Finset.mem_insert, Finset.mem_singleton]; split_ifs <;> simp

private lemma measurable_ceX : Measurable ceX := measurable_of_countable ceX
private lemma measurable_ceY : Measurable ceY := measurable_of_countable ceY
private lemma measurableSet_ceE (x : ℝ) : MeasurableSet (ceE x) := (Set.toFinite _).measurableSet
private lemma measurableSet_ceF (y : ℝ) : MeasurableSet (ceF y) := (Set.toFinite _).measurableSet

private lemma ceE_base : ceMeasure (ceE 0) = 0 := by
  have h0 : ceE 0 = ∅ := by simp [ceE]
  rw [h0, measure_empty]

private lemma ceMeasure_real_ceX_zero : ceMeasure.real (ceX ⁻¹' {0}) = 1 / 2 := by
  simp [ceMeasure_real_eq, ceX]; norm_num

private lemma ceMeasure_real_ceX_one : ceMeasure.real (ceX ⁻¹' {1}) = 1 / 2 := by
  simp [ceMeasure_real_eq, ceX]; norm_num

private lemma ceMeasure_real_ceY_zero : ceMeasure.real (ceY ⁻¹' {0}) = 1 / 2 := by
  simp [ceMeasure_real_eq, ceY]; norm_num

private lemma ceMeasure_real_ceY_two : ceMeasure.real (ceY ⁻¹' {2}) = 1 / 2 := by
  simp [ceMeasure_real_eq, ceY]; norm_num

private lemma ceMeasure_real_ceE_one : ceMeasure.real (ceE 1) = 1 / 2 := by
  simp [ceMeasure_real_eq, ceE]; norm_num

private lemma ce_cond_X1_E1 : (ceMeasure[|ceE 1]).real (ceX ⁻¹' {1}) = 1 / 2 := by
  rw [ceMeasure_cond_real]; simp [ceMeasure_real_eq, ceE, ceX]; norm_num

private lemma ce_cond_X1_E1c : (ceMeasure[|(ceE 1)ᶜ]).real (ceX ⁻¹' {1}) = 1 / 2 := by
  rw [ceMeasure_cond_real]; simp [ceMeasure_real_eq, ceE, ceX]; norm_num

private lemma ce_cond_F2_E1_Y2 : (ceMeasure[|ceE 1 ∩ ceY ⁻¹' {2}]).real (ceF 2) = 1 := by
  rw [ceMeasure_cond_real]; simp [ceMeasure_real_eq, ceE, ceY, ceF]

private lemma ce_cond_Y2_E1 : (ceMeasure[|ceE 1]).real (ceY ⁻¹' {2}) = 1 / 2 := by
  rw [ceMeasure_cond_real]; simp [ceMeasure_real_eq, ceE, ceY]; norm_num

private lemma ce_condExp_xiY_E1 :
    ∫ q, xiRV ceY 0 ceF q ∂(ceMeasure[|xiElem 1 0 (ceE 1) ⁻¹' {1}]) = 1 := by
  have hE1_pos : 0 < ceMeasure.real (ceE 1) := by rw [ceMeasure_real_ceE_one]; norm_num
  rw [condExp_xiRV_given_xiElem measurable_ceY ceY_mem 1 0 0 1
    (by simp) (measurableSet_ceE 1) measurableSet_ceF
    (fun _ ↦ hE1_pos) (fun h ↦ absurd h.symm zero_ne_one)
    (fun h ↦ absurd h one_ne_zero), ite_eq_left ⟨rfl, one_ne_zero⟩]
  have h02 : (0 : ℝ) ≠ 2 := by norm_num
  simp only [Finset.mem_singleton, h02, not_false_eq_true, Finset.sum_insert,
    Finset.sum_singleton, sub_zero, ce_cond_F2_E1_Y2, ce_cond_Y2_E1]
  norm_num

/-- **Counterexample 1 (line 504)**: when $x_A = 0$ (with $\mathbb{P}(E_0) = 0$), the constant-`1`
convention $\xi_{x_A, A} \equiv 1$ violates $\mathbb{P}(\xi_{x_A, A} = x_A) =
1 - \mathbb{P}(x_A \text{ is } A)$ and $\mathbb{E}[\xi_{x_A, A}] =
x_A + (x_A - x_A)\mathbb{P}(x_A \text{ is } A)$. -/
theorem counterexample_xiElem_base_const_one :
    let ξ₀ : Bool × Bool → ℝ := fun _ ↦ 1
    ceMeasure (ceE 0) = 0 ∧
      ceMeasure.real (ξ₀ ⁻¹' {0}) ≠ 1 - ceMeasure.real (ceE 0) ∧
      (∫ q, ξ₀ q ∂ceMeasure) ≠ 0 + (0 - 0) * ceMeasure.real (ceE 0) := by
  refine ⟨ceE_base, ?_, ?_⟩
  · have hpre : ((fun _ : Bool × Bool ↦ (1 : ℝ)) ⁻¹' {0}) = ∅ := by ext q; simp
    have hE0 : ceE 0 = ∅ := by simp [ceE]
    rw [hpre, hE0, measureReal_empty]; norm_num
  · have hE0 : ceE 0 = ∅ := by simp [ceE]
    rw [hE0, measureReal_empty, integral_const, probReal_univ, one_smul]; norm_num

/-- **Counterexample 2a (line 561)**: in Bullet 2, omitting $\mathbb{P}(y \text{ is } B)$ in
$\mathbb{P}(X = \alpha \mid \neg(y \text{ is } B)) = \frac{\mathbb{P}(X = \alpha) -
\mathbb{P}(X = \alpha \mid y \text{ is } B)}{1 - \mathbb{P}(y \text{ is } B)}$ fails when $X$ and
$(y \text{ is } B)$ are independent with $\mathbb{P}(X = 1) = \mathbb{P}(y \text{ is } B) = 1/2$. -/
theorem counterexample_bullet2_unscaled_bayes :
    ceMeasure.real (ceE 1) = 1 / 2 ∧
      (ceMeasure[|(ceE 1)ᶜ]).real (ceX ⁻¹' {1}) ≠
        (ceMeasure.real (ceX ⁻¹' {1}) - (ceMeasure[|ceE 1]).real (ceX ⁻¹' {1})) /
          (1 - ceMeasure.real (ceE 1)) := by
  refine ⟨ceMeasure_real_ceE_one, ?_⟩
  rw [ce_cond_X1_E1c, ce_cond_X1_E1, ceMeasure_real_ceX_one, ceMeasure_real_ceE_one]; norm_num

/-- **Counterexample 2b (line 568)**: in Bullet 2, omitting $\mathbb{P}(y \text{ is } B)$ in
$\mathbb{E}(X \mid \neg(y \text{ is } B)) =
\frac{\mathbb{E}(X) - \mathbb{E}(X \mid y \text{ is } B)}{1 - \mathbb{P}(y \text{ is } B)}$
fails on the same space ($1/2 \neq 0$). -/
theorem counterexample_bullet2_unscaled_condExp :
    ceMeasure.real (ceE 1) = 1 / 2 ∧
      (∫ q, ceX q ∂(ceMeasure[|(ceE 1)ᶜ])) ≠
        ((∫ q, ceX q ∂ceMeasure) - (∫ q, ceX q ∂(ceMeasure[|ceE 1]))) /
          (1 - ceMeasure.real (ceE 1)) := by
  refine ⟨ceMeasure_real_ceE_one, ?_⟩
  have hEc_pos : 0 < ceMeasure.real (ceE 1)ᶜ := by
    rw [probReal_compl_eq_one_sub (measurableSet_ceE 1), ceMeasure_real_ceE_one]; norm_num
  have hE_pos : 0 < ceMeasure.real (ceE 1) := by rw [ceMeasure_real_ceE_one]; norm_num
  have hEX : ∫ q, ceX q ∂ceMeasure = 1 / 2 := by
    rw [integral_eq_add_sum_sub_mul_probReal measurable_ceX ceX_mem 0]
    simp [ceMeasure_real_ceX_zero, ceMeasure_real_ceX_one]
  have hEX_E : ∫ q, ceX q ∂(ceMeasure[|ceE 1]) = 1 / 2 := by
    rw [condExp_eq_sum_mul_condProb measurable_ceX ceX_mem hE_pos]; simp [ce_cond_X1_E1]
  have hEX_Ec : ∫ q, ceX q ∂(ceMeasure[|(ceE 1)ᶜ]) = 1 / 2 := by
    rw [condExp_eq_sum_mul_condProb measurable_ceX ceX_mem hEc_pos]; simp [ce_cond_X1_E1c]
  rw [hEX_Ec, hEX, hEX_E, ceMeasure_real_ceE_one]; norm_num

/-- **Counterexample 3a (line 710)**: in Bullet 7, the extra $\beta$ factor in
$y_B + \sum_{\beta \in T} (\beta - y_B)\beta \mathbb{P}(\beta \text{ is } B \mid
(\alpha \text{ is } A) \cap (Y = \beta))\mathbb{P}(Y = \beta \mid \alpha \text{ is } A)$
evaluates to $2$ instead of $1$ when $T = \{0, 2\}$ and $y_B = 0$. -/
theorem counterexample_bullet7_quadratic_condExp :
    let T : Finset ℝ := {0, 2}
    let yB : ℝ := 0
    (∫ q, xiRV ceY yB ceF q ∂(ceMeasure[|xiElem 1 0 (ceE 1) ⁻¹' {1}])) ≠
      yB + ∑ β ∈ T, (β - yB) * β *
        (ceMeasure[|ceE 1 ∩ ceY ⁻¹' {β}]).real (ceF β) *
        (ceMeasure[|ceE 1]).real (ceY ⁻¹' {β}) := by
  intro T yB; rw [ce_condExp_xiY_E1]
  have h02 : (0 : ℝ) ≠ 2 := by norm_num
  simp only [T, yB, Finset.mem_singleton, h02, not_false_eq_true, Finset.sum_insert,
    Finset.sum_singleton, sub_zero, ce_cond_F2_E1_Y2, ce_cond_Y2_E1]
  norm_num

/-- **Counterexample 3b (line 725)**: under full independence of `ceE 1`, `ceY`, and `ceF`, the
quadratic $(\beta - y_B)\beta$ formula on line 725 also fails ($1 \neq 2$). -/
theorem counterexample_bullet7_indep_quadratic_condExp :
    let T : Finset ℝ := {0, 2}
    let yB : ℝ := 0
    (∀ β ∈ T, ceMeasure.real (ceF β ∩ (ceE 1 ∩ ceY ⁻¹' {β})) =
      (ceMeasure[|ceE 1]).real (ceF β) * ceMeasure.real (ceE 1 ∩ ceY ⁻¹' {β})) ∧
    (∀ β ∈ T, ceMeasure.real (ceE 1 ∩ ceY ⁻¹' {β}) =
      ceMeasure.real (ceE 1) * ceMeasure.real (ceY ⁻¹' {β})) ∧
    (∫ q, xiRV ceY yB ceF q ∂(ceMeasure[|xiElem 1 0 (ceE 1) ⁻¹' {1}])) ≠
      yB + ∑ β ∈ T, (β - yB) * β *
        (ceMeasure[|ceE 1]).real (ceF β) * ceMeasure.real (ceY ⁻¹' {β}) := by
  intro T yB
  have hE1_pos : 0 < ceMeasure.real (ceE 1) := by rw [ceMeasure_real_ceE_one]; norm_num
  have hprob : IsProbabilityMeasure (ceMeasure[|ceE 1]) :=
    isProbabilityMeasure_cond_of_real_pos hE1_pos
  refine ⟨?_, ?_, ?_⟩
  · intro β hβ
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hβ
    rcases hβ with rfl | rfl
    · have hF0 : ceF 0 = ∅ := by simp [ceF]
      simp [hF0]
    · have hF2 : ceF 2 = Set.univ := by simp [ceF]
      simp [hF2]
  · intro β hβ
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hβ
    rcases hβ with rfl | rfl
    · rw [ceMeasure_real_ceE_one, ceMeasure_real_ceY_zero]
      simp [ceMeasure_real_eq, ceE, ceY]; norm_num
    · rw [ceMeasure_real_ceE_one, ceMeasure_real_ceY_two]
      simp [ceMeasure_real_eq, ceE, ceY]; norm_num
  · have hF2 : ceF 2 = Set.univ := by simp [ceF]
    have h02 : (0 : ℝ) ≠ 2 := by norm_num
    rw [ce_condExp_xiY_E1]
    simp only [T, yB, Finset.mem_singleton, h02, not_false_eq_true, Finset.sum_insert,
      Finset.sum_singleton, sub_zero, hF2, probReal_univ, ceMeasure_real_ceY_two]
    norm_num

/-- **Counterexample 4a (line 782)**: in Bullet 8b for $\alpha \neq x_A$, using the unconditioned
$\mathbb{P}(Y = \beta)$ instead of $\mathbb{P}(Y = \beta \mid (\alpha \text{ is } A) \cap
(X = \alpha))$ gives $1/2$ instead of $1$ when $Y = 2 X$. -/
theorem counterexample_bullet8_unconditioned_Y_ne_base :
    (ceMeasure[|xiRV ceX 0 ceE ⁻¹' {1}]).real (xiRV ceY 0 ceF ⁻¹' {2}) ≠
      (ceMeasure[|ceE 1 ∩ ceX ⁻¹' {1} ∩ ceY ⁻¹' {2}]).real (ceF 2) *
        ceMeasure.real (ceY ⁻¹' {2}) := by
  have h1 : (ceMeasure[|ceE 1 ∩ ceX ⁻¹' {1} ∩ ceY ⁻¹' {2}]).real (ceF 2) = 1 := by
    rw [ceMeasure_cond_real]; simp [ceMeasure_real_eq, ceE, ceX, ceY, ceF]
  have h2 : (ceMeasure[|ceE 1 ∩ ceX ⁻¹' {1}]).real (ceY ⁻¹' {2}) = 1 := by
    rw [ceMeasure_cond_real]; simp [ceMeasure_real_eq, ceE, ceX, ceY]
  have htrue : (ceMeasure[|xiRV ceX 0 ceE ⁻¹' {1}]).real (xiRV ceY 0 ceF ⁻¹' {2}) = 1 := by
    rw [condProb_xiRV_given_xiRV_of_ne_base measurable_ceX ceX_mem measurable_ceY
      0 0 1 2 two_ne_zero measurableSet_ceE measurableSet_ceF ceE_base,
      ite_eq_left one_ne_zero, h1, h2, mul_one]
  rw [htrue, h1, ceMeasure_real_ceY_two]; norm_num

/-- **Counterexample 4b (line 783)**: in Bullet 8b for $\alpha = x_A$, dividing
$\sum_{x \in S} g_\beta(x)$ by $1 - \mathbb{P}(\Omega \text{ is } A \mid Y = \beta)$ instead of
$1 - \mathbb{P}(\Omega \text{ is } A)$ gives $1/2$ instead of $1/3$ when $Y = 2 X$. -/
theorem counterexample_bullet8_unconditioned_Y_base :
    let S : Finset ℝ := {0, 1}
    (ceMeasure[|xiRV ceX 0 ceE ⁻¹' {0}]).real (xiRV ceY 0 ceF ⁻¹' {2}) ≠
      (∑ x ∈ S, bullet8Weight ceMeasure ceX ceY ceE ceF x 2) /
        (1 - (ceMeasure[|ceY ⁻¹' {2}]).real (omegaIsA ceX ceE)) := by
  intro S
  have homega : ceMeasure.real (omegaIsA ceX ceE) = 1 / 4 := by
    simp [ceMeasure_real_eq, omegaIsA_def, ceE, ceX]
  have hg0 : bullet8Weight ceMeasure ceX ceY ceE ceF 0 2 = 0 := by
    rw [bullet8Weight_eq_probReal measurable_ceX measurable_ceY measurableSet_ceE 0 2]
    have hempty : ceF 2 ∩ (ceE 0)ᶜ ∩ ceX ⁻¹' {0} ∩ ceY ⁻¹' {2} = ∅ := by
      ext q; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false,
        iff_false]
      rintro ⟨⟨⟨_, _⟩, hX0⟩, hY2⟩; simp only [ceX, ceY] at hX0 hY2
      split_ifs at hX0 hY2 <;> linarith
    rw [hempty, measureReal_empty]
  have hg1 : bullet8Weight ceMeasure ceX ceY ceE ceF 1 2 = 1 / 4 := by
    rw [bullet8Weight_eq_probReal measurable_ceX measurable_ceY measurableSet_ceE 1 2]
    simp [ceMeasure_real_eq, ceE, ceX, ceY, ceF]
  have htrue : (ceMeasure[|xiRV ceX 0 ceE ⁻¹' {0}]).real (xiRV ceY 0 ceF ⁻¹' {2}) = 1 / 3 := by
    rw [condProb_xiRV_given_xiRV_of_ne_base measurable_ceX ceX_mem measurable_ceY
      0 0 0 2 two_ne_zero measurableSet_ceE measurableSet_ceF ceE_base,
      ite_eq_right (not_not.mpr rfl)]
    simp only [Finset.mem_singleton, zero_ne_one, not_false_eq_true, Finset.sum_insert,
      Finset.sum_singleton, hg0, hg1, homega]; norm_num
  have hcond_omega : (ceMeasure[|ceY ⁻¹' {2}]).real (omegaIsA ceX ceE) = 1 / 2 := by
    rw [ceMeasure_cond_real]; simp [ceMeasure_real_eq, omegaIsA_def, ceE, ceX, ceY]; norm_num
  rw [htrue, hcond_omega]
  simp only [S, Finset.mem_singleton, zero_ne_one, not_false_eq_true, Finset.sum_insert,
    Finset.sum_singleton, hg0, hg1]; norm_num

private def ceYAlt (q : Bool × Bool) : ℝ := if q.2 = true then 2 else 0

private lemma ceYAlt_mem (q : Bool × Bool) : ceYAlt q ∈ ({0, 2} : Finset ℝ) := by
  simp only [ceYAlt, Finset.mem_insert, Finset.mem_singleton]; split_ifs <;> simp

private lemma measurable_ceYAlt : Measurable ceYAlt := measurable_of_countable ceYAlt

private lemma ceMeasure_real_ceYAlt_two : ceMeasure.real (ceYAlt ⁻¹' {2}) = 1 / 2 := by
  simp [ceMeasure_real_eq, ceYAlt]; norm_num

/-- **Counterexample 3c (lines 704, 711, 719, 726)**: in Bullet 7, when $x = 1 \neq x_A = 0$ and
$\alpha = x_A = 0$, conditioning on $\neg(\alpha \text{ is } A) = \neg(0 \text{ is } A)$ instead
of $\neg(x \text{ is } A) = \neg(1 \text{ is } A)$ evaluates to $1/2$ instead of $0$ for
$\mathbb{P}(\xi_{Y', B} = 2 \mid \xi_{1, A} = 0)$ and $1$ instead of $0$ for
$\mathbb{E}(\xi_{Y', B} \mid \xi_{1, A} = 0)$. -/
theorem counterexample_bullet7_alpha_base_event :
    let Y' : Bool × Bool → ℝ := fun q ↦ if q.2 = true then 2 else 0
    let T : Finset ℝ := {0, 2}
    (ceMeasure[|xiElem 1 0 (ceE 1) ⁻¹' {0}]).real (xiRV Y' 0 ceF ⁻¹' {2}) ≠
      (ceMeasure[|(ceE 0)ᶜ ∩ Y' ⁻¹' {2}]).real (ceF 2) *
        (ceMeasure[|(ceE 0)ᶜ]).real (Y' ⁻¹' {2}) ∧
    (ceMeasure[|xiElem 1 0 (ceE 1) ⁻¹' {0}]).real (xiRV Y' 0 ceF ⁻¹' {2}) ≠
      (ceMeasure[|(ceE 0)ᶜ]).real (ceF 2) * ceMeasure.real (Y' ⁻¹' {2}) ∧
    (∫ q, xiRV Y' 0 ceF q ∂(ceMeasure[|xiElem 1 0 (ceE 1) ⁻¹' {0}])) ≠
      0 + ∑ β ∈ T, (β - 0) *
        (ceMeasure[|(ceE 0)ᶜ ∩ Y' ⁻¹' {β}]).real (ceF β) *
        (ceMeasure[|(ceE 0)ᶜ]).real (Y' ⁻¹' {β}) := by
  intro Y' T
  change
    (ceMeasure[|xiElem 1 0 (ceE 1) ⁻¹' {0}]).real (xiRV ceYAlt 0 ceF ⁻¹' {2}) ≠
      (ceMeasure[|(ceE 0)ᶜ ∩ ceYAlt ⁻¹' {2}]).real (ceF 2) *
        (ceMeasure[|(ceE 0)ᶜ]).real (ceYAlt ⁻¹' {2}) ∧
    (ceMeasure[|xiElem 1 0 (ceE 1) ⁻¹' {0}]).real (xiRV ceYAlt 0 ceF ⁻¹' {2}) ≠
      (ceMeasure[|(ceE 0)ᶜ]).real (ceF 2) * ceMeasure.real (ceYAlt ⁻¹' {2}) ∧
    (∫ q, xiRV ceYAlt 0 ceF q ∂(ceMeasure[|xiElem 1 0 (ceE 1) ⁻¹' {0}])) ≠
      0 + ∑ β ∈ T, (β - 0) *
        (ceMeasure[|(ceE 0)ᶜ ∩ ceYAlt ⁻¹' {β}]).real (ceF β) *
        (ceMeasure[|(ceE 0)ᶜ]).real (ceYAlt ⁻¹' {β})
  have hE0c : (ceE 0)ᶜ = Set.univ := by simp [ceE]
  have hF2 : ceF 2 = Set.univ := by simp [ceF]
  have h1 : (ceMeasure[|(ceE 0)ᶜ ∩ ceYAlt ⁻¹' {2}]).real (ceF 2) = 1 := by
    rw [hE0c, Set.univ_inter, hF2, ceMeasure_cond_real, Set.inter_univ,
      ceMeasure_real_ceYAlt_two]
    norm_num
  have h2 : (ceMeasure[|(ceE 0)ᶜ]).real (ceYAlt ⁻¹' {2}) = 1 / 2 := by
    rw [hE0c, ceMeasure_cond_real, Set.univ_inter, probReal_univ, ceMeasure_real_ceYAlt_two]
    norm_num
  have h3 : (ceMeasure[|(ceE 0)ᶜ]).real (ceF 2) = 1 := by
    rw [hE0c, hF2, ceMeasure_cond_real, Set.univ_inter, probReal_univ]
    norm_num
  have h4 : (ceMeasure[|(ceE 1)ᶜ]).real (ceYAlt ⁻¹' {2}) = 0 := by
    rw [ceMeasure_cond_real]; simp [ceMeasure_real_eq, ceE, ceYAlt]
  have hlhs_prob :
      (ceMeasure[|xiElem 1 0 (ceE 1) ⁻¹' {0}]).real (xiRV ceYAlt 0 ceF ⁻¹' {2}) = 0 := by
    rw [xiElem_preimage_base_of_ne one_ne_zero (ceE 1),
      xiRV_preimage_eq_of_ne_base ceYAlt two_ne_zero ceF, hF2, Set.univ_inter, h4]
  have hlhs_exp :
      (∫ q, xiRV ceYAlt 0 ceF q ∂(ceMeasure[|xiElem 1 0 (ceE 1) ⁻¹' {0}])) = 0 := by
    have hE1c_lt : ceMeasure.real (ceE 1) < 1 := by rw [ceMeasure_real_ceE_one]; norm_num
    rw [condExp_xiRV_given_xiElem measurable_ceYAlt ceYAlt_mem 1 0 0 0
      (by simp) (measurableSet_ceE 1) measurableSet_ceF
      (fun h ↦ absurd h.1 zero_ne_one) (fun _ ↦ hE1c_lt)
      (fun h ↦ absurd h one_ne_zero),
      ite_eq_right (fun h ↦ absurd h.1 zero_ne_one), ite_eq_left rfl]
    have h02 : (0 : ℝ) ≠ 2 := by norm_num
    simp only [Finset.mem_singleton, h02, not_false_eq_true, Finset.sum_insert,
      Finset.sum_singleton, sub_zero, h4]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [hlhs_prob, h1, h2]; norm_num
  · rw [hlhs_prob, h3, ceMeasure_real_ceYAlt_two]; norm_num
  · have h02 : (0 : ℝ) ≠ 2 := by norm_num
    rw [hlhs_exp]
    simp only [T, Finset.mem_singleton, h02, not_false_eq_true, Finset.sum_insert,
      Finset.sum_singleton, sub_zero, h1, h2]
    norm_num

end Counterexamples

end Papers.arxiv_2205_15016
