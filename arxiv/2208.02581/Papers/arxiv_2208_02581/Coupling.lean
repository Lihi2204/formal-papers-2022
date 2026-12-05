module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémi Lassalle, "A mass transport approach
   to the optimization of adapted couplings of real valued random variables", arXiv:2208.02581,
   https://arxiv.org/abs/2208.02581. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2208_02581.CausalPlan

import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral
import TauCeti.MeasureTheory.Measure.Restrict.Basic
import TauCeti.MeasureTheory.OptimalTransport.Compactness

/-!
# Equivalence of Adapted Couplings and Causal Plans, Existence of Optima, and Cyclical Monotonicity

This module formalizes Section 4 (`\label{section3}`) of Rémi Lassalle, *"A mass transport
approach to the optimization of adapted couplings of real valued random variables"*
(`arXiv:2208.02581`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2208.02581».exists_isAdaptedCouplingOf_of_isCausalPlan`,
  `Papers.«arxiv-2208.02581».isCausalPlan_map_of_isAdaptedCoupling`:
  Theorem 4.1 (`\label{thmpm}`), establishing the exact correspondence between causal transport
  plans $\gamma \in \Pi_c(\eta, \nu)$ and adapted couplings
  $(X, Y, (\Omega, \mathcal{A}, \mathbb{P})) \in Cpl_a(\eta, \nu)$ via completion of
  $\mathbb{R} \times \mathbb{R}$ and Lemma 3.1.
- `Papers.«arxiv-2208.02581».isCausalPlan_prod`,
  `Papers.«arxiv-2208.02581».nonempty_setOfPred_isCausalPlan`,
  `Papers.«arxiv-2208.02581».exists_isAdaptedCouplingOf`:
  causality of the independent product plan $\eta \otimes \nu$ and nonemptiness of
  $\Pi_c(\eta, \nu)$ and $Cpl_a(\eta, \nu)$.
- `Papers.«arxiv-2208.02581».isClosed_setOfPred_isCausalPlan`,
  `Papers.«arxiv-2208.02581».isCompact_setOfPred_isCausalPlan`:
  weak closedness and Prokhorov weak compactness of $\Pi_c(\eta, \nu)$ in
  `ProbabilityMeasure (ℝ × ℝ)`.
- `Papers.«arxiv-2208.02581».causalOptimalCost`,
  `Papers.«arxiv-2208.02581».exists_isMinOn_isCausalPlan`,
  `Papers.«arxiv-2208.02581».exists_isCausalPlan_eq_causalOptimalCost`,
  `Papers.«arxiv-2208.02581».isCausalPlan_attains_iff_exists_isAdaptedCouplingOf`,
  `Papers.«arxiv-2208.02581».exists_isAdaptedCouplingOf_optimal`:
  Corollary 4.1 (`\label{optimalexistence}`, `\label{AC23plpb1}`, `\label{MKC1P}`), proving
  attainment and equivalence between the adapted-coupling and causal Monge–Kantorovich
  optimization problems for lower semicontinuous costs.
- `Papers.«arxiv-2208.02581».restricted_cyclical_monotonicity_of_isMinOn_isCausalPlan`:
  Remark 4.1 (`\label{esmple}`), proving restricted $c$-cyclical monotonicity on separated points
  $\max_i x_i < \min_i y_i$ of the support of an optimal causal transport plan.

## Source correspondence

Source file: `AdaptedCouplArxivV2.tex` (`arXiv:2208.02581`)

- Section 4, Theorem 4.1 (`\label{thmpm}`):
  `exists_isAdaptedCouplingOf_of_isCausalPlan`, `isCausalPlan_map_of_isAdaptedCoupling`.
- Section 4, Corollary 4.1 (`\label{optimalexistence}`, `\label{AC23plpb1}`, `\label{MKC1P}`):
  `isClosed_setOfPred_isCausalPlan`, `isCompact_setOfPred_isCausalPlan`, `causalOptimalCost`,
  `exists_isMinOn_isCausalPlan`, `exists_isCausalPlan_eq_causalOptimalCost`,
  `isCausalPlan_attains_iff_exists_isAdaptedCouplingOf`, `exists_isAdaptedCouplingOf_optimal`.
- Section 4, Remark 4.1 (`\label{esmple}`):
  `restricted_cyclical_monotonicity_of_isMinOn_isCausalPlan`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory MeasurableSpace ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2208_02581

/-! ### Section 4.1: Equivalence of adapted couplings and causal transport plans -/

section Equivalence

private lemma isProbabilityMeasure_completion {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure μ.completion :=
  ⟨by change μ (univ : Set α) = 1; exact measure_univ⟩

private lemma measurable_fst_completion (γ : Measure (ℝ × ℝ)) :
    @Measurable (NullMeasurableSpace (ℝ × ℝ) γ) ℝ
      (inferInstance : MeasurableSpace (NullMeasurableSpace (ℝ × ℝ) γ)) inferInstance
      (fun p : NullMeasurableSpace (ℝ × ℝ) γ ↦ p.1) := by
  intro A hA
  exact (measurable_fst hA).nullMeasurableSet

private lemma measurable_snd_completion (γ : Measure (ℝ × ℝ)) :
    @Measurable (NullMeasurableSpace (ℝ × ℝ) γ) ℝ
      (inferInstance : MeasurableSpace (NullMeasurableSpace (ℝ × ℝ) γ)) inferInstance
      (fun p : NullMeasurableSpace (ℝ × ℝ) γ ↦ p.2) := by
  intro A hA
  exact (measurable_snd hA).nullMeasurableSet

private lemma completion_map_prod_eq (γ : Measure (ℝ × ℝ)) :
    γ.completion.map (fun p : NullMeasurableSpace (ℝ × ℝ) γ ↦ (p.1, p.2)) = γ := by
  have hmeas : @Measurable (NullMeasurableSpace (ℝ × ℝ) γ) (ℝ × ℝ)
      (inferInstance : MeasurableSpace (NullMeasurableSpace (ℝ × ℝ) γ)) inferInstance
      (fun p : NullMeasurableSpace (ℝ × ℝ) γ ↦ (p.1, p.2)) :=
    (measurable_fst_completion γ).prodMk (measurable_snd_completion γ)
  refine Measure.ext fun S hS ↦ ?_
  have hpre : (fun p : NullMeasurableSpace (ℝ × ℝ) γ ↦ (p.1, p.2)) ⁻¹' S = S := rfl
  rw [Measure.map_apply hmeas hS, hpre, Measure.completion_apply]

private lemma exists_isAdaptedCouplingOf_ulift.{u} {η ν : Measure ℝ} {γ : Measure (ℝ × ℝ)}
    {Ω₀ : Type} [m₀ : MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    [P₀.IsComplete] {X₀ Y₀ : Ω₀ → ℝ} (hadapt : IsAdaptedCouplingOf P₀ η ν X₀ Y₀)
    (hmap : P₀.map (fun ω ↦ (X₀ ω, Y₀ ω)) = γ) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (_ : P.IsComplete) (X Y : Ω → ℝ),
      IsAdaptedCouplingOf P η ν X Y ∧ P.map (fun ω ↦ (X ω, Y ω)) = γ := by
  let Ω := ULift.{u} Ω₀
  let mΩ : MeasurableSpace Ω := MeasurableSpace.comap ULift.down m₀
  have hdown : @Measurable Ω Ω₀ mΩ m₀ ULift.down := comap_measurable ULift.down
  have hup : @Measurable Ω₀ Ω m₀ mΩ ULift.up := by
    rintro _ ⟨t, ht, rfl⟩
    exact ht
  let P : @Measure Ω mΩ := @Measure.map Ω₀ Ω m₀ mΩ ULift.up P₀
  have hP_prob : @IsProbabilityMeasure Ω mΩ P := by
    refine ⟨?_⟩
    rw [@Measure.map_apply Ω₀ Ω m₀ mΩ P₀ ULift.up hup univ MeasurableSet.univ]
    exact measure_univ
  have hP_comp : @Measure.IsComplete Ω mΩ P :=
    (@Measure.isComplete_iff Ω mΩ P).mpr fun s hs ↦ by
      obtain ⟨t, hst, ht_meas, ht0⟩ := @exists_measurable_superset_of_null Ω mΩ P s hs
      have h0 : P₀ (ULift.up ⁻¹' t) = 0 := by
        rwa [@Measure.map_apply Ω₀ Ω m₀ mΩ P₀ ULift.up hup t ht_meas] at ht0
      have hs0 : P₀ (ULift.up ⁻¹' s) = 0 := measure_mono_null (preimage_mono hst) h0
      exact ⟨ULift.up ⁻¹' s, Measure.IsComplete.out inferInstance _ hs0, rfl⟩
  have hmp_down : @MeasurePreserving Ω Ω₀ mΩ m₀ ULift.down P P₀ := by
    refine ⟨hdown, ?_⟩
    rw [@Measure.map_map Ω₀ Ω Ω₀ m₀ mΩ m₀ P₀ ULift.down ULift.up hdown hup]
    exact Measure.map_id
  obtain ⟨⟨hX₀, hY₀, τ₀, Z₀, hτ₀, hZ₀, hY₀_eq, hZ₀_nonneg, hwait₀⟩, hX₀η, hY₀ν⟩ := hadapt
  let X : Ω → ℝ := X₀ ∘ ULift.down
  let Y : Ω → ℝ := Y₀ ∘ ULift.down
  let τ : Ω → ℝ := τ₀ ∘ ULift.down
  let Z : Ω → ℝ := Z₀ ∘ ULift.down
  have hX : @Measurable Ω ℝ mΩ _ X := hX₀.comp hdown
  have hY : @Measurable Ω ℝ mΩ _ Y := hY₀.comp hdown
  have hτ : @Measurable Ω ℝ mΩ _ τ := hτ₀.comp hdown
  have hZ : @Measurable Ω ℝ mΩ _ Z := hZ₀.comp hdown
  have hmap_eq : @Measure.map Ω (ℝ × ℝ) mΩ _ (fun ω ↦ (X ω, Y ω)) P = γ := by
    rw [@Measure.map_map Ω₀ Ω (ℝ × ℝ) m₀ mΩ _ P₀ (fun ω ↦ (X ω, Y ω)) ULift.up
      (hX.prodMk hY) hup]
    exact hmap
  have hmap_X : @Measure.map Ω ℝ mΩ _ X P = η := by
    rw [@Measure.map_map Ω₀ Ω ℝ m₀ mΩ _ P₀ X ULift.up hX hup]
    exact hX₀η
  have hmap_Y : @Measure.map Ω ℝ mΩ _ Y P = ν := by
    rw [@Measure.map_map Ω₀ Ω ℝ m₀ mΩ _ P₀ Y ULift.up hY hup]
    exact hY₀ν
  have hpre : ∀ S : Set Ω₀, MeasurableSet S → P (ULift.down ⁻¹' S) = P₀ S := fun S hS ↦
    @Measure.map_apply Ω₀ Ω m₀ mΩ P₀ ULift.up hup (ULift.down ⁻¹' S) (hdown hS)
  have hwait : @IsWaitingTimeFor Ω mΩ P X τ := by
    intro t ht A B hA hB hAt hBt
    have ht₀ : 0 < P₀ {ω | t ≤ X₀ ω} := by
      have hm : MeasurableSet {ω | t ≤ X₀ ω} := measurableSet_le measurable_const hX₀
      rwa [← hpre {ω | t ≤ X₀ ω} hm]
    have h1 : P (τ ⁻¹' A ∩ X ⁻¹' B ∩ {ω | t ≤ X ω}) =
        P₀ (τ₀ ⁻¹' A ∩ X₀ ⁻¹' B ∩ {ω | t ≤ X₀ ω}) :=
      hpre (τ₀ ⁻¹' A ∩ X₀ ⁻¹' B ∩ {ω | t ≤ X₀ ω})
        (((hτ₀ hA).inter (hX₀ hB)).inter (measurableSet_le measurable_const hX₀))
    have h2 : P (τ ⁻¹' A ∩ {ω | t ≤ X ω}) = P₀ (τ₀ ⁻¹' A ∩ {ω | t ≤ X₀ ω}) :=
      hpre (τ₀ ⁻¹' A ∩ {ω | t ≤ X₀ ω})
        ((hτ₀ hA).inter (measurableSet_le measurable_const hX₀))
    have h3 : P (X ⁻¹' B ∩ {ω | t ≤ X ω}) = P₀ (X₀ ⁻¹' B ∩ {ω | t ≤ X₀ ω}) :=
      hpre (X₀ ⁻¹' B ∩ {ω | t ≤ X₀ ω})
        ((hX₀ hB).inter (measurableSet_le measurable_const hX₀))
    have h4 : P {ω | t ≤ X ω} = P₀ {ω | t ≤ X₀ ω} :=
      hpre {ω | t ≤ X₀ ω} (measurableSet_le measurable_const hX₀)
    simpa only [measureReal_def, h1, h2, h3, h4] using hwait₀ t ht₀ A B hA hB hAt hBt
  exact ⟨Ω, mΩ, P, hP_prob, hP_comp, X, Y,
    ⟨⟨hX, hY, τ, Z, hτ, hZ, hmp_down.quasiMeasurePreserving.ae hY₀_eq,
      hmp_down.quasiMeasurePreserving.ae hZ₀_nonneg, hwait⟩, hmap_X, hmap_Y⟩, hmap_eq⟩

/-- Theorem 4.1 (1) (`\label{thmpm}`): every causal transport plan $\gamma \in \Pi_c(\eta, \nu)$
is realized as the joint law $p_{X, Y} = \gamma$ of an adapted coupling
$(X, Y, (\Omega, \mathcal{A}, \mathbb{P})) \in Cpl_a(\eta, \nu)$ on the $\gamma$-completed product
space $(\mathbb{R} \times \mathbb{R}, \mathcal{B}(\mathbb{R} \times \mathbb{R})^\gamma, \gamma)$
with $X = p_1$, $Y = p_2$, $\tau = \min(p_1, p_2)$, and
$Z = (Y - X) \mathbf{1}_{\{X \le \tau\}}$. -/
theorem exists_isAdaptedCouplingOf_of_isCausalPlan.{u} {η ν : Measure ℝ}
    [IsProbabilityMeasure η] [IsProbabilityMeasure ν] {γ : Measure (ℝ × ℝ)}
    (hγ : IsCausalPlan η ν γ) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (_ : P.IsComplete) (X Y : Ω → ℝ),
      IsAdaptedCouplingOf P η ν X Y ∧ P.map (fun ω ↦ (X ω, Y ω)) = γ := by
  have hγ_prob : IsProbabilityMeasure γ := hγ.1.isProbabilityMeasure
  let Ω := NullMeasurableSpace (ℝ × ℝ) γ
  let P : Measure Ω := γ.completion
  have hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_completion γ
  have hP_comp : P.IsComplete := Measure.completion.isComplete γ
  let X : Ω → ℝ := fun p ↦ p.1
  let Y : Ω → ℝ := fun p ↦ p.2
  have hX : Measurable X := measurable_fst_completion γ
  have hY : Measurable Y := measurable_snd_completion γ
  let τ : Ω → ℝ := fun p ↦ min p.1 p.2
  let Z : Ω → ℝ := fun p ↦ if p.1 ≤ min p.1 p.2 then p.2 - p.1 else 0
  have hτ : Measurable τ := hX.min hY
  have hZ : Measurable Z := Measurable.ite (measurableSet_le hX hτ) (hY.sub hX) measurable_const
  obtain ⟨Q, hQ⟩ := exists_isTransportKernel hγ.1
  have hwait : IsWaitingTimeFor P X τ := by
    rw [isWaitingTimeFor_iff_mul]
    intro t ht A B hA hB hAt hBt
    have hset_AB : τ ⁻¹' A ∩ X ⁻¹' B = (B ×ˢ A : Set (ℝ × ℝ)) := by
      ext p
      rcases p with ⟨x, y⟩
      change (min x y ∈ A ∧ x ∈ B) ↔ (x ∈ B ∧ y ∈ A)
      refine ⟨fun ⟨hpA, hpB⟩ ↦ ⟨hpB, ?_⟩, fun ⟨hpB, hpA⟩ ↦ ⟨?_, hpB⟩⟩
      · have htx : t ≤ x := hBt hpB
        have hlt : min x y < t := hAt hpA
        have hmin : min x y = y :=
          min_eq_right (le_of_not_ge fun hle ↦ not_lt_of_ge (le_min htx (htx.trans hle)) hlt)
        rwa [hmin] at hpA
      · have htx : t ≤ x := hBt hpB
        have hlt : y < t := hAt hpA
        rwa [min_eq_right (hlt.le.trans htx)]
    have hset_At : τ ⁻¹' A ∩ {p : Ω | t ≤ X p} = (Ici t ×ˢ A : Set (ℝ × ℝ)) := by
      ext p
      rcases p with ⟨x, y⟩
      change (min x y ∈ A ∧ t ≤ x) ↔ (t ≤ x ∧ y ∈ A)
      refine ⟨fun ⟨hpA, htx⟩ ↦ ⟨htx, ?_⟩, fun ⟨htx, hpA⟩ ↦ ⟨?_, htx⟩⟩
      · have hlt : min x y < t := hAt hpA
        have hmin : min x y = y :=
          min_eq_right (le_of_not_ge fun hle ↦ not_lt_of_ge (le_min htx (htx.trans hle)) hlt)
        rwa [hmin] at hpA
      · have hlt : y < t := hAt hpA
        rwa [min_eq_right (hlt.le.trans htx)]
    have hset_B : X ⁻¹' B = (B ×ˢ univ : Set (ℝ × ℝ)) := by
      ext p
      rcases p with ⟨x, y⟩
      change x ∈ B ↔ (x ∈ B ∧ y ∈ univ)
      simp
    have hset_t : {p : Ω | t ≤ X p} = (Ici t ×ˢ univ : Set (ℝ × ℝ)) := by
      ext p
      rcases p with ⟨x, y⟩
      change t ≤ x ↔ (t ≤ x ∧ y ∈ univ)
      simp
    have hreal_eq : ∀ S : Set (ℝ × ℝ), P.real S = γ.real S := fun _ ↦ rfl
    rw [hset_AB, hset_At, hset_B, hset_t, hreal_eq, hreal_eq, hreal_eq, hreal_eq]
    have hB_prod : γ.real (B ×ˢ univ) = η.real B := by
      rw [measureReal_def, measureReal_def, ← hγ.1.fst_eq, Measure.fst_apply hB, prod_univ]
    have ht_prod : γ.real (Ici t ×ˢ univ) = η.real (Ici t) := by
      rw [measureReal_def, measureReal_def, ← hγ.1.fst_eq, Measure.fst_apply measurableSet_Ici,
        prod_univ]
    have ht_pos : 0 < η.real (Ici t) := by
      rwa [hset_t, hreal_eq, ht_prod] at ht
    have htfae_12 := (isCausalPlan_tfae hγ.1 hQ).out 1 2
    have hker_ae : ∀ᵐ x ∂η, t ≤ x → (Q x).real A = γ.real (Ici t ×ˢ A) / η.real (Ici t) :=
      htfae_12.mp hγ t ht_pos A ⟨hA, Or.inl hAt⟩
    have hker_ae_B : ∀ᵐ x ∂η, x ∈ B → (Q x).real A = γ.real (Ici t ×ˢ A) / η.real (Ici t) := by
      filter_upwards [hker_ae] with x hx hxB
      exact hx (hBt hxB)
    have hBA : γ.real (B ×ˢ A) = η.real B * (γ.real (Ici t ×ˢ A) / η.real (Ici t)) := by
      rw [hQ.real_apply_prod hB hA, setIntegral_congr_ae hB hker_ae_B, setIntegral_const,
        smul_eq_mul]
    rw [hB_prod, ht_prod, hBA, mul_assoc, div_mul_cancel₀ _ ht_pos.ne', mul_comm]
  have hmap_eq : P.map (fun p ↦ (X p, Y p)) = γ := completion_map_prod_eq γ
  have hmap_X : P.map X = η := by
    have heq : X = Prod.fst ∘ fun p : Ω ↦ (X p, Y p) := rfl
    rw [heq, ← Measure.map_map measurable_fst (hX.prodMk hY), hmap_eq]
    exact hγ.1.fst_eq
  have hmap_Y : P.map Y = ν := by
    have heq : Y = Prod.snd ∘ fun p : Ω ↦ (X p, Y p) := rfl
    rw [heq, ← Measure.map_map measurable_snd (hX.prodMk hY), hmap_eq]
    exact hγ.1.snd_eq
  have hadapt₀ : IsAdaptedCouplingOf P η ν X Y := by
    refine ⟨⟨hX, hY, τ, Z, hτ, hZ, ?_, ?_, hwait⟩, hmap_X, hmap_Y⟩
    · refine Eventually.of_forall fun p ↦ ?_
      dsimp only [X, Y, τ, Z]
      by_cases hle : p.1 ≤ min p.1 p.2
      · simp [hle]
      · simp only [hle, ↓reduceIte]
        have hlt : p.2 < p.1 := by
          by_contra hge
          exact hle (le_min le_rfl (not_lt.mp hge))
        exact (min_eq_right hlt.le).symm
    · refine Eventually.of_forall fun p ↦ ?_
      dsimp only [Z]
      split_ifs with hle
      · exact sub_nonneg.mpr (hle.trans (min_le_right _ _))
      · exact le_rfl
  exact exists_isAdaptedCouplingOf_ulift.{u} hadapt₀ hmap_eq

/-- Theorem 4.1 (2) (`\label{thmpm}`): for any adapted coupling
$(X, Y, (\Omega, \mathcal{A}, \mathbb{P}))$, the joint law $p_{X, Y} = (X, Y)_\star \mathbb{P}$
belongs to $\Pi_c(p_X, p_Y)$. -/
theorem isCausalPlan_map_of_isAdaptedCoupling {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hadapt : IsAdaptedCoupling P X Y) :
    IsCausalPlan (P.map X) (P.map Y) (P.map (fun ω ↦ (X ω, Y ω))) := by
  obtain ⟨hX, hY, τ, Z, hτ, _, hY_eq, hZ_nonneg, hwait⟩ := hadapt
  let η := P.map X
  let ν := P.map Y
  let γ := P.map (fun ω ↦ (X ω, Y ω))
  have hγ_coup : TauCeti.IsCoupling γ η ν :=
    TauCeti.isCoupling_map_prodMk_of_aemeasurable hX.aemeasurable hY.aemeasurable rfl rfl
  obtain ⟨Q, hQ⟩ := exists_isTransportKernel hγ_coup
  have htfae_31 := (isCausalPlan_tfae hγ_coup hQ).out 3 1
  refine htfae_31.mp fun t ht a hat ↦ ?_
  have hY_iff_τ : ∀ᵐ ω ∂P, t ≤ X ω → (Y ω ≤ a ↔ τ ω ≤ a) := by
    filter_upwards [hY_eq, hZ_nonneg] with ω hYω hZω htx
    rw [hYω]
    split_ifs with hle
    · constructor
      · intro hsum
        exfalso
        linarith
      · intro hτa
        exfalso
        linarith
    · rfl
  let c : ℝ := P.real (τ ⁻¹' Iic a ∩ {ω : Ω | t ≤ X ω}) / η.real (Ici t)
  refine ⟨c, ?_⟩
  have hset_int : ∀ B : Set ℝ, MeasurableSet B →
      ∫ x in B, (Ici t).indicator (fun x ↦ (Q x).real (Iic a)) x ∂η =
        ∫ x in B, (Ici t).indicator (fun _ ↦ c) x ∂η := by
    intro B hB
    rw [setIntegral_indicator measurableSet_Ici, setIntegral_indicator measurableSet_Ici]
    have hBi_meas : MeasurableSet (B ∩ Ici t) := hB.inter measurableSet_Ici
    rw [← hQ.real_apply_prod hBi_meas measurableSet_Iic]
    have hγ_eq : γ.real ((B ∩ Ici t) ×ˢ Iic a) =
        P.real (τ ⁻¹' Iic a ∩ X ⁻¹' (B ∩ Ici t)) := by
      rw [measureReal_def, measureReal_def,
        Measure.map_apply (hX.prodMk hY) (hBi_meas.prod measurableSet_Iic)]
      congr 1
      refine measure_congr ?_
      filter_upwards [hY_iff_τ] with ω hiff
      simp only [mem_preimage, mem_prod, mem_inter_iff, mem_Ici, mem_Iic]
      refine ⟨fun ⟨⟨hxB, htx⟩, hYa⟩ ↦ ⟨(hiff htx).mp hYa, hxB, htx⟩,
        fun ⟨hτa, hxB, htx⟩ ↦ ⟨⟨hxB, htx⟩, (hiff htx).mpr hτa⟩⟩
    have hmul := (isWaitingTimeFor_iff_mul.mp hwait) t
      (by
        have heq : P.real {ω | t ≤ X ω} = η.real (Ici t) := by
          rw [measureReal_def, measureReal_def, Measure.map_apply hX measurableSet_Ici]
          rfl
        rwa [heq])
      (Iic a) (B ∩ Ici t) measurableSet_Iic hBi_meas
      (fun _ hx ↦ lt_of_le_of_lt hx hat) inter_subset_right
    have hXt_eq : P.real {ω | t ≤ X ω} = η.real (Ici t) := by
      rw [measureReal_def, measureReal_def, Measure.map_apply hX measurableSet_Ici]
      rfl
    have hXB_eq : P.real (X ⁻¹' (B ∩ Ici t)) = η.real (B ∩ Ici t) := by
      rw [measureReal_def, measureReal_def, Measure.map_apply hX hBi_meas]
    rw [hXt_eq, hXB_eq] at hmul
    rw [hγ_eq, setIntegral_const, smul_eq_mul]
    dsimp only [c]
    rw [mul_comm (η.real (B ∩ Ici t)), div_mul_eq_mul_div, ← hmul,
      mul_div_cancel_right₀ _ ht.ne']
  have hint_lhs : Integrable ((Ici t).indicator (fun x ↦ (Q x).real (Iic a))) η := by
    refine Integrable.indicator ?_ measurableSet_Ici
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (hQ.measurable_real (Iic a) measurableSet_Iic).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    have : IsProbabilityMeasure (Q x) := hQ.isProbabilityMeasure x
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := Q x))
  have hint_rhs : Integrable ((Ici t).indicator (fun _ : ℝ ↦ c)) η :=
    (integrable_const c).indicator measurableSet_Ici
  have hae := hint_lhs.ae_eq_of_forall_setIntegral_eq
    ((Ici t).indicator (fun x ↦ (Q x).real (Iic a)))
    ((Ici t).indicator (fun _ : ℝ ↦ c)) hint_rhs fun B hB _ ↦ hset_int B hB
  filter_upwards [hae] with x hx htx
  have : IsProbabilityMeasure (Q x) := hQ.isProbabilityMeasure x
  rw [condCdf_eq_kernelPhi_Iic, kernelPhi_apply]
  simpa [Set.indicator_of_mem (mem_Ici.mpr htx)] using hx

/-- The independent product plan $\eta \otimes \nu$ is a causal transport plan from $\eta$ to
$\nu$. -/
theorem isCausalPlan_prod (η ν : Measure ℝ) [IsProbabilityMeasure η] [IsProbabilityMeasure ν] :
    IsCausalPlan η ν (η.prod ν) := by
  have hQ : IsTransportKernel η (η.prod ν) (fun _ : ℝ ↦ ν) := by
    refine ⟨fun _ ↦ inferInstance, fun B _ ↦ measurable_const, fun A B hA hB ↦ ?_⟩
    rw [Measure.prod_prod, setLIntegral_const]
    exact mul_comm _ _
  have htfae_31 := (isCausalPlan_tfae (TauCeti.isCoupling_prod η ν) hQ).out 3 1
  refine htfae_31.mp fun t _ a _ ↦ ?_
  exact ⟨ProbabilityTheory.cdf ν a, Eventually.of_forall fun _ _ ↦ rfl⟩

/-- The set of causal transport plans between two Borel probability measures on $\mathbb{R}$ is
nonempty. -/
theorem nonempty_setOfPred_isCausalPlan (η ν : Measure ℝ) [IsProbabilityMeasure η]
    [IsProbabilityMeasure ν] :
    {π : ProbabilityMeasure (ℝ × ℝ) | IsCausalPlan η ν (π : Measure (ℝ × ℝ))}.Nonempty :=
  ⟨(η.prod ν).toProbabilityMeasure, by
    simpa [Measure.coe_toProbabilityMeasure] using isCausalPlan_prod η ν⟩

/-- Every pair of Borel probability measures $\eta, \nu$ on $\mathbb{R}$ admits an adapted
coupling in $Cpl_a(\eta, \nu)$. -/
theorem exists_isAdaptedCouplingOf.{u} (η ν : Measure ℝ) [IsProbabilityMeasure η]
    [IsProbabilityMeasure ν] :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (_ : P.IsComplete) (X Y : Ω → ℝ),
      IsAdaptedCouplingOf P η ν X Y := by
  obtain ⟨Ω, m, P, hP, hcomp, X, Y, hadapt, _⟩ :=
    exists_isAdaptedCouplingOf_of_isCausalPlan.{u} (isCausalPlan_prod η ν)
  exact ⟨Ω, m, P, hP, hcomp, X, Y, hadapt⟩

end Equivalence

/-! ### Section 4.2: Weak closedness and compactness of causal transport plans -/

section WeakCompactness

private lemma exists_gt_lt_singleton_measure_zero (ν : Measure ℝ) [IsFiniteMeasure ν]
    (a t : ℝ) (hat : a < t) :
    ∃ u : ℝ, a < u ∧ u < t ∧ ν {u} = 0 := by
  by_contra hall
  push Not at hall
  have hfin : ∀ n : ℕ, {u ∈ Ioo a t | 1 / ((n : ℝ) + 1) ≤ ν.real {u}}.Finite := by
    intro n
    by_contra hinf
    let M : ℕ := ⌊ν.real univ * ((n : ℝ) + 1)⌋₊ + 1
    obtain ⟨s, hssub, hscard⟩ := Set.Infinite.exists_subset_card_eq hinf M
    have hsum_le : ∑ u ∈ s, ν.real {u} ≤ ν.real univ := by
      rw [← measureReal_biUnion_finset (fun x _ y _ hxy ↦ disjoint_singleton.mpr hxy)
        (fun _ _ ↦ measurableSet_singleton _)]
      exact measureReal_mono (subset_univ _)
    have hsum_ge : (M : ℝ) * (1 / ((n : ℝ) + 1)) ≤ ∑ u ∈ s, ν.real {u} := by
      calc (M : ℝ) * (1 / ((n : ℝ) + 1))
          = ∑ _ ∈ s, (1 / ((n : ℝ) + 1)) := by simp [hscard]
        _ ≤ ∑ u ∈ s, ν.real {u} := Finset.sum_le_sum fun u hu ↦ (hssub hu).2
    have hgt : ν.real univ < (M : ℝ) * (1 / ((n : ℝ) + 1)) := by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [mul_one_div, lt_div_iff₀ hpos]
      dsimp only [M]
      rw [Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    linarith
  have hcount_union : (⋃ n : ℕ, {u ∈ Ioo a t | 1 / ((n : ℝ) + 1) ≤ ν.real {u}}).Countable :=
    Set.countable_iUnion fun n ↦ (hfin n).countable
  have heq : Ioo a t = ⋃ n : ℕ, {u ∈ Ioo a t | 1 / ((n : ℝ) + 1) ≤ ν.real {u}} := by
    ext u
    simp only [mem_iUnion, mem_ofPred_eq]
    refine ⟨fun hu ↦ ?_, fun ⟨_, hu, _⟩ ↦ hu⟩
    have hpos : 0 < ν.real {u} := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos (hall u hu.1 hu.2) (measure_ne_top ν _)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    exact ⟨n, hu, hn.le⟩
  have huncount : ¬ (Ioo a t).Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable, not_le, Cardinal.mk_Ioo_real hat]
    exact Cardinal.aleph0_lt_continuum
  exact huncount (heq ▸ hcount_union)

private lemma exists_strictMono_lt_singleton_measure_zero (η : Measure ℝ) [IsFiniteMeasure η]
    {lb t : ℝ} (hlb : lb < t) :
    ∃ u : ℕ → ℝ, StrictMono u ∧ (∀ n, lb < u n) ∧ (∀ n, u n < t) ∧ Tendsto u atTop (𝓝 t) ∧
      (∀ n, η {u n} = 0) ∧ (⋂ n, Ici (u n)) = Ici t := by
  have hstep : ∀ (n : ℕ) (prev : ℝ), prev < t →
      ∃ y : ℝ, max prev (t - 1 / ((n : ℝ) + 1)) < y ∧ y < t ∧ η {y} = 0 := by
    intro n prev hprev
    have hlo : max prev (t - 1 / ((n : ℝ) + 1)) < t :=
      max_lt hprev (sub_lt_self t (by positivity))
    exact exists_gt_lt_singleton_measure_zero η (max prev (t - 1 / ((n : ℝ) + 1))) t hlo
  have h0 : ∃ y : ℝ, max lb (t - 1) < y ∧ y < t ∧ η {y} = 0 :=
    exists_gt_lt_singleton_measure_zero η (max lb (t - 1)) t
      (max_lt hlb (sub_lt_self t zero_lt_one))
  let seq : ℕ → {y : ℝ // y < t ∧ η {y} = 0} :=
    Nat.rec ⟨Classical.choose h0, (Classical.choose_spec h0).2.1,
        (Classical.choose_spec h0).2.2⟩
      fun n prev ↦
        let hex := hstep (n + 1) prev.1 prev.2.1
        ⟨Classical.choose hex, (Classical.choose_spec hex).2.1,
          (Classical.choose_spec hex).2.2⟩
  let u : ℕ → ℝ := fun n ↦ (seq n).1
  have hu_lt : ∀ n, u n < t := fun n ↦ (seq n).2.1
  have hu_zero : ∀ n, η {u n} = 0 := fun n ↦ (seq n).2.2
  have hu_step : ∀ n, u n < u (n + 1) := fun n ↦
    (le_max_left _ _).trans_lt (Classical.choose_spec (hstep (n + 1) (seq n).1 (seq n).2.1)).1
  have hu_mono : StrictMono u := strictMono_nat_of_lt_succ hu_step
  have hu_lb : ∀ n, lb < u n := fun n ↦
    ((le_max_left lb (t - 1)).trans_lt (Classical.choose_spec h0).1).trans_le
      (hu_mono.monotone (Nat.zero_le n))
  have hu_ge : ∀ n : ℕ, t - 1 / ((n : ℝ) + 1) ≤ u n := by
    intro n
    cases n with
    | zero =>
      simpa [u, seq] using ((le_max_right lb (t - 1)).trans_lt (Classical.choose_spec h0).1).le
    | succ k =>
      exact (le_max_right _ _).trans
        (Classical.choose_spec (hstep (k + 1) (seq k).1 (seq k).2.1)).1.le
  have hu_tendsto : Tendsto u atTop (𝓝 t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun n : ℕ ↦ t - 1 / ((n : ℝ) + 1)) ?_ tendsto_const_nhds hu_ge
      (fun n ↦ (hu_lt n).le)
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hinter : (⋂ n, Ici (u n)) = Ici t := by
    ext x
    simp only [mem_iInter, mem_Ici]
    refine ⟨fun hx ↦ le_of_tendsto' hu_tendsto fun n ↦ hx n,
      fun htx n ↦ (hu_lt n).le.trans htx⟩
  exact ⟨u, hu_mono, hu_lb, hu_lt, hu_tendsto, hu_zero, hinter⟩

private lemma exists_strictAnti_gt_singleton_measure_zero (ν : Measure ℝ) [IsFiniteMeasure ν]
    {a ub : ℝ} (haub : a < ub) :
    ∃ v : ℕ → ℝ, StrictAnti v ∧ (∀ n, a < v n) ∧ (∀ n, v n < ub) ∧
      Tendsto v atTop (𝓝 a) ∧ (∀ n, ν {v n} = 0) ∧ (⋂ n, Iic (v n)) = Iic a := by
  have hstep : ∀ (n : ℕ) (prev : ℝ), a < prev →
      ∃ y : ℝ, a < y ∧ y < min prev (a + 1 / ((n : ℝ) + 1)) ∧ ν {y} = 0 := by
    intro n prev hprev
    have hhi : a < min prev (a + 1 / ((n : ℝ) + 1)) :=
      lt_min hprev (lt_add_of_pos_right a (by positivity))
    exact exists_gt_lt_singleton_measure_zero ν a (min prev (a + 1 / ((n : ℝ) + 1))) hhi
  have h0 : ∃ y : ℝ, a < y ∧ y < min ub (a + 1) ∧ ν {y} = 0 :=
    exists_gt_lt_singleton_measure_zero ν a (min ub (a + 1))
      (lt_min haub (lt_add_of_pos_right a one_pos))
  let seq : ℕ → {y : ℝ // a < y ∧ y < ub ∧ ν {y} = 0} :=
    Nat.rec ⟨Classical.choose h0, (Classical.choose_spec h0).1,
        (Classical.choose_spec h0).2.1.trans_le (min_le_left _ _),
        (Classical.choose_spec h0).2.2⟩
      fun n prev ↦
        let hex := hstep (n + 1) prev.1 prev.2.1
        ⟨Classical.choose hex, (Classical.choose_spec hex).1,
          (Classical.choose_spec hex).2.1.trans_le ((min_le_left _ _).trans prev.2.2.1.le),
          (Classical.choose_spec hex).2.2⟩
  let v : ℕ → ℝ := fun n ↦ (seq n).1
  have hv_gt : ∀ n, a < v n := fun n ↦ (seq n).2.1
  have hv_lt : ∀ n, v n < ub := fun n ↦ (seq n).2.2.1
  have hv_zero : ∀ n, ν {v n} = 0 := fun n ↦ (seq n).2.2.2
  have hv_step : ∀ n, v (n + 1) < v n := fun n ↦
    (Classical.choose_spec (hstep (n + 1) (seq n).1 (seq n).2.1)).2.1.trans_le (min_le_left _ _)
  have hv_anti : StrictAnti v := strictAnti_nat_of_succ_lt hv_step
  have hv_le : ∀ n : ℕ, v n ≤ a + 1 / ((n : ℝ) + 1) := by
    intro n
    cases n with
    | zero =>
      simpa [v, seq] using ((Classical.choose_spec h0).2.1.trans_le (min_le_right _ _)).le
    | succ k =>
      exact ((Classical.choose_spec (hstep (k + 1) (seq k).1 (seq k).2.1)).2.1.trans_le
        (min_le_right _ _)).le
  have hv_tendsto : Tendsto v atTop (𝓝 a) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun n : ℕ ↦ a + 1 / ((n : ℝ) + 1)) ?_ (fun n ↦ (hv_gt n).le) hv_le
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hinter : (⋂ n, Iic (v n)) = Iic a := by
    ext x
    simp only [mem_iInter, mem_Iic]
    refine ⟨fun hx ↦ ge_of_tendsto' hv_tendsto fun n ↦ hx n,
      fun hxa n ↦ hxa.trans (hv_gt n).le⟩
  exact ⟨v, hv_anti, hv_gt, hv_lt, hv_tendsto, hv_zero, hinter⟩

private lemma coupling_frontier_Ici_prod_Iic_eq_zero {η ν : Measure ℝ}
    {π : Measure (ℝ × ℝ)} (hπ : TauCeti.IsCoupling π η ν)
    {u v : ℝ} (hu : η {u} = 0) (hv : ν {v} = 0) :
    π (frontier (Ici u ×ˢ Iic v)) = 0 := by
  have hsub : frontier (Ici u ×ˢ Iic v) ⊆ ({u} ×ˢ univ) ∪ (univ ×ˢ {v}) := by
    rw [frontier_prod_eq, frontier_Ici, frontier_Iic]
    rintro ⟨x, y⟩ (⟨_, hy⟩ | ⟨hx, _⟩)
    · exact Or.inr ⟨mem_univ x, hy⟩
    · exact Or.inl ⟨hx, mem_univ y⟩
  have h1 : π ({u} ×ˢ univ) = 0 := by
    rw [hπ.measure_prod_univ (measurableSet_singleton u), hu]
  have h2 : π (univ ×ˢ {v}) = 0 := by
    rw [hπ.measure_univ_prod (measurableSet_singleton v), hv]
  exact measure_mono_null hsub (measure_union_null h1 h2)

private lemma ae_eq_const_of_forall_setIntegral_Ici {η : Measure ℝ} [IsProbabilityMeasure η]
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_bnd : ∀ x, |f x| ≤ 1)
    {t c : ℝ} (hIci : ∀ s ≥ t, ∫ x in Ici s, f x ∂η = c * η.real (Ici s)) :
    ∀ᵐ x ∂η, t ≤ x → f x = c := by
  have hf_int : Integrable f η :=
    Integrable.mono' (integrable_const (1 : ℝ)) hf_meas.aestronglyMeasurable
      (Eventually.of_forall hf_bnd)
  have hIco : ∀ s₁ s₂ : ℝ, t ≤ s₁ → s₁ ≤ s₂ →
      ∫ x in Ico s₁ s₂, f x ∂η = c * η.real (Ico s₁ s₂) := by
    intro s₁ s₂ hts₁ hs₁s₂
    have hdiff : Ico s₁ s₂ = Ici s₁ \ Ici s₂ := by
      ext x
      simp
    have hsub : Ici s₂ ⊆ Ici s₁ := Ici_subset_Ici.mpr hs₁s₂
    rw [hdiff, setIntegral_sdiff measurableSet_Ici hf_int.integrableOn hsub,
      measureReal_sdiff hsub measurableSet_Ici, hIci s₁ hts₁, hIci s₂ (hts₁.trans hs₁s₂)]
    ring
  have hIcc : ∀ r : ℝ, t ≤ r → ∫ x in Icc t r, f x ∂η = c * η.real (Icc t r) := by
    intro r htr
    let E : ℕ → Set ℝ := fun n ↦ Ico t (r + 1 / ((n : ℝ) + 1))
    have hinter : (⋂ n, E n) = Icc t r := by
      ext x
      simp only [E, mem_iInter, mem_Ico, mem_Icc]
      refine ⟨fun hx ↦ ⟨(hx 0).1, ?_⟩, fun ⟨htx, hxr⟩ n ↦ ⟨htx, ?_⟩⟩
      · have hlim : Tendsto (fun n : ℕ ↦ r + 1 / ((n : ℝ) + 1)) atTop (𝓝 r) := by
          simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        exact ge_of_tendsto' hlim fun n ↦ (hx n).2.le
      · exact lt_of_le_of_lt hxr (lt_add_of_pos_right r (by positivity))
    have hanti : Antitone E := fun m n hmn ↦
      Ico_subset_Ico_right (add_le_add_right (by gcongr) r)
    have hlim_int : Tendsto (fun n ↦ ∫ x in E n, f x ∂η) atTop (𝓝 (∫ x in ⋂ n, E n, f x ∂η)) :=
      tendsto_setIntegral_of_antitone (fun _ ↦ measurableSet_Ico) hanti ⟨0, hf_int.integrableOn⟩
    have hlim_meas : Tendsto (fun n ↦ c * η.real (E n)) atTop (𝓝 (c * η.real (⋂ n, E n))) := by
      refine tendsto_const_nhds.mul ?_
      have h_enn : Tendsto (fun n ↦ η (E n)) atTop (𝓝 (η (⋂ n, E n))) :=
        tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_Ico.nullMeasurableSet) hanti
          ⟨0, measure_ne_top η _⟩
      exact (ENNReal.tendsto_toReal (measure_ne_top η _)).comp h_enn
    rw [hinter] at hlim_int hlim_meas
    refine tendsto_nhds_unique hlim_int (hlim_meas.congr fun n ↦ ?_)
    exact (hIco t (r + 1 / ((n : ℝ) + 1)) le_rfl
      (htr.trans (lt_add_of_pos_right r (by positivity)).le)).symm
  have hIic : ∀ r : ℝ, ∫ x in Iic r, (Ici t).indicator f x ∂η =
      ∫ x in Iic r, (Ici t).indicator (fun _ ↦ c) x ∂η := by
    intro r
    rw [setIntegral_indicator measurableSet_Ici, setIntegral_indicator measurableSet_Ici]
    rcases lt_or_ge r t with hrt | htr
    · have hempty : Iic r ∩ Ici t = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_Iic, mem_Ici, mem_empty_iff_false, iff_false, not_and]
        intro hxr htx
        linarith
      simp [hempty]
    · have heq : Iic r ∩ Ici t = Icc t r := Iic_inter_Ici
      rw [heq, hIcc r htr, setIntegral_const, smul_eq_mul, mul_comm]
  have hall : ∀ B : Set ℝ, MeasurableSet B →
      ∫ x in B, (Ici t).indicator f x ∂η = ∫ x in B, (Ici t).indicator (fun _ ↦ c) x ∂η := by
    intro B hB
    induction B, hB using MeasurableSpace.induction_on_inter
      (borel_eq_generateFrom_Iic ℝ) isPiSystem_Iic with
    | empty => simp
    | basic s hs =>
      obtain ⟨r, rfl⟩ := hs
      exact hIic r
    | compl A hAm ih =>
      have h1 := setIntegral_compl (μ := η) hAm (hf_int.indicator (measurableSet_Ici (a := t)))
      have h2 := setIntegral_compl (μ := η) hAm
        ((integrable_const c).indicator (measurableSet_Ici (a := t)))
      have huniv : ∫ x, (Ici t).indicator f x ∂η = ∫ x, (Ici t).indicator (fun _ ↦ c) x ∂η := by
        rw [← setIntegral_univ (μ := η), ← setIntegral_univ (μ := η)]
        have huniv_eq : (univ : Set ℝ) = ⋃ n : ℕ, Iic (n : ℝ) := by
          ext x
          simp only [mem_univ, mem_iUnion, mem_Iic, true_iff]
          exact exists_nat_ge x
        have hmono : Monotone (fun n : ℕ ↦ Iic (n : ℝ)) := fun m n hmn ↦
          Iic_subset_Iic.mpr (Nat.cast_le.mpr hmn)
        have hlim1 : Tendsto (fun n : ℕ ↦ ∫ x in Iic (n : ℝ), (Ici t).indicator f x ∂η) atTop
            (𝓝 (∫ x in ⋃ n : ℕ, Iic (n : ℝ), (Ici t).indicator f x ∂η)) :=
          tendsto_setIntegral_of_monotone (fun _ ↦ measurableSet_Iic) hmono
            (hf_int.indicator measurableSet_Ici).integrableOn
        have hlim2 : Tendsto (fun n : ℕ ↦ ∫ x in Iic (n : ℝ), (Ici t).indicator (fun _ ↦ c) x ∂η)
            atTop (𝓝 (∫ x in ⋃ n : ℕ, Iic (n : ℝ), (Ici t).indicator (fun _ ↦ c) x ∂η)) :=
          tendsto_setIntegral_of_monotone (fun _ ↦ measurableSet_Iic) hmono
            ((integrable_const c).indicator measurableSet_Ici).integrableOn
        rw [← huniv_eq] at hlim1 hlim2
        exact tendsto_nhds_unique hlim1 (hlim2.congr fun (n : ℕ) ↦ (hIic (n : ℝ)).symm)
      linarith
    | iUnion g hdisj hgm ih =>
      rw [integral_iUnion hgm hdisj (hf_int.indicator measurableSet_Ici).integrableOn,
        integral_iUnion hgm hdisj ((integrable_const c).indicator measurableSet_Ici).integrableOn]
      exact tsum_congr ih
  have hae := (hf_int.indicator measurableSet_Ici).ae_eq_of_forall_setIntegral_eq
    ((Ici t).indicator f) ((Ici t).indicator (fun _ ↦ c))
    ((integrable_const c).indicator measurableSet_Ici) fun B hB _ ↦ hall B hB
  filter_upwards [hae] with x hx htx
  simpa [Set.indicator_of_mem (mem_Ici.mpr htx)] using hx

/-- The set of causal transport plans $\Pi_c(\eta, \nu)$ between two Borel probability measures
on $\mathbb{R}$ is weakly closed in `ProbabilityMeasure (ℝ × ℝ)`. -/
theorem isClosed_setOfPred_isCausalPlan (η ν : Measure ℝ) [IsProbabilityMeasure η]
    [IsProbabilityMeasure ν] :
    IsClosed {π : ProbabilityMeasure (ℝ × ℝ) | IsCausalPlan η ν (π : Measure (ℝ × ℝ))} := by
  let S : Set (ProbabilityMeasure (ℝ × ℝ)) :=
    {π | IsCausalPlan η ν (π : Measure (ℝ × ℝ))}
  rw [isClosed_iff_clusterPt]
  intro π hπ
  have hC_closed : IsClosed
      {σ : ProbabilityMeasure (ℝ × ℝ) | TauCeti.IsCoupling (σ : Measure (ℝ × ℝ)) η ν} := by
    simpa [Measure.coe_toProbabilityMeasure] using
      TauCeti.isClosed_setOfPred_isCoupling η.toProbabilityMeasure ν.toProbabilityMeasure
  have hSC : S ⊆ {σ : ProbabilityMeasure (ℝ × ℝ) | TauCeti.IsCoupling (σ : Measure (ℝ × ℝ)) η ν} :=
    fun _ hσ ↦ hσ.1
  have hπ_coup : TauCeti.IsCoupling (π : Measure (ℝ × ℝ)) η ν :=
    isClosed_iff_clusterPt.mp hC_closed π (hπ.mono (Filter.principal_mono.mpr hSC))
  obtain ⟨Q, hQ⟩ := exists_isTransportKernel hπ_coup
  have htfae_31 := (isCausalPlan_tfae hπ_coup hQ).out 3 1
  refine htfae_31.mp fun t ht a hat ↦ ?_
  let c : ℝ := (π : Measure (ℝ × ℝ)).real (Ici t ×ˢ Iic a) / η.real (Ici t)
  refine ⟨c, ?_⟩
  have hae_Q := ae_eq_const_of_forall_setIntegral_Ici (η := η) (t := t) (c := c)
    (hQ.measurable_real (Iic a) measurableSet_Iic) (fun x ↦ ?_) fun s hts ↦ ?_
  · filter_upwards [hae_Q] with x hx htx
    have : IsProbabilityMeasure (Q x) := hQ.isProbabilityMeasure x
    rw [condCdf_eq_kernelPhi_Iic, kernelPhi_apply]
    exact hx htx
  · have : IsProbabilityMeasure (Q x) := hQ.isProbabilityMeasure x
    rw [abs_of_nonneg measureReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := Q x))
  · rw [← hQ.real_apply_prod measurableSet_Ici measurableSet_Iic]
    suffices henn :
        (π : Measure (ℝ × ℝ)) (Ici s ×ˢ Iic a) * η (Ici t) =
          (π : Measure (ℝ × ℝ)) (Ici t ×ˢ Iic a) * η (Ici s) by
      have hreal : (π : Measure (ℝ × ℝ)).real (Ici s ×ˢ Iic a) * η.real (Ici t) =
          (π : Measure (ℝ × ℝ)).real (Ici t ×ˢ Iic a) * η.real (Ici s) := by
        simpa only [measureReal_def, ← ENNReal.toReal_mul] using congrArg ENNReal.toReal henn
      dsimp only [c]
      rw [div_mul_eq_mul_div, ← hreal, mul_div_cancel_right₀ _ ht.ne']
    obtain ⟨u, hu_mono, hu_lb, hu_lt, _, hu_zero, hu_inter⟩ :=
      exists_strictMono_lt_singleton_measure_zero η hat
    obtain ⟨w, hw_mono, _, hw_lt, _, hw_zero, hw_inter⟩ :=
      exists_strictMono_lt_singleton_measure_zero η (lt_of_lt_of_le hat hts)
    obtain ⟨v, hv_anti, _, hv_lt, _, hv_zero, hv_inter⟩ :=
      exists_strictAnti_gt_singleton_measure_zero ν (hu_lb 0)
    let s' : ℕ → ℝ := fun n ↦ max (u n) (w n)
    have hs'_mono : Monotone s' := fun m n hmn ↦
      max_le_max (hu_mono.monotone hmn) (hw_mono.monotone hmn)
    have hs'_zero : ∀ n, η {s' n} = 0 := fun n ↦ by
      rcases le_total (u n) (w n) with hle | hle
      · simp [s', max_eq_right hle, hw_zero n]
      · simp [s', max_eq_left hle, hu_zero n]
    have hs'_inter : (⋂ n, Ici (s' n)) = Ici s := by
      ext x
      have hxu : (∀ n, u n ≤ x) ↔ t ≤ x := by
        simpa only [mem_iInter, mem_Ici] using Set.ext_iff.mp hu_inter x
      have hxw : (∀ n, w n ≤ x) ↔ s ≤ x := by
        simpa only [mem_iInter, mem_Ici] using Set.ext_iff.mp hw_inter x
      simp only [s', mem_iInter, mem_Ici, max_le_iff]
      refine ⟨fun hx ↦ hxw.mp fun n ↦ (hx n).2,
        fun hxs n ↦ ⟨hxu.mpr (hts.trans hxs) n, hxw.mpr hxs n⟩⟩
    have h_step_enn : ∀ n : ℕ,
        (π : Measure (ℝ × ℝ)) (Ici (s' n) ×ˢ Iic (v n)) * η (Ici (u n)) =
          (π : Measure (ℝ × ℝ)) (Ici (u n) ×ˢ Iic (v n)) * η (Ici (s' n)) := by
      intro n
      have hun_pos : 0 < η.real (Ici (u n)) := by
        refine lt_of_lt_of_le ht ?_
        exact measureReal_mono (μ := η) (Ici_subset_Ici.mpr (hu_lt n).le)
      have hv_lt_un : v n < u n := (hv_lt n).trans_le (hu_mono.monotone (Nat.zero_le n))
      have h_sigma : ∀ σ ∈ S,
          (σ : Measure (ℝ × ℝ)) (Ici (s' n) ×ˢ Iic (v n)) * η (Ici (u n)) =
            (σ : Measure (ℝ × ℝ)) (Ici (u n) ×ˢ Iic (v n)) * η (Ici (s' n)) := by
        intro σ hσ
        obtain ⟨Qσ, hQσ⟩ := exists_isTransportKernel hσ.1
        have htfae_12 := (isCausalPlan_tfae hσ.1 hQσ).out 1 2
        have hσ_ii := htfae_12.mp hσ (u n) hun_pos (Iic (v n))
          (measurableSet_stoppedSigma_Iic hv_lt_un)
        have hsub_s' : Ici (s' n) ⊆ Ici (u n) := Ici_subset_Ici.mpr (le_max_left _ _)
        have hker_s' : ∀ᵐ x ∂η, x ∈ Ici (s' n) → (Qσ x).real (Iic (v n)) =
            (σ : Measure (ℝ × ℝ)).real (Ici (u n) ×ˢ Iic (v n)) / η.real (Ici (u n)) := by
          filter_upwards [hσ_ii] with x hx hxs'
          exact hx (hsub_s' hxs')
        have hreal_σ :
            (σ : Measure (ℝ × ℝ)).real (Ici (s' n) ×ˢ Iic (v n)) * η.real (Ici (u n)) =
              (σ : Measure (ℝ × ℝ)).real (Ici (u n) ×ˢ Iic (v n)) * η.real (Ici (s' n)) := by
          rw [hQσ.real_apply_prod measurableSet_Ici measurableSet_Iic,
            setIntegral_congr_ae measurableSet_Ici hker_s', setIntegral_const, smul_eq_mul,
            mul_assoc, div_mul_cancel₀ _ hun_pos.ne', mul_comm]
        have hfin_lhs : (σ : Measure (ℝ × ℝ)) (Ici (s' n) ×ˢ Iic (v n)) * η (Ici (u n)) ≠ ⊤ :=
          ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
        have hfin_rhs : (σ : Measure (ℝ × ℝ)) (Ici (u n) ×ˢ Iic (v n)) * η (Ici (s' n)) ≠ ⊤ :=
          ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
        rw [← ENNReal.ofReal_toReal hfin_lhs, ← ENNReal.ofReal_toReal hfin_rhs,
          ENNReal.toReal_mul, ENNReal.toReal_mul]
        exact congrArg ENNReal.ofReal hreal_σ
      have : (𝓝 π ⊓ 𝓟 S).NeBot := hπ
      have hlim_lhs : Tendsto
          (fun σ : ProbabilityMeasure (ℝ × ℝ) ↦
            (σ : Measure (ℝ × ℝ)) (Ici (s' n) ×ˢ Iic (v n)) * η (Ici (u n)))
          (𝓝 π ⊓ 𝓟 S) (𝓝 ((π : Measure (ℝ × ℝ)) (Ici (s' n) ×ˢ Iic (v n)) * η (Ici (u n)))) :=
        ENNReal.Tendsto.mul_const
          (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
            (tendsto_inf_left tendsto_id)
            (coupling_frontier_Ici_prod_Iic_eq_zero hπ_coup (hs'_zero n) (hv_zero n)))
          (Or.inr (measure_ne_top η _))
      have hlim_rhs : Tendsto
          (fun σ : ProbabilityMeasure (ℝ × ℝ) ↦
            (σ : Measure (ℝ × ℝ)) (Ici (u n) ×ˢ Iic (v n)) * η (Ici (s' n)))
          (𝓝 π ⊓ 𝓟 S) (𝓝 ((π : Measure (ℝ × ℝ)) (Ici (u n) ×ˢ Iic (v n)) * η (Ici (s' n)))) :=
        ENNReal.Tendsto.mul_const
          (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
            (tendsto_inf_left tendsto_id)
            (coupling_frontier_Ici_prod_Iic_eq_zero hπ_coup (hu_zero n) (hv_zero n)))
          (Or.inr (measure_ne_top η _))
      exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr'
        (eventually_inf_principal.mpr (Eventually.of_forall fun σ hσ ↦ (h_sigma σ hσ).symm)))
    have hrect_s' : (⋂ n, Ici (s' n) ×ˢ Iic (v n)) = Ici s ×ˢ Iic a := by
      rw [← iInter_prod_iInter, hs'_inter, hv_inter]
    have hrect_u : (⋂ n, Ici (u n) ×ˢ Iic (v n)) = Ici t ×ˢ Iic a := by
      rw [← iInter_prod_iInter, hu_inter, hv_inter]
    have hanti_s' : Antitone (fun n ↦ Ici (s' n) ×ˢ Iic (v n)) := fun m n hmn ↦
      prod_mono (Ici_subset_Ici.mpr (hs'_mono hmn)) (Iic_subset_Iic.mpr (hv_anti.antitone hmn))
    have hanti_u : Antitone (fun n ↦ Ici (u n) ×ˢ Iic (v n)) := fun m n hmn ↦
      prod_mono (Ici_subset_Ici.mpr (hu_mono.monotone hmn))
        (Iic_subset_Iic.mpr (hv_anti.antitone hmn))
    have hlim1 : Tendsto (fun n ↦ (π : Measure (ℝ × ℝ)) (Ici (s' n) ×ˢ Iic (v n)) * η (Ici (u n)))
        atTop (𝓝 ((π : Measure (ℝ × ℝ)) (Ici s ×ˢ Iic a) * η (Ici t))) := by
      rw [← hrect_s', ← hu_inter]
      refine ENNReal.Tendsto.mul
        (tendsto_measure_iInter_atTop
          (fun _ ↦ (measurableSet_Ici.prod measurableSet_Iic).nullMeasurableSet)
          hanti_s' ⟨0, measure_ne_top _ _⟩)
        (Or.inr (measure_ne_top η _))
        (tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_Ici.nullMeasurableSet)
          (fun m n hmn ↦ Ici_subset_Ici.mpr (hu_mono.monotone hmn)) ⟨0, measure_ne_top η _⟩)
        (Or.inr (measure_ne_top _ _))
    have hlim2 : Tendsto (fun n ↦ (π : Measure (ℝ × ℝ)) (Ici (u n) ×ˢ Iic (v n)) * η (Ici (s' n)))
        atTop (𝓝 ((π : Measure (ℝ × ℝ)) (Ici t ×ˢ Iic a) * η (Ici s))) := by
      rw [← hrect_u, ← hs'_inter]
      refine ENNReal.Tendsto.mul
        (tendsto_measure_iInter_atTop
          (fun _ ↦ (measurableSet_Ici.prod measurableSet_Iic).nullMeasurableSet)
          hanti_u ⟨0, measure_ne_top _ _⟩)
        (Or.inr (measure_ne_top η _))
        (tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_Ici.nullMeasurableSet)
          (fun m n hmn ↦ Ici_subset_Ici.mpr (hs'_mono hmn)) ⟨0, measure_ne_top η _⟩)
        (Or.inr (measure_ne_top _ _))
    exact tendsto_nhds_unique hlim1 (hlim2.congr fun n ↦ (h_step_enn n).symm)

/-- The set of causal transport plans $\Pi_c(\eta, \nu)$ between two Borel probability measures
on $\mathbb{R}$ is weakly compact in `ProbabilityMeasure (ℝ × ℝ)`. -/
theorem isCompact_setOfPred_isCausalPlan (η ν : Measure ℝ) [IsProbabilityMeasure η]
    [IsProbabilityMeasure ν] :
    IsCompact {π : ProbabilityMeasure (ℝ × ℝ) | IsCausalPlan η ν (π : Measure (ℝ × ℝ))} := by
  have hC_comp : IsCompact
      {π : ProbabilityMeasure (ℝ × ℝ) | TauCeti.IsCoupling (π : Measure (ℝ × ℝ)) η ν} := by
    simpa [Measure.coe_toProbabilityMeasure] using
      TauCeti.isCompact_setOfPred_isCoupling_of_polishSpace
        η.toProbabilityMeasure ν.toProbabilityMeasure
  exact hC_comp.of_isClosed_subset (isClosed_setOfPred_isCausalPlan η ν) fun _ hπ ↦ hπ.1

end WeakCompactness

/-! ### Section 4.3: Existence of optimal adapted couplings (Corollary 4.1) -/

section OptimalExistence

/-- The optimal causal transport value
$\inf_{\gamma \in \Pi_c(\eta, \nu)} \int_{\mathbb{R} \times \mathbb{R}} c(x, y)\, d\gamma(x, y)$
(`(\ref{MKC1P})`) in `ℝ≥0∞`. -/
def causalOptimalCost (η ν : Measure ℝ)
    (c : ℝ × ℝ → ℝ) : ℝ≥0∞ :=
  ⨅ (γ : Measure (ℝ × ℝ)) (_ : IsCausalPlan η ν γ), ∫⁻ p, ENNReal.ofReal (c p) ∂γ

/-- Definitional unfolding of `causalOptimalCost`. -/
theorem causalOptimalCost_def (η ν : Measure ℝ)
    (c : ℝ × ℝ → ℝ) :
    causalOptimalCost η ν c =
      ⨅ (γ : Measure (ℝ × ℝ)) (_ : IsCausalPlan η ν γ), ∫⁻ p, ENNReal.ofReal (c p) ∂γ :=
  rfl

/-- Every causal transport plan gives an upper bound on `causalOptimalCost`. -/
theorem causalOptimalCost_le_of_isCausalPlan {η ν : Measure ℝ}
    {c : ℝ × ℝ → ℝ} {γ : Measure (ℝ × ℝ)} (hγ : IsCausalPlan η ν γ) :
    causalOptimalCost η ν c ≤ ∫⁻ p, ENNReal.ofReal (c p) ∂γ :=
  iInf₂_le γ hγ

/-- Attainment in the causal Monge–Kantorovich problem `(\ref{MKC1P})`: for any lower
semicontinuous cost $c : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$, there exists a causal
transport plan $\gamma_\star \in \Pi_c(\eta, \nu)$ minimizing
$\int_{\mathbb{R} \times \mathbb{R}} \mathrm{ofReal}(c)\, d\gamma$ over $\Pi_c(\eta, \nu)$. -/
theorem exists_isMinOn_isCausalPlan {η ν : Measure ℝ} [IsProbabilityMeasure η]
    [IsProbabilityMeasure ν] {c : ℝ × ℝ → ℝ} (hc : LowerSemicontinuous c) :
    ∃ γ : Measure (ℝ × ℝ), IsCausalPlan η ν γ ∧
      ∀ γ' : Measure (ℝ × ℝ), IsCausalPlan η ν γ' →
        ∫⁻ p, ENNReal.ofReal (c p) ∂γ ≤ ∫⁻ p, ENNReal.ofReal (c p) ∂γ' := by
  have hc_enn : LowerSemicontinuous (fun p : ℝ × ℝ ↦ ENNReal.ofReal (c p)) :=
    ENNReal.continuous_ofReal.comp_lowerSemicontinuous hc ENNReal.ofReal_mono
  obtain ⟨π, hπK, hπ_min⟩ := TauCeti.exists_isMinOn_lintegral
    (nonempty_setOfPred_isCausalPlan η ν) (isCompact_setOfPred_isCausalPlan η ν) hc_enn
  refine ⟨(π : Measure (ℝ × ℝ)), hπK, fun γ' hγ' ↦ ?_⟩
  have hγ'_prob : IsProbabilityMeasure γ' := hγ'.1.isProbabilityMeasure
  have hmem : γ'.toProbabilityMeasure ∈
      {σ : ProbabilityMeasure (ℝ × ℝ) | IsCausalPlan η ν (σ : Measure (ℝ × ℝ))} := by
    simpa [Measure.coe_toProbabilityMeasure] using hγ'
  simpa [Measure.coe_toProbabilityMeasure] using hπ_min hmem

/-- Attainment of `causalOptimalCost` (`\label{optimalexistence}`, `\label{MKC1P}`): for any lower
semicontinuous cost $c : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$, there exists a causal
transport plan $\gamma_\star \in \Pi_c(\eta, \nu)$ whose expected cost equals
`causalOptimalCost η ν c`. -/
theorem exists_isCausalPlan_eq_causalOptimalCost {η ν : Measure ℝ} [IsProbabilityMeasure η]
    [IsProbabilityMeasure ν] {c : ℝ × ℝ → ℝ} (hc : LowerSemicontinuous c) :
    ∃ γ : Measure (ℝ × ℝ), IsCausalPlan η ν γ ∧
      ∫⁻ p, ENNReal.ofReal (c p) ∂γ = causalOptimalCost η ν c := by
  obtain ⟨γ, hγ, hmin⟩ := exists_isMinOn_isCausalPlan (η := η) (ν := ν) hc
  exact ⟨γ, hγ, le_antisymm (le_iInf₂ hmin) (causalOptimalCost_le_of_isCausalPlan hγ)⟩

private lemma lintegral_ofReal_comp_eq_lintegral_map {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    {c : ℝ × ℝ → ℝ} (hc : Measurable c) :
    ∫⁻ ω, ENNReal.ofReal (c (X ω, Y ω)) ∂P =
      ∫⁻ p, ENNReal.ofReal (c p) ∂(P.map (fun ω ↦ (X ω, Y ω))) :=
  (lintegral_map (ENNReal.measurable_ofReal.comp hc) (hX.prodMk hY)).symm

/-- Corollary 4.1 (`\label{optimalexistence}`, `\label{AC23plpb1}`, `\label{MKC1P}`), equivalence
of minimizers: for a measurable cost $c : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$, a causal
transport plan $\gamma \in \Pi_c(\eta, \nu)$ minimizes $\int \mathrm{ofReal}(c)\, d\gamma$ over
$\Pi_c(\eta, \nu)$ if and only if $\gamma = p_{X, Y}$ for an adapted coupling
$(X, Y, (\Omega, \mathcal{A}, \mathbb{P})) \in Cpl_a(\eta, \nu)$ minimizing
$\int \mathrm{ofReal}(c(X, Y))\, d\mathbb{P}$ over $Cpl_a(\eta, \nu)$. -/
theorem isCausalPlan_attains_iff_exists_isAdaptedCouplingOf.{u} {η ν : Measure ℝ}
    [IsProbabilityMeasure η] [IsProbabilityMeasure ν] {c : ℝ × ℝ → ℝ} (hc : Measurable c)
    (γ : Measure (ℝ × ℝ)) :
    (IsCausalPlan η ν γ ∧ ∀ γ' : Measure (ℝ × ℝ), IsCausalPlan η ν γ' →
        ∫⁻ p, ENNReal.ofReal (c p) ∂γ ≤ ∫⁻ p, ENNReal.ofReal (c p) ∂γ') ↔
      ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (_ : IsProbabilityMeasure P) (_ : P.IsComplete) (X Y : Ω → ℝ),
        IsAdaptedCouplingOf P η ν X Y ∧ P.map (fun ω ↦ (X ω, Y ω)) = γ ∧
        ∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω')
          [IsProbabilityMeasure P'] [P'.IsComplete] (X' Y' : Ω' → ℝ),
          IsAdaptedCouplingOf P' η ν X' Y' →
            ∫⁻ ω, ENNReal.ofReal (c (X ω, Y ω)) ∂P ≤
              ∫⁻ ω, ENNReal.ofReal (c (X' ω, Y' ω)) ∂P' := by
  constructor
  · rintro ⟨hγ, hγ_min⟩
    obtain ⟨Ω, m, P, hP, hcomp, X, Y, hadapt, hmap⟩ :=
      exists_isAdaptedCouplingOf_of_isCausalPlan.{u} hγ
    refine ⟨Ω, m, P, hP, hcomp, X, Y, hadapt, hmap, ?_⟩
    intro Ω' m' P' hP' hcomp' X' Y' hadapt'
    rw [lintegral_ofReal_comp_eq_lintegral_map hadapt.1.1 hadapt.1.2.1 hc, hmap,
      lintegral_ofReal_comp_eq_lintegral_map hadapt'.1.1 hadapt'.1.2.1 hc]
    have hγ' : IsCausalPlan η ν (P'.map (fun ω ↦ (X' ω, Y' ω))) := by
      have h := isCausalPlan_map_of_isAdaptedCoupling hadapt'.1
      obtain ⟨_, hX'η, hY'ν⟩ := hadapt'
      cases hX'η
      cases hY'ν
      exact h
    exact hγ_min _ hγ'
  · rintro ⟨Ω, m, P, hP, hcomp, X, Y, hadapt, hmap, hP_min⟩
    have hγ : IsCausalPlan η ν γ := by
      have h := isCausalPlan_map_of_isAdaptedCoupling hadapt.1
      obtain ⟨_, hXη, hYν⟩ := hadapt
      cases hXη
      cases hYν
      rwa [hmap] at h
    refine ⟨hγ, fun γ' hγ' ↦ ?_⟩
    obtain ⟨Ω', m', P', hP', hcomp', X', Y', hadapt', hmap'⟩ :=
      exists_isAdaptedCouplingOf_of_isCausalPlan.{u} hγ'
    rw [← hmap, ← hmap',
      ← lintegral_ofReal_comp_eq_lintegral_map hadapt.1.1 hadapt.1.2.1 hc,
      ← lintegral_ofReal_comp_eq_lintegral_map hadapt'.1.1 hadapt'.1.2.1 hc]
    exact hP_min Ω' P' X' Y' hadapt'

/-- Corollary 4.1 (`\label{optimalexistence}`), existence of an optimal adapted coupling: for any
lower semicontinuous cost $c : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ and Borel probability
measures $\eta, \nu$ on $\mathbb{R}$, there exists an adapted coupling
$(X_\star, Y_\star, (\Omega_\star, \mathcal{A}_\star, \mathbb{P}_\star)) \in Cpl_a(\eta, \nu)$
attaining the infimum of $\int \mathrm{ofReal}(c(X, Y))\, d\mathbb{P}$ over $Cpl_a(\eta, \nu)$. -/
theorem exists_isAdaptedCouplingOf_optimal.{u} {η ν : Measure ℝ} [IsProbabilityMeasure η]
    [IsProbabilityMeasure ν] {c : ℝ × ℝ → ℝ} (hc : LowerSemicontinuous c) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (_ : P.IsComplete) (X Y : Ω → ℝ),
      IsAdaptedCouplingOf P η ν X Y ∧
      ∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω')
        [IsProbabilityMeasure P'] [P'.IsComplete] (X' Y' : Ω' → ℝ),
        IsAdaptedCouplingOf P' η ν X' Y' →
          ∫⁻ ω, ENNReal.ofReal (c (X ω, Y ω)) ∂P ≤
            ∫⁻ ω, ENNReal.ofReal (c (X' ω, Y' ω)) ∂P' := by
  obtain ⟨γ, hγ, hγ_min⟩ := exists_isMinOn_isCausalPlan (η := η) (ν := ν) hc
  obtain ⟨Ω, m, P, hP, hcomp, X, Y, hadapt, _, hmin⟩ :=
    (isCausalPlan_attains_iff_exists_isAdaptedCouplingOf.{u} hc.measurable γ).mp ⟨hγ, hγ_min⟩
  exact ⟨Ω, m, P, hP, hcomp, X, Y, hadapt, hmin⟩

end OptimalExistence

/-! ### Section 4.4: Restricted $c$-cyclical monotonicity (Remark 4.1) -/

section RestrictedCyclicalMonotonicity

private lemma lintegral_sub_add_sum_map_lt {γ : Measure (ℝ × ℝ)} [IsFiniteMeasure γ]
    {c_enn : ℝ × ℝ → ℝ≥0∞} (hcm : Measurable c_enn) {n : ℕ}
    (ρ : Fin n → Measure (ℝ × ℝ)) [∀ i, IsProbabilityMeasure (ρ i)] (σ : Equiv.Perm (Fin n))
    (hGF : ∀ᵐ w ∂Measure.pi ρ, ∑ i, c_enn ((w i).1, (w (σ i)).2) < ∑ i, c_enn (w i))
    {r : ℝ≥0∞} (hr0 : r ≠ 0) (hrtop : r ≠ ∞)
    (hκ : r • Measure.sum ρ ≤ γ) (hfin : ∫⁻ p, c_enn p ∂γ ≠ ∞) :
    ∫⁻ p, c_enn p ∂(γ - r • Measure.sum ρ + r • Measure.sum fun i ↦
      (Measure.pi ρ).map fun w ↦ ((w i).1, (w (σ i)).2)) < ∫⁻ p, c_enn p ∂γ := by
  let F : (Fin n → ℝ × ℝ) → ℝ≥0∞ := fun w ↦ ∑ i, c_enn ((w i).1, (w (σ i)).2)
  let G : (Fin n → ℝ × ℝ) → ℝ≥0∞ := fun w ↦ ∑ i, c_enn (w i)
  have hFm : ∀ i, Measurable fun w : Fin n → ℝ × ℝ ↦ ((w i).1, (w (σ i)).2) := fun i ↦
    (measurable_pi_apply i).fst.prodMk (measurable_pi_apply (σ i)).snd
  let P := Measure.pi ρ
  have hev : ∀ i, MeasurePreserving (Function.eval i) P (ρ i) := measurePreserving_eval ρ
  let τ : Fin n → Measure (ℝ × ℝ) := fun i ↦ P.map fun w ↦ ((w i).1, (w (σ i)).2)
  let κ := r • Measure.sum ρ
  have : IsFiniteMeasure κ := isFiniteMeasure_of_le γ hκ
  have hlint_sum : ∀ ξ : Fin n → Measure (ℝ × ℝ),
      ∫⁻ p, c_enn p ∂(r • Measure.sum ξ) = r * ∑ i, ∫⁻ p, c_enn p ∂ξ i := fun ξ ↦ by
    rw [lintegral_smul_measure, lintegral_sum_measure, tsum_fintype, smul_eq_mul]
  have hτint : ∑ i, ∫⁻ p, c_enn p ∂τ i = ∫⁻ w, F w ∂P :=
    calc ∑ i, ∫⁻ p, c_enn p ∂τ i = ∑ i, ∫⁻ w, c_enn ((w i).1, (w (σ i)).2) ∂P :=
          Finset.sum_congr rfl fun i _ ↦ lintegral_map hcm (hFm i)
      _ = ∫⁻ w, F w ∂P := (lintegral_finsetSum _ fun i _ ↦ hcm.comp (hFm i)).symm
  have hρint : ∑ i, ∫⁻ p, c_enn p ∂ρ i = ∫⁻ w, G w ∂P :=
    calc ∑ i, ∫⁻ p, c_enn p ∂ρ i = ∑ i, ∫⁻ w, c_enn (w i) ∂P :=
          Finset.sum_congr rfl fun i _ ↦ ((hev i).lintegral_comp hcm).symm
      _ = ∫⁻ w, G w ∂P :=
          (lintegral_finsetSum _ fun i _ ↦ hcm.comp (measurable_pi_apply i)).symm
  have hγeq : ∫⁻ p, c_enn p ∂γ = ∫⁻ p, c_enn p ∂(γ - κ) + r * ∫⁻ w, G w ∂P := by
    conv_lhs => rw [← Measure.sub_add_cancel_of_le hκ]
    rw [lintegral_add_measure, hlint_sum, hρint]
  have hGfin : ∫⁻ w, G w ∂P ≠ ∞ := by
    intro htop
    have hle : r * ∫⁻ w, G w ∂P ≤ ∫⁻ p, c_enn p ∂γ := by
      rw [← hρint, ← hlint_sum]
      exact lintegral_mono' hκ le_rfl
    rw [htop, ENNReal.mul_top hr0] at hle
    exact hfin (top_le_iff.1 hle)
  have hFG : ∫⁻ w, F w ∂P < ∫⁻ w, G w ∂P :=
    lintegral_strict_mono (IsProbabilityMeasure.ne_zero P)
      (Finset.measurable_sum _ fun i _ ↦ hcm.comp (measurable_pi_apply i)).aemeasurable
      (ne_top_of_le_ne_top hGfin (lintegral_mono_ae (hGF.mono fun _ h ↦ h.le))) hGF
  rw [lintegral_add_measure, hlint_sum, hτint, hγeq]
  refine ENNReal.add_lt_add_left ?_ (ENNReal.mul_lt_mul_right hr0 hrtop hFG)
  exact ne_top_of_le_ne_top hfin (lintegral_mono' Measure.sub_le le_rfl)

/-- Remark 4.1 (`\label{esmple}`): if $c : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ is
continuous, non-negative, and dominated by $u(x) + v(y)$ with $u \in L^1(\eta)$ and
$v \in L^1(\nu)$, then any optimal causal transport plan $\gamma \in \Pi_c(\eta, \nu)$ satisfies
restricted $c$-cyclical monotonicity on separated points: for any finite family
$\{(x_i, y_i)\}_{i < n} \subseteq \mathrm{supp}(\gamma)$ with $\max_i x_i < \min_i y_i$ and
any permutation $\sigma \in \mathfrak{S}_n$,
$\sum_i c(x_i, y_i) \le \sum_i c(x_i, y_{\sigma(i)})$. -/
theorem restricted_cyclical_monotonicity_of_isMinOn_isCausalPlan {η ν : Measure ℝ}
    [IsProbabilityMeasure η] [IsProbabilityMeasure ν] {c : ℝ × ℝ → ℝ} (hc : Continuous c)
    (hc_nonneg : ∀ p, 0 ≤ c p) {u v : ℝ → ℝ} (hu : Integrable u η) (hv : Integrable v ν)
    (huv : ∀ x y, c (x, y) ≤ u x + v y) {γ : Measure (ℝ × ℝ)} (hγ : IsCausalPlan η ν γ)
    (hmin : ∀ γ' : Measure (ℝ × ℝ), IsCausalPlan η ν γ' → ∫ p, c p ∂γ ≤ ∫ p, c p ∂γ')
    {n : ℕ} {x y : Fin n → ℝ} (hsupp : ∀ i, (x i, y i) ∈ γ.support)
    (hsep : ∀ i j, x i < y j) (σ : Equiv.Perm (Fin n)) :
    ∑ i, c (x i, y i) ≤ ∑ i, c (x i, y (σ i)) := by
  by_contra hnot
  rw [not_le] at hnot
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hnot
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  let M : ℝ := (Finset.univ.image x).max' (Finset.univ_nonempty.image x)
  let m : ℝ := (Finset.univ.image y).min' (Finset.univ_nonempty.image y)
  have hMm : M < m := by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (Finset.max'_mem _ (Finset.univ_nonempty.image x))
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (Finset.min'_mem _ (Finset.univ_nonempty.image y))
    dsimp only [M, m]
    rw [← hi, ← hj]
    exact hsep i j
  let t₁ : ℝ := (M + m) / 2
  have ht₁ : (∀ i, x i < t₁) ∧ (∀ i, t₁ < y i) := by
    constructor
    · intro i
      have hle : x i ≤ M := Finset.le_max' _ _ (Finset.mem_image_of_mem x (Finset.mem_univ i))
      dsimp only [t₁]
      linarith
    · intro j
      have hle : m ≤ y j := Finset.min'_le _ _ (Finset.mem_image_of_mem y (Finset.mem_univ j))
      dsimp only [t₁]
      linarith
  have hγ_prob : IsProbabilityMeasure γ := hγ.1.isProbabilityMeasure
  have hint_of_coup : ∀ {π : Measure (ℝ × ℝ)}, TauCeti.IsCoupling π η ν → Integrable c π := by
    intro π hπ
    refine (hπ.integrable_add_split hu hv).mono' hc.measurable.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (hc_nonneg p)]
    exact huv p.1 p.2
  have hc_int_γ : Integrable c γ := hint_of_coup hγ.1
  let c_enn : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (c p)
  have hc_enn : Continuous c_enn := ENNReal.continuous_ofReal.comp hc
  have hfin_γ : ∫⁻ p, c_enn p ∂γ ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hc_int_γ (Eventually.of_forall hc_nonneg)]
    exact ENNReal.ofReal_ne_top
  have hlt_enn : ∑ i, c_enn (x i, y (σ i)) < ∑ i, c_enn (x i, y i) := by
    simp only [c_enn, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hc_nonneg _]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (Finset.sum_nonneg fun i _ ↦ hc_nonneg _)).mpr hnot
  let F : (Fin n → ℝ × ℝ) → ℝ≥0∞ := fun w ↦ ∑ i, c_enn ((w i).1, (w (σ i)).2)
  let G : (Fin n → ℝ × ℝ) → ℝ≥0∞ := fun w ↦ ∑ i, c_enn (w i)
  have hFc : Continuous F := continuous_finsetSum _ fun i _ ↦
    hc_enn.comp ((continuous_apply i).fst.prodMk (continuous_apply (σ i)).snd)
  have hGc : Continuous G := continuous_finsetSum _ fun i _ ↦ hc_enn.comp (continuous_apply i)
  obtain ⟨W₀, hW₀, hW₀F⟩ := isOpen_pi_iff'.1 (isOpen_lt hFc hGc) (fun i ↦ (x i, y i)) hlt_enn
  let W : Fin n → Set (ℝ × ℝ) := fun i ↦ W₀ i ∩ (Iio t₁ ×ˢ Ioi t₁)
  have hW_open : ∀ i, IsOpen (W i) := fun i ↦ (hW₀ i).1.inter (isOpen_Iio.prod isOpen_Ioi)
  have hW_mem : ∀ i, (x i, y i) ∈ W i := fun i ↦ ⟨(hW₀ i).2, ht₁.1 i, ht₁.2 i⟩
  have hW_pos : ∀ i, γ (W i) ≠ 0 := fun i ↦
    ((Measure.mem_support_iff_forall _).1 (hsupp i) _ ((hW_open i).mem_nhds (hW_mem i))).ne'
  let ρ : Fin n → Measure (ℝ × ℝ) := fun i ↦ (γ (W i))⁻¹ • γ.restrict (W i)
  have hρ_prob : ∀ i, IsProbabilityMeasure (ρ i) := fun i ↦
    ⟨by simp [ρ, ENNReal.inv_mul_cancel (hW_pos i) (measure_ne_top γ _)]⟩
  let P := Measure.pi ρ
  have hev : ∀ i, MeasurePreserving (Function.eval i) P (ρ i) := measurePreserving_eval ρ
  have hW_ae : ∀ᵐ w ∂P, ∀ i, w i ∈ W i := ae_all_iff.2 fun i ↦
    (hev i).quasiMeasurePreserving.ae
      (Measure.ae_smul_measure (ae_restrict_mem (hW_open i).measurableSet) _)
  have hGF : ∀ᵐ w ∂P, F w < G w := by
    filter_upwards [hW_ae] with w hw
    exact hW₀F (Set.mem_univ_pi.2 fun i ↦ (hw i).1)
  let τ : Fin n → Measure (ℝ × ℝ) := fun i ↦ P.map fun w ↦ ((w i).1, (w (σ i)).2)
  have hτ : TauCeti.IsCoupling (Measure.sum τ) (Measure.sum ρ).fst (Measure.sum ρ).snd :=
    TauCeti.isCoupling_sum_map_pi ρ σ
  obtain ⟨j, hj⟩ := Finite.exists_min fun i ↦ γ (W i)
  let r : ℝ≥0∞ := γ (W j) / n
  have hr0 : r ≠ 0 := ENNReal.div_ne_zero.2 ⟨hW_pos j, ENNReal.natCast_ne_top n⟩
  have hrtop : r ≠ ∞ := ENNReal.div_ne_top (measure_ne_top γ _) (Nat.cast_ne_zero.2 hn)
  let κ := r • Measure.sum ρ
  have hκ : κ ≤ γ := Measure.smul_sum_inv_smul_restrict_le hj
  have : IsFiniteMeasure κ := isFiniteMeasure_of_le γ hκ
  let γ' : Measure (ℝ × ℝ) := γ - κ + r • Measure.sum τ
  have hγ'_coup : TauCeti.IsCoupling γ' η ν := by
    have hκ' : TauCeti.IsCoupling κ κ.fst κ.snd := ⟨rfl, rfl⟩
    have hρ' : TauCeti.IsCoupling κ (r • (Measure.sum ρ).fst) (r • (Measure.sum ρ).snd) :=
      (TauCeti.IsCoupling.mk rfl rfl).smul r
    refine hγ.1.sub_add hκ ?_
    rw [hκ'.fst_eq.symm.trans hρ'.fst_eq, hκ'.snd_eq.symm.trans hρ'.snd_eq]
    exact hτ.smul r
  have hγ'_disj : ∀ S : Set (ℝ × ℝ), MeasurableSet S → Disjoint S (Iio t₁ ×ˢ Ioi t₁) →
      γ' S = γ S := by
    intro S hS hdisj
    have hκS : κ S = 0 := by
      simp only [κ, smul_apply, Measure.sum_apply _ hS, smul_eq_mul, ρ]
      have hterm : ∀ i, (γ (W i))⁻¹ * γ.restrict (W i) S = 0 := fun i ↦ by
        rw [Measure.restrict_apply hS]
        have hempty : S ∩ W i = ∅ :=
          disjoint_iff_inter_eq_empty.mp (hdisj.mono_right inter_subset_right)
        simp [hempty]
      simp [hterm]
    have hτS : (r • Measure.sum τ) S = 0 := by
      simp only [smul_apply, Measure.sum_apply _ hS, smul_eq_mul, τ]
      have hterm : ∀ i, P.map (fun w : Fin n → ℝ × ℝ ↦ ((w i).1, (w (σ i)).2)) S = 0 := fun i ↦ by
        have hm_i : Measurable fun w : Fin n → ℝ × ℝ ↦ ((w i).1, (w (σ i)).2) :=
          (measurable_pi_apply i).fst.prodMk (measurable_pi_apply (σ i)).snd
        rw [Measure.map_apply hm_i hS, measure_eq_zero_iff_ae_notMem]
        filter_upwards [hW_ae] with w hw hmem
        have hbox : ((w i).1, (w (σ i)).2) ∈ Iio t₁ ×ˢ Ioi t₁ :=
          ⟨(hw i).2.1, (hw (σ i)).2.2⟩
        exact disjoint_left.mp hdisj hmem hbox
      simp [hterm]
    simp only [γ', add_apply, Measure.sub_apply hS hκ, hκS, hτS, tsub_zero, add_zero]
  have hγ'_causal : IsCausalPlan η ν γ' := by
    obtain ⟨Q, hQ⟩ := exists_isTransportKernel hγ.1
    obtain ⟨Q', hQ'⟩ := exists_isTransportKernel hγ'_coup
    have htfae_31 := (isCausalPlan_tfae hγ'_coup hQ').out 3 1
    have htfae_13 := (isCausalPlan_tfae hγ.1 hQ).out 1 3
    refine htfae_31.mp fun t ht a hat ↦ ?_
    obtain ⟨c₀, hc₀⟩ := htfae_13.mp hγ t ht a hat
    refine ⟨c₀, ?_⟩
    have hae_Q : (fun x : ℝ ↦ (Q' x).real (Iic a)) =ᵐ[η.restrict (Ici t)]
        fun x : ℝ ↦ (Q x).real (Iic a) := by
      have h_prod_eq : ∀ A : Set ℝ, MeasurableSet A → A ⊆ Ici t →
          γ' (A ×ˢ Iic a) = γ (A ×ˢ Iic a) := by
        intro A hA hAt
        refine hγ'_disj (A ×ˢ Iic a) (hA.prod measurableSet_Iic) ?_
        rw [disjoint_left]
        rintro ⟨u, v⟩ ⟨huA, hva⟩ ⟨hut₁, hvt₁⟩
        rcases le_or_gt t₁ t with ht₁t | htt₁
        · exact not_lt_of_ge (ht₁t.trans (hAt huA)) hut₁
        · exact not_lt_of_ge (hva.trans (hat.le.trans htt₁.le)) hvt₁
      have hint_lhs : Integrable (fun x : ℝ ↦ (Q' x).real (Iic a)) (η.restrict (Ici t)) := by
        refine Integrable.mono' (integrable_const (1 : ℝ))
          (hQ'.measurable_real (Iic a) measurableSet_Iic).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ ?_)
        have : IsProbabilityMeasure (Q' x) := hQ'.isProbabilityMeasure x
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := Q' x))
      have hint_rhs : Integrable (fun x : ℝ ↦ (Q x).real (Iic a)) (η.restrict (Ici t)) := by
        refine Integrable.mono' (integrable_const (1 : ℝ))
          (hQ.measurable_real (Iic a) measurableSet_Iic).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ ?_)
        have : IsProbabilityMeasure (Q x) := hQ.isProbabilityMeasure x
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := Q x))
      refine hint_lhs.ae_eq_of_forall_setIntegral_eq
        (fun x : ℝ ↦ (Q' x).real (Iic a)) (fun x : ℝ ↦ (Q x).real (Iic a))
        hint_rhs fun B hB _ ↦ ?_
      rw [Measure.restrict_restrict hB]
      have hBi_meas : MeasurableSet (B ∩ Ici t) := hB.inter measurableSet_Ici
      rw [← hQ'.real_apply_prod hBi_meas measurableSet_Iic,
        ← hQ.real_apply_prod hBi_meas measurableSet_Iic]
      simp only [measureReal_def]
      exact congrArg ENNReal.toReal (h_prod_eq (B ∩ Ici t) hBi_meas inter_subset_right)
    have hae_Q' : ∀ᵐ x ∂η, x ∈ Ici t → (Q' x).real (Iic a) = (Q x).real (Iic a) :=
      (ae_restrict_iff' measurableSet_Ici).mp hae_Q
    filter_upwards [hae_Q', hc₀] with x hxQ hxc₀ htx
    have : IsProbabilityMeasure (Q' x) := hQ'.isProbabilityMeasure x
    have : IsProbabilityMeasure (Q x) := hQ.isProbabilityMeasure x
    rw [condCdf_eq_kernelPhi_Iic, kernelPhi_apply, hxQ htx, ← kernelPhi_apply,
      ← condCdf_eq_kernelPhi_Iic, hxc₀ htx]
  have hlt_lint : ∫⁻ p, c_enn p ∂γ' < ∫⁻ p, c_enn p ∂γ :=
    lintegral_sub_add_sum_map_lt hc_enn.measurable ρ σ hGF hr0 hrtop hκ hfin_γ
  have hc_int_γ' : Integrable c γ' := hint_of_coup hγ'_coup
  have hlt_int : ∫ p, c p ∂γ' < ∫ p, c p ∂γ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hc_int_γ (Eventually.of_forall hc_nonneg),
      ← ofReal_integral_eq_lintegral_ofReal hc_int_γ' (Eventually.of_forall hc_nonneg)] at hlt_lint
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (integral_nonneg fun p ↦ hc_nonneg p)).mp hlt_lint
  have hmin' := hmin γ' hγ'_causal
  exact hmin'.not_gt hlt_int

end RestrictedCyclicalMonotonicity

end Papers.arxiv_2208_02581
