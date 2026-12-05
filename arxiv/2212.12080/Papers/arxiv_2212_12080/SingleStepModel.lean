module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Yarcev, "Limit case of
   Hardy-Littlewood-Sobolev inequality for martingales", arXiv:2212.12080,
   https://arxiv.org/abs/2212.12080. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_12080.RieszPotential

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Single-Step Model, Condition Verification, and Induction Step

Formalizes Sections 5, 6, and the single-step `L^p` induction step of Section 8 of Dmitry
Yarcev, "Limit case of Hardy-Littlewood-Sobolev inequality for martingales" (`arXiv:2212.12080v1`).

## Main declarations

* `Papers.arxiv_2212_12080.condMeasure`, `Papers.arxiv_2212_12080.condFiltration`:
  conditional probability measure `(P a)⁻¹ • P.comap Subtype.val` and shifted filtration
  `n ↦ (ℱ (n + 1)).comap Subtype.val` on a step-1 atom `a`.
* `Papers.arxiv_2212_12080.conjRieszPotentialPartial_sub_first_ae_eq`: step-shift identity
  relating the tail sum `∑_{n=2}^{N+1} (E_n - E_{n-1}) M_n F` on `a` to `I'_{α,N}[G]`.
* `Papers.arxiv_2212_12080.stepProb`, `stepMean`, `stepAtomVal`, `firstSummandAbs`,
  `tailSummandsAbs`, `stepFragX`, `stepFragY`, `stepFragA`: single-step model quantities.
* `Papers.arxiv_2212_12080.tsum_stepProb_eq_one`, `stepFragX_le_stepFragY`,
  `stepFragX_non_singularity`, `stepFragA_holder_bound`: verification of the four conditions
  (including Lemmas 6.1 and 6.2).
* `Papers.arxiv_2212_12080.setIntegral_tailSummandsAbs_rpow_le`,
  `rpow_add_le_three_summands`, `setIntegral_add_rpow_le_three_summands`: single-step `L^p`
  induction estimates.

## Source correspondence

* Section 5 (`main.tex:139-174`): `condMeasure`, `condFiltration`, `stepProb`, `stepMean`,
  `stepAtomVal`, `firstSummandAbs`, `tailSummandsAbs`, `stepFragX`, `stepFragY`, `stepFragA`.
* Section 6 (`main.tex:175-193`, `\label{cond1}`-`\label{cond4}`): `tsum_stepProb_eq_one`,
  `stepFragX_le_stepFragY`, `stepFragX_non_singularity`, `stepFragA_holder_bound`.
* Section 8 (`main.tex:235-258`):
  `conjRieszPotentialPartial_sub_first_ae_eq`, `setIntegral_tailSummandsAbs_rpow_le`,
  `rpow_add_le_three_summands`, `setIntegral_add_rpow_le_three_summands`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter Function
open scoped ENNReal NNReal Topology MeasureTheory

namespace Papers.arxiv_2212_12080

/-! ### Section 5: Conditional subspaces and filtration shift -/

section ConditionalSubspace

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Conditional probability measure `(P a)⁻¹ • P.comap Subtype.val` on `↥a` (`main.tex:141`). -/
@[expose] noncomputable def condMeasure (P : Measure Ω) (a : Set Ω) : Measure ↥a :=
  (P a)⁻¹ • P.comap Subtype.val

/-- Shifted filtration `n ↦ (ℱ (n + 1)).comap Subtype.val` on `↥a` (`main.tex:141, 156`). -/
@[expose] def condFiltration (ℱ : Filtration ℕ mΩ) (a : Set Ω) :
    Filtration ℕ (inferInstance : MeasurableSpace ↥a) where
  seq n := (ℱ (n + 1)).comap (Subtype.val : ↥a → Ω)
  mono' _ _ hij := MeasurableSpace.comap_mono (ℱ.mono (Nat.add_le_add_right hij 1))
  le' n := MeasurableSpace.comap_mono (ℱ.le (n + 1))

theorem condMeasure_def (P : Measure Ω) (a : Set Ω) :
    condMeasure P a = (P a)⁻¹ • P.comap Subtype.val := rfl

@[simp]
theorem condFiltration_apply (ℱ : Filtration ℕ mΩ) (a : Set Ω) (n : ℕ) :
    condFiltration ℱ a n = (ℱ (n + 1)).comap (Subtype.val : ↥a → Ω) := rfl

theorem condMeasure_apply {P : Measure Ω} {a : Set Ω} (ha : MeasurableSet a) (s : Set ↥a) :
    condMeasure P a s = (P a)⁻¹ * P (Subtype.val '' s) := by
  rw [condMeasure_def, smul_apply, smul_eq_mul, (MeasurableEmbedding.subtype_coe ha).comap_apply]

theorem condMeasure_real_apply {P : Measure Ω} {a : Set Ω} (ha : MeasurableSet a) (s : Set ↥a) :
    (condMeasure P a).real s = P.real (Subtype.val '' s) / P.real a := by
  rw [Measure.real, condMeasure_apply ha s, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]
  rfl

/-- `condMeasure P a` is a probability measure whenever `0 < P a < ∞`. -/
theorem isProbabilityMeasure_condMeasure {P : Measure Ω} {a : Set Ω}
    (ha : MeasurableSet a) (hpos : 0 < P a) (hne_top : P a ≠ ∞) :
    IsProbabilityMeasure (condMeasure P a) where
  measure_univ := by
    rw [condMeasure_apply ha Set.univ, Set.image_univ, Subtype.range_val]
    exact ENNReal.inv_mul_cancel hpos.ne' hne_top

private lemma ae_subtype_of_ae {P : Measure Ω} {a : Set Ω} (ha : MeasurableSet a)
    {Q : Ω → Prop} (hQ : ∀ᵐ ω ∂P, Q ω) : ∀ᵐ x ∂(condMeasure P a), Q x.1 := by
  rw [ae_iff] at hQ ⊢; rw [condMeasure_apply ha]
  have hsub : Subtype.val '' {x : ↥a | ¬ Q x.1} ⊆ {ω : Ω | ¬ Q ω} := by
    rintro _ ⟨x, hx, rfl⟩; exact hx
  rw [measure_mono_null hsub hQ, mul_zero]

private lemma integrable_comp_val_condMeasure {P : Measure Ω} {a : Set Ω}
    (ha : MeasurableSet a) (hpos : 0 < P a) {h : Ω → ℝ} (hh : Integrable h P) :
    Integrable (fun x : ↥a ↦ h x.1) (condMeasure P a) := by
  have hemb := MeasurableEmbedding.subtype_coe ha
  have hcomap : Integrable (fun x : ↥a ↦ h x.1) (P.comap Subtype.val) := by
    change Integrable (h ∘ (Subtype.val : ↥a → Ω)) (P.comap Subtype.val)
    rw [← hemb.integrable_map_iff, hemb.map_comap]; exact hh.integrableOn
  rw [condMeasure_def]; exact hcomap.smul_measure (ENNReal.inv_ne_top.mpr hpos.ne')

private lemma setIntegral_comp_val_condMeasure {P : Measure Ω} {a : Set Ω}
    (ha : MeasurableSet a) {S : Set Ω} (hS : MeasurableSet S) (g : Ω → ℝ) :
    ∫ x : ↥a in (Subtype.val : ↥a → Ω) ⁻¹' S, g x.1 ∂(condMeasure P a) =
      (P.real a)⁻¹ * ∫ ω in S ∩ a, g ω ∂P := by
  have hemb := MeasurableEmbedding.subtype_coe ha
  rw [condMeasure_def, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_inv,
    ← integral_indicator (hemb.measurable hS)]
  have hcomp : ((Subtype.val : ↥a → Ω) ⁻¹' S).indicator (fun x : ↥a ↦ g x.1) =
      fun x : ↥a ↦ S.indicator g x.1 := by ext x; by_cases hx : x.1 ∈ S <;> simp [hx]
  rw [hcomp, ← hemb.integral_map, hemb.map_comap, integral_indicator hS,
    Measure.restrict_restrict hS, Subtype.range_val]; rfl

/-- The shifted filtration `condFiltration ℱ (atomOf (ℱ 1) ω₀)` is atomic (`main.tex:141, 156`). -/
theorem isAtomicFiltration_condFiltration {ℱ : Filtration ℕ mΩ} (hℱ : IsAtomicFiltration ℱ)
    (ω₀ : Ω) : IsAtomicFiltration (condFiltration ℱ (atomOf (ℱ 1) ω₀)) where
  zero_eq_bot := by
    set a := atomOf (ℱ 1) ω₀
    refine le_antisymm (fun s hs ↦ ?_) bot_le
    rcases hs with ⟨t, ht, rfl⟩
    by_cases hω : ω₀ ∈ t
    · have huniv : (Subtype.val : ↥a → Ω) ⁻¹' t = Set.univ := by
        ext x; simp [(atomOf_subset_of_measurableSet ht hω) x.2]
      rw [huniv]; exact @MeasurableSet.univ ↥a ⊥
    · have hemp : (Subtype.val : ↥a → Ω) ⁻¹' t = ∅ := by
        ext x; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        exact (atomOf_subset_of_measurableSet ht.compl hω) x.2
      rw [hemp]; exact @MeasurableSet.empty ↥a ⊥
  atomic n := by
    obtain ⟨b, _, hdisj, huniv, hgen⟩ := exists_partition_of_isAtomicSubalgebra (hℱ.atomic (n + 1))
    refine ⟨fun j ↦ Subtype.val ⁻¹' (b j), fun i j hij ↦ (hdisj hij).preimage Subtype.val, ?_, ?_⟩
    · rw [← Set.preimage_iUnion, huniv, Set.preimage_univ]
    · have hrange : Set.range (fun j ↦ (Subtype.val : ↥(atomOf (ℱ 1) ω₀) → Ω) ⁻¹' (b j)) =
          (Set.preimage Subtype.val) '' Set.range b := by ext s; simp
      rw [condFiltration_apply, hgen, MeasurableSpace.comap_generateFrom, hrange]
  separates x₁ x₂ hne := by
    obtain ⟨m, s, hs, hx₁, hx₂⟩ := hℱ.separates x₁.1 x₂.1 (Subtype.coe_ne_coe.mpr hne)
    refine ⟨m, Subtype.val ⁻¹' s, ⟨s, ℱ.mono (Nat.le_succ m) s hs, rfl⟩, hx₁, hx₂⟩

/-- Image of a canonical atom in `condFiltration ℱ (atomOf (ℱ 1) ω₀) n` under `Subtype.val`. -/
theorem atomOf_condFiltration_image {ℱ : Filtration ℕ mΩ} (hℱ : IsAtomicFiltration ℱ)
    (ω₀ : Ω) (n : ℕ) (x : ↥(atomOf (ℱ 1) ω₀)) :
    Subtype.val '' atomOf (condFiltration ℱ (atomOf (ℱ 1) ω₀) n) x = atomOf (ℱ (n + 1)) x.1 := by
  obtain ⟨b, _, hdisj, huniv, hgen⟩ := exists_partition_of_isAtomicSubalgebra (hℱ.atomic (n + 1))
  obtain ⟨j, hj⟩ := exists_atom_mem_of_partition huniv x.1
  have hrange :
      Set.range (fun k ↦ (Subtype.val : ↥(atomOf (ℱ 1) ω₀) → Ω) ⁻¹' (b k)) =
        (Set.preimage Subtype.val) '' Set.range b := by ext s; simp
  have hgen' : condFiltration ℱ (atomOf (ℱ 1) ω₀) n =
      MeasurableSpace.generateFrom
        (Set.range fun k ↦ (Subtype.val : ↥(atomOf (ℱ 1) ω₀) → Ω) ⁻¹' (b k)) := by
    rw [condFiltration_apply, hgen, MeasurableSpace.comap_generateFrom, hrange]
  rw [atomOf_eq_of_mem (fun i k hik ↦ (hdisj hik).preimage Subtype.val) hgen' hj,
    atomOf_eq_of_mem hdisj hgen hj]
  have hsub_a : atomOf (ℱ (n + 1)) x.1 ⊆ atomOf (ℱ 1) ω₀ := by
    have h1 := atomOf_mono (ℱ.mono (Nat.le_add_left 1 n)) x.1
    rwa [atomOf_eq_of_mem_atomOf (hℱ.atomic 1) x.2] at h1
  rw [atomOf_eq_of_mem hdisj hgen hj] at hsub_a
  ext ω
  simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hω⟩ ↦ hω, fun hω ↦ ⟨hsub_a hω, hω⟩⟩

/-- Atom-weight scaling on a step-1 atom (`main.tex:242`). -/
theorem atomWeight_condFiltration {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    (hℱ : IsAtomicFiltration ℱ) (ω₀ : Ω) (n : ℕ) (x : ↥(atomOf (ℱ 1) ω₀)) :
    atomWeight (condFiltration ℱ (atomOf (ℱ 1) ω₀) n)
      (condMeasure P (atomOf (ℱ 1) ω₀)) x =
      atomWeight (ℱ (n + 1)) P x.1 / P.real (atomOf (ℱ 1) ω₀) := by
  have ha : MeasurableSet[mΩ] (atomOf (ℱ 1) ω₀) :=
    (ℱ.le 1) _ (measurableSet_atomOf (hℱ.atomic 1) ω₀)
  rw [atomWeight_def, atomWeight_def, condMeasure_real_apply ha,
    atomOf_condFiltration_image hℱ ω₀ n x]

/-- Conditional expectation restriction on a positive-measure step-1 atom (`main.tex:242`). -/
theorem condExpOp_condFiltration_ae_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} (hℱ : IsAtomicFiltration ℱ) (ω₀ : Ω)
    (hpos : 0 < P (atomOf (ℱ 1) ω₀)) (n : ℕ) {h : Ω → ℝ} (hh : Integrable h P) :
    condExpOp (condMeasure P (atomOf (ℱ 1) ω₀)) (condFiltration ℱ (atomOf (ℱ 1) ω₀)) n
      (fun x : ↥(atomOf (ℱ 1) ω₀) ↦ h x.1) =ᵐ[condMeasure P (atomOf (ℱ 1) ω₀)]
      fun x : ↥(atomOf (ℱ 1) ω₀) ↦ condExpOp P ℱ (n + 1) h x.1 := by
  set a := atomOf (ℱ 1) ω₀
  set μ := condMeasure P a
  have ha1 : MeasurableSet[ℱ 1] a := measurableSet_atomOf (hℱ.atomic 1) ω₀
  have ha : MeasurableSet[mΩ] a := (ℱ.le 1) a ha1
  have : IsProbabilityMeasure μ := isProbabilityMeasure_condMeasure ha hpos (measure_ne_top P a)
  have hint : Integrable (fun x : ↥a ↦ h x.1) μ := integrable_comp_val_condMeasure ha hpos hh
  have hint' : Integrable (fun x : ↥a ↦ condExpOp P ℱ (n + 1) h x.1) μ :=
    integrable_comp_val_condMeasure ha hpos (integrable_condExpOp (n + 1) h)
  have hsm : StronglyMeasurable[condFiltration ℱ a n] (fun x : ↥a ↦ condExpOp P ℱ (n + 1) h x.1) :=
    (stronglyMeasurable_condExpOp (n + 1) h).comp_measurable (comap_measurable Subtype.val)
  have hset : ∀ s : Set ↥a, MeasurableSet[condFiltration ℱ a n] s → μ s < ∞ →
      ∫ x in s, (fun y : ↥a ↦ condExpOp P ℱ (n + 1) h y.1) x ∂μ = ∫ x in s, h x.1 ∂μ := by
    rintro s ⟨S, hS, rfl⟩ _
    have hSm : MeasurableSet[mΩ] S := (ℱ.le (n + 1)) S hS
    rw [setIntegral_comp_val_condMeasure ha hSm, setIntegral_comp_val_condMeasure ha hSm]
    congr 1
    exact setIntegral_condExp (ℱ.le (n + 1)) hh (hS.inter (ℱ.mono (Nat.le_add_left 1 n) a ha1))
  exact (ae_eq_condExp_of_forall_setIntegral_eq ((condFiltration ℱ a).le n) hint
    (fun _ _ _ ↦ hint'.integrableOn) hset hsm.aestronglyMeasurable).symm

/-- Step-shift identity on a positive-measure step-1 atom (`main.tex:242-244`). -/
theorem conjRieszPotentialPartial_sub_first_ae_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} (hℱ : IsAtomicFiltration ℱ) (ω₀ : Ω)
    (hpos : 0 < P (atomOf (ℱ 1) ω₀)) {p : ℝ} (hp : 1 < p) (N : ℕ)
    {F : Ω → ℝ} (hF : Integrable F P) :
    ∀ᵐ x ∂(condMeasure P (atomOf (ℱ 1) ω₀)),
      conjRieszPotentialPartial ℱ P ((p - 1) / p) (N + 1) F x.1 -
        conjRieszPotentialTerm ℱ P ((p - 1) / p) 1 F x.1 =
      (P.real (atomOf (ℱ 1) ω₀)) ^ ((p - 1) / p) *
        conjRieszPotentialPartial (condFiltration ℱ (atomOf (ℱ 1) ω₀))
          (condMeasure P (atomOf (ℱ 1) ω₀)) ((p - 1) / p) N
          (fun y : ↥(atomOf (ℱ 1) ω₀) ↦ condExpOp P ℱ (N + 1) F y.1) x := by
  set a := atomOf (ℱ 1) ω₀
  set μ := condMeasure P a
  set ℱ' := condFiltration ℱ a
  set α := (p - 1) / p
  set G : ↥a → ℝ := fun y ↦ condExpOp P ℱ (N + 1) F y.1
  have hα : 0 ≤ α := div_nonneg (by linarith) (by linarith)
  have ha : MeasurableSet[mΩ] a := (ℱ.le 1) a (measurableSet_atomOf (hℱ.atomic 1) ω₀)
  have hpa_pos : 0 < P.real a := ENNReal.toReal_pos hpos.ne' (measure_ne_top P a)
  have hterm : ∀ n ∈ Finset.Icc 1 N, ∀ᵐ x ∂μ,
      conjRieszPotentialTerm ℱ P α (n + 1) F x.1 =
        (P.real a) ^ α * conjRieszPotentialTerm ℱ' μ α n G x := by
    intro n hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    have htrunc_a := ae_subtype_of_ae (P := P) ha
      (conjRieszPotentialTerm_condExpOp_of_le hℱ hα (Nat.add_le_add_right hnN 1) hF).symm
    have hmul_eq : (fun y : ↥a ↦ atomMulOp ℱ P α (n + 1) (condExpOp P ℱ (N + 1) F) y.1) =
        (P.real a) ^ α • atomMulOp ℱ' μ α n G := by
      ext y; simp only [atomMulOp_def, G, Pi.smul_apply, smul_eq_mul]
      have hw : atomWeight (ℱ (n + 1)) P y.1 = atomWeight (ℱ' n) μ y * P.real a := by
        rw [atomWeight_condFiltration hℱ ω₀ n y, div_mul_cancel₀ _ hpa_pos.ne']
      rw [hw, Real.mul_rpow (atomWeight_nonneg _ _ _) hpa_pos.le]; ring
    have hM_int : Integrable (atomMulOp ℱ P α (n + 1) (condExpOp P ℱ (N + 1) F)) P :=
      atomMulOp_integrable hℱ hα (n + 1) (integrable_condExpOp (N + 1) F)
    have hsm1 : condExpOp μ ℱ' n (fun y : ↥a ↦
        atomMulOp ℱ P α (n + 1) (condExpOp P ℱ (N + 1) F) y.1) =ᵐ[μ]
        fun x ↦ (P.real a) ^ α * condExpOp μ ℱ' n (atomMulOp ℱ' μ α n G) x := by
      rw [hmul_eq, condExpOp_def]; exact condExp_smul ((P.real a) ^ α) (atomMulOp ℱ' μ α n G) (ℱ' n)
    have hsm2 : condExpOp μ ℱ' (n - 1) (fun y : ↥a ↦
        atomMulOp ℱ P α (n + 1) (condExpOp P ℱ (N + 1) F) y.1) =ᵐ[μ]
        fun x ↦ (P.real a) ^ α * condExpOp μ ℱ' (n - 1) (atomMulOp ℱ' μ α n G) x := by
      rw [hmul_eq, condExpOp_def]
      exact condExp_smul ((P.real a) ^ α) (atomMulOp ℱ' μ α n G) (ℱ' (n - 1))
    filter_upwards [htrunc_a, condExpOp_condFiltration_ae_eq hℱ ω₀ hpos n hM_int,
      condExpOp_condFiltration_ae_eq hℱ ω₀ hpos (n - 1) hM_int, hsm1, hsm2] with x ht h1 h2 hs1 hs2
    rw [ht]
    simp only [conjRieszPotentialTerm_def, Pi.sub_apply, Nat.add_sub_cancel] at h1 h2 hs1 hs2 ⊢
    rw [Nat.sub_add_cancel hn1] at h2; rw [← h1, ← h2, hs1, hs2]; ring
  filter_upwards [(Filter.eventually_all_finset (Finset.Icc 1 N)).mpr hterm] with x hx
  have hsplit :
      conjRieszPotentialPartial ℱ P α (N + 1) F x.1 - conjRieszPotentialTerm ℱ P α 1 F x.1 =
        ∑ n ∈ Finset.Icc 1 N, conjRieszPotentialTerm ℱ P α (n + 1) F x.1 := by
    simp only [conjRieszPotentialPartial_def]
    have hIcc : Finset.Icc 1 (N + 1) = insert 1 (Finset.Icc 2 (N + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), add_sub_cancel_left]
    have hshift : Finset.Icc 2 (N + 1) = (Finset.Icc 1 N).image (fun n ↦ n + 1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_image]
      exact ⟨fun ⟨h2, hN⟩ ↦ ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩,
        fun ⟨n, ⟨h1, hN⟩, _⟩ ↦ ⟨by omega, by omega⟩⟩
    rw [hshift, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
  rw [hsplit, Finset.sum_congr rfl hx, conjRieszPotentialPartial_def, Finset.mul_sum]

end ConditionalSubspace

/-! ### Section 5: Single-step model quantities -/

section SingleStepDefs

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Probability `p_j = P.real (a j)` of the `j`-th atom of `ℱ 1` (`main.tex:154`). -/
@[expose] noncomputable def stepProb (P : Measure Ω) (a : ℕ → Set Ω) (j : ℕ) : ℝ := P.real (a j)

/-- Mean value `\bar{f} = ∫ ω, F ω ∂P` of `F` at step `0` (`main.tex:160`). -/
@[expose] noncomputable def stepMean (P : Measure Ω) (F : Ω → ℝ) : ℝ := ∫ ω, F ω ∂P

/-- Value `f_j` of `F_1 = E_1 F` on the `j`-th atom `a j` (`main.tex:158`). -/
@[expose] noncomputable def stepAtomVal (P : Measure Ω) (a : ℕ → Set Ω) (F : Ω → ℝ) (j : ℕ) : ℝ :=
  if P.real (a j) = 0 then 0 else (P.real (a j))⁻¹ * ∫ ω in a j, F ω ∂P

/-- Magnitude `A = |(E_1 - E_0) M_1 F_1|` of the first summand (`main.tex:162`). -/
@[expose] noncomputable def firstSummandAbs (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (α : ℝ)
    (F : Ω → ℝ) (ω : Ω) : ℝ := |conjRieszPotentialTerm ℱ P α 1 F ω|

/-- Magnitude `B = |∑_{n=2}^{N+1} (E_n - E_{n-1}) M_n F_n|` of the tail (`main.tex:164`). -/
@[expose] noncomputable def tailSummandsAbs (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (α : ℝ)
    (N : ℕ) (F : Ω → ℝ) (ω : Ω) : ℝ :=
  |conjRieszPotentialPartial ℱ P α (N + 1) F ω - conjRieszPotentialTerm ℱ P α 1 F ω|

/-- Fragment `x_j = p_j max(|\bar{f}|, |f_j|)` (`main.tex:166`). -/
@[expose] noncomputable def stepFragX (P : Measure Ω) (a : ℕ → Set Ω) (F : Ω → ℝ) (j : ℕ) : ℝ :=
  stepProb P a j * max (|stepMean P F|) (|stepAtomVal P a F j|)

/-- Fragment `y_j = ∫_{a_j} F_{N+1}^* dP` (`main.tex:168`). -/
@[expose] noncomputable def stepFragY (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (a : ℕ → Set Ω)
    (F : Ω → ℝ) (N j : ℕ) : ℝ := ∫ ω in a j, martingaleMaxPartial P ℱ F (N + 1) ω ∂P

/-- Pseudofragment `A_j = p_j^{1/p} A|_{a_j}` (`main.tex:170, 192`). -/
@[expose] noncomputable def stepFragA (P : Measure Ω) (a : ℕ → Set Ω)
    (p : ℝ) (F : Ω → ℝ) (j : ℕ) : ℝ :=
  (stepProb P a j) ^ (1 / p) *
    |stepAtomVal P a F j * (stepProb P a j) ^ ((p - 1) / p) * (1 - stepProb P a j) -
      ∑' k, if k ≠ j then stepAtomVal P a F k * (stepProb P a k) ^ (1 + (p - 1) / p) else 0|

theorem stepProb_def (P : Measure Ω) (a : ℕ → Set Ω) (j : ℕ) : stepProb P a j = P.real (a j) := rfl
theorem stepMean_def (P : Measure Ω) (F : Ω → ℝ) : stepMean P F = ∫ ω, F ω ∂P := rfl
theorem stepAtomVal_def (P : Measure Ω) (a : ℕ → Set Ω) (F : Ω → ℝ) (j : ℕ) :
    stepAtomVal P a F j = if P.real (a j) = 0 then 0 else (P.real (a j))⁻¹ * ∫ ω in a j, F ω ∂P :=
  rfl
theorem firstSummandAbs_def (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (α : ℝ) (F : Ω → ℝ) (ω : Ω) :
    firstSummandAbs ℱ P α F ω = |conjRieszPotentialTerm ℱ P α 1 F ω| := rfl
theorem tailSummandsAbs_def (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (α : ℝ)
    (N : ℕ) (F : Ω → ℝ) (ω : Ω) :
    tailSummandsAbs ℱ P α N F ω =
      |conjRieszPotentialPartial ℱ P α (N + 1) F ω - conjRieszPotentialTerm ℱ P α 1 F ω| := rfl
theorem stepFragX_def (P : Measure Ω) (a : ℕ → Set Ω) (F : Ω → ℝ) (j : ℕ) :
    stepFragX P a F j = stepProb P a j * max (|stepMean P F|) (|stepAtomVal P a F j|) := rfl
theorem stepFragY_def (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (a : ℕ → Set Ω)
    (F : Ω → ℝ) (N j : ℕ) :
    stepFragY P ℱ a F N j = ∫ ω in a j, martingaleMaxPartial P ℱ F (N + 1) ω ∂P := rfl
theorem stepFragA_def (P : Measure Ω) (a : ℕ → Set Ω) (p : ℝ) (F : Ω → ℝ) (j : ℕ) :
    stepFragA P a p F j = (stepProb P a j) ^ (1 / p) *
      |stepAtomVal P a F j * (stepProb P a j) ^ ((p - 1) / p) * (1 - stepProb P a j) -
        ∑' k, if k ≠ j then stepAtomVal P a F k * (stepProb P a k) ^ (1 + (p - 1) / p) else 0| :=
  rfl

theorem stepProb_nonneg (P : Measure Ω) (a : ℕ → Set Ω) (j : ℕ) : 0 ≤ stepProb P a j :=
  MeasureTheory.measureReal_nonneg

theorem stepProb_le_one (P : Measure Ω) [IsProbabilityMeasure P] (a : ℕ → Set Ω) (j : ℕ) :
    stepProb P a j ≤ 1 :=
  (measureReal_mono (Set.subset_univ (a j)) (measure_ne_top P Set.univ)).trans_eq
    (@probReal_univ Ω mΩ P _)

theorem stepFragX_nonneg (P : Measure Ω) (a : ℕ → Set Ω) (F : Ω → ℝ) (j : ℕ) :
    0 ≤ stepFragX P a F j :=
  mul_nonneg (stepProb_nonneg P a j) (le_max_of_le_left (abs_nonneg _))

theorem stepFragY_nonneg (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (a : ℕ → Set Ω)
    (F : Ω → ℝ) (N j : ℕ) : 0 ≤ stepFragY P ℱ a F N j :=
  setIntegral_nonneg_of_ae
    (Eventually.of_forall fun ω ↦ martingaleMaxPartial_nonneg P ℱ F (N + 1) ω)

theorem stepFragA_nonneg (P : Measure Ω) (a : ℕ → Set Ω) (p : ℝ) (F : Ω → ℝ) (j : ℕ) :
    0 ≤ stepFragA P a p F j :=
  mul_nonneg (Real.rpow_nonneg (stepProb_nonneg P a j) _) (abs_nonneg _)

/-- Condition 1 (`\eqref{cond1}`, `main.tex:90, 176`): `∑' j, p_j = 1`. -/
theorem tsum_stepProb_eq_one (P : Measure Ω) [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {a : ℕ → Set Ω} (hdisj : Pairwise (Disjoint on a)) (huniv : ⋃ j, a j = Set.univ)
    (hgen : ℱ 1 = MeasurableSpace.generateFrom (Set.range a)) : ∑' j, stepProb P a j = 1 :=
  tsum_atom_measure_eq_one (ℱ.le 1)
    (fun j ↦ hgen ▸ MeasurableSpace.measurableSet_generateFrom ⟨j, rfl⟩) hdisj huniv P

theorem summable_stepProb (P : Measure Ω) [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {a : ℕ → Set Ω} (hdisj : Pairwise (Disjoint on a)) (huniv : ⋃ j, a j = Set.univ)
    (hgen : ℱ 1 = MeasurableSpace.generateFrom (Set.range a)) : Summable (stepProb P a) :=
  (hasSum_atom_measure_eq_one (ℱ.le 1)
    (fun j ↦ hgen ▸ MeasurableSpace.measurableSet_generateFrom ⟨j, rfl⟩) hdisj huniv P).summable

theorem tsum_stepProb_ne_eq_one_sub (P : Measure Ω) [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {a : ℕ → Set Ω} (hdisj : Pairwise (Disjoint on a)) (huniv : ⋃ j, a j = Set.univ)
    (hgen : ℱ 1 = MeasurableSpace.generateFrom (Set.range a)) (j : ℕ) :
    (∑' k, if k ≠ j then stepProb P a k else 0) = 1 - stepProb P a j := by
  have hsum := (summable_stepProb P (ℱ := ℱ) hdisj huniv hgen).tsum_eq_add_tsum_ite j
  simp_rw [ne_eq, ite_not] at hsum ⊢
  rw [tsum_stepProb_eq_one P (ℱ := ℱ) hdisj huniv hgen] at hsum; linarith

theorem stepProb_mul_stepAtomVal (P : Measure Ω) [IsProbabilityMeasure P] (a : ℕ → Set Ω)
    (F : Ω → ℝ) (j : ℕ) : stepProb P a j * stepAtomVal P a F j = ∫ ω in a j, F ω ∂P := by
  rw [stepProb_def, stepAtomVal_def]; split_ifs with hp0
  · rw [hp0, zero_mul, setIntegral_measure_zero _
      ((ENNReal.toReal_eq_zero_iff (x := P (a j))).mp hp0 |>.resolve_right
        (measure_ne_top P (a j)))]
  · rw [← mul_assoc, mul_inv_cancel₀ hp0, one_mul]

theorem summable_stepProb_mul_stepAtomVal (P : Measure Ω) [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {a : ℕ → Set Ω} (hdisj : Pairwise (Disjoint on a))
    (huniv : ⋃ j, a j = Set.univ) (hgen : ℱ 1 = MeasurableSpace.generateFrom (Set.range a))
    {F : Ω → ℝ} (hF : Integrable F P) :
    Summable (fun k ↦ stepProb P a k * stepAtomVal P a F k) := by
  simp_rw [stepProb_mul_stepAtomVal]
  exact (hasSum_integral_iUnion
    (fun k ↦ (ℱ.le 1) _ (hgen ▸ MeasurableSpace.measurableSet_generateFrom ⟨k, rfl⟩))
    hdisj (huniv ▸ hF.integrableOn)).summable

theorem tsum_stepProb_mul_stepAtomVal (P : Measure Ω) [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {a : ℕ → Set Ω} (hdisj : Pairwise (Disjoint on a))
    (huniv : ⋃ j, a j = Set.univ) (hgen : ℱ 1 = MeasurableSpace.generateFrom (Set.range a))
    {F : Ω → ℝ} (hF : Integrable F P) :
    ∑' k, stepProb P a k * stepAtomVal P a F k = stepMean P F := by
  simp_rw [stepProb_mul_stepAtomVal]
  rw [stepMean_def, integral_eq_tsum_atoms (ℱ.le 1)
    (fun k ↦ hgen ▸ MeasurableSpace.measurableSet_generateFrom ⟨k, rfl⟩) hdisj huniv hF]

theorem summable_stepFragX (P : Measure Ω) [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {a : ℕ → Set Ω} (hdisj : Pairwise (Disjoint on a)) (huniv : ⋃ j, a j = Set.univ)
    (hgen : ℱ 1 = MeasurableSpace.generateFrom (Set.range a))
    {F : Ω → ℝ} (hF : Integrable F P) : Summable (stepFragX P a F) := by
  have ha_meas : ∀ k, MeasurableSet[mΩ] (a k) := fun k ↦
    (ℱ.le 1) _ (hgen ▸ MeasurableSpace.measurableSet_generateFrom ⟨k, rfl⟩)
  have hsum_abs : Summable (fun k ↦ ∫ ω in a k, |F ω| ∂P) :=
    (hasSum_integral_iUnion ha_meas hdisj (huniv ▸ hF.norm.integrableOn)).summable
  have hsum_mean := (summable_stepProb P (ℱ := ℱ) hdisj huniv hgen).mul_right (|stepMean P F|)
  refine Summable.of_nonneg_of_le (stepFragX_nonneg P a F) (fun k ↦ ?_) (hsum_mean.add hsum_abs)
  rw [stepFragX_def]
  calc
    stepProb P a k * max (|stepMean P F|) (|stepAtomVal P a F k|)
      ≤ stepProb P a k * (|stepMean P F| + |stepAtomVal P a F k|) :=
        mul_le_mul_of_nonneg_left (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
          (stepProb_nonneg P a k)
    _ = stepProb P a k * |stepMean P F| + |∫ ω in a k, F ω ∂P| := by
        rw [mul_add, ← stepProb_mul_stepAtomVal, abs_mul, abs_of_nonneg (stepProb_nonneg P a k)]
    _ ≤ stepProb P a k * |stepMean P F| + ∫ ω in a k, |F ω| ∂P := by
        gcongr; simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm F

private lemma integral_atomMulOp_one_set (P : Measure Ω) [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {a : ℕ → Set Ω} (hdisj : Pairwise (Disjoint on a))
    (hgen : ℱ 1 = MeasurableSpace.generateFrom (Set.range a))
    {α : ℝ} (hα : 0 < α) (F : Ω → ℝ) (k : ℕ) :
    ∫ ω in a k, atomMulOp ℱ P α 1 F ω ∂P = stepAtomVal P a F k * (stepProb P a k) ^ (1 + α) := by
  have ha : MeasurableSet[mΩ] (a k) :=
    (ℱ.le 1) _ (hgen ▸ MeasurableSpace.measurableSet_generateFrom ⟨k, rfl⟩)
  by_cases hp0 : stepProb P a k = 0
  · rw [setIntegral_measure_zero _
      ((ENNReal.toReal_eq_zero_iff (x := P (a k))).mp hp0 |>.resolve_right
        (measure_ne_top P (a k))), hp0, Real.zero_rpow (by linarith), mul_zero]
  · have hpos : 0 < stepProb P a k := lt_of_le_of_ne (stepProb_nonneg P a k) (Ne.symm hp0)
    have hcongr : Set.EqOn (atomMulOp ℱ P α 1 F) (fun ω ↦ (stepProb P a k) ^ α * F ω) (a k) := by
      intro ω hω; rw [atomMulOp_def, atomWeight_def, atomOf_eq_of_mem hdisj hgen hω, stepProb_def]
    rw [setIntegral_congr_fun ha hcongr, integral_const_mul,
      ← stepProb_mul_stepAtomVal P a F k, Real.rpow_add hpos, Real.rpow_one]; ring

private lemma summable_stepAtomVal_mul_rpow (P : Measure Ω) [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} (hℱ : IsAtomicFiltration ℱ)
    {a : ℕ → Set Ω} (hdisj : Pairwise (Disjoint on a)) (huniv : ⋃ j, a j = Set.univ)
    (hgen : ℱ 1 = MeasurableSpace.generateFrom (Set.range a))
    {α : ℝ} (hα : 0 < α) {F : Ω → ℝ} (hF : Integrable F P) :
    Summable (fun k ↦ stepAtomVal P a F k * (stepProb P a k) ^ (1 + α)) := by
  simp_rw [← integral_atomMulOp_one_set P hdisj hgen hα F]
  exact (hasSum_integral_iUnion
    (fun k ↦ (ℱ.le 1) _ (hgen ▸ MeasurableSpace.measurableSet_generateFrom ⟨k, rfl⟩))
    hdisj (huniv ▸ (atomMulOp_integrable hℱ hα.le 1 hF).integrableOn)).summable

private lemma firstSummandAbs_ae_eq_on_atom {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} (hℱ : IsAtomicFiltration ℱ)
    {a : ℕ → Set Ω} (hdisj : Pairwise (Disjoint on a)) (huniv : ⋃ j, a j = Set.univ)
    (hgen : ℱ 1 = MeasurableSpace.generateFrom (Set.range a))
    {p : ℝ} (hp : 1 < p) {F : Ω → ℝ} (hF : Integrable F P) {j : ℕ}
    (hpos : 0 < stepProb P a j) :
    ∀ᵐ ω ∂P, ω ∈ a j →
      firstSummandAbs ℱ P ((p - 1) / p) F ω =
        |stepAtomVal P a F j * (stepProb P a j) ^ ((p - 1) / p) * (1 - stepProb P a j) -
          ∑' k, if k ≠ j then
            stepAtomVal P a F k * (stepProb P a k) ^ (1 + (p - 1) / p) else 0| := by
  set α := (p - 1) / p
  have hα : 0 < α := div_pos (by linarith) (by linarith)
  have hM : Integrable (atomMulOp ℱ P α 1 F) P := atomMulOp_integrable hℱ hα.le 1 hF
  obtain ⟨ω₀, hω₀⟩ := MeasureTheory.nonempty_of_measure_ne_zero
    ((ENNReal.toReal_pos_iff.mp hpos).1).ne'
  have hatom : atomOf (ℱ 1) ω₀ = a j := atomOf_eq_of_mem hdisj hgen hω₀
  have hE1 := condExp_ae_eq_setAverage_on_atom (hℱ.atomic 1) (ℱ.le 1) P hM ω₀ (hatom ▸ hpos)
  rw [hatom] at hE1
  have hE0 : condExpOp P ℱ 0 (atomMulOp ℱ P α 1 F) =ᵐ[P]
      fun _ ↦ ∫ x, atomMulOp ℱ P α 1 F x ∂P := by
    rw [condExpOp_def, hℱ.zero_eq_bot]; exact EventuallyEq.of_eq (condExp_bot (μ := P) _)
  have hint_tot : ∫ x, atomMulOp ℱ P α 1 F x ∂P =
      ∑' k, stepAtomVal P a F k * (stepProb P a k) ^ (1 + α) := by
    rw [integral_eq_tsum_atoms (ℱ.le 1)
      (fun k ↦ hgen ▸ MeasurableSpace.measurableSet_generateFrom ⟨k, rfl⟩) hdisj huniv hM]
    simp_rw [integral_atomMulOp_one_set P hdisj hgen hα F]
  have hsum_split :=
    (summable_stepAtomVal_mul_rpow P hℱ hdisj huniv hgen hα hF).tsum_eq_add_tsum_ite j
  simp_rw [ne_eq, ite_not]
  filter_upwards [hE1, hE0] with ω h1 h0 hω
  rw [firstSummandAbs_def, conjRieszPotentialTerm_def, Nat.sub_self, Pi.sub_apply,
    condExpOp_def, h1 hω, h0, hint_tot, hsum_split,
    integral_atomMulOp_one_set P hdisj hgen hα F j]
  have hpow : (stepProb P a j) ^ (1 + α) = (stepProb P a j) ^ α * stepProb P a j := by
    rw [Real.rpow_add hpos, Real.rpow_one]; ring
  rw [hpow, ← stepProb_def]
  have hinv : (stepProb P a j)⁻¹ * (stepAtomVal P a F j * ((stepProb P a j) ^ α * stepProb P a j)) =
      stepAtomVal P a F j * (stepProb P a j) ^ α := by field_simp [hpos.ne']
  rw [hinv]; congr 1; ring

/-- Identity `∫_{a_j} A^p dP = A_j^p` (`main.tex:142, 170, 192`). -/
theorem setIntegral_firstSummandAbs_rpow_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} (hℱ : IsAtomicFiltration ℱ)
    {a : ℕ → Set Ω} (hdisj : Pairwise (Disjoint on a)) (huniv : ⋃ j, a j = Set.univ)
    (hgen : ℱ 1 = MeasurableSpace.generateFrom (Set.range a))
    {p : ℝ} (hp : 1 < p) {F : Ω → ℝ} (hF : Integrable F P) (j : ℕ) :
    ∫ ω in a j, firstSummandAbs ℱ P ((p - 1) / p) F ω ^ p ∂P = (stepFragA P a p F j) ^ p := by
  by_cases hp0 : stepProb P a j = 0
  · rw [setIntegral_measure_zero _
      ((ENNReal.toReal_eq_zero_iff (x := P (a j))).mp hp0 |>.resolve_right
        (measure_ne_top P (a j))),
      stepFragA_def, hp0, Real.zero_rpow (one_div_pos.mpr (by linarith : 0 < p)).ne', zero_mul,
      Real.zero_rpow (by linarith)]
  · have hpos : 0 < stepProb P a j := lt_of_le_of_ne (stepProb_nonneg P a j) (Ne.symm hp0)
    have ha : MeasurableSet[mΩ] (a j) :=
      (ℱ.le 1) _ (hgen ▸ MeasurableSpace.measurableSet_generateFrom ⟨j, rfl⟩)
    have hae : ∀ᵐ ω ∂P, ω ∈ a j →
        firstSummandAbs ℱ P ((p - 1) / p) F ω ^ p =
          |stepAtomVal P a F j * (stepProb P a j) ^ ((p - 1) / p) * (1 - stepProb P a j) -
            ∑' k, if k ≠ j then
              stepAtomVal P a F k * (stepProb P a k) ^ (1 + (p - 1) / p) else 0| ^ p := by
      filter_upwards [firstSummandAbs_ae_eq_on_atom hℱ hdisj huniv hgen hp hF hpos] with ω hω hmem
      rw [hω hmem]
    rw [setIntegral_congr_ae ha hae, setIntegral_const, smul_eq_mul, ← stepProb_def,
      stepFragA_def, Real.mul_rpow (Real.rpow_nonneg hpos.le _) (abs_nonneg _),
      ← Real.rpow_mul hpos.le, one_div_mul_cancel (by linarith : p ≠ 0), Real.rpow_one]

end SingleStepDefs

/-! ### Section 6: Verification of the four conditions -/

section ConditionVerification

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℕ mΩ}

private lemma integrable_martingaleMaxPartial
    (ℱ : Filtration ℕ mΩ) (F : Ω → ℝ) (N : ℕ) :
    Integrable (martingaleMaxPartial P ℱ F N) P := by
  induction N with
  | zero =>
    have h0 : martingaleMaxPartial P ℱ F 0 = fun ω ↦ |condExpOp P ℱ 0 F ω| := by
      ext ω; simp [martingaleMaxPartial_def]
    rw [h0]; exact (integrable_condExpOp 0 F).norm
  | succ k ih =>
    have hsucc : martingaleMaxPartial P ℱ F (k + 1) =
        fun ω ↦ max (martingaleMaxPartial P ℱ F k ω) |condExpOp P ℱ (k + 1) F ω| := by
      ext ω; simp [martingaleMaxPartial_def]
    rw [hsucc]; exact ih.sup (integrable_condExpOp (k + 1) F).norm

private lemma summable_ite_ne_of_nonneg {f : ℕ → ℝ} (hf_nn : ∀ k, 0 ≤ f k)
    (hf : Summable f) (j : ℕ) : Summable (fun k ↦ if k ≠ j then f k else 0) :=
  Summable.of_nonneg_of_le (fun k ↦ by by_cases hkj : k = j <;> simp [hkj, hf_nn k])
    (fun k ↦ by
      by_cases hkj : k = j
      · simp [hkj, hf_nn j]
      · simp [hkj]) hf

/-- Condition 2 (`\eqref{cond2}`, `main.tex:91, 176`): `x_j ≤ y_j` for all `j`. -/
theorem stepFragX_le_stepFragY [IsProbabilityMeasure P] (hℱ : IsAtomicFiltration ℱ)
    {a : ℕ → Set Ω} (hdisj : Pairwise (Disjoint on a))
    (hgen : ℱ 1 = MeasurableSpace.generateFrom (Set.range a))
    {F : Ω → ℝ} (hF : Integrable F P) (N j : ℕ) :
    stepFragX P a F j ≤ stepFragY P ℱ a F N j := by
  by_cases hp0 : stepProb P a j = 0
  · rw [stepFragX_def, hp0, zero_mul]; exact stepFragY_nonneg P ℱ a F N j
  · have hpos : 0 < stepProb P a j := lt_of_le_of_ne (stepProb_nonneg P a j) (Ne.symm hp0)
    have ha : MeasurableSet[mΩ] (a j) :=
      (ℱ.le 1) _ (hgen ▸ MeasurableSpace.measurableSet_generateFrom ⟨j, rfl⟩)
    obtain ⟨ω₀, hω₀⟩ := MeasureTheory.nonempty_of_measure_ne_zero
      ((ENNReal.toReal_pos_iff.mp hpos).1).ne'
    have hatom : atomOf (ℱ 1) ω₀ = a j := atomOf_eq_of_mem hdisj hgen hω₀
    have hE1 := condExp_ae_eq_setAverage_on_atom (hℱ.atomic 1) (ℱ.le 1) P hF ω₀ (hatom ▸ hpos)
    rw [hatom] at hE1
    have hE0 : condExpOp P ℱ 0 F =ᵐ[P] fun _ ↦ stepMean P F := by
      rw [condExpOp_def, hℱ.zero_eq_bot, stepMean_def]
      exact EventuallyEq.of_eq (condExp_bot (μ := P) F)
    set m := max (|stepMean P F|) (|stepAtomVal P a F j|)
    have hae : ∀ᵐ ω ∂P.restrict (a j), m ≤ martingaleMaxPartial P ℱ F (N + 1) ω := by
      rw [ae_restrict_iff' ha]
      filter_upwards [hE1, hE0] with ω h1 h0 hω
      refine max_le ?_ ?_
      · rw [← h0]; exact abs_condExpOp_le_martingaleMaxPartial P ℱ F (Nat.zero_le (N + 1)) ω
      · have hval : stepAtomVal P a F j = condExpOp P ℱ 1 F ω := by
          rw [stepProb_def] at hp0
          simp only [stepAtomVal_def, hp0, ↓reduceIte, condExpOp_def, h1 hω]
        rw [hval]; exact abs_condExpOp_le_martingaleMaxPartial P ℱ F (Nat.le_add_left 1 N) ω
    calc
      stepFragX P a F j = ∫ _ in a j, m ∂P := by
        rw [setIntegral_const, smul_eq_mul, stepFragX_def, stepProb_def]
      _ ≤ ∫ ω in a j, martingaleMaxPartial P ℱ F (N + 1) ω ∂P :=
        integral_mono_ae integrableOn_const
          (integrable_martingaleMaxPartial ℱ F (N + 1)).integrableOn hae
      _ = stepFragY P ℱ a F N j := rfl

/-- Condition 3 / Lemma 6.1 (`\eqref{cond3}`, `main.tex:92, 177`):
non-singularity inequality `(1 - p_j) x_j ≤ 2 ∑_{k ≠ j} x_k`. -/
theorem stepFragX_non_singularity [IsProbabilityMeasure P]
    {a : ℕ → Set Ω} (hdisj : Pairwise (Disjoint on a)) (huniv : ⋃ j, a j = Set.univ)
    (hgen : ℱ 1 = MeasurableSpace.generateFrom (Set.range a))
    {F : Ω → ℝ} (hF : Integrable F P) (j : ℕ) :
    (1 - stepProb P a j) * stepFragX P a F j ≤
      2 * ∑' k, if k ≠ j then stepFragX P a F k else 0 := by
  have hsumX := summable_stepFragX P (ℱ := ℱ) hdisj huniv hgen hF
  have hsumX_ite := summable_ite_ne_of_nonneg (stepFragX_nonneg P a F) hsumX j
  by_cases hcase : stepFragX P a F j ≤ 2 * |stepMean P F|
  · have hsumP_ite := summable_ite_ne_of_nonneg (stepProb_nonneg P a)
      (summable_stepProb P (ℱ := ℱ) hdisj huniv hgen) j
    have hsumP_mul : Summable (fun k ↦ if k ≠ j then stepProb P a k * |stepMean P F| else 0) :=
      (hsumP_ite.mul_right (|stepMean P F|)).congr fun k ↦ by split_ifs <;> ring
    calc
      (1 - stepProb P a j) * stepFragX P a F j
        ≤ (1 - stepProb P a j) * (2 * |stepMean P F|) :=
          mul_le_mul_of_nonneg_left hcase (sub_nonneg.mpr (stepProb_le_one P a j))
      _ = 2 * ((∑' k, if k ≠ j then stepProb P a k else 0) * |stepMean P F|) := by
          rw [tsum_stepProb_ne_eq_one_sub P (ℱ := ℱ) hdisj huniv hgen j]; ring
      _ = 2 * ∑' k, if k ≠ j then stepProb P a k * |stepMean P F| else 0 := by
          rw [← hsumP_ite.tsum_mul_right]; congr 1; refine tsum_congr fun k ↦ ?_; split_ifs <;> ring
      _ ≤ 2 * ∑' k, if k ≠ j then stepFragX P a F k else 0 := by
          refine mul_le_mul_of_nonneg_left
            (hsumP_mul.tsum_le_tsum (fun k ↦ ?_) hsumX_ite) (by norm_num)
          split_ifs
          · rw [stepFragX_def]
            exact mul_le_mul_of_nonneg_left (le_max_left _ _) (stepProb_nonneg P a k)
          · exact le_rfl
  · push Not at hcase
    have hmean_lt : stepProb P a j * |stepMean P F| < stepFragX P a F j := by
      calc
        stepProb P a j * |stepMean P F| ≤ 1 * |stepMean P F| :=
          mul_le_mul_of_nonneg_right (stepProb_le_one P a j) (abs_nonneg _)
        _ ≤ 2 * |stepMean P F| := by linarith [abs_nonneg (stepMean P F)]
        _ < stepFragX P a F j := hcase
    have hmax_eq : max (|stepMean P F|) (|stepAtomVal P a F j|) = |stepAtomVal P a F j| := by
      rcases le_total (|stepMean P F|) (|stepAtomVal P a F j|) with hle | hlt
      · exact max_eq_right hle
      · exfalso; rw [stepFragX_def, max_eq_left hlt] at hmean_lt; exact lt_irrefl _ hmean_lt
    have hxj_eq : stepFragX P a F j = |stepProb P a j * stepAtomVal P a F j| := by
      rw [stepFragX_def, hmax_eq, abs_mul, abs_of_nonneg (stepProb_nonneg P a j)]
    have hsum_pf := summable_stepProb_mul_stepAtomVal P (ℱ := ℱ) hdisj huniv hgen hF
    have hsplit : stepProb P a j * stepAtomVal P a F j =
        stepMean P F - ∑' k, if k ≠ j then stepProb P a k * stepAtomVal P a F k else 0 := by
      have h := hsum_pf.tsum_eq_add_tsum_ite j
      simp_rw [ne_eq, ite_not] at h ⊢
      rw [tsum_stepProb_mul_stepAtomVal P (ℱ := ℱ) hdisj huniv hgen hF] at h; linarith
    have habs_sum :
        |∑' k, if k ≠ j then stepProb P a k * stepAtomVal P a F k else 0| ≤
          ∑' k, if k ≠ j then stepFragX P a F k else 0 := by
      have hnorm_sum :
          Summable (fun k ↦ ‖if k ≠ j then stepProb P a k * stepAtomVal P a F k else 0‖) :=
        (summable_ite_ne_of_nonneg (fun _ ↦ norm_nonneg _) hsum_pf.norm j).congr fun k ↦ by
          split_ifs <;> simp
      refine (norm_tsum_le_tsum_norm hnorm_sum).trans
        (hnorm_sum.tsum_le_tsum (fun k ↦ ?_) hsumX_ite)
      split_ifs
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stepProb_nonneg P a k), stepFragX_def]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) (stepProb_nonneg P a k)
      · simp
    have hxj_le : stepFragX P a F j ≤ 2 * ∑' k, if k ≠ j then stepFragX P a F k else 0 := by
      have htri : stepFragX P a F j ≤
          |stepMean P F| + ∑' k, if k ≠ j then stepFragX P a F k else 0 := by
        rw [hxj_eq, hsplit]; exact (abs_sub _ _).trans (add_le_add_right habs_sum _)
      linarith
    calc
      (1 - stepProb P a j) * stepFragX P a F j ≤ 1 * stepFragX P a F j :=
        mul_le_mul_of_nonneg_right
          (by linarith [stepProb_nonneg P a j]) (stepFragX_nonneg P a F j)
      _ ≤ 2 * ∑' k, if k ≠ j then stepFragX P a F k else 0 := by linarith

/-- Condition 4 / Lemma 6.2 (`\eqref{cond4}`, `main.tex:93, 186`): Hölder-type upper bound on
`A_j` in terms of `x_k` and `p_k`. -/
theorem stepFragA_holder_bound [IsProbabilityMeasure P] (hℱ : IsAtomicFiltration ℱ)
    {a : ℕ → Set Ω} (hdisj : Pairwise (Disjoint on a)) (huniv : ⋃ j, a j = Set.univ)
    (hgen : ℱ 1 = MeasurableSpace.generateFrom (Set.range a))
    {p : ℝ} (hp : 1 < p) {F : Ω → ℝ} (hF : Integrable F P) (j : ℕ) :
    stepFragA P a p F j ≤
      stepFragX P a F j * (1 - stepProb P a j) +
        (stepProb P a j) ^ (1 / p) *
          (∑' k, if k ≠ j then (stepFragX P a F k) ^ p else 0) ^ (1 / p) *
          (1 - stepProb P a j) ^ ((p - 1) / p) := by
  by_cases hp0 : stepProb P a j = 0
  · rw [stepFragA_def, hp0, Real.zero_rpow (one_div_pos.mpr (by linarith : 0 < p)).ne', zero_mul,
      stepFragX_def, hp0, zero_mul, zero_mul, zero_mul, zero_mul, zero_add]
  · have hpos : 0 < stepProb P a j := lt_of_le_of_ne (stepProb_nonneg P a j) (Ne.symm hp0)
    set α := (p - 1) / p
    set q := p / (p - 1)
    have hα : 0 < α := div_pos (by linarith) (by linarith)
    have hq_pos : 0 < q := div_pos (by linarith) (by linarith)
    have hp1_ne : p - 1 ≠ 0 := by linarith
    have hp_ne : p ≠ 0 := by linarith
    have hconj : Real.HolderConjugate p q := by
      rw [Real.holderConjugate_iff]; refine ⟨hp, ?_⟩
      dsimp [q]; field_simp [hp1_ne, hp_ne]; ring
    have h1q : 1 / q = α := by dsimp [q, α]; field_simp [hp1_ne, hp_ne]
    have hc_nn : 0 ≤ (stepProb P a j) ^ (1 / p) := Real.rpow_nonneg hpos.le _
    have hsum_d := summable_stepAtomVal_mul_rpow P hℱ hdisj huniv hgen hα hF
    have hsum_X := summable_stepFragX P (ℱ := ℱ) hdisj huniv hgen hF
    have hsum_P := summable_stepProb P (ℱ := ℱ) hdisj huniv hgen
    have hsum_Xp : Summable (fun k ↦ (stepFragX P a F k) ^ p) := by
      refine Summable.of_norm_bounded_eventually hsum_X ?_
      rw [Nat.cofinite_eq_atTop]
      filter_upwards [hsum_X.tendsto_atTop_zero.eventually (Metric.ball_mem_nhds 0 zero_lt_one)]
        with k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (stepFragX_nonneg P a F k)] at hk
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (stepFragX_nonneg P a F k) p)]
      exact Real.rpow_le_self_of_le_one (stepFragX_nonneg P a F k) hk.le hp.le
    set u : ℕ → ℝ := fun k ↦ if k ≠ j then stepFragX P a F k else 0
    set v : ℕ → ℝ := fun k ↦ if k ≠ j then (stepProb P a k) ^ α else 0
    have hu_nn : ∀ k, 0 ≤ u k := fun k ↦ by
      by_cases hkj : k = j <;> simp [u, hkj, stepFragX_nonneg]
    have hv_nn : ∀ k, 0 ≤ v k := fun k ↦ by
      by_cases hkj : k = j <;> simp [v, hkj, Real.rpow_nonneg, stepProb_nonneg]
    have hu_rpow : ∀ k, u k ^ p = if k ≠ j then (stepFragX P a F k) ^ p else 0 := fun k ↦ by
      by_cases hkj : k = j <;> simp [u, hkj, Real.zero_rpow hp_ne]
    have hv_rpow : ∀ k, v k ^ q = if k ≠ j then stepProb P a k else 0 := fun k ↦ by
      by_cases hkj : k = j
      · simp [v, hkj, Real.zero_rpow hq_pos.ne']
      · simp only [v, ne_eq, hkj, not_false_eq_true, ↓reduceIte,
          ← Real.rpow_mul (stepProb_nonneg P a k)]
        have hmul : α * q = 1 := by dsimp [α, q]; field_simp [hp1_ne, hp_ne]
        rw [hmul, Real.rpow_one]
    have hsum_up : Summable (fun k ↦ u k ^ p) := by
      simp_rw [hu_rpow]
      exact summable_ite_ne_of_nonneg
        (fun k ↦ Real.rpow_nonneg (stepFragX_nonneg P a F k) p) hsum_Xp j
    have hsum_vq : Summable (fun k ↦ v k ^ q) := by
      simp_rw [hv_rpow]; exact summable_ite_ne_of_nonneg (stepProb_nonneg P a) hsum_P j
    have hsum_uv : Summable (fun k ↦ u k * v k) :=
      Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hu_nn k) (hv_nn k))
        (fun k ↦ (Real.young_inequality (u k) (v k) hconj).trans_eq
          (by rw [abs_of_nonneg (hu_nn k), abs_of_nonneg (hv_nn k)]))
        ((hsum_up.div_const p).add (hsum_vq.div_const q))
    have hholder : ∑' k, u k * v k ≤ (∑' k, u k ^ p) ^ (1 / p) * (∑' k, v k ^ q) ^ (1 / q) := by
      refine le_of_tendsto_of_tendsto' hsum_uv.hasSum.tendsto_sum_nat
        ((hsum_up.hasSum.tendsto_sum_nat.rpow_const (Or.inr (one_div_pos.mpr (by linarith)).le)).mul
          (hsum_vq.hasSum.tendsto_sum_nat.rpow_const (Or.inr (one_div_pos.mpr hq_pos).le)))
        fun N ↦ ?_
      have hfin := Real.inner_le_Lp_mul_Lq (Finset.range N) u v hconj
      have hpu : (∑ i ∈ Finset.range N, |u i| ^ p) = ∑ i ∈ Finset.range N, u i ^ p :=
        Finset.sum_congr rfl fun i _ ↦ by rw [abs_of_nonneg (hu_nn i)]
      have hqv : (∑ i ∈ Finset.range N, |v i| ^ q) = ∑ i ∈ Finset.range N, v i ^ q :=
        Finset.sum_congr rfl fun i _ ↦ by rw [abs_of_nonneg (hv_nn i)]
      rwa [hpu, hqv] at hfin
    generalize hc_def : (stepProb P a j) ^ (1 / p) = c at hc_nn
    generalize hd_def : (fun k ↦ stepAtomVal P a F k * (stepProb P a k) ^ (1 + α)) = d at hsum_d
    have hsum_cd : Summable (fun k ↦ ‖c * d k‖) :=
      (hsum_d.norm.mul_left c).congr fun k ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc_nn]
    have hsum_tail_norm : Summable (fun k ↦ ‖if k ≠ j then c * d k else 0‖) :=
      (summable_ite_ne_of_nonneg (fun _ ↦ norm_nonneg _) hsum_cd j).congr fun k ↦ by
        by_cases hkj : k = j <;> simp [hkj]
    have hrewrite :
        stepFragA P a p F j =
          |stepAtomVal P a F j * stepProb P a j * (1 - stepProb P a j) -
            ∑' k, if k ≠ j then c * d k else 0| := by
      have hsum_ite : Summable (fun k ↦ if k ≠ j then d k else 0) :=
        Summable.of_norm ((summable_ite_ne_of_nonneg (fun _ ↦ norm_nonneg _) hsum_d.norm j).congr
          fun k ↦ by by_cases hkj : k = j <;> simp [hkj])
      rw [stepFragA_def, hc_def, ← abs_of_nonneg hc_nn, ← abs_mul, mul_sub]
      congr 2
      · have h1p : 1 / p + α = 1 := by dsimp [α]; field_simp [hp_ne]; ring
        calc
          c * (stepAtomVal P a F j * stepProb P a j ^ ((p - 1) / p) * (1 - stepProb P a j))
            = stepAtomVal P a F j * (stepProb P a j ^ (1 / p) * stepProb P a j ^ α) *
                (1 - stepProb P a j) := by rw [← hc_def]; dsimp [α]; ring
          _ = stepAtomVal P a F j * stepProb P a j * (1 - stepProb P a j) := by
              rw [← Real.rpow_add hpos, h1p, Real.rpow_one]
      · have hsum_ite' : Summable (fun k ↦
            if k ≠ j then stepAtomVal P a F k * (stepProb P a k) ^ (1 + α) else 0) := by
          simpa only [← hd_def] using hsum_ite
        rw [← hsum_ite'.tsum_mul_left, abs_of_nonneg hc_nn]
        refine tsum_congr fun k ↦ ?_
        by_cases hkj : k = j
        · simp [hkj]
        · simp only [ne_eq, hkj, not_false_eq_true, ↓reduceIte, ← hd_def]
    have htail_bound :
        |∑' k, if k ≠ j then c * d k else 0| ≤ c * ∑' k, u k * v k := by
      rw [← hsum_uv.tsum_mul_left]
      refine (norm_tsum_le_tsum_norm hsum_tail_norm).trans
        (hsum_tail_norm.tsum_le_tsum (fun k ↦ ?_) (hsum_uv.mul_left c))
      by_cases hkj : k = j
      · simp [hkj, u, v]
      · dsimp [u, v]
        simp only [hkj, not_false_eq_true, ↓reduceIte, ← hd_def, abs_mul, abs_of_nonneg hc_nn]
        refine mul_le_mul_of_nonneg_left ?_ hc_nn
        by_cases hpk0 : stepProb P a k = 0
        · simp [hpk0, Real.zero_rpow (by linarith : (0 : ℝ) < 1 + α).ne', Real.zero_rpow hα.ne']
        · have hpk_pos : 0 < stepProb P a k := lt_of_le_of_ne (stepProb_nonneg P a k) (Ne.symm hpk0)
          rw [abs_of_nonneg (Real.rpow_nonneg hpk_pos.le _), Real.rpow_add hpk_pos, Real.rpow_one]
          calc
            |stepAtomVal P a F k| * (stepProb P a k * (stepProb P a k) ^ α)
              = (stepProb P a k * |stepAtomVal P a F k|) * (stepProb P a k) ^ α := by ring
            _ ≤ stepFragX P a F k * (stepProb P a k) ^ α := by
                refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hpk_pos.le _)
                rw [stepFragX_def]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) hpk_pos.le
    calc
      stepFragA P a p F j
        ≤ |stepAtomVal P a F j * stepProb P a j * (1 - stepProb P a j)| +
            |∑' k, if k ≠ j then c * d k else 0| := hrewrite ▸ abs_sub _ _
      _ ≤ stepFragX P a F j * (1 - stepProb P a j) + c * ∑' k, u k * v k := by
          refine add_le_add ?_ htail_bound
          rw [abs_mul, abs_mul, abs_of_nonneg hpos.le,
            abs_of_nonneg (sub_nonneg.mpr (stepProb_le_one P a j))]
          refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (stepProb_le_one P a j))
          rw [mul_comm, stepFragX_def]
          exact mul_le_mul_of_nonneg_left (le_max_right _ _) hpos.le
      _ ≤ stepFragX P a F j * (1 - stepProb P a j) +
            c * ((∑' k, u k ^ p) ^ (1 / p) * (∑' k, v k ^ q) ^ (1 / q)) := by gcongr
      _ = stepFragX P a F j * (1 - stepProb P a j) +
            c * (∑' k, if k ≠ j then (stepFragX P a F k) ^ p else 0) ^ (1 / p) *
              (1 - stepProb P a j) ^ α := by
          simp_rw [hu_rpow, hv_rpow]
          rw [tsum_stepProb_ne_eq_one_sub P (ℱ := ℱ) hdisj huniv hgen j, h1q, mul_assoc]

end ConditionVerification

/-! ### Section 8: Single-step `L^p` induction estimates -/

section InductionStep

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℕ mΩ}

private lemma memLp_condExp_atomMulOp [IsProbabilityMeasure P] (hℱ : IsAtomicFiltration ℱ)
    {p : ℝ} (hp : 1 < p) {r k : ℕ} (hrk : r ≤ k) {F : Ω → ℝ} (hF : Integrable F P) :
    MemLp (P[atomMulOp ℱ P ((p - 1) / p) k F | ℱ r]) (ENNReal.ofReal p) P := by
  set α := (p - 1) / p
  have hα : 0 ≤ α := div_nonneg (by linarith) (by linarith)
  have hm_le : ℱ r ≤ mΩ := ℱ.le r
  have hM : Integrable (atomMulOp ℱ P α k F) P := atomMulOp_integrable hℱ hα k hF
  have hsm : AEStronglyMeasurable (P[atomMulOp ℱ P α k F | ℱ r]) P :=
    ((stronglyMeasurable_condExp (μ := P) (m := ℱ r) (f := atomMulOp ℱ P α k F)).mono
      hm_le).aestronglyMeasurable
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (by positivity) ENNReal.ofReal_ne_top hsm, ENNReal.toReal_ofReal (by linarith)]
  obtain ⟨b, hb_meas, hdisj, huniv, hgen⟩ := exists_partition_of_isAtomicSubalgebra (hℱ.atomic r)
  rw [lintegral_eq_tsum_atoms hm_le hb_meas hdisj huniv]
  have hterm_le : ∀ i : ℕ,
      ∫⁻ ω in b i, ‖P[atomMulOp ℱ P α k F | ℱ r] ω‖ₑ ^ p ∂P ≤
        ENNReal.ofReal ((∫ x in b i, |F x| ∂P) ^ p) := by
    intro i
    by_cases hp0 : P.real (b i) = 0
    · rw [setLIntegral_measure_zero (b i)
        (fun ω ↦ ‖P[atomMulOp ℱ P α k F | ℱ r] ω‖ₑ ^ p)
        ((ENNReal.toReal_eq_zero_iff (x := P (b i))).mp hp0 |>.resolve_right
          (measure_ne_top P (b i)))]
      exact zero_le
    · have hpos : 0 < P.real (b i) := lt_of_le_of_ne measureReal_nonneg (Ne.symm hp0)
      obtain ⟨ω₀, hω₀⟩ := MeasureTheory.nonempty_of_measure_ne_zero
        ((ENNReal.toReal_pos_iff.mp hpos).1).ne'
      have hatom : atomOf (ℱ r) ω₀ = b i := atomOf_eq_of_mem hdisj hgen hω₀
      have hce := condExp_ae_eq_setAverage_on_atom (hℱ.atomic r) hm_le P hM ω₀ (hatom ▸ hpos)
      rw [hatom] at hce
      set c := (P.real (b i))⁻¹ * ∫ x in b i, atomMulOp ℱ P α k F x ∂P
      have hae : (fun ω ↦ ‖P[atomMulOp ℱ P α k F | ℱ r] ω‖ₑ ^ p) =ᵐ[P.restrict (b i)]
          fun _ ↦ ‖c‖ₑ ^ p := by
        change ∀ᵐ ω ∂P.restrict (b i), ‖P[atomMulOp ℱ P α k F | ℱ r] ω‖ₑ ^ p = ‖c‖ₑ ^ p
        rw [ae_restrict_iff' (hm_le _ (hb_meas i))]
        filter_upwards [hce] with ω hω hmem; rw [hω hmem]
      rw [lintegral_congr_ae hae, setLIntegral_const,
        ← ENNReal.ofReal_toReal (measure_ne_top P (b i)), Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by linarith),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have habs_c : |c| ≤ (P.real (b i)) ^ (α - 1) * ∫ x in b i, |F x| ∂P := by
        have hM_bound : |∫ x in b i, atomMulOp ℱ P α k F x ∂P| ≤
            (P.real (b i)) ^ α * ∫ x in b i, |F x| ∂P := by
          have hpt : ∀ x ∈ b i, |atomMulOp ℱ P α k F x| ≤ (P.real (b i)) ^ α * |F x| := by
            intro x hx
            rw [atomMulOp_def, abs_mul,
              abs_of_nonneg (Real.rpow_nonneg (atomWeight_nonneg _ _ _) _)]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            refine Real.rpow_le_rpow (atomWeight_nonneg _ _ _) ?_ hα
            rw [atomWeight_def, ← atomOf_eq_of_mem hdisj hgen hx]
            exact measureReal_mono (atomOf_mono (ℱ.mono hrk) x) (measure_ne_top P _)
          calc
            |∫ x in b i, atomMulOp ℱ P α k F x ∂P|
              ≤ ∫ x in b i, |atomMulOp ℱ P α k F x| ∂P :=
                  norm_integral_le_integral_norm (fun x ↦ atomMulOp ℱ P α k F x)
            _ ≤ ∫ x in b i, (P.real (b i)) ^ α * |F x| ∂P :=
                setIntegral_mono_on hM.norm.integrableOn
                  (hF.norm.const_mul _).integrableOn (hm_le _ (hb_meas i)) hpt
            _ = (P.real (b i)) ^ α * ∫ x in b i, |F x| ∂P := integral_const_mul _ _
        dsimp [c]; rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
        calc
          (P.real (b i))⁻¹ * |∫ x in b i, atomMulOp ℱ P α k F x ∂P|
            ≤ (P.real (b i))⁻¹ * ((P.real (b i)) ^ α * ∫ x in b i, |F x| ∂P) :=
              mul_le_mul_of_nonneg_left hM_bound (inv_nonneg.mpr hpos.le)
          _ = (P.real (b i)) ^ (α - 1) * ∫ x in b i, |F x| ∂P := by
              rw [Real.rpow_sub hpos, Real.rpow_one, div_eq_inv_mul]; ring
      have hpow : (α - 1) * p = -1 := by dsimp [α]; field_simp [show p ≠ 0 by linarith]; ring
      calc
        |c| ^ p * P.real (b i)
          ≤ ((P.real (b i)) ^ (α - 1) * ∫ x in b i, |F x| ∂P) ^ p * P.real (b i) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (abs_nonneg _) habs_c (by linarith)) hpos.le
        _ = (P.real (b i)) ^ ((α - 1) * p) * P.real (b i) * (∫ x in b i, |F x| ∂P) ^ p := by
            rw [Real.mul_rpow (Real.rpow_nonneg hpos.le _) (integral_nonneg fun _ ↦ abs_nonneg _),
              ← Real.rpow_mul hpos.le]; ring
        _ = (∫ x in b i, |F x| ∂P) ^ p := by
            rw [hpow, Real.rpow_neg_one, inv_mul_cancel₀ hpos.ne', one_mul]
  have hb_mΩ : ∀ i, MeasurableSet[mΩ] (b i) := fun i ↦ hm_le _ (hb_meas i)
  have hsum_F : Summable (fun i ↦ ∫ x in b i, |F x| ∂P) :=
    (hasSum_integral_iUnion hb_mΩ hdisj (huniv ▸ hF.norm.integrableOn)).summable
  have hsum_Fp : Summable (fun i ↦ (∫ x in b i, |F x| ∂P) ^ p) := by
    refine Summable.of_norm_bounded_eventually hsum_F ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hsum_F.tendsto_atTop_zero.eventually (Metric.ball_mem_nhds 0 zero_lt_one)]
      with i hi
    have hnn : 0 ≤ ∫ x in b i, |F x| ∂P := integral_nonneg fun _ ↦ abs_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hi
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hnn p)]
    exact Real.rpow_le_self_of_le_one hnn hi.le hp.le
  calc
    ∑' i, ∫⁻ ω in b i, ‖P[atomMulOp ℱ P α k F | ℱ r] ω‖ₑ ^ p ∂P
      ≤ ∑' i, ENNReal.ofReal ((∫ x in b i, |F x| ∂P) ^ p) := tsum_le_tsum hterm_le
    _ = ENNReal.ofReal (∑' i, (∫ x in b i, |F x| ∂P) ^ p) :=
        (ENNReal.ofReal_tsum_of_nonneg
          (fun i ↦ Real.rpow_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) p) hsum_Fp).symm
    _ < ∞ := ENNReal.ofReal_lt_top

/-- Every term `(E_k - E_{k-1}) M_k F` with `α = (p - 1) / p` belongs to `L^p(P)`. -/
theorem memLp_conjRieszPotentialTerm_of_integrable [IsProbabilityMeasure P]
    (hℱ : IsAtomicFiltration ℱ) {p : ℝ} (hp : 1 < p) (k : ℕ) {F : Ω → ℝ} (hF : Integrable F P) :
    MemLp (conjRieszPotentialTerm ℱ P ((p - 1) / p) k F) (ENNReal.ofReal p) P := by
  rw [conjRieszPotentialTerm_def, condExpOp_def, condExpOp_def]
  exact (memLp_condExp_atomMulOp hℱ hp le_rfl hF).sub
    (memLp_condExp_atomMulOp hℱ hp (Nat.sub_le k 1) hF)

/-- Every partial sum `I'_{α,M}[F]` with `α = (p - 1) / p` belongs to `L^p(P)`. -/
theorem memLp_conjRieszPotentialPartial_of_integrable [IsProbabilityMeasure P]
    (hℱ : IsAtomicFiltration ℱ) {p : ℝ} (hp : 1 < p) (M : ℕ) {F : Ω → ℝ} (hF : Integrable F P) :
    MemLp (conjRieszPotentialPartial ℱ P ((p - 1) / p) M F) (ENNReal.ofReal p) P := by
  change MemLp (fun ω ↦ ∑ k ∈ Finset.Icc 1 M, conjRieszPotentialTerm ℱ P ((p - 1) / p) k F ω)
    (ENNReal.ofReal p) P
  exact memLp_finsetSum (Finset.Icc 1 M) fun k _ ↦
    memLp_conjRieszPotentialTerm_of_integrable hℱ hp k hF

/-- Induction estimate for the tail sum `B` on `a j` (`\label{bbound}`, `main.tex:245`). -/
theorem setIntegral_tailSummandsAbs_rpow_le [IsProbabilityMeasure P]
    (hℱ : IsAtomicFiltration ℱ) {a : ℕ → Set Ω} (hdisj : Pairwise (Disjoint on a))
    (hgen : ℱ 1 = MeasurableSpace.generateFrom (Set.range a))
    {p C : ℝ} (hp : 1 < p) (hC : 0 ≤ C) (N : ℕ) {F : Ω → ℝ} (hF : Integrable F P) (j : ℕ)
    (hind : 0 < P (a j) →
      ∫ x : ↥(a j),
        |conjRieszPotentialPartial (condFiltration ℱ (a j)) (condMeasure P (a j))
          ((p - 1) / p) N (fun y : ↥(a j) ↦ condExpOp P ℱ (N + 1) F y.1) x| ^ p
          ∂(condMeasure P (a j)) ≤
        C * (∫ x : ↥(a j),
          martingaleMaxPartial (condMeasure P (a j)) (condFiltration ℱ (a j))
            (fun y : ↥(a j) ↦ condExpOp P ℱ (N + 1) F y.1) N x
            ∂(condMeasure P (a j))) ^ p) :
    ∫ ω in a j, tailSummandsAbs ℱ P ((p - 1) / p) N F ω ^ p ∂P ≤
      C * (stepFragY P ℱ a F N j) ^ p := by
  by_cases hp0 : stepProb P a j = 0
  · have hnull : P (a j) = 0 :=
      (ENNReal.toReal_eq_zero_iff (x := P (a j))).mp hp0 |>.resolve_right
        (measure_ne_top P (a j))
    rw [setIntegral_measure_zero _ hnull, stepFragY_def, setIntegral_measure_zero _ hnull,
      Real.zero_rpow (by linarith), mul_zero]
  · have hpos : 0 < stepProb P a j := lt_of_le_of_ne (stepProb_nonneg P a j) (Ne.symm hp0)
    have hPpos : 0 < P (a j) := (ENNReal.toReal_pos_iff.mp hpos).1
    have ha : MeasurableSet[mΩ] (a j) :=
      (ℱ.le 1) _ (hgen ▸ MeasurableSpace.measurableSet_generateFrom ⟨j, rfl⟩)
    obtain ⟨ω₀, hω₀⟩ := MeasureTheory.nonempty_of_measure_ne_zero hPpos.ne'
    have hatom : atomOf (ℱ 1) ω₀ = a j := atomOf_eq_of_mem hdisj hgen hω₀
    set μ := condMeasure P (a j)
    set ℱ' := condFiltration ℱ (a j)
    set α := (p - 1) / p
    set G : ↥(a j) → ℝ := fun y ↦ condExpOp P ℱ (N + 1) F y.1
    have : IsProbabilityMeasure μ :=
      isProbabilityMeasure_condMeasure ha hPpos (measure_ne_top P (a j))
    have hshift : ∀ᵐ x ∂μ,
        tailSummandsAbs ℱ P α N F x.1 =
          (stepProb P a j) ^ α * |conjRieszPotentialPartial ℱ' μ α N G x| := by
      have hs := conjRieszPotentialPartial_sub_first_ae_eq hℱ ω₀ (hatom ▸ hPpos) hp N hF
      rw [hatom] at hs; filter_upwards [hs] with x hx
      rw [tailSummandsAbs_def, hx, abs_mul, stepProb_def,
        abs_of_nonneg (Real.rpow_nonneg measureReal_nonneg _)]
    have hpull :
        ∫ ω in a j, tailSummandsAbs ℱ P α N F ω ^ p ∂P =
          stepProb P a j * ∫ x : ↥(a j), tailSummandsAbs ℱ P α N F x.1 ^ p ∂μ := by
      have h := setIntegral_comp_val_condMeasure (P := P) (a := a j) ha MeasurableSet.univ
        (fun ω ↦ tailSummandsAbs ℱ P α N F ω ^ p)
      rw [Set.preimage_univ, Set.univ_inter, setIntegral_univ, ← stepProb_def] at h
      rw [h, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    have hint_rhs :
        ∫ x : ↥(a j), tailSummandsAbs ℱ P α N F x.1 ^ p ∂μ =
          (stepProb P a j) ^ (p - 1) *
            ∫ x : ↥(a j), |conjRieszPotentialPartial ℱ' μ α N G x| ^ p ∂μ := by
      have hae_p : (fun x : ↥(a j) ↦ tailSummandsAbs ℱ P α N F x.1 ^ p) =ᵐ[μ]
          fun x ↦ (stepProb P a j) ^ (p - 1) * |conjRieszPotentialPartial ℱ' μ α N G x| ^ p := by
        filter_upwards [hshift] with x hx
        rw [hx, Real.mul_rpow (Real.rpow_nonneg hpos.le _) (abs_nonneg _), ← Real.rpow_mul hpos.le]
        have hmul : α * p = p - 1 := by dsimp [α]; field_simp [show p ≠ 0 by linarith]
        rw [hmul]
      rw [integral_congr_ae hae_p, integral_const_mul]
    have hmax_le :
        stepProb P a j * ∫ x : ↥(a j), martingaleMaxPartial μ ℱ' G N x ∂μ ≤
          stepFragY P ℱ a F N j := by
      have hce_m : ∀ m ∈ Finset.Iic N, ∀ᵐ x ∂μ,
          condExpOp μ ℱ' m G x = condExpOp P ℱ (m + 1) F x.1 := by
        intro m hm
        have h1 := condExpOp_condFiltration_ae_eq hℱ ω₀ (hatom ▸ hPpos) m
          (integrable_condExpOp (ℱ := ℱ) (N + 1) F)
        rw [hatom] at h1
        have h2 : condExpOp P ℱ (m + 1) (condExpOp P ℱ (N + 1) F) =ᵐ[P]
            condExpOp P ℱ (m + 1) F := by
          simpa [min_eq_left (Nat.add_le_add_right (Finset.mem_Iic.mp hm) 1)] using
            condExpOp_comp (P := P) (ℱ := ℱ) (m + 1) (N + 1) F
        filter_upwards [h1, ae_subtype_of_ae (P := P) ha h2] with x hx1 hx2; exact hx1.trans hx2
      have hae_max : ∀ᵐ x ∂μ,
          martingaleMaxPartial μ ℱ' G N x ≤ martingaleMaxPartial P ℱ F (N + 1) x.1 := by
        filter_upwards [(Filter.eventually_all_finset (Finset.Iic N)).mpr hce_m] with x hx
        rw [martingaleMaxPartial_def, partialSups_apply, Finset.sup'_apply]
        refine Finset.sup'_le _ _ fun m hm ↦ ?_
        rw [hx m hm]
        exact abs_condExpOp_le_martingaleMaxPartial P ℱ F
          (Nat.add_le_add_right (Finset.mem_Iic.mp hm) 1) x.1
      have hpull_Y :
          stepProb P a j * ∫ x : ↥(a j), martingaleMaxPartial P ℱ F (N + 1) x.1 ∂μ =
            stepFragY P ℱ a F N j := by
        have h := setIntegral_comp_val_condMeasure (P := P) (a := a j) ha MeasurableSet.univ
          (martingaleMaxPartial P ℱ F (N + 1))
        rw [Set.preimage_univ, Set.univ_inter, setIntegral_univ, ← stepProb_def] at h
        rw [h, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, stepFragY_def]
      calc
        stepProb P a j * ∫ x : ↥(a j), martingaleMaxPartial μ ℱ' G N x ∂μ
          ≤ stepProb P a j * ∫ x : ↥(a j), martingaleMaxPartial P ℱ F (N + 1) x.1 ∂μ :=
            mul_le_mul_of_nonneg_left
              (integral_mono_ae (integrable_martingaleMaxPartial (P := μ) ℱ' G N)
                (integrable_comp_val_condMeasure ha hPpos
                  (integrable_martingaleMaxPartial (P := P) ℱ F (N + 1))) hae_max) hpos.le
        _ = stepFragY P ℱ a F N j := hpull_Y
    have hpow_p : stepProb P a j * (stepProb P a j) ^ (p - 1) = (stepProb P a j) ^ p := by
      rw [Real.rpow_sub hpos, Real.rpow_one, mul_div_cancel₀ _ hpos.ne']
    calc
      ∫ ω in a j, tailSummandsAbs ℱ P α N F ω ^ p ∂P
        = (stepProb P a j) ^ p *
            ∫ x : ↥(a j), |conjRieszPotentialPartial ℱ' μ α N G x| ^ p ∂μ := by
          rw [hpull, hint_rhs, ← mul_assoc, hpow_p]
      _ ≤ (stepProb P a j) ^ p *
            (C * (∫ x : ↥(a j), martingaleMaxPartial μ ℱ' G N x ∂μ) ^ p) :=
          mul_le_mul_of_nonneg_left (hind hPpos) (Real.rpow_nonneg hpos.le p)
      _ = C * (stepProb P a j * ∫ x : ↥(a j), martingaleMaxPartial μ ℱ' G N x ∂μ) ^ p := by
          rw [Real.mul_rpow hpos.le
            (integral_nonneg fun x ↦ martingaleMaxPartial_nonneg _ _ _ _ x)]; ring
      _ ≤ C * (stepFragY P ℱ a F N j) ^ p :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow
              (mul_nonneg hpos.le (integral_nonneg fun x ↦ martingaleMaxPartial_nonneg _ _ _ _ x))
              hmax_le (by linarith)) hC

private lemma rpow_sub_one_add_le {p a b : ℝ} (hp : 1 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ (p - 1) ≤ max 1 ((2 : ℝ) ^ (p - 2)) * (a ^ (p - 1) + b ^ (p - 1)) := by
  have hp1 : 0 < p - 1 := by linarith
  rcases le_total p 2 with hp2 | hp2
  · have hsub : (a + b) ^ (p - 1) ≤ a ^ (p - 1) + b ^ (p - 1) := by
      by_cases hab : a + b = 0
      · have ha0 : a = 0 := by linarith
        have hb0 : b = 0 := by linarith
        simp [ha0, hb0, Real.zero_rpow hp1.ne']
      · have hab_pos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
        have hle_a : a / (a + b) ≤ 1 := by
          rw [← div_self hab_pos.ne']; exact div_le_div_of_nonneg_right (by linarith) hab_pos.le
        have hle_b : b / (a + b) ≤ 1 := by
          rw [← div_self hab_pos.ne']; exact div_le_div_of_nonneg_right (by linarith) hab_pos.le
        have hpa :=
          Real.self_le_rpow_of_le_one (y := p - 1) (div_nonneg ha hab_pos.le) hle_a (by linarith)
        have hpb :=
          Real.self_le_rpow_of_le_one (y := p - 1) (div_nonneg hb hab_pos.le) hle_b (by linarith)
        have hsum1 : (1 : ℝ) ≤ (a / (a + b)) ^ (p - 1) + (b / (a + b)) ^ (p - 1) := by
          have h1 : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self hab_pos.ne']
          linarith
        rw [Real.div_rpow ha hab_pos.le, Real.div_rpow hb hab_pos.le, ← add_div] at hsum1
        exact (one_le_div (Real.rpow_pos_of_pos hab_pos _)).mp hsum1
    calc
      (a + b) ^ (p - 1) ≤ 1 * (a ^ (p - 1) + b ^ (p - 1)) := by linarith
      _ ≤ max 1 ((2 : ℝ) ^ (p - 2)) * (a ^ (p - 1) + b ^ (p - 1)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _)
            (add_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _))
  · have hconv := convexOn_rpow (by linarith : (1 : ℝ) ≤ p - 1)
    have hj := hconv.2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hj
    have hmul := mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (p - 1))
    have hlhs : (2 : ℝ) ^ (p - 1) * ((1 / 2) * a + (1 / 2) * b) ^ (p - 1) = (a + b) ^ (p - 1) := by
      rw [← Real.mul_rpow (by norm_num) (by linarith)]; congr 1; ring
    have hrhs : (2 : ℝ) ^ (p - 1) * ((1 / 2) * a ^ (p - 1) + (1 / 2) * b ^ (p - 1)) =
        (2 : ℝ) ^ (p - 2) * (a ^ (p - 1) + b ^ (p - 1)) := by
      have h2 : (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ (p - 2) * 2 := by
        rw [← Real.rpow_add_one (by norm_num)]; congr 1; ring
      rw [h2]; ring
    rw [hlhs, hrhs] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (add_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)))

/-- Elementary three-summand power inequality (`main.tex:247-249`):
`(a + b)^p ≤ b^p + μ (a^p + a b^{p-1})` for `a, b ≥ 0`, `p > 1`, `μ = p max(1, 2^{p-2})`. -/
theorem rpow_add_le_three_summands {p a b : ℝ} (hp : 1 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p ≤ b ^ p + p * max 1 ((2 : ℝ) ^ (p - 2)) * (a ^ p + a * b ^ (p - 1)) := by
  have hp1 : 0 < p - 1 := by linarith
  have hstep1 : (a + b) ^ p ≤ b ^ p + a * p * (a + b) ^ (p - 1) := by
    by_cases ha0 : a = 0
    · simp [ha0]
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p)
        (fun t ↦ p * t ^ (p - 1)) (by linarith : b < a + b)
        (Real.continuous_rpow_const (by linarith)).continuousOn
        fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_of_le_of_lt hb ht.1).ne')
      have hdiff : (a + b) ^ p - b ^ p = a * (p * c ^ (p - 1)) := by
        symm at hslope; rw [div_eq_iff (by linarith : a + b - b ≠ 0)] at hslope; linarith
      have hcle : c ^ (p - 1) ≤ (a + b) ^ (p - 1) :=
        Real.rpow_le_rpow (le_trans hb hc.1.le) hc.2.le hp1.le
      nlinarith [mul_nonneg ha (by positivity : 0 ≤ p)]
  have hstep2 := rpow_sub_one_add_le hp ha hb
  have ha_pow : a * a ^ (p - 1) = a ^ p := by
    by_cases ha0 : a = 0
    · simp [ha0, Real.zero_rpow (by linarith : p ≠ 0)]
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      conv_rhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add_one ha_pos.ne']
      rw [mul_comm]
  calc
    (a + b) ^ p ≤ b ^ p + a * p * (a + b) ^ (p - 1) := hstep1
    _ ≤ b ^ p + a * p * (max 1 ((2 : ℝ) ^ (p - 2)) * (a ^ (p - 1) + b ^ (p - 1))) := by gcongr
    _ = b ^ p + p * max 1 ((2 : ℝ) ^ (p - 2)) * (a * a ^ (p - 1) + a * b ^ (p - 1)) := by ring
    _ = b ^ p + p * max 1 ((2 : ℝ) ^ (p - 2)) * (a ^ p + a * b ^ (p - 1)) := by rw [ha_pow]

/-- Three-summand `L^p` induction inequality on `a j` (`\label{threesummands}`, `main.tex:255`). -/
theorem setIntegral_add_rpow_le_three_summands [IsProbabilityMeasure P]
    (hℱ : IsAtomicFiltration ℱ) {a : ℕ → Set Ω} (hdisj : Pairwise (Disjoint on a))
    (huniv : ⋃ j, a j = Set.univ) (hgen : ℱ 1 = MeasurableSpace.generateFrom (Set.range a))
    {p C : ℝ} (hp : 1 < p) (hC : 0 ≤ C) (N : ℕ) {F : Ω → ℝ} (hF : Integrable F P) (j : ℕ)
    (hb : ∫ ω in a j, tailSummandsAbs ℱ P ((p - 1) / p) N F ω ^ p ∂P ≤
      C * (stepFragY P ℱ a F N j) ^ p) :
    ∫ ω in a j,
      (firstSummandAbs ℱ P ((p - 1) / p) F ω + tailSummandsAbs ℱ P ((p - 1) / p) N F ω) ^ p ∂P ≤
      C * (stepFragY P ℱ a F N j) ^ p +
        p * max 1 ((2 : ℝ) ^ (p - 2)) * (stepFragA P a p F j) ^ p +
        C ^ ((p - 1) / p) * (p * max 1 ((2 : ℝ) ^ (p - 2))) *
          stepFragA P a p F j * (stepFragY P ℱ a F N j) ^ (p - 1) := by
  set α := (p - 1) / p
  set q := p / (p - 1)
  set μ := p * max 1 ((2 : ℝ) ^ (p - 2))
  set A := firstSummandAbs ℱ P α F
  set B := tailSummandsAbs ℱ P α N F
  have hp_pos : 0 < p := by linarith
  have hp0 : 0 ≤ p := hp_pos.le
  have hp1 : 0 < p - 1 := by linarith
  have hq_pos : 0 < q := div_pos hp_pos hp1
  have hμ : 0 ≤ μ := mul_nonneg hp0 (le_trans zero_le_one (le_max_left _ _))
  have hq_mul : (p - 1) * q = p := by dsimp [q]; field_simp [hp1.ne']
  have hconj : Real.HolderConjugate p q := by
    rw [Real.holderConjugate_iff]; refine ⟨hp, ?_⟩
    dsimp [q]; field_simp [hp1.ne', hp_pos.ne']; ring
  have h1q : 1 / q = α := by dsimp [q, α]; field_simp [hp1.ne', hp_pos.ne']
  have hmemA : MemLp A (ENNReal.ofReal p) P :=
    (memLp_conjRieszPotentialTerm_of_integrable hℱ hp 1 hF).norm
  have hmemB : MemLp B (ENNReal.ofReal p) P :=
    ((memLp_conjRieszPotentialPartial_of_integrable hℱ hp (N + 1) hF).sub
      (memLp_conjRieszPotentialTerm_of_integrable hℱ hp 1 hF)).norm
  have hintAp : Integrable (fun ω ↦ A ω ^ p) P :=
    (hmemA.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top).congr
      (Eventually.of_forall fun ω ↦ by
        simp [A, firstSummandAbs_def, Real.norm_eq_abs, ENNReal.toReal_ofReal hp0])
  have hintBp : Integrable (fun ω ↦ B ω ^ p) P :=
    (hmemB.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top).congr
      (Eventually.of_forall fun ω ↦ by
        simp [B, tailSummandsAbs_def, Real.norm_eq_abs, ENNReal.toReal_ofReal hp0])
  have hintABp : Integrable (fun ω ↦ (A ω + B ω) ^ p) P :=
    ((hmemA.add hmemB).integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top).congr
      (Eventually.of_forall fun ω ↦ by
        have hnn : 0 ≤ A ω + B ω := add_nonneg (abs_nonneg _) (abs_nonneg _)
        simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg hnn, ENNReal.toReal_ofReal hp0])
  have hmemBq : MemLp (fun ω ↦ B ω ^ (p - 1)) (ENNReal.ofReal q) P := by
    have hsmBq : AEStronglyMeasurable (fun ω ↦ B ω ^ (p - 1)) P :=
      (hmemB.aestronglyMeasurable.aemeasurable.pow_const (p - 1)).aestronglyMeasurable
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top hsmBq,
      ENNReal.toReal_ofReal hq_pos.le]
    have hbp := memLp_iff.mp hmemB
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top hmemB.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0] at hbp
    convert hbp using 1
    refine lintegral_congr fun ω ↦ ?_
    have hBnn : 0 ≤ B ω := abs_nonneg _
    calc
      ‖B ω ^ (p - 1)‖ₑ ^ q
        = (ENNReal.ofReal (B ω ^ (p - 1))) ^ q := by
            rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg hBnn _)]
      _ = ENNReal.ofReal ((B ω ^ (p - 1)) ^ q) :=
            ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hBnn _) hq_pos.le
      _ = ENNReal.ofReal (B ω ^ p) := by rw [← Real.rpow_mul hBnn, hq_mul]
      _ = (ENNReal.ofReal (B ω)) ^ p := (ENNReal.ofReal_rpow_of_nonneg hBnn hp0).symm
      _ = ‖B ω‖ₑ ^ p := by rw [Real.eNorm_eq_ofReal hBnn]
  have : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) 1 :=
    ⟨by rw [← ENNReal.ofReal_inv_of_pos hp_pos, ← ENNReal.ofReal_inv_of_pos hq_pos,
          ← ENNReal.ofReal_add (inv_nonneg.mpr hp0) (inv_nonneg.mpr hq_pos.le),
          hconj.inv_add_inv_eq_one, ENNReal.ofReal_one, inv_one]⟩
  have hintAB1 : Integrable (fun ω ↦ A ω * B ω ^ (p - 1)) P := hmemA.integrable_mul hmemBq
  have ha : MeasurableSet[mΩ] (a j) :=
    (ℱ.le 1) _ (hgen ▸ MeasurableSpace.measurableSet_generateFrom ⟨j, rfl⟩)
  have hpt_int :
      ∫ ω in a j, (A ω + B ω) ^ p ∂P ≤
        ∫ ω in a j, (B ω ^ p + μ * (A ω ^ p + A ω * B ω ^ (p - 1))) ∂P :=
    setIntegral_mono_on hintABp.integrableOn
      (hintBp.add ((hintAp.add hintAB1).const_mul μ)).integrableOn ha fun _ _ ↦
      rpow_add_le_three_summands hp (abs_nonneg _) (abs_nonneg _)
  have hlin :
      ∫ ω in a j, (B ω ^ p + μ * (A ω ^ p + A ω * B ω ^ (p - 1))) ∂P =
        ∫ ω in a j, B ω ^ p ∂P + μ * ∫ ω in a j, A ω ^ p ∂P +
          μ * ∫ ω in a j, A ω * B ω ^ (p - 1) ∂P := by
    have h1 := integral_add (μ := P.restrict (a j)) hintBp.integrableOn
      ((hintAp.add hintAB1).const_mul μ).integrableOn
    have h2 := integral_add (μ := P.restrict (a j)) hintAp.integrableOn hintAB1.integrableOn
    simp only [Pi.add_apply] at h1 h2; rw [h1, integral_const_mul, h2]; ring
  have hholder_int :
      ∫ ω in a j, A ω * B ω ^ (p - 1) ∂P ≤
        stepFragA P a p F j * (∫ ω in a j, B ω ^ p ∂P) ^ α := by
    have hh := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hconj
      (Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) ω)
      (Eventually.of_forall fun ω ↦
        Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) ω)
      (hmemA.indicator ha.nullMeasurableSet) (hmemBq.indicator ha.nullMeasurableSet)
    have hlhs : ∫ ω, (a j).indicator A ω * (a j).indicator (fun x ↦ B x ^ (p - 1)) ω ∂P =
        ∫ ω in a j, A ω * B ω ^ (p - 1) ∂P := by
      rw [← integral_indicator ha]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      by_cases hω : ω ∈ a j <;> simp [hω]
    have hrhs1 : (∫ ω, (a j).indicator A ω ^ p ∂P) ^ (1 / p) = stepFragA P a p F j := by
      have hind_p : (fun ω ↦ (a j).indicator A ω ^ p) = (a j).indicator (fun ω ↦ A ω ^ p) := by
        ext ω; by_cases hω : ω ∈ a j <;> simp [hω, Real.zero_rpow hp_pos.ne']
      rw [hind_p, integral_indicator ha,
        setIntegral_firstSummandAbs_rpow_eq hℱ hdisj huniv hgen hp hF j,
        ← Real.rpow_mul (stepFragA_nonneg P a p F j),
        mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    have hrhs2 : (∫ ω, (a j).indicator (fun x ↦ B x ^ (p - 1)) ω ^ q ∂P) ^ (1 / q) =
        (∫ ω in a j, B ω ^ p ∂P) ^ α := by
      have hBnn : ∀ ω, 0 ≤ B ω := fun _ ↦ abs_nonneg _
      have hind_q : (fun ω ↦ (a j).indicator (fun x ↦ B x ^ (p - 1)) ω ^ q) =
          (a j).indicator (fun ω ↦ B ω ^ p) := by
        ext ω; by_cases hω : ω ∈ a j
        · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, ← Real.rpow_mul (hBnn ω), hq_mul]
        · simp [hω, Real.zero_rpow hq_pos.ne']
      rw [hind_q, integral_indicator ha, h1q]
    calc
      ∫ ω in a j, A ω * B ω ^ (p - 1) ∂P
        = ∫ ω, (a j).indicator A ω * (a j).indicator (fun x ↦ B x ^ (p - 1)) ω ∂P := hlhs.symm
      _ ≤ (∫ ω, (a j).indicator A ω ^ p ∂P) ^ (1 / p) *
            (∫ ω, (a j).indicator (fun x ↦ B x ^ (p - 1)) ω ^ q ∂P) ^ (1 / q) := hh
      _ = stepFragA P a p F j * (∫ ω in a j, B ω ^ p ∂P) ^ α := by rw [hrhs1, hrhs2]
  have hb_pow : (∫ ω in a j, B ω ^ p ∂P) ^ α ≤ C ^ α * (stepFragY P ℱ a F N j) ^ (p - 1) := by
    calc
      (∫ ω in a j, B ω ^ p ∂P) ^ α
        ≤ (C * (stepFragY P ℱ a F N j) ^ p) ^ α :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hb
            (div_nonneg hp1.le hp0)
      _ = C ^ α * (stepFragY P ℱ a F N j) ^ (p - 1) := by
          rw [Real.mul_rpow hC (Real.rpow_nonneg (stepFragY_nonneg P ℱ a F N j) _),
            ← Real.rpow_mul (stepFragY_nonneg P ℱ a F N j)]
          have hmul : p * α = p - 1 := by dsimp [α]; field_simp [hp_pos.ne']
          rw [hmul]
  calc
    ∫ ω in a j, (A ω + B ω) ^ p ∂P
      ≤ ∫ ω in a j, B ω ^ p ∂P + μ * ∫ ω in a j, A ω ^ p ∂P +
          μ * ∫ ω in a j, A ω * B ω ^ (p - 1) ∂P := hpt_int.trans_eq hlin
    _ ≤ C * (stepFragY P ℱ a F N j) ^ p + μ * (stepFragA P a p F j) ^ p +
          μ * (stepFragA P a p F j * (C ^ α * (stepFragY P ℱ a F N j) ^ (p - 1))) := by
        rw [setIntegral_firstSummandAbs_rpow_eq hℱ hdisj huniv hgen hp hF j]
        refine add_le_add (add_le_add hb le_rfl) ?_
        exact mul_le_mul_of_nonneg_left
          (hholder_int.trans (mul_le_mul_of_nonneg_left hb_pow (stepFragA_nonneg P a p F j))) hμ
    _ = C * (stepFragY P ℱ a F N j) ^ p +
          p * max 1 ((2 : ℝ) ^ (p - 2)) * (stepFragA P a p F j) ^ p +
          C ^ ((p - 1) / p) * (p * max 1 ((2 : ℝ) ^ (p - 2))) *
            stepFragA P a p F j * (stepFragY P ℱ a F N j) ^ (p - 1) := by
        dsimp [μ, α]; ring

end InductionStep

end Papers.arxiv_2212_12080
