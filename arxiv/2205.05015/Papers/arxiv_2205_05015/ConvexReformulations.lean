module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasper Goseling, Milan Lopuhaä-Zwakenberg,
   "Robust Optimization for Local Differential Privacy", arXiv:2205.05015 (v1),
   https://arxiv.org/abs/2205.05015. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05015.RobustPrivacy

import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Convex Reformulations for Chi-Squared Robust Local Differential Privacy

Formalization of the convex dual reformulations `\eqref{eq:robpriv2}`, `\eqref{eq:WR}`,
`\eqref{eq:RW}`, and `\eqref{eq:RR}` and convexity of the feasible sets for `NUNP`, `NURP`,
`RUNP`, and `RURP` in Goseling and Lopuhaä-Zwakenberg (`arXiv:2205.05015v1`):

1. **Robust privacy reformulations (`isRLDP_chiSq_iff_supportFun_le`,
   `isRLDP_chiSq_iff_convex`)**: support-function and explicit dual reformulations of
   `(ε, F)`-RLDP over `chiSqUncertaintySet P_hat B`.
2. **Feasible set reformulations (`isFeasibleNURP_chiSq_iff_convex`,
   `isFeasibleRUNP_chiSq_iff_convex`, `isFeasibleRURP_chiSq_iff_convex`)**: explicit convex
   reformulations of `NURP`, `RUNP`, and `RURP`.
3. **Convexity of feasible sets (`convex_setOf_isFeasibleNUNP`, `convex_setOf_isFeasibleNURP`,
   `convex_setOf_isFeasibleRUNP`, `convex_setOf_isFeasibleRURP`)**: convexity of the feasible
   regions of all four robust and non-robust optimization problems.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Set
open scoped BigOperators

namespace Papers.arxiv_2205_05015

section ConvexProblemReformulations

/-- Support-function reformulation `\eqref{eq:robpriv2}` of `(ε, F)`-RLDP on
`chiSqUncertaintySet P_hat B` when `0 < B`. -/
theorem isRLDP_chiSq_iff_supportFun_le
    {S U Y : Type*} [Fintype S] [Fintype U] [Nonempty U]
    {P_hat : S × U → ℝ} (hP_hat : ProbabilityTheory.IsProbDist P_hat)
    {B : ℝ} (hB : 0 < B) (hpos : ∀ s : S, 0 < marginalS P_hat s)
    {P_Y : S × U → Y → ℝ} (hPY : ∀ p y, 0 ≤ P_Y p y) {ε : ℝ} (hε : 0 ≤ ε) :
    IsRLDP (chiSqUncertaintySet P_hat B) P_Y ε ↔
      ∀ s₁ s₂ : S, s₁ ≠ s₂ → ∀ y : Y,
        VariationalAnalysis.supportFun (TauCeti.piDotPairing (U ⊕ U))
          ((fun R : (U → ℝ) × (U → ℝ) ↦ Sum.elim R.1 R.2) '' chiSqCondProj P_hat B s₁ s₂)
          (Sum.elim (fun u ↦ P_Y (s₁, u) y) (fun u ↦ -Real.exp ε * P_Y (s₂, u) y)) ≤ 0 := by
  classical
  rw [isRLDP_chiSq_iff_forall_chiSqCondProj hpos B hPY hε]
  refine forall₃_congr fun s₁ s₂ hsne ↦ forall_congr' fun y ↦ ?_
  let A : Set (U ⊕ U → ℝ) :=
    (fun R : (U → ℝ) × (U → ℝ) ↦ Sum.elim R.1 R.2) '' chiSqCondProj P_hat B s₁ s₂
  have hA_conv : Convex ℝ A := by
    rintro _ ⟨R, hR, rfl⟩ _ ⟨Q, hQ, rfl⟩ a b ha hb hab
    have hmem := convex_chiSqCondProj hP_hat hB.le hsne (hpos s₁) (hpos s₂) hR hQ ha hb hab
    refine ⟨a • R + b • Q, hmem, ?_⟩
    ext x; cases x <;> simp
  have hriA : (intrinsicInterior ℝ A).Nonempty :=
    intrinsicInterior_image_chiSqCondProj_nonempty hP_hat hB hsne (hpos s₁) (hpos s₂)
  have hri : (intrinsicInterior ℝ A ∩
      intrinsicInterior ℝ (Set.univ : Set (U ⊕ U → ℝ))).Nonempty := by
    simpa [TauCeti.intrinsicInterior_univ] using hriA
  have hconc : ConcaveOn ℝ Set.univ
      (fun X : U ⊕ U → ℝ ↦
        bilinPrivacyLoss P_Y ε y s₁ s₂ (fun u ↦ X (Sum.inl u)) (fun u ↦ X (Sum.inr u))) := by
    refine ⟨convex_univ, fun X₁ _ X₂ _ a b _ _ hab ↦ ?_⟩
    simp only [bilinPrivacyLoss_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsum1 : ∑ u : U, ((a * X₁ (Sum.inl u) + b * X₂ (Sum.inl u)) * P_Y (s₁, u) y -
          Real.exp ε * (a * X₁ (Sum.inr u) + b * X₂ (Sum.inr u)) * P_Y (s₂, u) y) =
        a * ∑ u : U, (X₁ (Sum.inl u) * P_Y (s₁, u) y -
            Real.exp ε * X₁ (Sum.inr u) * P_Y (s₂, u) y) +
          b * ∑ u : U, (X₂ (Sum.inl u) * P_Y (s₁, u) y -
            Real.exp ε * X₂ (Sum.inr u) * P_Y (s₂, u) y) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ by ring
    linarith
  have hdual := robustConstraint_iff_exists_concaveConjugate_le hA_conv hconc hri
  rw [Set.inter_univ] at hdual
  simp only [concaveConjugate_bilinPrivacyLoss] at hdual
  let b : U ⊕ U → ℝ :=
    Sum.elim (fun u ↦ P_Y (s₁, u) y) (fun u ↦ -Real.exp ε * P_Y (s₂, u) y)
  have hlhs :
      (∀ R ∈ chiSqCondProj P_hat B s₁ s₂, bilinPrivacyLoss P_Y ε y s₁ s₂ R.1 R.2 ≤ 0) ↔
        ∀ X ∈ A, bilinPrivacyLoss P_Y ε y s₁ s₂
          (fun u ↦ X (Sum.inl u)) (fun u ↦ X (Sum.inr u)) ≤ 0 := by
    refine ⟨fun h X hX ↦ ?_, fun h R hR ↦ h (Sum.elim R.1 R.2) ⟨R, hR, rfl⟩⟩
    rcases hX with ⟨R, hR, rfl⟩
    exact h R hR
  rw [hlhs, hdual]
  have hb_cond :
      (∀ u : U, b (Sum.inl u) = P_Y (s₁, u) y) ∧
        (∀ u : U, b (Sum.inr u) = -Real.exp ε * P_Y (s₂, u) y) :=
    ⟨fun u ↦ by simp [b], fun u ↦ by simp [b]⟩
  refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun hle ↦ ⟨b, ?_⟩⟩
  · by_cases hcond :
        (∀ u : U, v (Sum.inl u) = P_Y (s₁, u) y) ∧
          (∀ u : U, v (Sum.inr u) = -Real.exp ε * P_Y (s₂, u) y)
    · simp only [hcond, implies_true, and_self, ↓reduceIte] at hv
      have hvb : v = b := by
        ext x
        cases x with
        | inl u => simp [b, hcond.1 u]
        | inr u => simp [b, hcond.2 u]
      rw [hvb] at hv
      exact hv
    · simp only [hcond, ↓reduceIte] at hv
      obtain ⟨X₀, hX₀⟩ := hriA
      have hs_bot : VariationalAnalysis.supportFun (TauCeti.piDotPairing (U ⊕ U)) A v ≠ ⊥ :=
        ne_bot_of_le_ne_bot (EReal.coe_ne_bot _)
          (VariationalAnalysis.le_supportFun (TauCeti.piDotPairing (U ⊕ U))
            (intrinsicInterior_subset hX₀) v)
      exact absurd (le_bot_iff.mp hv) hs_bot
  · simp only [hb_cond, implies_true, and_self, ↓reduceIte]
    exact hle

/-- Explicit convex dual reformulation of `(ε, F)`-RLDP on `chiSqUncertaintySet P_hat B` when
`0 < B` (Theorem `\ref{th:proj_support}` + `\eqref{eq:robpriv2}`). -/
theorem isRLDP_chiSq_iff_convex
    {S U Y : Type*} [Fintype S] [Fintype U] [Nonempty U]
    {P_hat : S × U → ℝ} (hP_hat : ProbabilityTheory.IsProbDist P_hat)
    {B : ℝ} (hB : 0 < B) (hpos : ∀ s : S, 0 < marginalS P_hat s)
    {P_Y : S × U → Y → ℝ} (hPY : ∀ p y, 0 ≤ P_Y p y) {ε : ℝ} (hε : 0 ≤ ε) :
    IsRLDP (chiSqUncertaintySet P_hat B) P_Y ε ↔
      ∀ s₁ s₂ : S, s₁ ≠ s₂ → ∀ y : Y,
        ∃ (w₁ w₂ : U → ℝ) (c : ℝ),
          (∀ u : U, P_Y (s₁, u) y ≤ w₁ u) ∧
          (∀ u : U, -Real.exp ε * P_Y (s₂, u) y ≤ w₂ u) ∧
          0 ≤ c ∧
          projSupportDualObj P_hat B s₁ s₂
            (fun u ↦ P_Y (s₁, u) y) (fun u ↦ -Real.exp ε * P_Y (s₂, u) y) w₁ w₂ c ≤ 0 := by
  rw [isRLDP_chiSq_iff_supportFun_le hP_hat hB hpos hPY hε]
  refine forall₃_congr fun s₁ s₂ hsne ↦ forall_congr' fun y ↦ ?_
  let v₁ : U → ℝ := fun u ↦ P_Y (s₁, u) y
  let v₂ : U → ℝ := fun u ↦ -Real.exp ε * P_Y (s₂, u) y
  obtain ⟨w₁₀, w₂₀, c₀, hw₁₀, hw₂₀, hc₀, heq₀⟩ :=
    exists_supportFun_chiSqCondProj_eq hP_hat hB hsne (hpos s₁) (hpos s₂) v₁ v₂
  refine ⟨fun hle ↦ ?_, fun ⟨w₁, w₂, c, hw₁, hw₂, hc, hle⟩ ↦ ?_⟩
  · rw [heq₀, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hle
    exact ⟨w₁₀, w₂₀, c₀, hw₁₀, hw₂₀, hc₀, hle⟩
  · exact (supportFun_chiSqCondProj_le_projSupportDualObj
      hP_hat hB.le hsne (hpos s₁) (hpos s₂) v₁ v₂ w₁ w₂ hw₁ hw₂ hc).trans
      (EReal.coe_le_coe_iff.2 hle)

/-- Complete convex reformulation of feasibility for `NURP` (`\eqref{eq:WR}`) over
`chiSqUncertaintySet P_hat B` when `0 < B`. -/
theorem isFeasibleNURP_chiSq_iff_convex
    {S U Y : Type*} [Fintype S] [Fintype U] [Fintype Y] [Nonempty U]
    {P_hat : S × U → ℝ} (hP_hat : ProbabilityTheory.IsProbDist P_hat)
    {B : ℝ} (hB : 0 < B) (hpos : ∀ s : S, 0 < marginalS P_hat s)
    {ε : ℝ} (hε : 0 ≤ ε) (P_Y : S × U → Y → ℝ) :
    IsFeasibleNURP (chiSqUncertaintySet P_hat B) ε P_Y ↔
      InformationTheory.IsDiscreteMarkovKernel P_Y ∧
      ∀ s₁ s₂ : S, s₁ ≠ s₂ → ∀ y : Y,
        ∃ (w₁ w₂ : U → ℝ) (c : ℝ),
          (∀ u : U, P_Y (s₁, u) y ≤ w₁ u) ∧
          (∀ u : U, -Real.exp ε * P_Y (s₂, u) y ≤ w₂ u) ∧
          0 ≤ c ∧
          projSupportDualObj P_hat B s₁ s₂
            (fun u ↦ P_Y (s₁, u) y) (fun u ↦ -Real.exp ε * P_Y (s₂, u) y) w₁ w₂ c ≤ 0 := by
  rw [isFeasibleNURP_iff]
  refine and_congr_right fun hPY ↦ ?_
  exact isRLDP_chiSq_iff_convex hP_hat hB hpos (fun p y ↦ hPY.nonneg p y) hε

/-- Complete convex reformulation of feasibility for `RUNP` (`\eqref{eq:RW}`) over
`chiSqUncertaintySet P_hat B` when `0 < B`. -/
theorem isFeasibleRUNP_chiSq_iff_convex
    {S U Y : Type*} [Fintype S] [Fintype U] [Fintype Y] [Nonempty S] [Nonempty U]
    {P_hat : S × U → ℝ} (hP_hat : ProbabilityTheory.IsProbDist P_hat)
    {B : ℝ} (hB : 0 < B) (d : U → Y → ℝ) (ε : ℝ) (P_Y : S × U → Y → ℝ) (D : ℝ) :
    IsFeasibleRUNP (chiSqUncertaintySet P_hat B) P_hat d ε P_Y D ↔
      InformationTheory.IsDiscreteMarkovKernel P_Y ∧
      IsRLDP {P_hat} P_Y ε ∧
      (∃ (w : S × U → ℝ) (c : ℝ),
        (∀ s u, ∑ y : Y, P_Y (s, u) y * d u y ≤ w (s, u)) ∧
        0 ≤ c ∧
        chiSqSupportDualObj P_hat B (fun p ↦ ∑ y : Y, P_Y p y * d p.2 y) w c ≤ D) := by
  rw [isFeasibleRUNP_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_expectedDistortion_le_chiSq_iff hP_hat hB d P_Y D

/-- Complete convex reformulation of feasibility for `RURP` (`\eqref{eq:RR}`) over
`chiSqUncertaintySet P_hat B` when `0 < B`. -/
theorem isFeasibleRURP_chiSq_iff_convex
    {S U Y : Type*} [Fintype S] [Fintype U] [Fintype Y] [Nonempty S] [Nonempty U]
    {P_hat : S × U → ℝ} (hP_hat : ProbabilityTheory.IsProbDist P_hat)
    {B : ℝ} (hB : 0 < B) (hpos : ∀ s : S, 0 < marginalS P_hat s)
    (d : U → Y → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (P_Y : S × U → Y → ℝ) (D : ℝ) :
    IsFeasibleRURP (chiSqUncertaintySet P_hat B) d ε P_Y D ↔
      InformationTheory.IsDiscreteMarkovKernel P_Y ∧
      (∀ s₁ s₂ : S, s₁ ≠ s₂ → ∀ y : Y,
        ∃ (w₁ w₂ : U → ℝ) (c : ℝ),
          (∀ u : U, P_Y (s₁, u) y ≤ w₁ u) ∧
          (∀ u : U, -Real.exp ε * P_Y (s₂, u) y ≤ w₂ u) ∧
          0 ≤ c ∧
          projSupportDualObj P_hat B s₁ s₂
            (fun u ↦ P_Y (s₁, u) y) (fun u ↦ -Real.exp ε * P_Y (s₂, u) y) w₁ w₂ c ≤ 0) ∧
      (∃ (w : S × U → ℝ) (c : ℝ),
        (∀ s u, ∑ y : Y, P_Y (s, u) y * d u y ≤ w (s, u)) ∧
        0 ≤ c ∧
        chiSqSupportDualObj P_hat B (fun p ↦ ∑ y : Y, P_Y p y * d p.2 y) w c ≤ D) := by
  rw [isFeasibleRURP_iff]
  refine and_congr_right fun hPY ↦ ?_
  exact and_congr
    (isRLDP_chiSq_iff_convex hP_hat hB hpos (fun p y ↦ hPY.nonneg p y) hε)
    (forall_expectedDistortion_le_chiSq_iff hP_hat hB d P_Y D)

private lemma convex_isDiscreteMarkovKernel {S U Y : Type*} [Fintype Y]
    {P₁ P₂ : S × U → Y → ℝ}
    (hP₁ : InformationTheory.IsDiscreteMarkovKernel P₁)
    (hP₂ : InformationTheory.IsDiscreteMarkovKernel P₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    InformationTheory.IsDiscreteMarkovKernel (a • P₁ + b • P₂) :=
  InformationTheory.isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one.mpr
    ⟨fun p y ↦ add_nonneg (mul_nonneg ha (hP₁.nonneg p y)) (mul_nonneg hb (hP₂.nonneg p y)),
      fun p ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hP₁.sum_eq_one p, hP₂.sum_eq_one p, mul_one]
        exact hab⟩

private lemma inducedOutputKernel_add_smul {S U Y : Type*} [Fintype U]
    (P : S × U → ℝ) (P₁ P₂ : S × U → Y → ℝ) (a b : ℝ) (s : S) (y : Y) :
    inducedOutputKernel P (a • P₁ + b • P₂) s y =
      a * inducedOutputKernel P P₁ s y + b * inducedOutputKernel P P₂ s y := by
  simp only [inducedOutputKernel_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun u _ ↦ by ring

private lemma convex_isRLDP {S U Y : Type*} [Fintype U] (F : Set (S × U → ℝ)) (ε : ℝ)
    {P₁ P₂ : S × U → Y → ℝ} (h₁ : IsRLDP F P₁ ε) (h₂ : IsRLDP F P₂ ε)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsRLDP F (a • P₁ + b • P₂) ε := by
  rw [isRLDP_iff] at h₁ h₂ ⊢
  intro P hP s₁ s₂ hs₁ hs₂ y
  rw [inducedOutputKernel_add_smul, inducedOutputKernel_add_smul]
  have h1 := mul_le_mul_of_nonneg_left (h₁ P hP s₁ s₂ hs₁ hs₂ y) ha
  have h2 := mul_le_mul_of_nonneg_left (h₂ P hP s₁ s₂ hs₁ hs₂ y) hb
  linarith

private lemma expectedDistortion_add_smul {S U Y : Type*} [Fintype S] [Fintype U] [Fintype Y]
    (d : U → Y → ℝ) (P : S × U → ℝ) (P₁ P₂ : S × U → Y → ℝ) (a b : ℝ) :
    expectedDistortion d P (a • P₁ + b • P₂) =
      a * expectedDistortion d P P₁ + b * expectedDistortion d P P₂ := by
  simp only [expectedDistortion_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun u _ ↦
    Finset.sum_congr rfl fun y _ ↦ by ring

/-- Convexity of the feasible set of release protocols for `NUNP`. -/
theorem convex_setOf_isFeasibleNUNP {S U Y : Type*} [Fintype U] [Fintype Y]
    (P_hat : S × U → ℝ) (ε : ℝ) :
    Convex ℝ {P_Y : S × U → Y → ℝ | IsFeasibleNUNP P_hat ε P_Y} := by
  intro P₁ h₁ P₂ h₂ a b ha hb hab
  change IsFeasibleNUNP P_hat ε (a • P₁ + b • P₂)
  rw [Set.mem_ofPred_eq, isFeasibleNUNP_iff] at h₁ h₂
  rw [isFeasibleNUNP_iff]
  exact ⟨convex_isDiscreteMarkovKernel h₁.1 h₂.1 ha hb hab,
    convex_isRLDP {P_hat} ε h₁.2 h₂.2 ha hb⟩

/-- Convexity of the feasible set of release protocols for `NURP`. -/
theorem convex_setOf_isFeasibleNURP {S U Y : Type*} [Fintype U] [Fintype Y]
    (F : Set (S × U → ℝ)) (ε : ℝ) :
    Convex ℝ {P_Y : S × U → Y → ℝ | IsFeasibleNURP F ε P_Y} := by
  intro P₁ h₁ P₂ h₂ a b ha hb hab
  change IsFeasibleNURP F ε (a • P₁ + b • P₂)
  rw [Set.mem_ofPred_eq, isFeasibleNURP_iff] at h₁ h₂
  rw [isFeasibleNURP_iff]
  exact ⟨convex_isDiscreteMarkovKernel h₁.1 h₂.1 ha hb hab,
    convex_isRLDP F ε h₁.2 h₂.2 ha hb⟩

/-- Convexity of the feasible set of `(P_Y, D)` pairs for `RUNP`. -/
theorem convex_setOf_isFeasibleRUNP {S U Y : Type*} [Fintype S] [Fintype U] [Fintype Y]
    (F : Set (S × U → ℝ)) (P_hat : S × U → ℝ) (d : U → Y → ℝ) (ε : ℝ) :
    Convex ℝ {q : (S × U → Y → ℝ) × ℝ | IsFeasibleRUNP F P_hat d ε q.1 q.2} := by
  rintro ⟨P₁, D₁⟩ h₁ ⟨P₂, D₂⟩ h₂ a b ha hb hab
  change IsFeasibleRUNP F P_hat d ε (a • P₁ + b • P₂) (a * D₁ + b * D₂)
  rw [Set.mem_ofPred_eq, isFeasibleRUNP_iff] at h₁ h₂
  rw [isFeasibleRUNP_iff]
  refine ⟨convex_isDiscreteMarkovKernel h₁.1 h₂.1 ha hb hab,
    convex_isRLDP {P_hat} ε h₁.2.1 h₂.2.1 ha hb, fun P hP ↦ ?_⟩
  rw [expectedDistortion_add_smul]
  linarith [mul_le_mul_of_nonneg_left (h₁.2.2 P hP) ha,
    mul_le_mul_of_nonneg_left (h₂.2.2 P hP) hb]

/-- Convexity of the feasible set of `(P_Y, D)` pairs for `RURP`. -/
theorem convex_setOf_isFeasibleRURP {S U Y : Type*} [Fintype S] [Fintype U] [Fintype Y]
    (F : Set (S × U → ℝ)) (d : U → Y → ℝ) (ε : ℝ) :
    Convex ℝ {q : (S × U → Y → ℝ) × ℝ | IsFeasibleRURP F d ε q.1 q.2} := by
  rintro ⟨P₁, D₁⟩ h₁ ⟨P₂, D₂⟩ h₂ a b ha hb hab
  change IsFeasibleRURP F d ε (a • P₁ + b • P₂) (a * D₁ + b * D₂)
  rw [Set.mem_ofPred_eq, isFeasibleRURP_iff] at h₁ h₂
  rw [isFeasibleRURP_iff]
  refine ⟨convex_isDiscreteMarkovKernel h₁.1 h₂.1 ha hb hab,
    convex_isRLDP F ε h₁.2.1 h₂.2.1 ha hb, fun P hP ↦ ?_⟩
  rw [expectedDistortion_add_smul]
  linarith [mul_le_mul_of_nonneg_left (h₁.2.2 P hP) ha,
    mul_le_mul_of_nonneg_left (h₂.2.2 P hP) hb]

end ConvexProblemReformulations

end Papers.arxiv_2205_05015
