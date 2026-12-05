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

public import Papers.arxiv_2205_05015.InvWeightedSqrt
public import Papers.arxiv_2205_05015.RobustUtility

import Mathlib.Analysis.MeanInequalities
import Mathlib.Basic.Real.Basic

/-!
# Conditional Distribution Projection and Closed-Form Characterization

Formalization of Section `\ref{sec:results}` (Subsection "Robust privacy":
Lemma `\ref{lem:tildeLstar}` and Theorem `\ref{th:proj_form}`) and Appendix A
(`\ref{app:form}`) of Goseling and Lopuhaä-Zwakenberg (`arXiv:2205.05015v1`):

1. **Conditional pair projection (`condPairProj`, `chiSqCondProj`, `bilinPrivacyLoss`)**:
   projection `P ↦ (P(· | s₁), P(· | s₂))` of `chiSqUncertaintySet P_hat B` and bilinearized
   privacy-loss functional `\tilde{L}_{y, s₁, s₂}`.
2. **Bilinear privacy-loss conjugate (`concaveConjugate_bilinPrivacyLoss`)**:
   closed form of `\tilde{L}_{y, s₁, s₂*}(v₁, v₂, P_{Y|SU})` (Lemma `\ref{lem:tildeLstar}`).
3. **Closed-form conditional projection (`chiSqCondProjClosedForm`,
   `chiSqCondProj_eq_closedForm`)**: exact characterization `\eqref{eq:fuss}` of
   `\mathcal{F}_{U | s₁, s₂}` via the inverse-weighted `\ell_2` norm
   (Theorem `\ref{th:proj_form}` and Appendix A) and convexity `convex_chiSqCondProj`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Set
open scoped BigOperators

namespace Papers.arxiv_2205_05015

section ConditionalProjectionDefs

/-- Projection map `P ↦ (P(· | s₁), P(· | s₂))` onto a pair of conditional distributions. -/
noncomputable def condPairProj {S U : Type*} [Fintype U] (s₁ s₂ : S)
    (P : S × U → ℝ) : (U → ℝ) × (U → ℝ) :=
  (condU P s₁, condU P s₂)

/-- Unfolding formula for `condPairProj`. -/
theorem condPairProj_def {S U : Type*} [Fintype U] (s₁ s₂ : S) (P : S × U → ℝ) :
    condPairProj s₁ s₂ P = (condU P s₁, condU P s₂) := by rfl

/-- Pointwise evaluation formula for `condPairProj`. -/
@[simp, grind =]
theorem condPairProj_apply {S U : Type*} [Fintype U] (s₁ s₂ : S) (P : S × U → ℝ) :
    condPairProj s₁ s₂ P = (condU P s₁, condU P s₂) := by rfl

/-- Image `\mathcal{F}_{U | s₁, s₂}` of `chiSqUncertaintySet P_hat B` under `condPairProj s₁ s₂`.
-/
noncomputable def chiSqCondProj {S U : Type*} [Fintype S] [Fintype U]
    (P_hat : S × U → ℝ) (B : ℝ) (s₁ s₂ : S) : Set ((U → ℝ) × (U → ℝ)) :=
  condPairProj s₁ s₂ '' chiSqUncertaintySet P_hat B

/-- Unfolding formula for `chiSqCondProj`. -/
theorem chiSqCondProj_def {S U : Type*} [Fintype S] [Fintype U]
    (P_hat : S × U → ℝ) (B : ℝ) (s₁ s₂ : S) :
    chiSqCondProj P_hat B s₁ s₂ = condPairProj s₁ s₂ '' chiSqUncertaintySet P_hat B := by rfl

/-- Membership characterization for `chiSqCondProj`. -/
@[simp, grind =]
theorem mem_chiSqCondProj_iff {S U : Type*} [Fintype S] [Fintype U]
    {P_hat : S × U → ℝ} {B : ℝ} {s₁ s₂ : S} {R : (U → ℝ) × (U → ℝ)} :
    R ∈ chiSqCondProj P_hat B s₁ s₂ ↔
      ∃ P ∈ chiSqUncertaintySet P_hat B, condPairProj s₁ s₂ P = R := by
  exact Iff.rfl

/-- Bilinearized privacy-loss functional
`\tilde{L}_{y, s₁, s₂}(R₁, R₂, P_Y) = ∑ u, (R₁ u * P_Y (s₁, u) y - e^ε * R₂ u * P_Y (s₂, u) y)`.
-/
noncomputable def bilinPrivacyLoss {S U Y : Type*} [Fintype U]
    (P_Y : S × U → Y → ℝ) (ε : ℝ) (y : Y) (s₁ s₂ : S) (R₁ R₂ : U → ℝ) : ℝ :=
  ∑ u : U, (R₁ u * P_Y (s₁, u) y - Real.exp ε * R₂ u * P_Y (s₂, u) y)

/-- Unfolding formula for `bilinPrivacyLoss`. -/
theorem bilinPrivacyLoss_def {S U Y : Type*} [Fintype U]
    (P_Y : S × U → Y → ℝ) (ε : ℝ) (y : Y) (s₁ s₂ : S) (R₁ R₂ : U → ℝ) :
    bilinPrivacyLoss P_Y ε y s₁ s₂ R₁ R₂ =
      ∑ u : U, (R₁ u * P_Y (s₁, u) y - Real.exp ε * R₂ u * P_Y (s₂, u) y) := by rfl

/-- Pointwise evaluation formula for `bilinPrivacyLoss`. -/
@[simp, grind =]
theorem bilinPrivacyLoss_apply {S U Y : Type*} [Fintype U]
    (P_Y : S × U → Y → ℝ) (ε : ℝ) (y : Y) (s₁ s₂ : S) (R₁ R₂ : U → ℝ) :
    bilinPrivacyLoss P_Y ε y s₁ s₂ R₁ R₂ =
      ∑ u : U, (R₁ u * P_Y (s₁, u) y - Real.exp ε * R₂ u * P_Y (s₂, u) y) := by rfl

/-- Equality of `privacyLoss` and `bilinPrivacyLoss` evaluated at `(condU P s₁, condU P s₂)`. -/
theorem privacyLoss_eq_bilinPrivacyLoss {S U Y : Type*} [Fintype U]
    (P : S × U → ℝ) (P_Y : S × U → Y → ℝ) (ε : ℝ) (y : Y) (s₁ s₂ : S) :
    privacyLoss P P_Y ε y s₁ s₂ =
      bilinPrivacyLoss P_Y ε y s₁ s₂ (condU P s₁) (condU P s₂) := by
  rw [privacyLoss_apply, bilinPrivacyLoss_apply]

/-- Equivalence of `(ε, F)`-RLDP on `chiSqUncertaintySet P_hat B` with nonpositivity of
`bilinPrivacyLoss` across all `s₁ ≠ s₂`, `y`, and `(R₁, R₂) ∈ chiSqCondProj P_hat B s₁ s₂`. -/
theorem isRLDP_chiSq_iff_forall_chiSqCondProj {S U Y : Type*} [Fintype S] [Fintype U]
    {P_hat : S × U → ℝ} (hpos : ∀ s : S, 0 < marginalS P_hat s)
    (B : ℝ) {P_Y : S × U → Y → ℝ} (hPY : ∀ p y, 0 ≤ P_Y p y) {ε : ℝ} (hε : 0 ≤ ε) :
    IsRLDP (chiSqUncertaintySet P_hat B) P_Y ε ↔
      ∀ s₁ s₂ : S, s₁ ≠ s₂ → ∀ y : Y,
        ∀ R ∈ chiSqCondProj P_hat B s₁ s₂, bilinPrivacyLoss P_Y ε y s₁ s₂ R.1 R.2 ≤ 0 := by
  rw [isRLDP_iff_privacyLoss_nonpos]
  refine ⟨fun h s₁ s₂ _ y R hR ↦ ?_, fun h P hP s₁ s₂ hs₁ hs₂ y ↦ ?_⟩
  · rw [mem_chiSqCondProj_iff] at hR
    obtain ⟨P, hP, rfl⟩ := hR
    rw [condPairProj_apply, ← privacyLoss_eq_bilinPrivacyLoss]
    exact h P hP s₁ s₂ (marginalS_pos_of_mem_chiSqUncertaintySet hP (hpos s₁))
      (marginalS_pos_of_mem_chiSqUncertaintySet hP (hpos s₂)) y
  · by_cases hs : s₁ = s₂
    · subst hs
      rw [privacyLoss_eq_inducedOutputKernel_sub, inducedOutputKernel_apply]
      have hnn : 0 ≤ ∑ u : U, condU P s₁ u * P_Y (s₁, u) y :=
        Finset.sum_nonneg fun u _ ↦
          mul_nonneg (condU_nonneg (mem_chiSqUncertaintySet.1 hP).1 s₁ u) (hPY (s₁, u) y)
      nlinarith [Real.one_le_exp hε]
    · rw [privacyLoss_eq_bilinPrivacyLoss]
      exact h s₁ s₂ hs y (condPairProj s₁ s₂ P) (mem_chiSqCondProj_iff.2 ⟨P, hP, rfl⟩)

/-- Partial concave conjugate `\tilde{L}_{y, s₁, s₂*}(v₁, v₂, P_{Y|SU})` of the bilinearized
privacy loss (Lemma `\ref{lem:tildeLstar}`). -/
theorem concaveConjugate_bilinPrivacyLoss
    {S U Y : Type*} [Fintype U] (P_Y : S × U → Y → ℝ) (ε : ℝ) (y : Y)
    (s₁ s₂ : S) (v : U ⊕ U → ℝ) :
    VariationalAnalysis.concaveConjugate (TauCeti.piDotPairing (U ⊕ U))
        (fun R : U ⊕ U → ℝ ↦
          bilinPrivacyLoss P_Y ε y s₁ s₂ (fun u ↦ R (Sum.inl u)) (fun u ↦ R (Sum.inr u)))
        Set.univ v =
      if (∀ u : U, v (Sum.inl u) = P_Y (s₁, u) y) ∧
          (∀ u : U, v (Sum.inr u) = -Real.exp ε * P_Y (s₂, u) y) then
        (0 : EReal)
      else ⊥ := by
  let b : U ⊕ U → ℝ :=
    Sum.elim (fun u ↦ P_Y (s₁, u) y) (fun u ↦ -Real.exp ε * P_Y (s₂, u) y)
  have hfn :
      (fun R : U ⊕ U → ℝ ↦
        bilinPrivacyLoss P_Y ε y s₁ s₂ (fun u ↦ R (Sum.inl u)) (fun u ↦ R (Sum.inr u))) =
      fun R ↦ TauCeti.piDotPairing (U ⊕ U) R b + 0 := by
    ext R
    simp only [bilinPrivacyLoss_apply, TauCeti.piDotPairing_apply, Fintype.sum_sum_type, b,
      Sum.elim_inl, Sum.elim_inr, add_zero, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ by ring
  rw [hfn, concaveConjugate_affine_univ, neg_zero, EReal.coe_zero]
  have hvb : v = b ↔
      (∀ u : U, v (Sum.inl u) = P_Y (s₁, u) y) ∧
        (∀ u : U, v (Sum.inr u) = -Real.exp ε * P_Y (s₂, u) y) := by
    refine ⟨fun h ↦ ⟨fun u ↦ by simp [h, b], fun u ↦ by simp [h, b]⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
    ext x
    cases x with
    | inl u => simp [b, h1 u]
    | inr u => simp [b, h2 u]
  by_cases hcond :
      (∀ u : U, v (Sum.inl u) = P_Y (s₁, u) y) ∧
        (∀ u : U, v (Sum.inr u) = -Real.exp ε * P_Y (s₂, u) y)
  · simp [hvb.2 hcond, b]
  · have hnot : ¬(v = b) := fun h ↦ hcond (hvb.1 h)
    simp only [hnot, hcond, ↓reduceIte]

end ConditionalProjectionDefs

section ClosedFormProjection

/-- Closed-form conditional distribution projection set `\eqref{eq:fuss}` from
Theorem `\ref{th:proj_form}`. -/
noncomputable def chiSqCondProjClosedForm {S U : Type*} [Fintype U]
    (P_hat : S × U → ℝ) (B : ℝ) (s₁ s₂ : S) : Set ((U → ℝ) × (U → ℝ)) :=
  {R : (U → ℝ) × (U → ℝ) |
    ProbabilityTheory.IsProbDist R.1 ∧ ProbabilityTheory.IsProbDist R.2 ∧
    (∀ u : U, R.1 u = 0 → P_hat (s₁, u) = 0) ∧
    (∀ u : U, R.2 u = 0 → P_hat (s₂, u) = 0) ∧
    invWeightedSqrt (fun u ↦ P_hat (s₁, u)) R.1 +
      invWeightedSqrt (fun u ↦ P_hat (s₂, u)) R.2 ≤
        √(B + 1) - 1 + marginalS P_hat s₁ + marginalS P_hat s₂}

/-- Unfolding formula for `chiSqCondProjClosedForm`. -/
theorem chiSqCondProjClosedForm_def {S U : Type*} [Fintype U]
    (P_hat : S × U → ℝ) (B : ℝ) (s₁ s₂ : S) :
    chiSqCondProjClosedForm P_hat B s₁ s₂ =
      {R : (U → ℝ) × (U → ℝ) |
        ProbabilityTheory.IsProbDist R.1 ∧ ProbabilityTheory.IsProbDist R.2 ∧
        (∀ u : U, R.1 u = 0 → P_hat (s₁, u) = 0) ∧
        (∀ u : U, R.2 u = 0 → P_hat (s₂, u) = 0) ∧
        invWeightedSqrt (fun u ↦ P_hat (s₁, u)) R.1 +
          invWeightedSqrt (fun u ↦ P_hat (s₂, u)) R.2 ≤
            √(B + 1) - 1 + marginalS P_hat s₁ + marginalS P_hat s₂} := by rfl

/-- Membership characterization for `chiSqCondProjClosedForm`. -/
@[simp, grind =]
theorem mem_chiSqCondProjClosedForm_iff {S U : Type*} [Fintype U]
    {P_hat : S × U → ℝ} {B : ℝ} {s₁ s₂ : S} {R : (U → ℝ) × (U → ℝ)} :
    R ∈ chiSqCondProjClosedForm P_hat B s₁ s₂ ↔
      ProbabilityTheory.IsProbDist R.1 ∧ ProbabilityTheory.IsProbDist R.2 ∧
      (∀ u : U, R.1 u = 0 → P_hat (s₁, u) = 0) ∧
      (∀ u : U, R.2 u = 0 → P_hat (s₂, u) = 0) ∧
      invWeightedSqrt (fun u ↦ P_hat (s₁, u)) R.1 +
        invWeightedSqrt (fun u ↦ P_hat (s₂, u)) R.2 ≤
          √(B + 1) - 1 + marginalS P_hat s₁ + marginalS P_hat s₂ := by
  exact Iff.rfl

private lemma marginalS_le_invWeightedSqrt {S U : Type*} [Fintype S] [Fintype U]
    {P_hat : S × U → ℝ} (hP_hat : ProbabilityTheory.IsProbDist P_hat) (s : S)
    {R : U → ℝ} (hR : ProbabilityTheory.IsProbDist R)
    (hsupp : ∀ u : U, R u = 0 → P_hat (s, u) = 0) :
    marginalS P_hat s ≤ invWeightedSqrt (fun u ↦ P_hat (s, u)) R := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset U)
    (fun u ↦ √(R u)) (fun u ↦ P_hat (s, u) / √(R u))
  have hprod : ∑ u : U, √(R u) * (P_hat (s, u) / √(R u)) = marginalS P_hat s := by
    rw [marginalS_apply]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rcases (hR.nonneg u).eq_or_lt with hu0 | hupos
    · simp [← hu0, hsupp u hu0.symm]
    · have hsqrt : √(R u) ≠ 0 := (Real.sqrt_pos.2 hupos).ne'
      field_simp [hsqrt]
  have h1 : ∑ u : U, (√(R u)) ^ 2 = 1 := by
    simp_rw [Real.sq_sqrt (hR.nonneg _)]
    exact hR.sum_eq_one
  have h2 : ∑ u : U, (P_hat (s, u) / √(R u)) ^ 2 = ∑ u : U, P_hat (s, u) ^ 2 / R u :=
    Finset.sum_congr rfl fun u _ ↦ by rw [div_pow, Real.sq_sqrt (hR.nonneg u)]
  rw [hprod, h1, h2, one_mul] at hcs
  have hsq : (marginalS P_hat s) ^ 2 ≤ (invWeightedSqrt (fun u ↦ P_hat (s, u)) R) ^ 2 := by
    rw [invWeightedSqrt_apply, Real.sq_sqrt (Finset.sum_nonneg fun u _ ↦
      div_nonneg (sq_nonneg _) (hR.nonneg u))]
    exact hcs
  have hm_nn : 0 ≤ marginalS P_hat s := marginalS_nonneg hP_hat s
  nlinarith [invWeightedSqrt_nonneg (fun u ↦ P_hat (s, u)) R]

private lemma invWeightedSqrt_condU_eq {S U : Type*} [Fintype U]
    (P_hat P : S × U → ℝ) {s : S} (hs : 0 < marginalS P s) :
    invWeightedSqrt (fun u ↦ P_hat (s, u)) (condU P s) =
      √(marginalS P s) * √(∑ u : U, P_hat (s, u) ^ 2 / P (s, u)) := by
  rw [invWeightedSqrt_apply, ← Real.sqrt_mul hs.le]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [condU_apply]
  field_simp [hs.ne']

/-- Exact characterization of the conditional distribution projection `\mathcal{F}_{U | s₁, s₂}`
(Theorem `\ref{th:proj_form}` / `\eqref{eq:fuss}` and Appendix `\ref{app:form}`). -/
theorem chiSqCondProj_eq_closedForm {S U : Type*} [Fintype S] [Fintype U]
    {P_hat : S × U → ℝ} (hP_hat : ProbabilityTheory.IsProbDist P_hat)
    {B : ℝ} (hB : 0 ≤ B) {s₁ s₂ : S} (hsne : s₁ ≠ s₂)
    (hs₁ : 0 < marginalS P_hat s₁) (hs₂ : 0 < marginalS P_hat s₂) :
    chiSqCondProj P_hat B s₁ s₂ = chiSqCondProjClosedForm P_hat B s₁ s₂ := by
  classical
  ext ⟨R₁, R₂⟩
  rw [mem_chiSqCondProj_iff, mem_chiSqCondProjClosedForm_iff]
  let Srest : Finset S := Finset.univ.filter fun s ↦ s ≠ s₁ ∧ s ≠ s₂
  have huniv_split : ∀ f : S → ℝ,
      ∑ s : S, f s = f s₁ + f s₂ + ∑ s ∈ Srest, f s := fun f ↦ by
    have hdisj : Disjoint ({s₁, s₂} : Finset S) Srest := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs1
      simp only [Srest, Finset.mem_filter, Finset.mem_univ, true_and] at hs2
      rcases hs1 with rfl | rfl <;> simp at hs2
    have hunion : ({s₁, s₂} : Finset S) ∪ Srest = Finset.univ := by
      ext s
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Srest,
        Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases h1 : s = s₁
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : s = s₂
        · exact Or.inl (Or.inr h2)
        · exact Or.inr ⟨h1, h2⟩
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_pair hsne]
  refine ⟨?_, ?_⟩
  · rintro ⟨P, hP, hproj⟩
    have hP_sum := (mem_chiSqUncertaintySet_iff_sum_sq_div hP_hat).1 hP
    have hPs₁ : 0 < marginalS P s₁ := marginalS_pos_of_mem_chiSqUncertaintySet hP hs₁
    have hPs₂ : 0 < marginalS P s₂ := marginalS_pos_of_mem_chiSqUncertaintySet hP hs₂
    have hR₁_eq : condU P s₁ = R₁ := congr_arg Prod.fst hproj
    have hR₂_eq : condU P s₂ = R₂ := congr_arg Prod.snd hproj
    have hR₁ : ProbabilityTheory.IsProbDist R₁ := hR₁_eq ▸ isProbDist_condU hP_sum.1 hPs₁
    have hR₂ : ProbabilityTheory.IsProbDist R₂ := hR₂_eq ▸ isProbDist_condU hP_sum.1 hPs₂
    have hsupp₁ : ∀ u : U, R₁ u = 0 → P_hat (s₁, u) = 0 := fun u hu0 ↦ by
      have h0 : condU P s₁ u = 0 := by rw [hR₁_eq]; exact hu0
      have hP0 : P (s₁, u) = 0 := by
        rw [← marginalS_mul_condU_eq_of_pos hPs₁ u, h0, mul_zero]
      exact hP_sum.2.1 (s₁, u) hP0
    have hsupp₂ : ∀ u : U, R₂ u = 0 → P_hat (s₂, u) = 0 := fun u hu0 ↦ by
      have h0 : condU P s₂ u = 0 := by rw [hR₂_eq]; exact hu0
      have hP0 : P (s₂, u) = 0 := by
        rw [← marginalS_mul_condU_eq_of_pos hPs₂ u, h0, mul_zero]
      exact hP_sum.2.1 (s₂, u) hP0
    refine ⟨hR₁, hR₂, hsupp₁, hsupp₂, ?_⟩
    set T₁ : ℝ := ∑ u : U, P_hat (s₁, u) ^ 2 / P (s₁, u)
    set T₂ : ℝ := ∑ u : U, P_hat (s₂, u) ^ 2 / P (s₂, u)
    set T₃ : ℝ := ∑ s ∈ Srest, ∑ u : U, P_hat (s, u) ^ 2 / P (s, u)
    have hT_sum : T₁ + T₂ + T₃ ≤ B + 1 := by
      have h := hP_sum.2.2
      rw [Fintype.sum_prod_type, huniv_split] at h
      exact h
    set M₃ : ℝ := ∑ s ∈ Srest, marginalS P s
    set Mhat₃ : ℝ := ∑ s ∈ Srest, marginalS P_hat s
    have hM_sum : marginalS P s₁ + marginalS P s₂ + M₃ = 1 := by
      have h := sum_marginalS_eq_one hP_sum.1
      rw [huniv_split] at h
      exact h
    have hMhat_sum : marginalS P_hat s₁ + marginalS P_hat s₂ + Mhat₃ = 1 := by
      have h := sum_marginalS_eq_one hP_hat
      rw [huniv_split] at h
      exact h
    have hM₃_nn : 0 ≤ M₃ := Finset.sum_nonneg fun s _ ↦ marginalS_nonneg hP_sum.1 s
    have hMhat₃_nn : 0 ≤ Mhat₃ := Finset.sum_nonneg fun s _ ↦ marginalS_nonneg hP_hat s
    have hT₁_nn : 0 ≤ T₁ := Finset.sum_nonneg fun u _ ↦ div_nonneg (sq_nonneg _) (hP_sum.1.nonneg _)
    have hT₂_nn : 0 ≤ T₂ := Finset.sum_nonneg fun u _ ↦ div_nonneg (sq_nonneg _) (hP_sum.1.nonneg _)
    have hT₃_nn : 0 ≤ T₃ := Finset.sum_nonneg fun s _ ↦
      Finset.sum_nonneg fun u _ ↦ div_nonneg (sq_nonneg _) (hP_sum.1.nonneg _)
    have hrest_cs : Mhat₃ ≤ √M₃ * √T₃ := by
      let idx : Finset (S × U) := Srest ×ˢ (Finset.univ : Finset U)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq idx
        (fun p : S × U ↦ √(P p)) (fun p : S × U ↦ P_hat p / √(P p))
      have hprod : ∑ p ∈ idx, √(P p) * (P_hat p / √(P p)) = Mhat₃ := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [marginalS_apply]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rcases (hP_sum.1.nonneg (s, u)).eq_or_lt with hp0 | hppos
        · simp [← hp0, hP_sum.2.1 (s, u) hp0.symm]
        · have hsqrt : √(P (s, u)) ≠ 0 := (Real.sqrt_pos.2 hppos).ne'
          field_simp [hsqrt]
      have h1 : ∑ p ∈ idx, (√(P p)) ^ 2 = M₃ := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp_rw [Real.sq_sqrt (hP_sum.1.nonneg _)]
        rw [marginalS_apply]
      have h2 : ∑ p ∈ idx, (P_hat p / √(P p)) ^ 2 = T₃ := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
        rw [div_pow, Real.sq_sqrt (hP_sum.1.nonneg _)]
      rw [hprod, h1, h2] at hcs
      have hsq : Mhat₃ ^ 2 ≤ (√M₃ * √T₃) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hM₃_nn, Real.sq_sqrt hT₃_nn]
        exact hcs
      nlinarith [mul_nonneg (Real.sqrt_nonneg M₃) (Real.sqrt_nonneg T₃)]
    have hcs3 : (√(marginalS P s₁) * √T₁ + √(marginalS P s₂) * √T₂ + √M₃ * √T₃) ^ 2 ≤
        T₁ + T₂ + T₃ := by
      have hlag :
          (√(marginalS P s₁) * √T₁ + √(marginalS P s₂) * √T₂ + √M₃ * √T₃) ^ 2 +
            (√(marginalS P s₁) * √T₂ - √(marginalS P s₂) * √T₁) ^ 2 +
            (√(marginalS P s₁) * √T₃ - √M₃ * √T₁) ^ 2 +
            (√(marginalS P s₂) * √T₃ - √M₃ * √T₂) ^ 2 =
          ((√(marginalS P s₁)) ^ 2 + (√(marginalS P s₂)) ^ 2 + (√M₃) ^ 2) *
            ((√T₁) ^ 2 + (√T₂) ^ 2 + (√T₃) ^ 2) := by ring
      rw [Real.sq_sqrt hPs₁.le, Real.sq_sqrt hPs₂.le, Real.sq_sqrt hM₃_nn,
        Real.sq_sqrt hT₁_nn, Real.sq_sqrt hT₂_nn, Real.sq_sqrt hT₃_nn, hM_sum, one_mul] at hlag
      nlinarith [sq_nonneg (√(marginalS P s₁) * √T₂ - √(marginalS P s₂) * √T₁),
        sq_nonneg (√(marginalS P s₁) * √T₃ - √M₃ * √T₁),
        sq_nonneg (√(marginalS P s₂) * √T₃ - √M₃ * √T₂)]
    have hL_nn : 0 ≤ √(marginalS P s₁) * √T₁ + √(marginalS P s₂) * √T₂ + √M₃ * √T₃ := by
      positivity
    have hL_le : √(marginalS P s₁) * √T₁ + √(marginalS P s₂) * √T₂ + √M₃ * √T₃ ≤ √(B + 1) := by
      have hsq : (√(marginalS P s₁) * √T₁ + √(marginalS P s₂) * √T₂ + √M₃ * √T₃) ^ 2 ≤
          (√(B + 1)) ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]
        exact hcs3.trans hT_sum
      nlinarith [Real.sqrt_nonneg (B + 1)]
    rw [← hR₁_eq, ← hR₂_eq, invWeightedSqrt_condU_eq P_hat P hPs₁,
      invWeightedSqrt_condU_eq P_hat P hPs₂]
    change √(marginalS P s₁) * √T₁ + √(marginalS P s₂) * √T₂ ≤
      √(B + 1) - 1 + marginalS P_hat s₁ + marginalS P_hat s₂
    linarith
  · rintro ⟨hR₁, hR₂, hsupp₁, hsupp₂, hbound⟩
    set κ₁ : ℝ := invWeightedSqrt (fun u ↦ P_hat (s₁, u)) R₁
    set κ₂ : ℝ := invWeightedSqrt (fun u ↦ P_hat (s₂, u)) R₂
    set κ₃ : ℝ := 1 - marginalS P_hat s₁ - marginalS P_hat s₂
    set K : ℝ := κ₁ + κ₂ + κ₃
    have hκ₁_ge : marginalS P_hat s₁ ≤ κ₁ :=
      marginalS_le_invWeightedSqrt hP_hat s₁ hR₁ hsupp₁
    have hκ₂_ge : marginalS P_hat s₂ ≤ κ₂ :=
      marginalS_le_invWeightedSqrt hP_hat s₂ hR₂ hsupp₂
    have hκ₁_pos : 0 < κ₁ := hs₁.trans_le hκ₁_ge
    have hκ₂_pos : 0 < κ₂ := hs₂.trans_le hκ₂_ge
    have hκ₃_eq : κ₃ = ∑ s ∈ Srest, marginalS P_hat s := by
      have h := sum_marginalS_eq_one hP_hat
      rw [huniv_split] at h
      dsimp [κ₃]; linarith
    have hκ₃_nn : 0 ≤ κ₃ := by
      rw [hκ₃_eq]; exact Finset.sum_nonneg fun s _ ↦ marginalS_nonneg hP_hat s
    have hK_ge1 : 1 ≤ K := by dsimp [K, κ₃]; linarith
    have hK_pos : 0 < K := zero_lt_one.trans_le hK_ge1
    have hK_le : K ≤ √(B + 1) := by dsimp [K, κ₃]; linarith
    let P : S × U → ℝ := fun p ↦
      if p.1 = s₁ then (κ₁ / K) * R₁ p.2
      else if p.1 = s₂ then (κ₂ / K) * R₂ p.2
      else (1 / K) * P_hat p
    have hP_nn : ∀ p, 0 ≤ P p := fun ⟨s, u⟩ ↦ by
      dsimp [P]
      split_ifs
      · exact mul_nonneg (div_nonneg hκ₁_pos.le hK_pos.le) (hR₁.nonneg u)
      · exact mul_nonneg (div_nonneg hκ₂_pos.le hK_pos.le) (hR₂.nonneg u)
      · exact mul_nonneg (div_nonneg zero_le_one hK_pos.le) (hP_hat.nonneg (s, u))
    have hP_marg₁ : marginalS P s₁ = κ₁ / K := by
      simp only [marginalS_apply, P, ↓reduceIte, ← Finset.mul_sum, hR₁.sum_eq_one, mul_one]
    have hP_marg₂ : marginalS P s₂ = κ₂ / K := by
      simp only [marginalS_apply, P, hsne.symm, ↓reduceIte, ← Finset.mul_sum, hR₂.sum_eq_one,
        mul_one]
    have hP_marg_rest : ∀ s ∈ Srest, marginalS P s = (1 / K) * marginalS P_hat s := fun s hs ↦ by
      simp only [Srest, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      simp only [marginalS_apply, P, hs.1, hs.2, ↓reduceIte, ← Finset.mul_sum]
    have hP_sum1 : ∑ p : S × U, P p = 1 := by
      rw [Fintype.sum_prod_type]
      simp_rw [← marginalS_apply]
      rw [huniv_split, hP_marg₁, hP_marg₂,
        Finset.sum_congr rfl fun s hs ↦ hP_marg_rest s hs, ← Finset.mul_sum, ← hκ₃_eq]
      dsimp [K]; field_simp [hK_pos.ne']
    have hP_prob : ProbabilityTheory.IsProbDist P :=
      ProbabilityTheory.isProbDist_iff.2 ⟨hP_nn, hP_sum1⟩
    have hP_supp : ∀ p : S × U, P p = 0 → P_hat p = 0 := fun ⟨s, u⟩ hp0 ↦ by
      dsimp [P] at hp0
      split_ifs at hp0 with hs1 hs2
      · subst hs1
        have hRu : R₁ u = 0 := (mul_eq_zero.1 hp0).resolve_left (div_pos hκ₁_pos hK_pos).ne'
        exact hsupp₁ u hRu
      · subst hs2
        have hRu : R₂ u = 0 := (mul_eq_zero.1 hp0).resolve_left (div_pos hκ₂_pos hK_pos).ne'
        exact hsupp₂ u hRu
      · exact (mul_eq_zero.1 hp0).resolve_left (div_pos zero_lt_one hK_pos).ne'
    have hP_chi2 : ∑ p : S × U, P_hat p ^ 2 / P p ≤ B + 1 := by
      rw [Fintype.sum_prod_type, huniv_split]
      have hterm₁ : ∑ u : U, P_hat (s₁, u) ^ 2 / P (s₁, u) = K * κ₁ := by
        have h1 : ∑ u : U, P_hat (s₁, u) ^ 2 / P (s₁, u) =
            (K / κ₁) * ∑ u : U, P_hat (s₁, u) ^ 2 / R₁ u := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp only [P, ↓reduceIte]
          field_simp [hκ₁_pos.ne', hK_pos.ne']
        have hκ₁_sq : ∑ u : U, P_hat (s₁, u) ^ 2 / R₁ u = κ₁ ^ 2 := by
          dsimp [κ₁]
          rw [invWeightedSqrt_apply, Real.sq_sqrt (Finset.sum_nonneg fun u _ ↦
            div_nonneg (sq_nonneg _) (hR₁.nonneg u))]
        rw [h1, hκ₁_sq]; field_simp [hκ₁_pos.ne']
      have hterm₂ : ∑ u : U, P_hat (s₂, u) ^ 2 / P (s₂, u) = K * κ₂ := by
        have h1 : ∑ u : U, P_hat (s₂, u) ^ 2 / P (s₂, u) =
            (K / κ₂) * ∑ u : U, P_hat (s₂, u) ^ 2 / R₂ u := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp only [P, hsne.symm, ↓reduceIte]
          field_simp [hκ₂_pos.ne', hK_pos.ne']
        have hκ₂_sq : ∑ u : U, P_hat (s₂, u) ^ 2 / R₂ u = κ₂ ^ 2 := by
          dsimp [κ₂]
          rw [invWeightedSqrt_apply, Real.sq_sqrt (Finset.sum_nonneg fun u _ ↦
            div_nonneg (sq_nonneg _) (hR₂.nonneg u))]
        rw [h1, hκ₂_sq]; field_simp [hκ₂_pos.ne']
      have hterm₃ : ∑ s ∈ Srest, ∑ u : U, P_hat (s, u) ^ 2 / P (s, u) = K * κ₃ := by
        rw [hκ₃_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        simp only [Srest, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        rw [marginalS_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        simp only [P, hs.1, hs.2, ↓reduceIte]
        rcases (hP_hat.nonneg (s, u)).eq_or_lt with h0 | hpos
        · simp [← h0]
        · field_simp [hK_pos.ne', hpos.ne']
      rw [hterm₁, hterm₂, hterm₃]
      have hK_sq : K * κ₁ + K * κ₂ + K * κ₃ = K ^ 2 := by dsimp [K]; ring
      rw [hK_sq]
      calc
        K ^ 2 ≤ (√(B + 1)) ^ 2 := by nlinarith
        _ = B + 1 := Real.sq_sqrt (by linarith)
    refine ⟨P, (mem_chiSqUncertaintySet_iff_sum_sq_div hP_hat).2 ⟨hP_prob, hP_supp, hP_chi2⟩, ?_⟩
    rw [condPairProj_apply]
    ext1
    · ext u
      dsimp only
      rw [condU_apply, hP_marg₁]
      simp only [P, ↓reduceIte]
      field_simp [hκ₁_pos.ne', hK_pos.ne']
    · ext u
      dsimp only
      rw [condU_apply, hP_marg₂]
      simp only [P, hsne.symm, ↓reduceIte]
      field_simp [hκ₂_pos.ne', hK_pos.ne']

/-- Convexity of the conditional distribution projection `chiSqCondProj P_hat B s₁ s₂`. -/
theorem convex_chiSqCondProj {S U : Type*} [Fintype S] [Fintype U]
    {P_hat : S × U → ℝ} (hP_hat : ProbabilityTheory.IsProbDist P_hat)
    {B : ℝ} (hB : 0 ≤ B) {s₁ s₂ : S} (hsne : s₁ ≠ s₂)
    (hs₁ : 0 < marginalS P_hat s₁) (hs₂ : 0 < marginalS P_hat s₂) :
    Convex ℝ (chiSqCondProj P_hat B s₁ s₂) := by
  rw [chiSqCondProj_eq_closedForm hP_hat hB hsne hs₁ hs₂]
  rintro ⟨R₁, R₂⟩ ⟨hR₁, hR₂, hsR₁, hsR₂, hsumR⟩ ⟨Q₁, Q₂⟩ ⟨hQ₁, hQ₂, hsQ₁, hsQ₂, hsumQ⟩ a b ha hb hab
  rw [mem_chiSqCondProjClosedForm_iff]
  have h1 : ProbabilityTheory.IsProbDist (a • R₁ + b • Q₁) := ProbabilityTheory.isProbDist_iff.2
    ⟨fun u ↦ add_nonneg (mul_nonneg ha (hR₁.nonneg u)) (mul_nonneg hb (hQ₁.nonneg u)), by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hR₁.sum_eq_one, hQ₁.sum_eq_one, mul_one]; exact hab⟩
  have h2 : ProbabilityTheory.IsProbDist (a • R₂ + b • Q₂) := ProbabilityTheory.isProbDist_iff.2
    ⟨fun u ↦ add_nonneg (mul_nonneg ha (hR₂.nonneg u)) (mul_nonneg hb (hQ₂.nonneg u)), by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hR₂.sum_eq_one, hQ₂.sum_eq_one, mul_one]; exact hab⟩
  have hc1 := convexOn_invWeightedSqrt (fun u ↦ P_hat (s₁, u))
  have hc2 := convexOn_invWeightedSqrt (fun u ↦ P_hat (s₂, u))
  have hm1 := hc1.1 ⟨hR₁.nonneg, hsR₁⟩ ⟨hQ₁.nonneg, hsQ₁⟩ ha hb hab
  have hm2 := hc2.1 ⟨hR₂.nonneg, hsR₂⟩ ⟨hQ₂.nonneg, hsQ₂⟩ ha hb hab
  have hi1 := hc1.2 ⟨hR₁.nonneg, hsR₁⟩ ⟨hQ₁.nonneg, hsQ₁⟩ ha hb hab
  have hi2 := hc2.2 ⟨hR₂.nonneg, hsR₂⟩ ⟨hQ₂.nonneg, hsQ₂⟩ ha hb hab
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    at hi1 hi2 hsumR hsumQ ⊢
  refine ⟨h1, h2, hm1.2, hm2.2, ?_⟩
  have hcomb :
      a * (invWeightedSqrt (fun u ↦ P_hat (s₁, u)) R₁ +
          invWeightedSqrt (fun u ↦ P_hat (s₂, u)) R₂) +
        b * (invWeightedSqrt (fun u ↦ P_hat (s₁, u)) Q₁ +
          invWeightedSqrt (fun u ↦ P_hat (s₂, u)) Q₂) ≤
      (a + b) * (√(B + 1) - 1 + marginalS P_hat s₁ + marginalS P_hat s₂) := by
    nlinarith
  rw [hab, one_mul] at hcomb
  linarith

end ClosedFormProjection

end Papers.arxiv_2205_05015
