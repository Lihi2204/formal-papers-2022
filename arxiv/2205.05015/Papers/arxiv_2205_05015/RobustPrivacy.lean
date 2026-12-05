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

public import Papers.arxiv_2205_05015.ConditionalProjection

import Mathlib.Analysis.MeanInequalities
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Support Function of the Conditional Distribution Projection

Formalization of Theorem `\ref{th:proj_support}` and Appendix C of Goseling and
Lopuhaä-Zwakenberg (`arXiv:2205.05015v1`):

1. **Dual objective (`projSupportDualObj`)**: closed-form dual objective for the support function
   of `chiSqCondProj P_hat B s₁ s₂`.
2. **Slater point and intrinsic interior (`exists_slaterPoint_chiSqCondProj`,
   `intrinsicInterior_image_chiSqCondProj_nonempty`)**: strictly positive conditional pair
   witness and nonemptiness of the intrinsic interior of the embedded conditional projection.
3. **Weak and strong duality (`supportFun_chiSqCondProj_le_projSupportDualObj`,
   `exists_supportFun_chiSqCondProj_eq`, `supportFun_chiSqCondProj_eq_sInf`)**: exact closed-form
   minimization formula for `\delta^*(v_1, v_2 \mid \mathcal{F}_{U | s_1, s_2})`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Set
open scoped BigOperators

namespace Papers.arxiv_2205_05015

section ConditionalProjectionSupport

/-- Dual objective for the support function of `chiSqCondProj P_hat B s₁ s₂`
(Theorem `\ref{th:proj_support}`). -/
noncomputable def projSupportDualObj {S U : Type*} [Fintype U] [Nonempty U]
    (P_hat : S × U → ℝ) (B : ℝ) (s₁ s₂ : S) (v₁ v₂ w₁ w₂ : U → ℝ) (c : ℝ) : ℝ :=
  -(2 ^ (-(2 : ℝ) / 3) + 2 ^ ((1 : ℝ) / 3)) * c ^ ((2 : ℝ) / 3) *
      ((∑ u : U, P_hat (s₁, u) * √(w₁ u - v₁ u)) ^ ((2 : ℝ) / 3) +
        (∑ u : U, P_hat (s₂, u) * √(w₂ u - v₂ u)) ^ ((2 : ℝ) / 3)) +
    Finset.univ.sup' Finset.univ_nonempty w₁ +
    Finset.univ.sup' Finset.univ_nonempty w₂ +
    c * (√(B + 1) - 1 + marginalS P_hat s₁ + marginalS P_hat s₂)

/-- Unfolding formula for `projSupportDualObj`. -/
theorem projSupportDualObj_def {S U : Type*} [Fintype U] [Nonempty U]
    (P_hat : S × U → ℝ) (B : ℝ) (s₁ s₂ : S) (v₁ v₂ w₁ w₂ : U → ℝ) (c : ℝ) :
    projSupportDualObj P_hat B s₁ s₂ v₁ v₂ w₁ w₂ c =
      -(2 ^ (-(2 : ℝ) / 3) + 2 ^ ((1 : ℝ) / 3)) * c ^ ((2 : ℝ) / 3) *
          ((∑ u : U, P_hat (s₁, u) * √(w₁ u - v₁ u)) ^ ((2 : ℝ) / 3) +
            (∑ u : U, P_hat (s₂, u) * √(w₂ u - v₂ u)) ^ ((2 : ℝ) / 3)) +
        Finset.univ.sup' Finset.univ_nonempty w₁ +
        Finset.univ.sup' Finset.univ_nonempty w₂ +
        c * (√(B + 1) - 1 + marginalS P_hat s₁ + marginalS P_hat s₂) := by rfl

/-- Pointwise evaluation formula for `projSupportDualObj`. -/
@[simp, grind =]
theorem projSupportDualObj_apply {S U : Type*} [Fintype U] [Nonempty U]
    (P_hat : S × U → ℝ) (B : ℝ) (s₁ s₂ : S) (v₁ v₂ w₁ w₂ : U → ℝ) (c : ℝ) :
    projSupportDualObj P_hat B s₁ s₂ v₁ v₂ w₁ w₂ c =
      -(2 ^ (-(2 : ℝ) / 3) + 2 ^ ((1 : ℝ) / 3)) * c ^ ((2 : ℝ) / 3) *
          ((∑ u : U, P_hat (s₁, u) * √(w₁ u - v₁ u)) ^ ((2 : ℝ) / 3) +
            (∑ u : U, P_hat (s₂, u) * √(w₂ u - v₂ u)) ^ ((2 : ℝ) / 3)) +
        Finset.univ.sup' Finset.univ_nonempty w₁ +
        Finset.univ.sup' Finset.univ_nonempty w₂ +
        c * (√(B + 1) - 1 + marginalS P_hat s₁ + marginalS P_hat s₂) := by rfl

private lemma isOpen_setOf_forall_lt_sum {U : Type*} [Finite U] (a : ℝ) :
    IsOpen {x : U ⊕ U → ℝ | ∀ i, a < x i} := by
  have heq : {x : U ⊕ U → ℝ | ∀ i, a < x i} = ⋂ i : U ⊕ U, (fun x : U ⊕ U → ℝ ↦ x i) ⁻¹' Ioi a := by
    ext x; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (continuous_apply i)

private lemma mem_intrinsicInterior_prodStdSimplex {U : Type*} [Fintype U]
    {R₁ R₂ : U → ℝ} (hR₁ : ProbabilityTheory.IsProbDist R₁) (hR₂ : ProbabilityTheory.IsProbDist R₂)
    (hpos₁ : ∀ u, 0 < R₁ u) (hpos₂ : ∀ u, 0 < R₂ u) :
    Sum.elim R₁ R₂ ∈ intrinsicInterior ℝ
      (prodFunctionSet {R : U → ℝ | ProbabilityTheory.IsProbDist R}
        {R : U → ℝ | ProbabilityTheory.IsProbDist R}) := by
  let Sprod := prodFunctionSet {R : U → ℝ | ProbabilityTheory.IsProbDist R}
    {R : U → ℝ | ProbabilityTheory.IsProbDist R}
  rw [TauCeti.mem_intrinsicInterior_iff_eventually]
  refine ⟨subset_affineSpan ℝ Sprod (mem_prodFunctionSet_iff.2 ⟨hR₁, hR₂⟩), ?_⟩
  have hpos : ∀ i : U ⊕ U, 0 < Sum.elim R₁ R₂ i := fun i ↦ by cases i <;> simp [hpos₁, hpos₂]
  filter_upwards [(isOpen_setOf_forall_lt_sum (0 : ℝ)).mem_nhds hpos] with Q hQpos hQaff
  let L₁ : (U ⊕ U → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun X ↦ ∑ u : U, X (Sum.inl u), map_add' := fun _ _ ↦ Finset.sum_add_distrib,
      map_smul' := fun _ _ ↦ by simp [smul_eq_mul, Finset.mul_sum] }
  let L₂ : (U ⊕ U → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun X ↦ ∑ u : U, X (Sum.inr u), map_add' := fun _ _ ↦ Finset.sum_add_distrib,
      map_smul' := fun _ _ ↦ by simp [smul_eq_mul, Finset.mul_sum] }
  let H : AffineSubspace ℝ (U ⊕ U → ℝ) :=
    AffineSubspace.mk' (Sum.elim R₁ R₂) (LinearMap.ker L₁ ⊓ LinearMap.ker L₂)
  have hsub : Sprod ⊆ (H : Set (U ⊕ U → ℝ)) := fun X hX ↦ by
    rw [mem_prodFunctionSet_iff] at hX
    change X -ᵥ Sum.elim R₁ R₂ ∈ LinearMap.ker L₁ ⊓ LinearMap.ker L₂
    rw [vsub_eq_sub, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker, map_sub, map_sub]
    refine ⟨?_, ?_⟩
    · change ∑ u : U, X (Sum.inl u) - ∑ u : U, R₁ u = 0
      rw [hX.1.sum_eq_one, hR₁.sum_eq_one, sub_self]
    · change ∑ u : U, X (Sum.inr u) - ∑ u : U, R₂ u = 0
      rw [hX.2.sum_eq_one, hR₂.sum_eq_one, sub_self]
  have hQH : Q ∈ (H : Set (U ⊕ U → ℝ)) := affineSpan_le.2 hsub hQaff
  change Q -ᵥ Sum.elim R₁ R₂ ∈ LinearMap.ker L₁ ⊓ LinearMap.ker L₂ at hQH
  rw [vsub_eq_sub, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker, map_sub, map_sub]
    at hQH
  have hQ₁sum : ∑ u : U, Q (Sum.inl u) = 1 :=
    sub_eq_zero.1 hQH.1 |>.trans hR₁.sum_eq_one
  have hQ₂sum : ∑ u : U, Q (Sum.inr u) = 1 :=
    sub_eq_zero.1 hQH.2 |>.trans hR₂.sum_eq_one
  rw [mem_prodFunctionSet_iff]
  exact ⟨ProbabilityTheory.isProbDist_iff.2 ⟨fun u ↦ (hQpos (Sum.inl u)).le, hQ₁sum⟩,
    ProbabilityTheory.isProbDist_iff.2 ⟨fun u ↦ (hQpos (Sum.inr u)).le, hQ₂sum⟩⟩

/-- Slater point for the conditional pair projection `chiSqCondProj P_hat B s₁ s₂` when `0 < B`
and `s₁ ≠ s₂` have positive nominal marginals: there exist strictly positive conditional
distributions `R₁, R₂` strictly satisfying the inverse-weighted `\ell_2` norm bound. -/
theorem exists_slaterPoint_chiSqCondProj
    {S U : Type*} [Fintype S] [Fintype U] [Nonempty U]
    {P_hat : S × U → ℝ} (hP_hat : ProbabilityTheory.IsProbDist P_hat)
    {B : ℝ} (hB : 0 < B) {s₁ s₂ : S} (hsne : s₁ ≠ s₂)
    (hs₁ : 0 < marginalS P_hat s₁) (hs₂ : 0 < marginalS P_hat s₂) :
    ∃ R₁ R₂ : U → ℝ,
      ProbabilityTheory.IsProbDist R₁ ∧ ProbabilityTheory.IsProbDist R₂ ∧
      (∀ u, 0 < R₁ u) ∧ (∀ u, 0 < R₂ u) ∧
      invWeightedSqrt (fun u ↦ P_hat (s₁, u)) R₁ +
        invWeightedSqrt (fun u ↦ P_hat (s₂, u)) R₂ <
          √(B + 1) - 1 + marginalS P_hat s₁ + marginalS P_hat s₂ := by
  classical
  have hsqrtB : 1 < √(B + 1) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num; linarith)
  set θ : ℝ := (√(B + 1) - 1) / (2 * √(B + 1))
  have hθ_pos : 0 < θ := div_pos (by linarith) (by positivity)
  have h1θ : 0 < 1 - θ := by
    have : θ < 1 / 2 := by dsimp [θ]; rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith
    linarith
  set m : ℝ := (Fintype.card U : ℝ)
  have hm : 0 < m := Nat.cast_pos.2 Fintype.card_pos
  let R : S → U → ℝ := fun s u ↦ (1 - θ) * condU P_hat s u + θ * (1 / m)
  have hR_pos : ∀ s u, 0 < R s u := fun s u ↦ by
    dsimp [R]; linarith [mul_nonneg h1θ.le (condU_nonneg hP_hat s u),
      mul_pos hθ_pos (div_pos zero_lt_one hm)]
  have hR_prob : ∀ s, 0 < marginalS P_hat s → ProbabilityTheory.IsProbDist (R s) := fun s hs ↦ by
    refine ProbabilityTheory.isProbDist_iff.2 ⟨fun u ↦ (hR_pos s u).le, ?_⟩
    simp only [R, Finset.sum_add_distrib, ← Finset.mul_sum, sum_condU_eq_one hs.ne',
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (1 - θ) * 1 + θ * (m * (1 / m)) = 1
    rw [mul_one_div_cancel hm.ne']; ring
  have hbound : ∀ s, 0 < marginalS P_hat s →
      invWeightedSqrt (fun u ↦ P_hat (s, u)) (R s) ≤ marginalS P_hat s / √(1 - θ) := fun s hs ↦ by
    rw [invWeightedSqrt_apply, ← Real.sqrt_sq hs.le, ← Real.sqrt_div (sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ u : U, P_hat (s, u) ^ 2 / R s u
        ≤ ∑ u : U, marginalS P_hat s * P_hat (s, u) / (1 - θ) := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          rcases (hP_hat.nonneg (s, u)).eq_or_lt with h0 | hpos
          · simp [← h0]
          · have hge : (1 - θ) * condU P_hat s u ≤ R s u := by
              dsimp [R]; linarith [mul_nonneg hθ_pos.le (div_nonneg zero_le_one hm.le)]
            have hcond_pos : 0 < condU P_hat s u := by rw [condU_apply]; exact div_pos hpos hs
            calc P_hat (s, u) ^ 2 / R s u
                ≤ P_hat (s, u) ^ 2 / ((1 - θ) * condU P_hat s u) :=
                  div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos h1θ hcond_pos) hge
              _ = marginalS P_hat s * P_hat (s, u) / (1 - θ) := by
                  rw [condU_apply]; field_simp [hs.ne', h1θ.ne', hpos.ne']
      _ = (marginalS P_hat s) ^ 2 / (1 - θ) := by
          simp_rw [← Finset.sum_div, ← Finset.mul_sum, marginalS_apply]; ring
  have hmsum_le1 : marginalS P_hat s₁ + marginalS P_hat s₂ ≤ 1 := by
    rw [← Finset.sum_pair hsne, ← sum_marginalS_eq_one hP_hat]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun s _ _ ↦ marginalS_nonneg hP_hat s
  have hinv_sqrt : 1 / √(1 - θ) < √(B + 1) := by
    have hsq : (1 / √(1 - θ)) ^ 2 < (√(B + 1)) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt h1θ.le, Real.sq_sqrt (by linarith), div_lt_iff₀ h1θ,
        show (B + 1) * (1 - θ) = (B + 1) * (√(B + 1) + 1) / (2 * √(B + 1)) by
          dsimp [θ]; field_simp [show √(B + 1) ≠ 0 by positivity]; ring,
        lt_div_iff₀ (by positivity)]
      nlinarith [Real.mul_self_sqrt (by linarith : 0 ≤ B + 1)]
    nlinarith [div_nonneg zero_le_one (Real.sqrt_nonneg (1 - θ)), Real.sqrt_nonneg (B + 1)]
  set M : ℝ := marginalS P_hat s₁ + marginalS P_hat s₂
  have hM_pos : 0 < M := add_pos hs₁ hs₂
  have hratio : marginalS P_hat s₁ / √(1 - θ) + marginalS P_hat s₂ / √(1 - θ) <
      √(B + 1) - 1 + marginalS P_hat s₁ + marginalS P_hat s₂ := by
    rw [← add_div, show (marginalS P_hat s₁ + marginalS P_hat s₂) / √(1 - θ) =
      M * (1 / √(1 - θ)) by dsimp [M]; ring]
    nlinarith
  exact ⟨R s₁, R s₂, hR_prob s₁ hs₁, hR_prob s₂ hs₂, hR_pos s₁, hR_pos s₂,
    by linarith [hbound s₁ hs₁, hbound s₂ hs₂]⟩

private def condProjDom {S U : Type*} (P_hat : S × U → ℝ) (s₁ s₂ : S) :
    Fin 2 → Set (U → ℝ) :=
  Fin.cases {R : U → ℝ | (∀ u, 0 ≤ R u) ∧ (∀ u, R u = 0 → P_hat (s₁, u) = 0)}
    (fun _ ↦ {R : U → ℝ | (∀ u, 0 ≤ R u) ∧ (∀ u, R u = 0 → P_hat (s₂, u) = 0)})

private noncomputable def condProjFun {S U : Type*} [Fintype U]
    (P_hat : S × U → ℝ) (B : ℝ) (s₁ s₂ : S) :
    Fin 2 → (U → ℝ) → ℝ :=
  fun i R ↦ Fin.cases
    (invWeightedSqrt (fun u ↦ P_hat (s₁, u)) R -
      (√(B + 1) - 1 + marginalS P_hat s₁ + marginalS P_hat s₂) / 2)
    (fun _ ↦ invWeightedSqrt (fun u ↦ P_hat (s₂, u)) R -
      (√(B + 1) - 1 + marginalS P_hat s₁ + marginalS P_hat s₂) / 2) i

private lemma fin_cases_two_one {α : Sort*} (a b : α) :
    Fin.cases a (fun _ ↦ b) (1 : Fin 2) = b := rfl

private lemma convex_image_sublevelSet_condProj {S U : Type*} [Fintype U]
    (P_hat : S × U → ℝ) (B : ℝ) (s₁ s₂ : S) :
    (∀ j : Fin 2, ConvexOn ℝ (condProjDom P_hat s₁ s₂ j) (condProjFun P_hat B s₁ s₂ j)) ∧
      Convex ℝ ((fun X : Fin 2 × U → ℝ ↦ Sum.elim (fun u ↦ X (0, u)) (fun u ↦ X (1, u))) ''
        sublevelSet (condProjDom P_hat s₁ s₂) (condProjFun P_hat B s₁ s₂)) := by
  set Cconst : ℝ := √(B + 1) - 1 + marginalS P_hat s₁ + marginalS P_hat s₂
  have hsub : ∀ κ : U → ℝ,
      ConvexOn ℝ {R : U → ℝ | (∀ u, 0 ≤ R u) ∧ (∀ u, R u = 0 → κ u = 0)}
        (fun R ↦ invWeightedSqrt κ R - Cconst / 2) := fun κ ↦
    ⟨(convexOn_invWeightedSqrt κ).1, fun R₁ hR₁ R₂ hR₂ a b ha hb hab ↦ by
      have h1 := (convexOn_invWeightedSqrt κ).2 hR₁ hR₂ ha hb hab
      simp only [smul_eq_mul] at h1 ⊢
      have hc : (a + b) * (Cconst / 2) = Cconst / 2 := by rw [hab, one_mul]
      linarith⟩
  have hh_conv : ∀ j : Fin 2,
      ConvexOn ℝ (condProjDom P_hat s₁ s₂ j) (condProjFun P_hat B s₁ s₂ j) := fun j ↦ by
    fin_cases j
    · exact hsub fun u ↦ P_hat (s₁, u)
    · exact hsub fun u ↦ P_hat (s₂, u)
  refine ⟨hh_conv, ?_⟩
  rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩ a b ha hb hab
  rw [mem_sublevelSet_iff] at hX hY
  refine ⟨a • X + b • Y, (mem_sublevelSet_iff).2
    ⟨fun j ↦ (hh_conv j).1 (hX.1 j) (hY.1 j) ha hb hab, ?_⟩, ?_⟩
  · have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
      (hh_conv j).2 (hX.1 j) (hY.1 j) ha hb hab
    have hfun : ∀ j : Fin 2, (fun i ↦ (a • X + b • Y) (j, i)) =
        (a • fun i ↦ X (j, i)) + b • fun i ↦ Y (j, i) := fun _ ↦ rfl
    simp_rw [hfun]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, smul_eq_mul] at hsum
    nlinarith [hX.2, hY.2]
  · ext x; cases x <;> simp

private lemma image_sumElim_chiSqCondProj_eq
    {S U : Type*} [Fintype S] [Fintype U]
    {P_hat : S × U → ℝ} (hP_hat : ProbabilityTheory.IsProbDist P_hat)
    {B : ℝ} (hB : 0 ≤ B) {s₁ s₂ : S} (hsne : s₁ ≠ s₂)
    (hs₁ : 0 < marginalS P_hat s₁) (hs₂ : 0 < marginalS P_hat s₂) :
    ((fun R : (U → ℝ) × (U → ℝ) ↦ Sum.elim R.1 R.2) '' chiSqCondProj P_hat B s₁ s₂) =
      prodFunctionSet {R : U → ℝ | ProbabilityTheory.IsProbDist R}
        {R : U → ℝ | ProbabilityTheory.IsProbDist R} ∩
        ((fun X : Fin 2 × U → ℝ ↦ Sum.elim (fun u ↦ X (0, u)) (fun u ↦ X (1, u))) ''
          sublevelSet (condProjDom P_hat s₁ s₂) (condProjFun P_hat B s₁ s₂)) := by
  rw [chiSqCondProj_eq_closedForm hP_hat hB hsne hs₁ hs₂]
  ext X
  simp only [Set.mem_image, mem_chiSqCondProjClosedForm_iff, Set.mem_inter_iff,
    mem_prodFunctionSet_iff, mem_sublevelSet_iff, Fin.sum_univ_two,
    condProjDom, condProjFun, Fin.cases_zero, fin_cases_two_one]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨R₁, R₂⟩, ⟨hR₁, hR₂, hsR₁, hsR₂, hsumR⟩, hR_eq⟩
    refine ⟨⟨by simpa [← hR_eq] using hR₁, by simpa [← hR_eq] using hR₂⟩,
      fun p ↦ Fin.cases R₁ (fun _ ↦ R₂) p.1 p.2, ⟨fun j ↦ ?_, ?_⟩, ?_⟩
    · fin_cases j
      · exact ⟨hR₁.nonneg, hsR₁⟩
      · exact ⟨hR₂.nonneg, hsR₂⟩
    · have h1 : (fun i ↦ Fin.cases (n := 1) R₁ (fun _ ↦ R₂) 0 i) = R₁ := rfl
      have h2 : (fun i ↦ Fin.cases (n := 1) R₁ (fun _ ↦ R₂) 1 i) = R₂ := rfl
      rw [h1, h2]; linarith
    · ext x; cases x <;> [exact congr_fun hR_eq (Sum.inl _); exact congr_fun hR_eq (Sum.inr _)]
  · rintro ⟨⟨hX₁, hX₂⟩, Y, ⟨hYD, hYh⟩, hY_eq⟩
    have hY0 := hYD 0
    have hY1 := hYD 1
    simp only [Fin.cases_zero, fin_cases_two_one] at hY0 hY1
    refine ⟨(fun u ↦ Y (0, u), fun u ↦ Y (1, u)), ⟨?_, ?_, hY0.2, hY1.2, by linarith⟩, ?_⟩
    · simpa [← hY_eq] using hX₁
    · simpa [← hY_eq] using hX₂
    · ext x; cases x <;> [exact congr_fun hY_eq (Sum.inl _); exact congr_fun hY_eq (Sum.inr _)]

private lemma mem_intrinsicInterior_condProjSublevel
    {S U : Type*} [Fintype U]
    (P_hat : S × U → ℝ) (B : ℝ) (s₁ s₂ : S)
    {R₁₀ R₂₀ : U → ℝ} (hR₁₀_pos : ∀ u, 0 < R₁₀ u) (hR₂₀_pos : ∀ u, 0 < R₂₀ u)
    (hR₀_lt : invWeightedSqrt (fun u ↦ P_hat (s₁, u)) R₁₀ +
      invWeightedSqrt (fun u ↦ P_hat (s₂, u)) R₂₀ <
        √(B + 1) - 1 + marginalS P_hat s₁ + marginalS P_hat s₂) :
    Sum.elim R₁₀ R₂₀ ∈ intrinsicInterior ℝ
      ((fun X : Fin 2 × U → ℝ ↦ Sum.elim (fun u ↦ X (0, u)) (fun u ↦ X (1, u))) ''
        sublevelSet (condProjDom P_hat s₁ s₂) (condProjFun P_hat B s₁ s₂)) := by
  classical
  let Cconst : ℝ := √(B + 1) - 1 + marginalS P_hat s₁ + marginalS P_hat s₂
  let Uopen : Set (U ⊕ U → ℝ) :=
    {Q : U ⊕ U → ℝ | (∀ i, 0 < Q i) ∧
      invWeightedSqrt (fun u ↦ P_hat (s₁, u)) (fun u ↦ Q (Sum.inl u)) +
        invWeightedSqrt (fun u ↦ P_hat (s₂, u)) (fun u ↦ Q (Sum.inr u)) < Cconst}
  have hcont : ∀ (s : S) (proj : U → U ⊕ U),
      (∀ u, Continuous (fun Q : U ⊕ U → ℝ ↦ Q (proj u))) →
      ContinuousOn
        (fun Q : U ⊕ U → ℝ ↦ invWeightedSqrt (fun u ↦ P_hat (s, u)) (fun u ↦ Q (proj u)))
        {Q : U ⊕ U → ℝ | ∀ i, 0 < Q i} := fun s proj hproj ↦ by
    simp_rw [invWeightedSqrt_apply]
    refine ContinuousOn.sqrt ?_
    induction (Finset.univ : Finset U) using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert u t hu ih =>
      simp only [Finset.sum_insert hu]
      exact (continuousOn_const.div (hproj u).continuousOn
        fun Q hQ ↦ (hQ (proj u)).ne').add ih
  have hU_open : IsOpen Uopen := by
    have h2 := ((hcont s₁ Sum.inl fun u ↦ continuous_apply (Sum.inl u)).add
      (hcont s₂ Sum.inr fun u ↦ continuous_apply (Sum.inr u))).isOpen_inter_preimage
      (isOpen_setOf_forall_lt_sum 0) (isOpen_Iio (a := Cconst))
    convert h2 using 1
    ext Q; simp [Uopen]
  have hU_sub : Uopen ⊆
      (fun X : Fin 2 × U → ℝ ↦ Sum.elim (fun u ↦ X (0, u)) (fun u ↦ X (1, u))) ''
        sublevelSet (condProjDom P_hat s₁ s₂) (condProjFun P_hat B s₁ s₂) :=
    fun Q ⟨hQpos, hQlt⟩ ↦ by
      refine ⟨fun p ↦ Fin.cases (fun u ↦ Q (Sum.inl u)) (fun _ u ↦ Q (Sum.inr u)) p.1 p.2,
        (mem_sublevelSet_iff).2 ⟨fun j ↦ ?_, ?_⟩, ?_⟩
      · fin_cases j <;>
          exact ⟨fun u ↦ (hQpos _).le, fun u h0 ↦ absurd h0 (hQpos _).ne'⟩
      · simp only [Fin.sum_univ_two, condProjFun, Fin.cases_zero, fin_cases_two_one]
        linarith
      · ext x; cases x <;> rfl
  have hmemU : Sum.elim R₁₀ R₂₀ ∈ Uopen :=
    ⟨fun i ↦ by cases i <;> simp [hR₁₀_pos, hR₂₀_pos], by simpa [Uopen, Cconst] using hR₀_lt⟩
  exact interior_subset_intrinsicInterior (interior_maximal hU_sub hU_open hmemU)

private lemma supportFun_image_sumElim_fin2 {U : Type*} [Fintype U]
    (S : Set (Fin 2 × U → ℝ)) (t₁ t₂ : U → ℝ) :
    VariationalAnalysis.supportFun (TauCeti.piDotPairing (U ⊕ U))
        ((fun X : Fin 2 × U → ℝ ↦ Sum.elim (fun u ↦ X (0, u)) (fun u ↦ X (1, u))) '' S)
        (Sum.elim t₁ t₂) =
      VariationalAnalysis.supportFun (TauCeti.piDotPairing (Fin 2 × U))
        S (Function.uncurry (fun j : Fin 2 ↦ Fin.cases t₁ (fun _ ↦ t₂) j)) := by
  have hpair : ∀ X : Fin 2 × U → ℝ,
      TauCeti.piDotPairing (U ⊕ U)
          (Sum.elim (fun u ↦ X (0, u)) (fun u ↦ X (1, u))) (Sum.elim t₁ t₂) =
        TauCeti.piDotPairing (Fin 2 × U) X
          (Function.uncurry (fun j : Fin 2 ↦ Fin.cases t₁ (fun _ ↦ t₂) j)) := fun X ↦ by
    simp [TauCeti.piDotPairing_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fin.sum_univ_two, fin_cases_two_one]
  rw [VariationalAnalysis.supportFun_apply, VariationalAnalysis.supportFun_apply]
  refine le_antisymm (iSup₂_le fun Y ⟨X, hX, hXY⟩ ↦ ?_) (iSup₂_le fun X hX ↦ ?_)
  · rw [← hXY, hpair X]
    exact le_iSup₂ (f := fun (Z : Fin 2 × U → ℝ) (_ : Z ∈ S) ↦
      (TauCeti.piDotPairing (Fin 2 × U) Z
        (Function.uncurry (fun j : Fin 2 ↦ Fin.cases t₁ (fun _ ↦ t₂) j)) : EReal)) X hX
  · rw [← hpair X]
    exact le_iSup₂ (f := fun (Z : U ⊕ U → ℝ)
        (_ : Z ∈ (fun X : Fin 2 × U → ℝ ↦
          Sum.elim (fun u ↦ X (0, u)) (fun u ↦ X (1, u))) '' S) ↦
        (TauCeti.piDotPairing (U ⊕ U) Z (Sum.elim t₁ t₂) : EReal))
      (Sum.elim (fun u ↦ X (0, u)) (fun u ↦ X (1, u))) ⟨X, hX, rfl⟩

private lemma biSup_invWeightedSqrt_sub_const_eq
    {U : Type*} [Fintype U] {κ : U → ℝ} (hκ : ∀ u, 0 ≤ κ u) (M : ℝ) (y : U → ℝ) :
    (⨆ R ∈ {R : U → ℝ | (∀ u, 0 ≤ R u) ∧ (∀ u, R u = 0 → κ u = 0)},
        ((TauCeti.piDotPairing U R y - (invWeightedSqrt κ R - M) : ℝ) : EReal)) =
      (if ∀ u, y u ≤ 0 then
        ((-(2 ^ (-(2 : ℝ) / 3) + 2 ^ ((1 : ℝ) / 3)) *
          (∑ u : U, κ u * √(-y u)) ^ ((2 : ℝ) / 3) : ℝ) : EReal)
      else ⊤) + (M : EReal) := by
  let D : Set (U → ℝ) := {R : U → ℝ | (∀ u, 0 ≤ R u) ∧ (∀ u, R u = 0 → κ u = 0)}
  have hbi :
      (⨆ R ∈ D, ((TauCeti.piDotPairing U R y - (invWeightedSqrt κ R - M) : ℝ) : EReal)) =
        (⨆ R ∈ D, ((TauCeti.piDotPairing U R y - invWeightedSqrt κ R : ℝ) : EReal)) +
          (M : EReal) := by
    refine le_antisymm (iSup₂_le fun R hR ↦ ?_) (EReal.add_le_of_le_sub (iSup₂_le fun R hR ↦ ?_))
    · rw [show ((TauCeti.piDotPairing U R y - (invWeightedSqrt κ R - M) : ℝ) : EReal) =
          ((TauCeti.piDotPairing U R y - invWeightedSqrt κ R : ℝ) : EReal) + (M : EReal) from by
        norm_cast; ring]
      exact add_le_add (le_iSup₂ (f := fun (Z : U → ℝ) (_ : Z ∈ D) ↦
        ((TauCeti.piDotPairing U Z y - invWeightedSqrt κ Z : ℝ) : EReal)) R hR) le_rfl
    · have hle := EReal.sub_le_sub (le_iSup₂ (f := fun (Z : U → ℝ) (_ : Z ∈ D) ↦
        ((TauCeti.piDotPairing U Z y - (invWeightedSqrt κ Z - M) : ℝ) : EReal)) R hR)
        (le_refl (M : EReal))
      rwa [show ((TauCeti.piDotPairing U R y - (invWeightedSqrt κ R - M) : ℝ) : EReal) -
          (M : EReal) =
          ((TauCeti.piDotPairing U R y - invWeightedSqrt κ R : ℝ) : EReal) from by
        norm_cast; ring] at hle
  rw [hbi, biSup_invWeightedSqrt_eq_fenchelConjugate, fenchelConjugate_invWeightedSqrtExt hκ]

private lemma biSup_condProj_eq_top_of_pos
    {S U : Type*} [Fintype U] (P_hat : S × U → ℝ) (s₁ s₂ : S)
    (hP₁ : ∀ u, 0 ≤ P_hat (s₁, u)) (hP₂ : ∀ u, 0 ≤ P_hat (s₂, u))
    (B : ℝ) (j : Fin 2) {c : ℝ} (hc : 0 < c) {v : U → ℝ} {u : U} (hu : 0 < v u) :
    (⨆ R ∈ condProjDom P_hat s₁ s₂ j,
      ((TauCeti.piDotPairing U R (c⁻¹ • v) - condProjFun P_hat B s₁ s₂ j R : ℝ) : EReal)) = ⊤ := by
  have hnot : ¬∀ u' : U, (c⁻¹ • v) u' ≤ 0 :=
    fun hall ↦ not_lt.2 (hall u) (mul_pos (inv_pos.2 hc) hu)
  fin_cases j
  · simp only [Fin.zero_eta, condProjDom, condProjFun, Fin.cases_zero]
    rw [biSup_invWeightedSqrt_sub_const_eq hP₁ _ (c⁻¹ • v),
      ite_eq_right_iff.mpr fun hall ↦ absurd hall hnot, EReal.top_add_coe]
  · simp only [Fin.mk_one, condProjDom, condProjFun, fin_cases_two_one]
    rw [biSup_invWeightedSqrt_sub_const_eq hP₂ _ (c⁻¹ • v),
      ite_eq_right_iff.mpr fun hall ↦ absurd hall hnot, EReal.top_add_coe]

private lemma mul_rpow_two_thirds_sum_sqrt_inv_mul
    {U : Type*} [Fintype U] {κ : U → ℝ} (hκ : ∀ u, 0 ≤ κ u) {c : ℝ} (hc : 0 < c)
    (w v : U → ℝ) :
    c * (∑ u : U, κ u * √(c⁻¹ * (w u - v u))) ^ ((2 : ℝ) / 3) =
      c ^ ((2 : ℝ) / 3) * (∑ u : U, κ u * √(w u - v u)) ^ ((2 : ℝ) / 3) := by
  set S := ∑ u : U, κ u * √(w u - v u)
  have hS : 0 ≤ S := Finset.sum_nonneg fun u _ ↦ mul_nonneg (hκ u) (Real.sqrt_nonneg _)
  have hsum : ∑ u : U, κ u * √(c⁻¹ * (w u - v u)) = c ^ (-(1 : ℝ) / 2) * S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Real.sqrt_mul (inv_nonneg.2 hc.le), Real.sqrt_inv, Real.sqrt_eq_rpow,
      ← Real.rpow_neg hc.le, show -(1 / 2 : ℝ) = -(1 : ℝ) / 2 by ring]
    ring
  rw [hsum, Real.mul_rpow (Real.rpow_nonneg hc.le _) hS, ← Real.rpow_mul hc.le,
    show (-(1 : ℝ) / 2) * ((2 : ℝ) / 3) = -(1 : ℝ) / 3 by norm_num, ← mul_assoc]
  congr 1
  calc c * c ^ (-(1 : ℝ) / 3) = c ^ (1 : ℝ) * c ^ (-(1 : ℝ) / 3) := by rw [Real.rpow_one]
    _ = c ^ ((1 : ℝ) + (-(1 : ℝ) / 3)) := (Real.rpow_add hc _ _).symm
    _ = c ^ ((2 : ℝ) / 3) := by norm_num

private lemma c_mul_sum_biSup_condProj_eq
    {S U : Type*} [Fintype U] (P_hat : S × U → ℝ) (s₁ s₂ : S)
    (hP₁ : ∀ u, 0 ≤ P_hat (s₁, u)) (hP₂ : ∀ u, 0 ≤ P_hat (s₂, u))
    (B : ℝ) (v₁ v₂ w₁ w₂ t₁ t₂ : U → ℝ)
    (ht₁ : ∀ u, t₁ u ≤ 0) (ht₂ : ∀ u, t₂ u ≤ 0)
    (ht1_eq : ∀ u, t₁ u = -(w₁ u - v₁ u)) (ht2_eq : ∀ u, t₂ u = -(w₂ u - v₂ u))
    {c : ℝ} (hc : 0 < c) :
    (c : EReal) *
        ((⨆ R ∈ condProjDom P_hat s₁ s₂ 0,
          ((TauCeti.piDotPairing U R (c⁻¹ • t₁) - condProjFun P_hat B s₁ s₂ 0 R : ℝ) : EReal)) +
        (⨆ R ∈ condProjDom P_hat s₁ s₂ 1,
          ((TauCeti.piDotPairing U R (c⁻¹ • t₂) - condProjFun P_hat B s₁ s₂ 1 R : ℝ) : EReal))) =
      ((-(2 ^ (-(2 : ℝ) / 3) + 2 ^ ((1 : ℝ) / 3)) * c ^ ((2 : ℝ) / 3) *
          ((∑ u : U, P_hat (s₁, u) * √(w₁ u - v₁ u)) ^ ((2 : ℝ) / 3) +
            (∑ u : U, P_hat (s₂, u) * √(w₂ u - v₂ u)) ^ ((2 : ℝ) / 3)) +
        c * (√(B + 1) - 1 + marginalS P_hat s₁ + marginalS P_hat s₂) : ℝ) : EReal) := by
  let Cconst : ℝ := √(B + 1) - 1 + marginalS P_hat s₁ + marginalS P_hat s₂
  have hterm : ∀ (κ : U → ℝ) (hκ : ∀ u, 0 ≤ κ u) (t w v : U → ℝ)
      (ht : ∀ u, t u ≤ 0) (ht_eq : ∀ u, t u = -(w u - v u)),
      (⨆ R ∈ {R : U → ℝ | (∀ u, 0 ≤ R u) ∧ (∀ u, R u = 0 → κ u = 0)},
        ((TauCeti.piDotPairing U R (c⁻¹ • t) - (invWeightedSqrt κ R - Cconst / 2) : ℝ) : EReal)) =
      ((-(2 ^ (-(2 : ℝ) / 3) + 2 ^ ((1 : ℝ) / 3)) *
        (∑ u : U, κ u * √(c⁻¹ * (w u - v u))) ^ ((2 : ℝ) / 3) + Cconst / 2 : ℝ) : EReal) := by
    intro κ hκ t w v ht ht_eq
    rw [biSup_invWeightedSqrt_sub_const_eq hκ (Cconst / 2) (c⁻¹ • t),
      ite_eq_left_iff.mpr fun hnot ↦ absurd
        (fun u ↦ show (c⁻¹ • t) u ≤ 0 from
          mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hc.le) (ht u)) hnot, ← EReal.coe_add]
    have hsum_u : ∑ u : U, κ u * √(-(c⁻¹ • t) u) = ∑ u : U, κ u * √(c⁻¹ * (w u - v u)) :=
      Finset.sum_congr rfl fun u _ ↦ by
        rw [Pi.smul_apply, smul_eq_mul, ht_eq u, mul_neg, neg_neg]
    rw [hsum_u]
  dsimp only [condProjDom, condProjFun, Fin.cases_zero, fin_cases_two_one]
  rw [hterm _ hP₁ t₁ w₁ v₁ ht₁ ht1_eq, hterm _ hP₂ t₂ w₂ v₂ ht₂ ht2_eq,
    ← EReal.coe_add, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
  have hf1 := mul_rpow_two_thirds_sum_sqrt_inv_mul hP₁ hc w₁ v₁
  have hf2 := mul_rpow_two_thirds_sum_sqrt_inv_mul hP₂ hc w₂ v₂
  linear_combination -((2 : ℝ) ^ (-(2 : ℝ) / 3) + (2 : ℝ) ^ ((1 : ℝ) / 3)) * (hf1 + hf2)

private lemma supportFun_condProjDom_le_zero
    {S U : Type*} [Fintype U] (P_hat : S × U → ℝ) (s₁ s₂ : S) (j : Fin 2)
    {v : U → ℝ} (hv : ∀ u, v u ≤ 0) :
    VariationalAnalysis.supportFun (TauCeti.piDotPairing U)
      (condProjDom P_hat s₁ s₂ j) v ≤ 0 := by
  refine (VariationalAnalysis.supportFun_le_iff _).2 fun R hR ↦ ?_
  rw [← EReal.coe_zero, EReal.coe_le_coe_iff, TauCeti.piDotPairing_apply]
  have hnn : ∀ u, 0 ≤ R u := by fin_cases j <;> exact hR.1
  exact Finset.sum_nonpos fun u _ ↦ mul_nonpos_of_nonneg_of_nonpos (hnn u) (hv u)

private lemma supportFun_condProjDom_eq_zero
    {S U : Type*} [Fintype U] (P_hat : S × U → ℝ) (s₁ s₂ : S) (j : Fin 2)
    {R₀ : U → ℝ} (hR₀ : R₀ ∈ condProjDom P_hat s₁ s₂ j) (hR₀_pos : ∀ u, 0 < R₀ u)
    {v : U → ℝ} (hv : ∀ u, v u ≤ 0) :
    VariationalAnalysis.supportFun (TauCeti.piDotPairing U) (condProjDom P_hat s₁ s₂ j) v = 0 := by
  refine le_antisymm (supportFun_condProjDom_le_zero P_hat s₁ s₂ j hv) ?_
  cases hval : VariationalAnalysis.supportFun (TauCeti.piDotPairing U)
      (condProjDom P_hat s₁ s₂ j) v with
  | top => exact le_top
  | bot => exact absurd hval (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _)
      (VariationalAnalysis.le_supportFun (TauCeti.piDotPairing U) hR₀ v))
  | coe M =>
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
    by_contra! hM
    set N : ℝ := (Fintype.card U : ℝ) + 1
    have hN : 0 < N := by positivity
    set δ : ℝ := (-M) / (2 * N)
    have hδ : 0 < δ := div_pos (by linarith) (by positivity)
    let R' : U → ℝ := fun u ↦ if v u = 0 then R₀ u else min (R₀ u) (δ / (-v u))
    have hR'_pos : ∀ u, 0 < R' u := fun u ↦ by
      by_cases htu : v u = 0
      · simp [R', htu, hR₀_pos u]
      · simp only [R', htu, ↓reduceIte, lt_min_iff]
        exact ⟨hR₀_pos u, div_pos hδ (neg_pos.2 ((hv u).lt_of_ne htu))⟩
    have hR'_mem : R' ∈ condProjDom P_hat s₁ s₂ j := by
      fin_cases j <;> exact ⟨fun u ↦ (hR'_pos u).le, fun u h0 ↦ absurd h0 (hR'_pos u).ne'⟩
    have hsum : (Fintype.card U : ℝ) * (-δ) ≤ TauCeti.piDotPairing U R' v := by
      rw [TauCeti.piDotPairing_apply, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      by_cases htu : v u = 0
      · simp [htu]; linarith
      · have hneg : 0 < -v u := neg_pos.2 ((hv u).lt_of_ne htu)
        have hmul := mul_le_mul_of_nonneg_right
          (show R' u ≤ δ / (-v u) by simp only [R', htu, ↓reduceIte]; exact min_le_right _ _)
          hneg.le
        rw [div_mul_cancel₀ _ hneg.ne'] at hmul; linarith
    have hle_R' := VariationalAnalysis.le_supportFun (TauCeti.piDotPairing U) hR'_mem v
    rw [hval, EReal.coe_le_coe_iff] at hle_R'
    have hcard : (Fintype.card U : ℝ) * ((-M) / (2 * N)) ≤ (-M) / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * N) two_pos]; nlinarith
    dsimp [δ] at hsum; linarith

private lemma supportFun_condProjDom_eq_top_of_pos
    {S U : Type*} [Fintype U] (P_hat : S × U → ℝ) (s₁ s₂ : S) (j : Fin 2)
    {R₀ : U → ℝ} (hR₀ : R₀ ∈ condProjDom P_hat s₁ s₂ j) (hR₀_pos : ∀ u, 0 < R₀ u)
    {v : U → ℝ} {u : U} (hu : 0 < v u) :
    VariationalAnalysis.supportFun (TauCeti.piDotPairing U) (condProjDom P_hat s₁ s₂ j) v = ⊤ := by
  classical
  cases hval : VariationalAnalysis.supportFun (TauCeti.piDotPairing U)
      (condProjDom P_hat s₁ s₂ j) v with
  | top => rfl
  | bot => exact absurd hval (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _)
      (VariationalAnalysis.le_supportFun (TauCeti.piDotPairing U) hR₀ v))
  | coe M =>
    exfalso
    set S₀ : ℝ := ∑ u' ∈ Finset.univ.erase u, R₀ u' * v u'
    set α : ℝ := max 1 ((M - S₀ + 1) / v u)
    have hα0 : 0 < α := zero_lt_one.trans_le (le_max_left _ _)
    let R' : U → ℝ := fun u' ↦ if u' = u then α else R₀ u'
    have hR'_pos : ∀ u', 0 < R' u' := fun u' ↦ by
      by_cases h' : u' = u <;> simp [R', h', hα0, hR₀_pos u']
    have hR'_mem : R' ∈ condProjDom P_hat s₁ s₂ j := by
      fin_cases j <;> exact ⟨fun u' ↦ (hR'_pos u').le, fun u' hu' ↦ absurd hu' (hR'_pos u').ne'⟩
    have hpair : TauCeti.piDotPairing U R' v = α * v u + S₀ := by
      rw [TauCeti.piDotPairing_apply,
        ← Finset.add_sum_erase Finset.univ (fun u' ↦ R' u' * v u') (Finset.mem_univ u)]
      simp only [R', ↓reduceIte, add_right_inj]
      exact Finset.sum_congr rfl fun u' hu' ↦ by simp [Finset.ne_of_mem_erase hu']
    have hmul : M - S₀ + 1 ≤ α * v u := by
      have h1 := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) ((M - S₀ + 1) / v u)) hu.le
      rwa [div_mul_cancel₀ _ hu.ne'] at h1
    have hle := VariationalAnalysis.le_supportFun (TauCeti.piDotPairing U) hR'_mem v
    rw [hpair, hval, EReal.coe_le_coe_iff] at hle; linarith

/-- Weak duality for the support function of `chiSqCondProj P_hat B s₁ s₂`
(Theorem `\ref{th:proj_support}`). -/
theorem supportFun_chiSqCondProj_le_projSupportDualObj
    {S U : Type*} [Fintype S] [Fintype U] [Nonempty U]
    {P_hat : S × U → ℝ} (hP_hat : ProbabilityTheory.IsProbDist P_hat)
    {B : ℝ} (hB : 0 ≤ B) {s₁ s₂ : S} (hsne : s₁ ≠ s₂)
    (hs₁ : 0 < marginalS P_hat s₁) (hs₂ : 0 < marginalS P_hat s₂)
    (v₁ v₂ w₁ w₂ : U → ℝ) (hw₁ : ∀ u, v₁ u ≤ w₁ u) (hw₂ : ∀ u, v₂ u ≤ w₂ u)
    {c : ℝ} (hc : 0 ≤ c) :
    VariationalAnalysis.supportFun (TauCeti.piDotPairing (U ⊕ U))
        ((fun R : (U → ℝ) × (U → ℝ) ↦ Sum.elim R.1 R.2) '' chiSqCondProj P_hat B s₁ s₂)
        (Sum.elim v₁ v₂) ≤
      (projSupportDualObj P_hat B s₁ s₂ v₁ v₂ w₁ w₂ c : EReal) := by
  classical
  let Pset := prodFunctionSet {R : U → ℝ | ProbabilityTheory.IsProbDist R}
    {R : U → ℝ | ProbabilityTheory.IsProbDist R}
  let D := condProjDom P_hat s₁ s₂
  let h := condProjFun P_hat B s₁ s₂
  let t₁ : U → ℝ := fun u ↦ v₁ u - w₁ u
  let t₂ : U → ℝ := fun u ↦ v₂ u - w₂ u
  have htw : Sum.elim w₁ w₂ + Sum.elim t₁ t₂ = Sum.elim v₁ v₂ := by
    ext x; cases x <;> simp [t₁, t₂]
  rw [image_sumElim_chiSqCondProj_eq hP_hat hB hsne hs₁ hs₂]
  refine (supportFun_inter_le_add _ _ htw).trans ?_
  have hPset_eq : VariationalAnalysis.supportFun (TauCeti.piDotPairing (U ⊕ U)) Pset
      (Sum.elim w₁ w₂) =
      ((Finset.univ.sup' Finset.univ_nonempty w₁ +
        Finset.univ.sup' Finset.univ_nonempty w₂ : ℝ) : EReal) := by
    have hne : {R : U → ℝ | ProbabilityTheory.IsProbDist R}.Nonempty :=
      ⟨Pi.single (Classical.arbitrary U) 1, ProbabilityTheory.isProbDist_pi_single _⟩
    rw [supportFun_prod hne hne w₁ w₂, supportFun_stdSimplex_eq_sup' w₁,
      supportFun_stdSimplex_eq_sup' w₂, ← EReal.coe_add]
  have hsub_le :
      VariationalAnalysis.supportFun (TauCeti.piDotPairing (U ⊕ U))
          ((fun X : Fin 2 × U → ℝ ↦ Sum.elim (fun u ↦ X (0, u)) (fun u ↦ X (1, u))) ''
            sublevelSet D h) (Sum.elim t₁ t₂) ≤
        ((-(2 ^ (-(2 : ℝ) / 3) + 2 ^ ((1 : ℝ) / 3)) * c ^ ((2 : ℝ) / 3) *
            ((∑ u : U, P_hat (s₁, u) * √(w₁ u - v₁ u)) ^ ((2 : ℝ) / 3) +
              (∑ u : U, P_hat (s₂, u) * √(w₂ u - v₂ u)) ^ ((2 : ℝ) / 3)) +
          c * (√(B + 1) - 1 + marginalS P_hat s₁ + marginalS P_hat s₂) : ℝ) : EReal) := by
    let tv : Fin 2 → U → ℝ := fun j ↦ Fin.cases t₁ (fun _ ↦ t₂) j
    rw [supportFun_image_sumElim_fin2]
    refine (supportFun_sublevelSet_le D h tv hc).trans ?_
    rcases hc.eq_or_lt with rfl | hcpos
    · rw [sumSublevelDualTerm_zero, Fin.sum_univ_two]
      have h0_1 := supportFun_condProjDom_le_zero P_hat s₁ s₂ 0 (fun u ↦ sub_nonpos.2 (hw₁ u))
      have h0_2 := supportFun_condProjDom_le_zero P_hat s₁ s₂ 1 (fun u ↦ sub_nonpos.2 (hw₂ u))
      have hzero : (0 : ℝ) ^ ((2 : ℝ) / 3) = 0 := Real.zero_rpow (by norm_num)
      simp only [hzero, mul_zero, zero_mul, zero_add]
      dsimp only [D, tv, Fin.cases_zero, fin_cases_two_one]
      simpa using add_le_add h0_1 h0_2
    · rw [sumSublevelDualTerm_of_pos D h tv hcpos, Fin.sum_univ_two]
      exact (c_mul_sum_biSup_condProj_eq P_hat s₁ s₂ (fun u ↦ hP_hat.nonneg (s₁, u))
        (fun u ↦ hP_hat.nonneg (s₂, u)) B v₁ v₂ w₁ w₂ t₁ t₂
        (fun u ↦ sub_nonpos.2 (hw₁ u)) (fun u ↦ sub_nonpos.2 (hw₂ u))
        (fun u ↦ by dsimp [t₁]; ring) (fun u ↦ by dsimp [t₂]; ring) hcpos).le
  rw [hPset_eq, projSupportDualObj_apply]
  have hadd := add_le_add (le_refl ((Finset.univ.sup' Finset.univ_nonempty w₁ +
    Finset.univ.sup' Finset.univ_nonempty w₂ : ℝ) : EReal)) hsub_le
  rw [← EReal.coe_add] at hadd
  exact hadd.trans (EReal.coe_le_coe_iff.2 (by linarith))

/-- Strong duality attainment for the support function of `chiSqCondProj P_hat B s₁ s₂`
when `0 < B` (Theorem `\ref{th:proj_support}`). -/
theorem exists_supportFun_chiSqCondProj_eq
    {S U : Type*} [Fintype S] [Fintype U] [Nonempty U]
    {P_hat : S × U → ℝ} (hP_hat : ProbabilityTheory.IsProbDist P_hat)
    {B : ℝ} (hB : 0 < B) {s₁ s₂ : S} (hsne : s₁ ≠ s₂)
    (hs₁ : 0 < marginalS P_hat s₁) (hs₂ : 0 < marginalS P_hat s₂)
    (v₁ v₂ : U → ℝ) :
    ∃ (w₁ w₂ : U → ℝ) (c : ℝ),
      (∀ u, v₁ u ≤ w₁ u) ∧ (∀ u, v₂ u ≤ w₂ u) ∧ 0 ≤ c ∧
      VariationalAnalysis.supportFun (TauCeti.piDotPairing (U ⊕ U))
          ((fun R : (U → ℝ) × (U → ℝ) ↦ Sum.elim R.1 R.2) '' chiSqCondProj P_hat B s₁ s₂)
          (Sum.elim v₁ v₂) =
        (projSupportDualObj P_hat B s₁ s₂ v₁ v₂ w₁ w₂ c : EReal) := by
  classical
  let Pset := prodFunctionSet {R : U → ℝ | ProbabilityTheory.IsProbDist R}
    {R : U → ℝ | ProbabilityTheory.IsProbDist R}
  let D := condProjDom P_hat s₁ s₂
  let h := condProjFun P_hat B s₁ s₂
  let Aset : Set (U ⊕ U → ℝ) :=
    (fun X : Fin 2 × U → ℝ ↦ Sum.elim (fun u ↦ X (0, u)) (fun u ↦ X (1, u))) ''
      sublevelSet D h
  have hSimp_conv : Convex ℝ {R : U → ℝ | ProbabilityTheory.IsProbDist R} :=
    fun R₁ hR₁ R₂ hR₂ a b ha hb hab ↦ ProbabilityTheory.isProbDist_iff.2
      ⟨fun u ↦ add_nonneg (mul_nonneg ha (hR₁.nonneg u)) (mul_nonneg hb (hR₂.nonneg u)), by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hR₁.sum_eq_one, hR₂.sum_eq_one, mul_one]; exact hab⟩
  have hPset_conv : Convex ℝ Pset := convex_prodFunctionSet hSimp_conv hSimp_conv
  obtain ⟨hh_conv, hAset_conv⟩ := convex_image_sublevelSet_condProj P_hat B s₁ s₂
  obtain ⟨R₁₀, R₂₀, hR₁₀_prob, hR₂₀_prob, hR₁₀_pos, hR₂₀_pos, hR₀_lt⟩ :=
    exists_slaterPoint_chiSqCondProj hP_hat hB hsne hs₁ hs₂
  have hri : (intrinsicInterior ℝ Pset ∩ intrinsicInterior ℝ Aset).Nonempty :=
    ⟨Sum.elim R₁₀ R₂₀, mem_intrinsicInterior_prodStdSimplex hR₁₀_prob hR₂₀_prob hR₁₀_pos hR₂₀_pos,
      mem_intrinsicInterior_condProjSublevel P_hat B s₁ s₂ hR₁₀_pos hR₂₀_pos hR₀_lt⟩
  obtain ⟨w, t, htw, hsplit⟩ :=
    exists_supportFun_inter_eq_add hPset_conv hAset_conv hri (Sum.elim v₁ v₂)
  rw [add_comm] at htw
  let t₁ : U → ℝ := fun u ↦ t (Sum.inl u)
  let t₂ : U → ℝ := fun u ↦ t (Sum.inr u)
  let w₁ : U → ℝ := fun u ↦ w (Sum.inl u)
  let w₂ : U → ℝ := fun u ↦ w (Sum.inr u)
  have ht_eq : t = Sum.elim t₁ t₂ := by ext x; cases x <;> rfl
  have hw_eq : w = Sum.elim w₁ w₂ := by ext x; cases x <;> rfl
  let tv : Fin 2 → U → ℝ := fun j ↦ Fin.cases t₁ (fun _ ↦ t₂) j
  have hR₁₀_mem : R₁₀ ∈ D 0 :=
    ⟨fun u' ↦ (hR₁₀_pos u').le, fun u' h0 ↦ absurd h0 (hR₁₀_pos u').ne'⟩
  have hR₂₀_mem : R₂₀ ∈ D 1 :=
    ⟨fun u' ↦ (hR₂₀_pos u').le, fun u' h0 ↦ absurd h0 (hR₂₀_pos u').ne'⟩
  have hslater : ∃ x₀ : Fin 2 → U → ℝ, (∀ j, x₀ j ∈ D j) ∧ ∑ j : Fin 2, h j (x₀ j) < 0 :=
    ⟨Fin.cases R₁₀ (fun _ ↦ R₂₀), fun j ↦ by fin_cases j <;> assumption,
      by simp only [Fin.sum_univ_two, h, condProjFun, Fin.cases_zero, fin_cases_two_one]; linarith⟩
  obtain ⟨c, hc, hc_eq⟩ :=
    exists_supportFun_sublevelSet_eq (fun j ↦ (hh_conv j).1) hh_conv hslater tv
  have hF_ne_top : VariationalAnalysis.supportFun (TauCeti.piDotPairing (U ⊕ U))
      ((fun R : (U → ℝ) × (U → ℝ) ↦ Sum.elim R.1 R.2) '' chiSqCondProj P_hat B s₁ s₂)
      (Sum.elim v₁ v₂) ≠ ⊤ := by
    have hle := supportFun_chiSqCondProj_le_projSupportDualObj hP_hat hB.le hsne hs₁ hs₂ v₁ v₂
      (fun _ ↦ Finset.univ.sup' Finset.univ_nonempty v₁)
      (fun _ ↦ Finset.univ.sup' Finset.univ_nonempty v₂)
      (fun u ↦ Finset.le_sup' v₁ (Finset.mem_univ u))
      (fun u ↦ Finset.le_sup' v₂ (Finset.mem_univ u)) le_rfl
    exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hle
  have hne_simp : {R : U → ℝ | ProbabilityTheory.IsProbDist R}.Nonempty :=
    ⟨Pi.single (Classical.arbitrary U) 1, ProbabilityTheory.isProbDist_pi_single _⟩
  rw [image_sumElim_chiSqCondProj_eq hP_hat hB.le hsne hs₁ hs₂, hsplit, ht_eq,
    supportFun_image_sumElim_fin2, hc_eq, hw_eq, supportFun_prod hne_simp hne_simp w₁ w₂,
    supportFun_stdSimplex_eq_sup' w₁, supportFun_stdSimplex_eq_sup' w₂, ← EReal.coe_add]
    at hF_ne_top ⊢
  have ht1_eq : ∀ u : U, t₁ u = -(w₁ u - v₁ u) := fun u ↦ by
    have hu := congr_fun htw (Sum.inl u); simp only [Pi.add_apply, Sum.elim_inl] at hu; linarith
  have ht2_eq : ∀ u : U, t₂ u = -(w₂ u - v₂ u) := fun u ↦ by
    have hu := congr_fun htw (Sum.inr u); simp only [Pi.add_apply, Sum.elim_inr] at hu; linarith
  have ht_nonpos : (∀ u, t₁ u ≤ 0) ∧ (∀ u, t₂ u ≤ 0) := by
    have hdir : ∀ (j : Fin 2) (R₀ : U → ℝ), R₀ ∈ D j → (∀ u, 0 < R₀ u) → ∀ u, tv j u ≤ 0 := by
      intro j R₀ hR₀ hR₀_pos u
      by_contra! htu
      have hsum_top : sumSublevelDualTerm D h tv c = ⊤ := by
        rcases hc.eq_or_lt with rfl | hcpos
        · rw [sumSublevelDualTerm_zero, Fin.sum_univ_two]
          have htop_j := supportFun_condProjDom_eq_top_of_pos P_hat s₁ s₂ j hR₀ hR₀_pos htu
          fin_cases j
          · simp only [Fin.zero_eta] at htop_j; rw [htop_j]
            exact EReal.top_add_of_ne_bot (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _)
              (VariationalAnalysis.le_supportFun (TauCeti.piDotPairing U) hR₂₀_mem (tv 1)))
          · simp only [Fin.mk_one] at htop_j; rw [htop_j]
            exact EReal.add_top_of_ne_bot (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _)
              (VariationalAnalysis.le_supportFun (TauCeti.piDotPairing U) hR₁₀_mem (tv 0)))
        · rw [sumSublevelDualTerm_of_pos D h tv hcpos]
          suffices hsum : (∑ k : Fin 2, ⨆ R ∈ D k,
              ((TauCeti.piDotPairing U R (c⁻¹ • tv k) - h k R : ℝ) : EReal)) = ⊤ by
            rw [hsum, EReal.coe_mul_top_of_pos hcpos]
          rw [Fin.sum_univ_two]
          fin_cases j <;>
          · simp only [Fin.zero_eta, Fin.mk_one, D, h, tv, Fin.cases_zero, fin_cases_two_one]
              at htu ⊢
            rw [biSup_condProj_eq_top_of_pos P_hat s₁ s₂ (fun u' ↦ hP_hat.nonneg (s₁, u'))
              (fun u' ↦ hP_hat.nonneg (s₂, u')) B _ hcpos htu]
            first
            | exact EReal.top_add_of_ne_bot (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (le_iSup₂
                (f := fun (Z : U → ℝ) (_ : Z ∈ condProjDom P_hat s₁ s₂ 1) ↦
                  ((TauCeti.piDotPairing U Z (c⁻¹ • t₂) -
                    condProjFun P_hat B s₁ s₂ 1 Z : ℝ) : EReal)) R₂₀ hR₂₀_mem))
            | exact EReal.add_top_of_ne_bot (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (le_iSup₂
                (f := fun (Z : U → ℝ) (_ : Z ∈ condProjDom P_hat s₁ s₂ 0) ↦
                  ((TauCeti.piDotPairing U Z (c⁻¹ • t₁) -
                    condProjFun P_hat B s₁ s₂ 0 Z : ℝ) : EReal)) R₁₀ hR₁₀_mem))
      rw [hsum_top, EReal.coe_add_top] at hF_ne_top; exact hF_ne_top rfl
    exact ⟨fun u ↦ hdir 0 R₁₀ hR₁₀_mem hR₁₀_pos u, fun u ↦ hdir 1 R₂₀ hR₂₀_mem hR₂₀_pos u⟩
  refine ⟨w₁, w₂, c, fun u ↦ by linarith [ht1_eq u, ht_nonpos.1 u],
    fun u ↦ by linarith [ht2_eq u, ht_nonpos.2 u], hc, ?_⟩
  rcases hc.eq_or_lt with rfl | hcpos
  · rw [sumSublevelDualTerm_zero, Fin.sum_univ_two, projSupportDualObj_apply]
    dsimp only [D, tv, Fin.cases_zero, fin_cases_two_one]
    rw [supportFun_condProjDom_eq_zero P_hat s₁ s₂ 0 hR₁₀_mem hR₁₀_pos ht_nonpos.1,
      supportFun_condProjDom_eq_zero P_hat s₁ s₂ 1 hR₂₀_mem hR₂₀_pos ht_nonpos.2]
    have hzero : (0 : ℝ) ^ ((2 : ℝ) / 3) = 0 := Real.zero_rpow (by norm_num)
    simp only [add_zero, zero_add, hzero, mul_zero, zero_mul]
  · rw [sumSublevelDualTerm_of_pos D h tv hcpos, Fin.sum_univ_two, projSupportDualObj_apply]
    have hcb := c_mul_sum_biSup_condProj_eq P_hat s₁ s₂ (fun u ↦ hP_hat.nonneg (s₁, u))
      (fun u ↦ hP_hat.nonneg (s₂, u)) B v₁ v₂ w₁ w₂ t₁ t₂
      ht_nonpos.1 ht_nonpos.2 ht1_eq ht2_eq hcpos
    dsimp only [D, h, tv, Fin.cases_zero, fin_cases_two_one]
    rw [hcb, ← EReal.coe_add, EReal.coe_eq_coe_iff]; ring

/-- Nonemptiness of the intrinsic interior of the embedded conditional pair projection
`Sum.elim '' chiSqCondProj P_hat B s₁ s₂` when `0 < B` and `s₁ ≠ s₂` have positive nominal
marginals. -/
theorem intrinsicInterior_image_chiSqCondProj_nonempty
    {S U : Type*} [Fintype S] [Fintype U] [Nonempty U]
    {P_hat : S × U → ℝ} (hP_hat : ProbabilityTheory.IsProbDist P_hat)
    {B : ℝ} (hB : 0 < B) {s₁ s₂ : S} (hsne : s₁ ≠ s₂)
    (hs₁ : 0 < marginalS P_hat s₁) (hs₂ : 0 < marginalS P_hat s₂) :
    (intrinsicInterior ℝ ((fun R : (U → ℝ) × (U → ℝ) ↦ Sum.elim R.1 R.2) ''
      chiSqCondProj P_hat B s₁ s₂)).Nonempty := by
  obtain ⟨R₁₀, R₂₀, hR₁₀_prob, hR₂₀_prob, hR₁₀_pos, hR₂₀_pos, hR₀_lt⟩ :=
    exists_slaterPoint_chiSqCondProj hP_hat hB hsne hs₁ hs₂
  rw [image_sumElim_chiSqCondProj_eq hP_hat hB.le hsne hs₁ hs₂]
  exact ⟨Sum.elim R₁₀ R₂₀, TauCeti.intrinsicInterior_inter_intrinsicInterior_subset
    ⟨mem_intrinsicInterior_prodStdSimplex hR₁₀_prob hR₂₀_prob hR₁₀_pos hR₂₀_pos,
      mem_intrinsicInterior_condProjSublevel P_hat B s₁ s₂ hR₁₀_pos hR₂₀_pos hR₀_lt⟩⟩

/-- Closed-form minimum formula for the support function of `chiSqCondProj P_hat B s₁ s₂`
(Theorem `\ref{th:proj_support}`). -/
theorem supportFun_chiSqCondProj_eq_sInf
    {S U : Type*} [Fintype S] [Fintype U] [Nonempty U]
    {P_hat : S × U → ℝ} (hP_hat : ProbabilityTheory.IsProbDist P_hat)
    {B : ℝ} (hB : 0 < B) {s₁ s₂ : S} (hsne : s₁ ≠ s₂)
    (hs₁ : 0 < marginalS P_hat s₁) (hs₂ : 0 < marginalS P_hat s₂)
    (v₁ v₂ : U → ℝ) :
    VariationalAnalysis.supportFun (TauCeti.piDotPairing (U ⊕ U))
        ((fun R : (U → ℝ) × (U → ℝ) ↦ Sum.elim R.1 R.2) '' chiSqCondProj P_hat B s₁ s₂)
        (Sum.elim v₁ v₂) =
      ((sInf {val : ℝ | ∃ (w₁ w₂ : U → ℝ) (c : ℝ),
        (∀ u, v₁ u ≤ w₁ u) ∧ (∀ u, v₂ u ≤ w₂ u) ∧ 0 ≤ c ∧
        val = projSupportDualObj P_hat B s₁ s₂ v₁ v₂ w₁ w₂ c} : ℝ) : EReal) := by
  obtain ⟨w₁₀, w₂₀, c₀, hw₁₀, hw₂₀, hc₀, heq₀⟩ :=
    exists_supportFun_chiSqCondProj_eq hP_hat hB hsne hs₁ hs₂ v₁ v₂
  have hlb : ∀ val ∈ {val : ℝ | ∃ (w₁ w₂ : U → ℝ) (c : ℝ),
      (∀ u, v₁ u ≤ w₁ u) ∧ (∀ u, v₂ u ≤ w₂ u) ∧ 0 ≤ c ∧
      val = projSupportDualObj P_hat B s₁ s₂ v₁ v₂ w₁ w₂ c},
      projSupportDualObj P_hat B s₁ s₂ v₁ v₂ w₁₀ w₂₀ c₀ ≤ val := by
    rintro _ ⟨w₁, w₂, c, hw₁, hw₂, hc, rfl⟩
    have hle := supportFun_chiSqCondProj_le_projSupportDualObj
      hP_hat hB.le hsne hs₁ hs₂ v₁ v₂ w₁ w₂ hw₁ hw₂ hc
    rwa [heq₀, EReal.coe_le_coe_iff] at hle
  rw [heq₀, EReal.coe_eq_coe_iff]
  exact le_antisymm
    (le_csInf ⟨_, w₁₀, w₂₀, c₀, hw₁₀, hw₂₀, hc₀, rfl⟩ hlb)
    (csInf_le ⟨_, hlb⟩ ⟨w₁₀, w₂₀, c₀, hw₁₀, hw₂₀, hc₀, rfl⟩)

end ConditionalProjectionSupport

end Papers.arxiv_2205_05015
