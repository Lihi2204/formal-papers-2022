module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nana Dikhaminjia, Jemal Rogava, Mikheil
   Tsiklauri, "Parallel Type Decomposition Scheme for Quasi-Linear Abstract Hyperbolic
   Equation", arXiv:2202.12381, https://arxiv.org/abs/2202.12381, DOI:
   https://doi.org/10.1515/gmj-2022-2176. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.DampedResolvent
public import PaperLib.Analysis.UnboundedOperator.PositiveDiagonal
public import PaperLib.Analysis.UnboundedOperator.PositiveSqrt
public import Papers.arxiv_2202_12381.Chebyshev
public import Papers.arxiv_2202_12381.Defs

import PaperLib.Analysis.InnerProductSpace.PositivePerturbation

/-!
# Auxiliary Resolvent Bounds, Repaired Formula (4.3), and Cancellation Estimates

This module formalizes Section 4 (Remark 4.1, Lemma 4.2, Remark 4.3 via
`posDefInv_antitone_of_form_le` and `ringInverse_antitone_of_le`, repaired Remark 4.4 together
with its `ℓ²` counterexample to the literal misprint in `(4.3)`, Lemma 4.5, and Lemma 4.6) and
the Section 5/6 resolvent cancellation bounds for *Parallel Type Decomposition Scheme for
Quasi-Linear Abstract Hyperbolic Equation* (`arXiv:2202.12381v1`) by N. Dikhaminjia, J. Rogava,
and M. Tsiklauri.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2202_12381

open scoped InnerProductSpace

/-! ### 1. Remark 4.1, Lemma 4.2, and Remark 4.3 -/

section RemarksAndLemma42

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ} {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ}

/-- Remark 4.1: `‖A_j u‖ ≤ a_j ‖A u‖` for every `u ∈ D(A)`. -/
theorem norm_Aj_apply_le_schemeAjBound (hs : IsEllipticSplitting A α Aj αj)
    (j : Fin m) (u : A.domain) :
    ‖Aj j ⟨(u : H), hs.domain_le j u.2⟩‖ ≤ schemeAjBound hs j * ‖A u‖ := by
  rw [schemeAjBound_def, schemeAjOp_def]
  exact LinearPMap.norm_apply_le_norm_compPosDefInv hs.isSelfAdjoint_A hs.hasLowerBound_A
    hs.alpha_pos (hs.isSelfAdjoint_Aj j).isClosed (hs.domain_le j) u

/-- Remark 4.1 sum identity: `∑ j, A_j A⁻¹ = I`. -/
theorem sum_schemeAjOp_eq_one (hs : IsEllipticSplitting A α Aj αj) :
    ∑ j : Fin m, schemeAjOp hs j = 1 := by
  ext x
  rw [sum_apply, one_apply_eq_self]
  let u : A.domain := ⟨LinearPMap.posDefInv A x,
    LinearPMap.posDefInv_mem_domain hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos x⟩
  have hsum : ∑ j : Fin m, schemeAjOp hs j x =
      ∑ j : Fin m, Aj j ⟨(u : H), hs.domain_le j u.2⟩ :=
    Finset.sum_congr rfl fun j _ ↦ by rw [schemeAjOp_def, LinearPMap.compPosDefInv_apply]
  rw [hsum, ← hs.apply_eq_sum u]
  exact LinearPMap.apply_posDefInv hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos x

/-- Remark 4.1 norm comparison: `a_j ≤ 1 + ∑ l ≠ j, a_l`. -/
theorem schemeAjBound_le_one_add_sum_ne (hs : IsEllipticSplitting A α Aj αj) (j : Fin m) :
    schemeAjBound hs j ≤ 1 + ∑ l ∈ Finset.univ.erase j, schemeAjBound hs l := by
  have hsplit := Finset.add_sum_erase Finset.univ (schemeAjOp hs) (Finset.mem_univ j)
  rw [sum_schemeAjOp_eq_one hs] at hsplit
  rw [schemeAjBound_def, eq_sub_of_add_eq hsplit]
  refine (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le ?_)
  simpa only [schemeAjBound_def] using norm_sum_le (Finset.univ.erase j) (schemeAjOp hs)

/-- Quadratic-form comparison `(4.1)`: `⟪u, A_j u⟫ ≤ ⟪u, A u⟫` for every `u ∈ D(A)`. -/
theorem inner_Aj_le_inner_A (hs : IsEllipticSplitting A α Aj αj)
    (j : Fin m) (u : A.domain) :
    ⟪(u : H), Aj j ⟨(u : H), hs.domain_le j u.2⟩⟫_ℝ ≤ ⟪(u : H), A u⟫_ℝ := by
  rw [hs.apply_eq_sum u, inner_sum]
  exact Finset.single_le_sum (fun k _ ↦ ((hs.hasLowerBound_Aj k).isNonnegative
    (hs.alphaj_pos k).le).re_inner_nonneg ⟨(u : H), hs.domain_le k u.2⟩) (Finset.mem_univ j)

/-- Lemma 4.2 domain inclusion: `D(A^{1/2}) ≤ D(A_j^{1/2})`. -/
theorem posDefSqrt_domain_le_Aj (hs : IsEllipticSplitting A α Aj αj) (j : Fin m) :
    (LinearPMap.posDefSqrt A).domain ≤ (LinearPMap.posDefSqrt (Aj j)).domain :=
  LinearPMap.posDefSqrt_domain_le_of_form_le hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos
    (hs.isSelfAdjoint_Aj j) (hs.hasLowerBound_Aj j) (hs.alphaj_pos j) (hs.domain_le j)
    fun u ↦ inner_Aj_le_inner_A hs j u

/-- Lemma 4.2 `(4.2)`: `‖A_j^{1/2} u‖ ≤ ‖A^{1/2} u‖` on `D(A^{1/2})`. -/
theorem norm_posDefSqrt_Aj_le (hs : IsEllipticSplitting A α Aj αj)
    (j : Fin m) (u : (LinearPMap.posDefSqrt A).domain) :
    ‖LinearPMap.posDefSqrt (Aj j) ⟨(u : H), posDefSqrt_domain_le_Aj hs j u.2⟩‖ ≤
      ‖LinearPMap.posDefSqrt A u‖ :=
  LinearPMap.norm_posDefSqrt_le_of_form_le hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos
    (hs.isSelfAdjoint_Aj j) (hs.hasLowerBound_Aj j) (hs.alphaj_pos j) (hs.domain_le j)
    (fun v ↦ inner_Aj_le_inner_A hs j v) u

/-- Remark 4.3 (unbounded Kato VI.2.21): `A⁻¹ ≤ B⁻¹` whenever `D(A) ≤ D(B)` and
`⟪u, B u⟫ ≤ ⟪u, A u⟫` on `D(A)`. -/
theorem posDefInv_antitone_of_form_le {A B : H →ₗ.[ℝ] H} {α β : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α)
    (hB : IsSelfAdjoint B) (hB_lb : B.HasLowerBound β) (hβ : 0 < β)
    (hdom : A.domain ≤ B.domain)
    (hle : ∀ u : A.domain, ⟪(u : H), B ⟨(u : H), hdom u.2⟩⟫_ℝ ≤ ⟪(u : H), A u⟫_ℝ) :
    LinearPMap.posDefInv A ≤ LinearPMap.posDefInv B :=
  LinearPMap.posDefInv_antitone hA hA_lb hα hB hB_lb hβ hdom fun u ↦ hle u

/-- Remark 4.3 (bounded Loewner antitonicity): `0 < S ≤ T` implies `T⁻¹ ≤ S⁻¹`. -/
theorem ringInverse_antitone_of_le {S T : H →L[ℝ] H}
    (hS : IsStrictlyPositive S) (hT : IsStrictlyPositive T) (hST : S ≤ T) :
    Ring.inverse T ≤ Ring.inverse S :=
  ContinuousLinearMap.ringInverse_antitone hS hT hST

end RemarksAndLemma42

/-! ### 2. Remark 4.4: Bounded Operator `A L`, Repaired `(4.3)`, Second-Order Formulas,
Cancellation Identities, and `ℓ²` Counterexample -/

section Remark44

section OperatorAL

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma apply_schemeL_comm {A : H →ₗ.[ℝ] H} {α τ : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) (hτ : τ ≠ 0)
    (u : A.domain) :
    A ⟨schemeL A τ (u : H), schemeL_mem_domain hA hA_lb hα.le hτ (u : H)⟩ =
      schemeL A τ (A u) := by
  have h := LinearPMap.apply_dampedInv_comm hA hA_lb hα (sq_pos_of_ne_zero hτ) u
  simp only [← schemeL_def] at h; exact h

/-- Bounded operator `A L = τ⁻² (I - L)` (`0` when `τ = 0`). -/
noncomputable def schemeAL (A : H →ₗ.[ℝ] H) (τ : ℝ) : H →L[ℝ] H :=
  if τ = 0 then 0 else (τ⁻¹ ^ 2) • (1 - schemeL A τ)

omit [CompleteSpace H] in
theorem schemeAL_def (A : H →ₗ.[ℝ] H) (τ : ℝ) :
    schemeAL A τ = if τ = 0 then 0 else (τ⁻¹ ^ 2) • (1 - schemeL A τ) := by rfl

omit [CompleteSpace H] in
@[simp]
theorem schemeAL_zero (A : H →ₗ.[ℝ] H) : schemeAL A 0 = 0 := by simp [schemeAL_def]

omit [CompleteSpace H] in
theorem schemeAL_of_ne_zero (A : H →ₗ.[ℝ] H) {τ : ℝ} (hτ : τ ≠ 0) :
    schemeAL A τ = (τ⁻¹ ^ 2) • (1 - schemeL A τ) := by simp [schemeAL_def, hτ]

/-- Exact action `A (L x) = (τ ^ 2)⁻¹ • (x - L x)` for `τ ≠ 0`. -/
theorem apply_schemeL_eq {A : H →ₗ.[ℝ] H} {α τ : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 ≤ α) (hτ : τ ≠ 0) (x : H) :
    A ⟨schemeL A τ x, schemeL_mem_domain hA hA_lb hα hτ x⟩ = (τ ^ 2)⁻¹ • (x - schemeL A τ x) := by
  have h := LinearPMap.apply_dampedInv_eq hA hA_lb hα (sq_pos_of_ne_zero hτ) x
  simp only [← schemeL_def] at h; exact h

/-- Pointwise evaluation `schemeAL A τ x = A (L x)` for `τ ≠ 0`. -/
theorem schemeAL_apply {A : H →ₗ.[ℝ] H} {α τ : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 ≤ α) (hτ : τ ≠ 0) (x : H) :
    schemeAL A τ x = A ⟨schemeL A τ x, schemeL_mem_domain hA hA_lb hα hτ x⟩ := by
  rw [schemeAL_of_ne_zero A hτ, smul_apply, sub_apply, one_apply_eq_self,
    apply_schemeL_eq hA hA_lb hα hτ x, inv_pow]

/-- Norm identity `‖schemeAL A τ x‖ = ‖A (L x)‖` for `τ ≠ 0`. -/
theorem norm_schemeAL_apply {A : H →ₗ.[ℝ] H} {α τ : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 ≤ α) (hτ : τ ≠ 0) (x : H) :
    ‖schemeAL A τ x‖ = ‖A ⟨schemeL A τ x, schemeL_mem_domain hA hA_lb hα hτ x⟩‖ := by
  rw [schemeAL_apply hA hA_lb hα hτ x]

/-- Composition identity `(A L) ∘L A⁻¹ = L` for `τ ≠ 0`. -/
theorem schemeAL_comp_posDefInv {A : H →ₗ.[ℝ] H} {α τ : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) (hτ : τ ≠ 0) :
    schemeAL A τ ∘L LinearPMap.posDefInv A = schemeL A τ := by
  ext x
  rw [ContinuousLinearMap.comp_apply, schemeAL_apply hA hA_lb hα.le hτ]
  let u : A.domain :=
    ⟨LinearPMap.posDefInv A x, LinearPMap.posDefInv_mem_domain hA hA_lb hα x⟩
  simpa [u, LinearPMap.apply_posDefInv hA hA_lb hα x] using apply_schemeL_comm hA hA_lb hα hτ u

private lemma dampedInv_second_order_eq {B : H →ₗ.[ℝ] H} {β c : ℝ}
    (hB : IsSelfAdjoint B) (hB_lb : B.HasLowerBound β) (hβ : 0 < β) (hc : 0 < c)
    (u : B.domain) :
    ∃ (h1 : LinearPMap.dampedInv B c (u : H) ∈ B.domain)
      (h2 : B ⟨LinearPMap.dampedInv B c (u : H), h1⟩ ∈ B.domain),
      LinearPMap.dampedInv B c (u : H) =
        (c ^ 2) • B ⟨B ⟨LinearPMap.dampedInv B c (u : H), h1⟩, h2⟩ - c • B u + (u : H) := by
  have h1 := LinearPMap.dampedInv_mem_domain hB hB_lb hβ.le hc (u : H)
  have hcomm := LinearPMap.apply_dampedInv_comm hB hB_lb hβ hc u
  have h2_mem := LinearPMap.dampedInv_mem_domain hB hB_lb hβ.le hc (B u)
  have h2 : B ⟨LinearPMap.dampedInv B c (u : H), h1⟩ ∈ B.domain := hcomm ▸ h2_mem
  refine ⟨h1, h2, ?_⟩
  have hDu : LinearPMap.dampedInv B c (u : H) = (u : H) - c • LinearPMap.dampedInv B c (B u) := by
    rw [← hcomm]
    exact eq_sub_of_add_eq (LinearPMap.apply_dampedInv_add hB hB_lb hβ.le hc (u : H))
  have hDBu : LinearPMap.dampedInv B c (B u) =
      B u - c • B ⟨B ⟨LinearPMap.dampedInv B c (u : H), h1⟩, h2⟩ := by
    have hsub : (⟨LinearPMap.dampedInv B c (B u), h2_mem⟩ : B.domain) =
        ⟨B ⟨LinearPMap.dampedInv B c (u : H), h1⟩, h2⟩ := Subtype.ext hcomm.symm
    rw [← hsub]
    exact eq_sub_of_add_eq (LinearPMap.apply_dampedInv_add hB hB_lb hβ.le hc (B u))
  conv_lhs => rw [hDu]
  rw [hDBu, smul_sub, smul_smul, ← sq]; abel

/-- Second-order closeness formula (`DRT-Preprint.tex:478`) for `L` on `D(A)`. -/
theorem schemeL_second_order_eq {A : H →ₗ.[ℝ] H} {α τ : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) (hτ : τ ≠ 0)
    (u : A.domain) :
    ∃ (h1 : schemeL A τ (u : H) ∈ A.domain)
      (h2 : A ⟨schemeL A τ (u : H), h1⟩ ∈ A.domain),
      schemeL A τ (u : H) =
        (τ ^ 4) • A ⟨A ⟨schemeL A τ (u : H), h1⟩, h2⟩ - (τ ^ 2) • A u + (u : H) := by
  simp only [schemeL_def]
  obtain ⟨h1, h2, heq⟩ := dampedInv_second_order_eq hA hA_lb hα (sq_pos_of_ne_zero hτ) u
  exact ⟨h1, h2, by simpa only [show (τ ^ 2) ^ 2 = τ ^ 4 by ring] using heq⟩

end OperatorAL

section SplittingIdentities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ} {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ}

private lemma schemeSj_mem_domain (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) {τ : ℝ} (hτ : τ ≠ 0) (j : Fin m) (x : H) :
    schemeSj Aj η τ j x ∈ (Aj j).domain := by
  rw [schemeSj_def]
  exact LinearPMap.dampedInv_mem_domain (hs.isSelfAdjoint_Aj j) (hs.hasLowerBound_Aj j)
    (hs.alphaj_pos j).le (mul_pos (sq_pos_of_ne_zero hτ) (inv_pos.mpr (hη.eta_pos j))) x

private lemma schemeSj_sub_self_on_domain (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) {τ : ℝ} (hτ : τ ≠ 0) (j : Fin m)
    (u : (Aj j).domain) :
    schemeSj Aj η τ j (u : H) - (u : H) =
      -((τ ^ 2 * (η j)⁻¹) • schemeSj Aj η τ j (Aj j u)) := by
  have hc := LinearPMap.apply_dampedInv_comm (hs.isSelfAdjoint_Aj j) (hs.hasLowerBound_Aj j)
    (hs.alphaj_pos j) (mul_pos (sq_pos_of_ne_zero hτ) (inv_pos.mpr (hη.eta_pos j))) u
  have ha := LinearPMap.apply_dampedInv_add (hs.isSelfAdjoint_Aj j) (hs.hasLowerBound_Aj j)
    (hs.alphaj_pos j).le (mul_pos (sq_pos_of_ne_zero hτ) (inv_pos.mpr (hη.eta_pos j))) (u : H)
  simp only [← schemeSj_def] at hc ha
  rw [← hc]; conv_lhs => rhs; rw [← ha]
  abel

/-- Repaired Remark 4.4 `(4.3)`: pointwise evaluation
`(S - L) x = τ² ∑ j, η_j (I - S_j)(η_j⁻¹ A_j A⁻¹ - I) A L x`. -/
theorem schemeS_sub_schemeL_apply (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) (τ : ℝ) (x : H) :
    (schemeS Aj η τ - schemeL A τ) x =
      (τ ^ 2) • ∑ j : Fin m, (η j) • (((1 - schemeSj Aj η τ j) ∘L
        ((η j)⁻¹ • schemeAjOp hs j - 1) ∘L schemeAL A τ) x) := by
  by_cases hτ : τ = 0
  · subst hτ; simp [schemeS_def, schemeSj_def, schemeL_def, ← Finset.sum_smul, hη.sum_eq_one]
  · have hu_mem := schemeL_mem_domain hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos.le hτ x
    let u : A.domain := ⟨schemeL A τ x, hu_mem⟩
    have hL_add := apply_schemeL_add hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos.le hτ x
    have hAL_x := schemeAL_apply hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos.le hτ x
    have hterm : ∀ j : Fin m, (η j) • schemeSj Aj η τ j x - (η j) • (u : H) =
        (τ ^ 2) • ((η j) • (((1 - schemeSj Aj η τ j) ∘L ((η j)⁻¹ • schemeAjOp hs j - 1) ∘L
            schemeAL A τ) x) + ((η j) • A u - Aj j ⟨(u : H), hs.domain_le j hu_mem⟩)) := by
      intro j
      have hηj : η j ≠ 0 := (hη.eta_pos j).ne'
      have hSj_x : schemeSj Aj η τ j x =
          schemeSj Aj η τ j (u : H) + (τ ^ 2) • schemeSj Aj η τ j (A u) := by
        conv_lhs => rw [← hL_add, map_add, map_smul]
      have hsub := schemeSj_sub_self_on_domain hs hη hτ j ⟨(u : H), hs.domain_le j hu_mem⟩
      have hinner : (η j) • (((η j)⁻¹ • schemeAjOp hs j - 1) (schemeAL A τ x)) =
          Aj j ⟨(u : H), hs.domain_le j hu_mem⟩ - (η j) • A u := by
        rw [sub_apply, smul_apply, one_apply_eq_self, hAL_x, schemeAjOp_apply_self hs j u,
          smul_sub, smul_smul, mul_inv_cancel₀ hηj, one_smul]
      calc (η j) • schemeSj Aj η τ j x - (η j) • (u : H)
          = (η j) • (schemeSj Aj η τ j (u : H) - (u : H)) +
              (η j) • ((τ ^ 2) • schemeSj Aj η τ j (A u)) := by
            rw [hSj_x, smul_add, smul_sub]; abel
        _ = (τ ^ 2) • ((η j) • schemeSj Aj η τ j (A u) -
              schemeSj Aj η τ j (Aj j ⟨(u : H), hs.domain_le j hu_mem⟩)) := by
            rw [hsub, smul_neg, smul_smul, smul_comm (η j) (τ ^ 2),
              show η j * (τ ^ 2 * (η j)⁻¹) = τ ^ 2 by field_simp [hηj], smul_sub]; abel
        _ = _ := by
            rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
              ← (1 - schemeSj Aj η τ j).map_smul, hinner, sub_apply, one_apply_eq_self,
              map_sub, map_smul]
            congr 1; abel
    have hvanish : ∑ j : Fin m, ((η j) • A u - Aj j ⟨(u : H), hs.domain_le j hu_mem⟩) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hη.sum_eq_one, one_smul, ← hs.apply_eq_sum u,
        sub_self]
    rw [sub_apply, schemeS_apply,
      show schemeL A τ x = ∑ j : Fin m, (η j) • (u : H) by
        rw [← Finset.sum_smul, hη.sum_eq_one, one_smul],
      ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.smul_sum,
      Finset.sum_add_distrib, hvanish, add_zero]

/-- Repaired Remark 4.4 `(4.3)` in operator form:
`S - L = τ² ∑ j, η_j (I - S_j)(η_j⁻¹ A_j A⁻¹ - I) A L`. -/
theorem schemeS_sub_schemeL_eq (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) (τ : ℝ) :
    schemeS Aj η τ - schemeL A τ = (τ ^ 2) • ∑ j : Fin m,
      (η j) • ((1 - schemeSj Aj η τ j) ∘L ((η j)⁻¹ • schemeAjOp hs j - 1) ∘L schemeAL A τ) := by
  ext x; rw [schemeS_sub_schemeL_apply hs hη τ x, smul_apply, sum_apply]; rfl

/-- Alternate form of repaired `(4.3)`:
`S - L = τ² ∑ j, (I - S_j)(A_j A⁻¹ - η_j I) A L`. -/
theorem schemeS_sub_schemeL_eq' (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) (τ : ℝ) :
    schemeS Aj η τ - schemeL A τ = (τ ^ 2) • ∑ j : Fin m,
      ((1 - schemeSj Aj η τ j) ∘L (schemeAjOp hs j - (η j) • (1 : H →L[ℝ] H)) ∘L
        schemeAL A τ) := by
  rw [schemeS_sub_schemeL_eq hs hη τ]
  refine congrArg ((τ ^ 2) • ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [← ContinuousLinearMap.comp_smul, ← ContinuousLinearMap.smul_comp, smul_sub, smul_smul,
    mul_inv_cancel₀ (hη.eta_pos j).ne', one_smul]

/-- Second-order closeness formula (`DRT-Preprint.tex:476`) for `S_j` on `D(A_j)`. -/
theorem schemeSj_second_order_eq (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) {τ : ℝ} (hτ : τ ≠ 0) (j : Fin m)
    (u : (Aj j).domain) :
    ∃ (h1 : schemeSj Aj η τ j (u : H) ∈ (Aj j).domain)
      (h2 : Aj j ⟨schemeSj Aj η τ j (u : H), h1⟩ ∈ (Aj j).domain),
      schemeSj Aj η τ j (u : H) =
        (τ ^ 4 * (η j)⁻¹ ^ 2) • Aj j ⟨Aj j ⟨schemeSj Aj η τ j (u : H), h1⟩, h2⟩ -
          (τ ^ 2 * (η j)⁻¹) • Aj j u + (u : H) := by
  simp only [schemeSj_def]
  obtain ⟨h1, h2, heq⟩ := dampedInv_second_order_eq (hs.isSelfAdjoint_Aj j)
    (hs.hasLowerBound_Aj j) (hs.alphaj_pos j)
    (mul_pos (sq_pos_of_ne_zero hτ) (inv_pos.mpr (hη.eta_pos j))) u
  exact ⟨h1, h2, by simpa only [show (τ ^ 2 * (η j)⁻¹) ^ 2 = τ ^ 4 * (η j)⁻¹ ^ 2 by ring] using heq⟩

/-- Second-order closeness formula (`DRT-Preprint.tex:477`) for `S` on `D(A)`. -/
theorem schemeS_second_order_eq (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) {τ : ℝ} (hτ : τ ≠ 0) (u : A.domain) :
    ∃ (h1 : ∀ j : Fin m, schemeSj Aj η τ j (u : H) ∈ (Aj j).domain)
      (h2 : ∀ j : Fin m, Aj j ⟨schemeSj Aj η τ j (u : H), h1 j⟩ ∈ (Aj j).domain),
      schemeS Aj η τ (u : H) =
        (τ ^ 4) • ∑ j : Fin m, (η j)⁻¹ • Aj j ⟨Aj j ⟨schemeSj Aj η τ j (u : H), h1 j⟩, h2 j⟩ -
          (τ ^ 2) • A u + (u : H) := by
  choose h1 h2 heq using fun j : Fin m ↦
    schemeSj_second_order_eq hs hη hτ j ⟨(u : H), hs.domain_le j u.2⟩
  refine ⟨h1, h2, ?_⟩
  rw [schemeS_apply]
  have hterm : ∀ j : Fin m, (η j) • schemeSj Aj η τ j (u : H) =
      (τ ^ 4) • ((η j)⁻¹ • Aj j ⟨Aj j ⟨schemeSj Aj η τ j (u : H), h1 j⟩, h2 j⟩) -
        (τ ^ 2) • Aj j ⟨(u : H), hs.domain_le j u.2⟩ + (η j) • (u : H) := fun j ↦ by
    have hηj : η j ≠ 0 := (hη.eta_pos j).ne'
    have hj := heq j; dsimp only at hj; conv_lhs => rw [hj]
    rw [smul_add, smul_sub, smul_smul, smul_smul,
      show η j * (τ ^ 4 * (η j)⁻¹ ^ 2) = τ ^ 4 * (η j)⁻¹ by field_simp [hηj],
      show η j * (τ ^ 2 * (η j)⁻¹) = τ ^ 2 by field_simp [hηj], smul_smul]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.smul_sum, ← Finset.smul_sum, ← Finset.sum_smul, hη.sum_eq_one, one_smul,
    ← hs.apply_eq_sum u]

/-- Section 6 cancellation identity: `(S - 1) ∘L A⁻¹ = -τ² ∑ j, S_j ∘L (A_j A⁻¹)`. -/
theorem schemeS_sub_one_comp_posDefInv_eq (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) (τ : ℝ) :
    (schemeS Aj η τ - 1) ∘L LinearPMap.posDefInv A =
      -(τ ^ 2) • ∑ j : Fin m, schemeSj Aj η τ j ∘L schemeAjOp hs j := by
  by_cases hτ : τ = 0
  · subst hτ; ext x; simp [schemeS_def, schemeSj_def, ← Finset.sum_smul, hη.sum_eq_one]
  · ext x
    rw [ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self, neg_smul, neg_apply,
      smul_apply, sum_apply]
    let u : A.domain := ⟨LinearPMap.posDefInv A x,
      LinearPMap.posDefInv_mem_domain hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos x⟩
    have hAu : A u = x :=
      LinearPMap.apply_posDefInv hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos x
    have hterm : ∀ j : Fin m, (η j) • (schemeSj Aj η τ j (u : H) - (u : H)) =
        -((τ ^ 2) • (schemeSj Aj η τ j ∘L schemeAjOp hs j) x) := fun j ↦ by
      rw [schemeSj_sub_self_on_domain hs hη hτ j ⟨(u : H), hs.domain_le j u.2⟩, smul_neg,
        smul_smul, show η j * (τ ^ 2 * (η j)⁻¹) = τ ^ 2 by field_simp [(hη.eta_pos j).ne'],
        ContinuousLinearMap.comp_apply, ← hAu, schemeAjOp_apply_self hs j u]
    have hu_sum : (u : H) = ∑ j : Fin m, (η j) • (u : H) := by
      rw [← Finset.sum_smul, hη.sum_eq_one, one_smul]
    change schemeS Aj η τ (u : H) - (u : H) = _
    rw [schemeS_apply]; conv_lhs => rhs; rw [hu_sum]
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun j _ ↦ by rw [← smul_sub, hterm j],
      Finset.sum_neg_distrib, ← Finset.smul_sum]

/-- Section 6 cancellation identity:
`((S - L) ∘L A⁻¹) + τ² • (1 - L) = τ² ∑ j, (1 - S_j) ∘L (A_j A⁻¹)`. -/
theorem schemeS_sub_schemeL_comp_posDefInv_add_eq (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) (τ : ℝ) :
    ((schemeS Aj η τ - schemeL A τ) ∘L LinearPMap.posDefInv A) +
        (τ ^ 2) • ((1 : H →L[ℝ] H) - schemeL A τ) =
      (τ ^ 2) • ∑ j : Fin m, (1 - schemeSj Aj η τ j) ∘L schemeAjOp hs j := by
  by_cases hτ : τ = 0
  · subst hτ; ext x; simp [schemeS_def, schemeSj_def, schemeL_def, ← Finset.sum_smul, hη.sum_eq_one]
  · have hL_id : LinearPMap.posDefInv A - schemeL A τ ∘L LinearPMap.posDefInv A =
        (τ ^ 2) • schemeL A τ := by
      have hpos := LinearPMap.posDefInv_comp_one_sub_dampedInv hs.isSelfAdjoint_A
        hs.hasLowerBound_A hs.alpha_pos (sq_pos_of_ne_zero hτ)
      have hcomm := LinearPMap.dampedInv_comm_posDefInv hs.isSelfAdjoint_A hs.hasLowerBound_A
        hs.alpha_pos (sq_nonneg τ)
      rw [← ContinuousLinearMap.mul_def, mul_sub, mul_one, hcomm.symm.eq,
        ContinuousLinearMap.mul_def] at hpos
      rwa [schemeL_def]
    calc ((schemeS Aj η τ - schemeL A τ) ∘L LinearPMap.posDefInv A) +
          (τ ^ 2) • ((1 : H →L[ℝ] H) - schemeL A τ)
        = (schemeS Aj η τ - 1) ∘L LinearPMap.posDefInv A +
            (LinearPMap.posDefInv A - schemeL A τ ∘L LinearPMap.posDefInv A) +
            (τ ^ 2) • (1 : H →L[ℝ] H) - (τ ^ 2) • schemeL A τ := by
            simp only [← ContinuousLinearMap.mul_def, sub_mul, one_mul, smul_sub]; abel
      _ = -(τ ^ 2) • ∑ j : Fin m, schemeSj Aj η τ j ∘L schemeAjOp hs j +
            (τ ^ 2) • ∑ j : Fin m, schemeAjOp hs j := by
            rw [hL_id, show ∀ a b c : H →L[ℝ] H, a + b + c - b = a + c by intros; abel,
              schemeS_sub_one_comp_posDefInv_eq hs hη τ, sum_schemeAjOp_eq_one hs]
      _ = (τ ^ 2) • ∑ j : Fin m, (1 - schemeSj Aj η τ j) ∘L schemeAjOp hs j := by
            rw [neg_smul, neg_add_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]
            refine congrArg ((τ ^ 2) • ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
            simp only [← ContinuousLinearMap.mul_def, sub_mul, one_mul]

end SplittingIdentities

section Counterexample

private lemma lpRealDiagOp_apply_smul_single (d : ℕ → ℝ) (c : ℝ) (i : ℕ)
    (hm : c • lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1 ∈ (LinearPMap.lpRealDiagOp d).domain) :
    LinearPMap.lpRealDiagOp d ⟨c • lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1, hm⟩ =
      (c * d i) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1 := by
  have heq : (⟨c • lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1, hm⟩ :
      (LinearPMap.lpRealDiagOp (𝕜 := ℝ) d).domain) =
      c • ⟨lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1,
        LinearPMap.lp_single_mem_lpRealDiagOp_domain (𝕜 := ℝ) d i (1 : ℝ)⟩ := Subtype.ext rfl
  rw [heq, (LinearPMap.lpRealDiagOp (𝕜 := ℝ) d).map_smul, LinearPMap.lpRealDiagOp_apply_single,
    smul_smul]; simp only [RCLike.ofReal_real_eq_id, id_eq]

private lemma linearPMap_congr_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B C : E →ₗ.[ℝ] E} (h : B = C) {x : E} (hx : x ∈ B.domain) :
    B ⟨x, hx⟩ = C ⟨x, h ▸ hx⟩ := by subst h; rfl

private lemma dampedInv_lpRealDiagOp_single {d : ℕ → ℝ} (hbd : ∀ n, (1 : ℝ) ≤ d n)
    {c : ℝ} (hc : 0 < c) (i : ℕ) :
    LinearPMap.dampedInv (LinearPMap.lpRealDiagOp (𝕜 := ℝ) d) c
        (lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1) =
      (1 + c * d i)⁻¹ • lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1 := by
  let e := lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (1 : ℝ); let r := (1 + c * d i)⁻¹
  have hm := (LinearPMap.lpRealDiagOp (𝕜 := ℝ) d).domain.smul_mem r
    (LinearPMap.lp_single_mem_lpRealDiagOp_domain (𝕜 := ℝ) d i (1 : ℝ))
  have hpos : 0 < 1 + c * d i := by have := hbd i; positivity
  have hadd : r • e + c • LinearPMap.lpRealDiagOp (𝕜 := ℝ) d ⟨r • e, hm⟩ = e := by
    rw [lpRealDiagOp_apply_smul_single d r i hm, smul_smul, ← add_smul,
      show r + c * (r * d i) = 1 by dsimp [r]; field_simp [hpos.ne'], one_smul]
  have hleft := LinearPMap.dampedInv_apply_add (LinearPMap.isSelfAdjoint_lpRealDiagOp d hbd)
    (LinearPMap.hasLowerBound_lpRealDiagOp d hbd) (by norm_num) hc ⟨r • e, hm⟩
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hleft; rwa [hadd] at hleft

/-- Unbounded `ℓ²(ℕ, ℝ)` counterexample disproving literal `(4.3)` (`DRT-Preprint.tex:447`),
which prints `η_j⁻¹` instead of `η_j` before `(I - S_j)(η_j⁻¹ A_j A⁻¹ - I) A L`.
Here `m = 2`, `d₁ n = n + 1`, `d₂ n = 2(n + 1)`, `d = d₁ + d₂`, `η = ![1 / 2, 1 / 2]`, `τ = 1`:
`A` is unbounded self-adjoint with strict domain separation `D(A) < D(A^{1/2}) < ⊤`, and at
`lp.single 2 0 1` the left-hand side `(S - L) e₀ = (1/60) • e₀` whereas the literal right-hand
side evaluates to `(1/15) • e₀`. -/
theorem not_literal_remark_four_four :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let d₁ : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ)
    let d₂ : ℕ → ℝ := fun n ↦ 2 * ((n + 1 : ℕ) : ℝ)
    let d : ℕ → ℝ := fun n ↦ 3 * ((n + 1 : ℕ) : ℝ)
    let A : H →ₗ.[ℝ] H := LinearPMap.lpRealDiagOp d
    let Aj : Fin 2 → H →ₗ.[ℝ] H := ![LinearPMap.lpRealDiagOp d₁, LinearPMap.lpRealDiagOp d₂]
    let αj : Fin 2 → ℝ := ![1, 2]
    let η : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    ∃ hs : IsEllipticSplitting A 3 Aj αj,
      IsSchemeWeights η ∧
      A.domain < (LinearPMap.posDefSqrt A).domain ∧
      (LinearPMap.posDefSqrt A).domain < ⊤ ∧
      schemeS Aj η 1 - schemeL A 1 ≠
        ((1 : ℝ) ^ 2) • ∑ j : Fin 2, (η j)⁻¹ •
          ((1 - schemeSj Aj η 1 j) ∘L ((η j)⁻¹ • schemeAjOp hs j - 1) ∘L schemeAL A 1) := by
  intro H d₁ d₂ d A Aj αj η
  have hbd₁ : ∀ n, (1 : ℝ) ≤ d₁ n := fun n ↦ by dsimp [d₁]; exact_mod_cast Nat.succ_pos n
  have hbd₂ : ∀ n, (2 : ℝ) ≤ d₂ n := fun n ↦ by dsimp [d₂, d₁]; linarith [hbd₁ n]
  have hbd : ∀ n, (3 : ℝ) ≤ d n := fun n ↦ by dsimp [d, d₁]; linarith [hbd₁ n]
  have hAj0 : Aj 0 = LinearPMap.lpRealDiagOp d₁ := rfl
  have hAj1 : Aj 1 = LinearPMap.lpRealDiagOp d₂ := rfl
  have hη0 : η 0 = 1 / 2 := rfl; have hη1 : η 1 = 1 / 2 := rfl
  have hsplit : A = ∑ j : Fin 2, Aj j := by
    rw [Fin.sum_univ_two, hAj0, hAj1]
    refine LinearPMap.ext ?_ fun x hx hy ↦ ?_
    · ext f; dsimp only [A]
      rw [LinearPMap.add_domain, Submodule.mem_inf,
        LinearPMap.mem_lpRealDiagOp_domain_iff_summable,
        LinearPMap.mem_lpRealDiagOp_domain_iff_summable,
        LinearPMap.mem_lpRealDiagOp_domain_iff_summable]
      refine ⟨fun hf ↦ ⟨hf.of_nonneg_of_le (fun _ ↦ by positivity) fun i ↦ by
          dsimp [d, d₁]; nlinarith [sq_nonneg ‖f i‖],
        hf.of_nonneg_of_le (fun _ ↦ by positivity) fun i ↦ by
          dsimp [d, d₂]; nlinarith [sq_nonneg ‖f i‖]⟩, fun ⟨h1, _⟩ ↦ ?_⟩
      simpa only [show (fun i ↦ d i ^ 2 * ‖f i‖ ^ 2) = fun i ↦ 9 * (d₁ i ^ 2 * ‖f i‖ ^ 2) by
        ext i; dsimp [d, d₁]; ring] using h1.mul_left 9
    · ext i; rw [LinearPMap.add_domain] at hy
      have hadd := LinearPMap.add_apply (LinearPMap.lpRealDiagOp (𝕜 := ℝ) d₁)
        (LinearPMap.lpRealDiagOp (𝕜 := ℝ) d₂) ⟨x, ⟨hy.1, hy.2⟩⟩
      change (LinearPMap.lpRealDiagOp (𝕜 := ℝ) d ⟨x, hx⟩ : H) i =
        ((LinearPMap.lpRealDiagOp (𝕜 := ℝ) d₁ + LinearPMap.lpRealDiagOp (𝕜 := ℝ) d₂)
          ⟨x, hy⟩ : H) i
      rw [show (⟨x, hy⟩ : (LinearPMap.lpRealDiagOp (𝕜 := ℝ) d₁ +
          LinearPMap.lpRealDiagOp (𝕜 := ℝ) d₂).domain) = ⟨x, ⟨hy.1, hy.2⟩⟩ from Subtype.ext rfl,
        hadd, lp.coeFn_add, Pi.add_apply, LinearPMap.lpRealDiagOp_apply_coord,
        LinearPMap.lpRealDiagOp_apply_coord, LinearPMap.lpRealDiagOp_apply_coord]
      dsimp [d, d₁, d₂]; ring
  have hs : IsEllipticSplitting A 3 Aj αj := by
    rw [isEllipticSplitting_iff]
    refine ⟨by norm_num, LinearPMap.isSelfAdjoint_lpRealDiagOp d hbd,
      LinearPMap.hasLowerBound_lpRealDiagOp d hbd, by norm_num, fun j ↦ ?_, hsplit⟩
    fin_cases j
    · exact ⟨LinearPMap.isSelfAdjoint_lpRealDiagOp d₁ hbd₁,
        LinearPMap.hasLowerBound_lpRealDiagOp d₁ hbd₁, by dsimp [αj]; norm_num⟩
    · exact ⟨LinearPMap.isSelfAdjoint_lpRealDiagOp d₂ hbd₂,
        LinearPMap.hasLowerBound_lpRealDiagOp d₂ hbd₂, by dsimp [αj]; norm_num⟩
  have hη : IsSchemeWeights η := by
    rw [isSchemeWeights_iff]
    exact ⟨fun j ↦ by fin_cases j <;> simp [η] <;> norm_num,
      by simp [η, Fin.sum_univ_two]; norm_num⟩
  have hsep := LinearPMap.nat_lpRealDiagOp_strict_domain_separation (𝕜 := ℝ) d (α := 3)
    (by norm_num) hbd fun R ↦ by
      obtain ⟨n, hn⟩ := exists_nat_gt R
      have h1 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
      have hn0 : (0 : ℝ) ≤ n := by positivity
      exact ⟨n, by dsimp [d]; linarith⟩
  refine ⟨hs, hη, hsep.1, hsep.2, fun heq ↦ ?_⟩
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1
  have hL_e0 : schemeL A 1 e₀ = ((1 / 4 : ℝ) • e₀) := by
    rw [schemeL_def, dampedInv_lpRealDiagOp_single (fun n ↦ by linarith [hbd n]) (by norm_num) 0]
    dsimp [d, e₀]; norm_num
  have hS0_e0 : schemeSj Aj η 1 0 e₀ = ((1 / 3 : ℝ) • e₀) := by
    rw [schemeSj_def, hAj0, hη0, dampedInv_lpRealDiagOp_single hbd₁ (by norm_num) 0]
    dsimp [d₁, e₀]; norm_num
  have hS1_e0 : schemeSj Aj η 1 1 e₀ = ((1 / 5 : ℝ) • e₀) := by
    rw [schemeSj_def, hAj1, hη1,
      dampedInv_lpRealDiagOp_single (fun n ↦ by linarith [hbd₂ n]) (by norm_num) 0]
    dsimp [d₂, e₀]; norm_num
  have hAL_e0 : schemeAL A 1 e₀ = ((3 / 4 : ℝ) • e₀) := by
    rw [schemeAL_of_ne_zero A one_ne_zero, smul_apply, sub_apply, one_apply_eq_self, hL_e0,
      inv_one, one_pow, one_smul]
    calc e₀ - (1 / 4 : ℝ) • e₀ = (1 : ℝ) • e₀ - (1 / 4 : ℝ) • e₀ := by rw [one_smul]
      _ = (3 / 4 : ℝ) • e₀ := by rw [← sub_smul]; norm_num
  have hmem_s := A.domain.smul_mem (1 / 3 : ℝ)
    (LinearPMap.lp_single_mem_lpRealDiagOp_domain (𝕜 := ℝ) d 0 (1 : ℝ))
  have hA_s : A ⟨(1 / 3 : ℝ) • e₀, hmem_s⟩ = e₀ := by
    change LinearPMap.lpRealDiagOp d ⟨(1 / 3 : ℝ) • e₀, hmem_s⟩ = e₀
    rw [lpRealDiagOp_apply_smul_single d (1 / 3) 0 hmem_s]; dsimp [d, e₀]; norm_num
  have hAj0_e0 : schemeAjOp hs 0 e₀ = ((1 / 3 : ℝ) • e₀) := by
    conv_lhs => rw [← hA_s]
    rw [schemeAjOp_apply_self hs 0, linearPMap_congr_apply hAj0 (hs.domain_le 0 hmem_s),
      lpRealDiagOp_apply_smul_single d₁ (1 / 3) 0 _]; dsimp [d₁, e₀]; norm_num
  have hAj1_e0 : schemeAjOp hs 1 e₀ = ((2 / 3 : ℝ) • e₀) := by
    conv_lhs => rw [← hA_s]
    rw [schemeAjOp_apply_self hs 1, linearPMap_congr_apply hAj1 (hs.domain_le 1 hmem_s),
      lpRealDiagOp_apply_smul_single d₂ (1 / 3) 0 _]; dsimp [d₂, e₀]; norm_num
  have hlhs : (schemeS Aj η 1 - schemeL A 1) e₀ = ((1 / 60 : ℝ) • e₀) := by
    rw [sub_apply, schemeS_apply, Fin.sum_univ_two, hS0_e0, hS1_e0, hη0, hη1, smul_smul,
      smul_smul, ← add_smul, hL_e0, ← sub_smul]; norm_num
  have hterm : ∀ j : Fin 2, ∀ s a : ℝ, schemeSj Aj η 1 j e₀ = s • e₀ →
      schemeAjOp hs j e₀ = a • e₀ →
      ((η j)⁻¹ • ((1 - schemeSj Aj η 1 j) ∘L ((η j)⁻¹ • schemeAjOp hs j - 1) ∘L
        schemeAL A 1)) e₀ = (2 * (1 - s) * (2 * a - 1) * (3 / 4)) • e₀ := by
    intro j s a hsj haj
    have hηj : (η j)⁻¹ = 2 := by fin_cases j <;> simp [η]
    have h1 : ((η j)⁻¹ • schemeAjOp hs j - 1) ((3 / 4 : ℝ) • e₀) =
        ((2 * a - 1) * (3 / 4)) • e₀ := by
      rw [sub_apply, smul_apply, one_apply_eq_self, map_smul, haj, smul_smul, hηj, smul_smul,
        ← sub_smul]; congr 1; ring
    rw [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hAL_e0, h1,
      sub_apply, one_apply_eq_self, map_smul, hsj, smul_smul, hηj, ← sub_smul, smul_smul]
    congr 1; ring
  have hrhs : (((1 : ℝ) ^ 2) • ∑ j : Fin 2, (η j)⁻¹ • ((1 - schemeSj Aj η 1 j) ∘L
      ((η j)⁻¹ • schemeAjOp hs j - 1) ∘L schemeAL A 1)) e₀ = ((1 / 15 : ℝ) • e₀) := by
    rw [one_pow, one_smul, sum_apply, Fin.sum_univ_two, hterm 0 _ _ hS0_e0 hAj0_e0,
      hterm 1 _ _ hS1_e0 hAj1_e0, ← add_smul]; norm_num
  have hvec := congrArg (fun T : H →L[ℝ] H ↦ T e₀) heq
  rw [hlhs, hrhs] at hvec
  have hzero : ((1 / 60 - 1 / 15 : ℝ) • e₀) = 0 := by rw [sub_smul, hvec, sub_self]
  rcases smul_eq_zero.mp hzero with hc | he0
  · norm_num at hc
  · have hc0 := congrArg (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ x 0) he0
    simp [e₀, lp.single_apply] at hc0

end Counterexample

end Remark44

/-! ### 3. Lemma 4.5: Operator Estimates `(4.4)`–`(4.13)` and `(4.22)` -/

section Lemma45

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Range inclusion `CFC.sqrt (schemeL A τ) f ∈ D(A^{1/2})` for `τ ≠ 0`. -/
theorem cfcSqrt_schemeL_mem_posDefSqrt_domain {A : H →ₗ.[ℝ] H} {α τ : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) (hτ : τ ≠ 0) (f : H) :
    CFC.sqrt (schemeL A τ) f ∈ (LinearPMap.posDefSqrt A).domain := by
  rw [schemeL_def]
  exact LinearPMap.cfcSqrt_dampedInv_mem_posDefSqrt_domain hA hA_lb hα (sq_pos_of_ne_zero hτ) f

variable {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ} {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ}

private lemma schemeSj_nonneg (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) (τ : ℝ) (j : Fin m) : 0 ≤ schemeSj Aj η τ j := by
  rw [schemeSj_def]
  exact LinearPMap.dampedInv_nonneg (hs.isSelfAdjoint_Aj j) (hs.hasLowerBound_Aj j)
    (hs.alphaj_pos j).le (mul_nonneg (sq_nonneg τ) (inv_nonneg.mpr (hη.eta_pos j).le))

private lemma schemeSj_le_one (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) (τ : ℝ) (j : Fin m) :
    schemeSj Aj η τ j ≤ (1 : H →L[ℝ] H) := by
  rw [schemeSj_def]
  exact LinearPMap.dampedInv_le_one (hs.isSelfAdjoint_Aj j) (hs.hasLowerBound_Aj j)
    (hs.alphaj_pos j).le (mul_nonneg (sq_nonneg τ) (inv_nonneg.mpr (hη.eta_pos j).le))

private lemma norm_one_sub_schemeSj_le_one (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) (τ : ℝ) (j : Fin m) :
    ‖1 - schemeSj Aj η τ j‖ ≤ 1 := by
  refine (ContinuousLinearMap.opNorm_le_iff_le_smul_one_of_nonneg
    (sub_nonneg.mpr (schemeSj_le_one hs hη τ j)) zero_le_one).mpr ?_
  rw [one_smul]; exact sub_le_self 1 (schemeSj_nonneg hs hη τ j)

private lemma schemeC0_nonneg (hs : IsEllipticSplitting A α Aj αj) (η : Fin m → ℝ) :
    0 ≤ schemeC0 hs η := by
  rw [schemeC0_def]
  exact Finset.sum_nonneg fun j _ ↦
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (schemeAjBound_nonneg hs j)

/-- Strict positivity of `1 - S_j` when `τ ≠ 0`. -/
theorem isStrictlyPositive_one_sub_schemeSj (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) {τ : ℝ} (hτ : τ ≠ 0) (j : Fin m) :
    IsStrictlyPositive (1 - schemeSj Aj η τ j) := by
  rw [schemeSj_def]
  exact LinearPMap.isStrictlyPositive_one_sub_dampedInv (hs.isSelfAdjoint_Aj j)
    (hs.hasLowerBound_Aj j) (hs.alphaj_pos j)
    (mul_pos (sq_pos_of_ne_zero hτ) (inv_pos.mpr (hη.eta_pos j)))

/-- Loewner bound `(4.22)` for `S_j`: `S_j ≤ (1 + τ² ν)⁻¹ I`. -/
theorem schemeSj_le_inv_smul_one (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) (τ : ℝ) (j : Fin m) :
    schemeSj Aj η τ j ≤ (1 + τ ^ 2 * schemeNu hs.hm_pos αj)⁻¹ • (1 : H →L[ℝ] H) := by
  rw [schemeSj_def]
  have hc_nn : 0 ≤ τ ^ 2 * (η j)⁻¹ := mul_nonneg (sq_nonneg τ) (inv_nonneg.mpr (hη.eta_pos j).le)
  refine (LinearPMap.dampedInv_le_inv_smul_one (hs.isSelfAdjoint_Aj j) (hs.hasLowerBound_Aj j)
    (hs.alphaj_pos j).le hc_nn).trans (smul_le_smul_of_nonneg_right ?_ zero_le_one)
  have hnu_pos := schemeNu_pos hs.hm_pos fun k ↦ hs.alphaj_pos k
  have hmul : τ ^ 2 * schemeNu hs.hm_pos αj ≤ (τ ^ 2 * (η j)⁻¹) * αj j := by
    simpa only [mul_one] using mul_le_mul
      (mul_le_mul_of_nonneg_left ((one_le_inv₀ (hη.eta_pos j)).mpr (hη.eta_lt_one j).le)
        (sq_nonneg τ))
      (schemeNu_le hs.hm_pos αj j) hnu_pos.le hc_nn
  exact inv_anti₀ (by positivity) (by linarith)

/-- Loewner bound `(4.22)` for `S`: `S ≤ (1 + τ² ν)⁻¹ I`. -/
theorem schemeS_le_inv_smul_one (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) (τ : ℝ) :
    schemeS Aj η τ ≤ (1 + τ ^ 2 * schemeNu hs.hm_pos αj)⁻¹ • (1 : H →L[ℝ] H) := by
  set r := (1 + τ ^ 2 * schemeNu hs.hm_pos αj)⁻¹
  have hr_eq : r • (1 : H →L[ℝ] H) = ∑ j : Fin m, (η j) • (r • (1 : H →L[ℝ] H)) := by
    simp only [smul_smul, ← Finset.sum_smul, ← Finset.sum_mul, hη.sum_eq_one, one_mul]
  rw [schemeS_def, hr_eq, ← sub_nonneg, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  rw [sub_nonneg]
  exact smul_le_smul_of_nonneg_left (schemeSj_le_inv_smul_one hs hη τ j) (hη.eta_pos j).le

/-- Loewner contraction `S ≤ I`. -/
theorem schemeS_le_one (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) (τ : ℝ) :
    schemeS Aj η τ ≤ (1 : H →L[ℝ] H) := by
  have hnu := schemeNu_pos hs.hm_pos fun k ↦ hs.alphaj_pos k
  have hinv : (1 + τ ^ 2 * schemeNu hs.hm_pos αj)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg τ])
  refine (schemeS_le_inv_smul_one hs hη τ).trans ?_
  conv_rhs => rw [← one_smul ℝ (1 : H →L[ℝ] H)]
  exact smul_le_smul_of_nonneg_right hinv (zero_le_one : (0 : H →L[ℝ] H) ≤ 1)

/-- Loewner comparison `η_j (I - S_j) ≤ I - S`. -/
theorem eta_smul_one_sub_schemeSj_le_one_sub_schemeS (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) (τ : ℝ) (j : Fin m) :
    (η j) • (1 - schemeSj Aj η τ j) ≤ 1 - schemeS Aj η τ := by
  have hdecomp : 1 - schemeS Aj η τ = ∑ k : Fin m, (η k) • (1 - schemeSj Aj η τ k) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hη.sum_eq_one, one_smul,
      ← schemeS_def]
  have hdiff : (1 - schemeS Aj η τ) - (η j) • (1 - schemeSj Aj η τ j) =
      ∑ k ∈ Finset.univ.erase j, (η k) • (1 - schemeSj Aj η τ k) := by
    rw [hdecomp, ← Finset.add_sum_erase Finset.univ
      (fun k : Fin m ↦ (η k) • (1 - schemeSj Aj η τ k)) (Finset.mem_univ j)]
    abel
  rw [← sub_nonneg, hdiff]
  exact Finset.sum_nonneg fun k _ ↦
    smul_nonneg (hη.eta_pos k).le (sub_nonneg.mpr (schemeSj_le_one hs hη τ k))

/-- Strict positivity of `I - S` when `τ ≠ 0`. -/
theorem isStrictlyPositive_one_sub_schemeS (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) {τ : ℝ} (hτ : τ ≠ 0) :
    IsStrictlyPositive (1 - schemeS Aj η τ) := by
  have hsa : IsSelfAdjoint (1 - schemeS Aj η τ) :=
    (isSelfAdjoint_iff.mpr (star_one (H →L[ℝ] H))).sub (schemeS_nonneg hs hη τ).isSelfAdjoint
  have hnu := schemeNu_pos hs.hm_pos fun j ↦ hs.alphaj_pos j
  have hpos : 0 < 1 - (1 + τ ^ 2 * schemeNu hs.hm_pos αj)⁻¹ := by
    linarith [inv_lt_one_of_one_lt₀ (by nlinarith [sq_pos_of_ne_zero hτ] :
      1 < 1 + τ ^ 2 * schemeNu hs.hm_pos αj)]
  refine ContinuousLinearMap.isStrictlyPositive_of_smul_one_le hsa hpos ?_
  rw [sub_smul, one_smul]; exact sub_le_sub_left (schemeS_le_inv_smul_one hs hη τ) 1

/-- Contraction norm bound `‖S‖ ≤ 1`. -/
theorem norm_schemeS_le_one (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) (τ : ℝ) : ‖schemeS Aj η τ‖ ≤ 1 :=
  (ContinuousLinearMap.opNorm_le_iff_le_smul_one_of_nonneg (schemeS_nonneg hs hη τ)
    zero_le_one).mpr (by rw [one_smul]; exact schemeS_le_one hs hη τ)

/-- Contraction norm bound `‖I - S‖ ≤ 1`. -/
theorem norm_one_sub_schemeS_le_one (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) (τ : ℝ) : ‖1 - schemeS Aj η τ‖ ≤ 1 := by
  refine (ContinuousLinearMap.opNorm_le_iff_le_smul_one_of_nonneg
    (sub_nonneg.mpr (schemeS_le_one hs hη τ)) zero_le_one).mpr ?_
  rw [one_smul]; exact sub_le_self 1 (schemeS_nonneg hs hη τ)

private lemma invSqrt_smul_of_pos {c : ℝ} (hc : 0 < c) {T : H →L[ℝ] H}
    (hT : IsStrictlyPositive T) (hcT : IsStrictlyPositive (c • T)) :
    ContinuousLinearMap.invSqrt (c • T) = (Real.sqrt c)⁻¹ • ContinuousLinearMap.invSqrt T := by
  symm
  refine (ContinuousLinearMap.eq_invSqrt_iff hcT).mpr
    ⟨smul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg c)) (ContinuousLinearMap.invSqrt_nonneg T), ?_⟩
  have hcomp : ((Real.sqrt c)⁻¹ • ContinuousLinearMap.invSqrt T) ∘L (c • T) ∘L
      ((Real.sqrt c)⁻¹ • ContinuousLinearMap.invSqrt T) =
      ((Real.sqrt c)⁻¹ * (c * (Real.sqrt c)⁻¹)) •
        (ContinuousLinearMap.invSqrt T ∘L T ∘L ContinuousLinearMap.invSqrt T) := by
    ext x; simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul, smul_smul, mul_assoc]
  have hc1 : (Real.sqrt c)⁻¹ * (c * (Real.sqrt c)⁻¹) = 1 := by
    have hs : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    have hsq : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc.le
    calc (Real.sqrt c)⁻¹ * (c * (Real.sqrt c)⁻¹)
        = (Real.sqrt c)⁻¹ * ((Real.sqrt c * Real.sqrt c) * (Real.sqrt c)⁻¹) := by rw [hsq]
      _ = 1 := by field_simp [hs]
  rw [hcomp, hc1, one_smul, ContinuousLinearMap.invSqrt_comp_self_comp_invSqrt hT]

/-- Lemma 4.5 `(4.12)`:
`‖(I - S)^{-1/2} h‖ ≤ η_j^{-1/2} ‖(I - S_j)^{-1/2} h‖`. -/
theorem norm_invSqrt_one_sub_schemeS_le_Sj (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) {τ : ℝ} (hτ : τ ≠ 0) (j : Fin m) (h : H) :
    ‖ContinuousLinearMap.invSqrt (1 - schemeS Aj η τ) h‖ ≤
      (Real.sqrt (η j))⁻¹ * ‖ContinuousLinearMap.invSqrt (1 - schemeSj Aj η τ j) h‖ := by
  have hSj := isStrictlyPositive_one_sub_schemeSj hs hη hτ j
  have hS := isStrictlyPositive_one_sub_schemeS hs hη hτ
  have hc_pos := hη.eta_pos j
  have hsp_cT : IsStrictlyPositive ((η j) • (1 - schemeSj Aj η τ j)) := by
    have hc_j := mul_pos (sq_pos_of_ne_zero hτ) (inv_pos.mpr hc_pos)
    have hle_j := LinearPMap.dampedInv_le_inv_smul_one (hs.isSelfAdjoint_Aj j)
      (hs.hasLowerBound_Aj j) (hs.alphaj_pos j).le hc_j.le
    have hpos_coef : 0 < 1 - (1 + (τ ^ 2 * (η j)⁻¹) * αj j)⁻¹ := by
      linarith [inv_lt_one_of_one_lt₀ (by nlinarith [hs.alphaj_pos j] :
        1 < 1 + (τ ^ 2 * (η j)⁻¹) * αj j)]
    refine ContinuousLinearMap.isStrictlyPositive_of_smul_one_le
      (by rw [isSelfAdjoint_iff, star_smul, star_trivial, hSj.nonneg.isSelfAdjoint.star_eq])
      (mul_pos hc_pos hpos_coef) ?_
    rw [← smul_smul]
    refine smul_le_smul_of_nonneg_left ?_ hc_pos.le
    rw [sub_smul, one_smul, schemeSj_def]; exact sub_le_sub_left hle_j 1
  have hle := ContinuousLinearMap.norm_invSqrt_le_of_le hsp_cT hS
    (eta_smul_one_sub_schemeSj_le_one_sub_schemeS hs hη τ j) h
  rwa [invSqrt_smul_of_pos hc_pos hSj hsp_cT, smul_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg (η j)))] at hle

/-- Lemma 4.5 `(4.13)`:
`‖(I - S)^{-1/2} (I - S_j) f‖ ≤ η_j^{-1/2} ‖f‖`. -/
theorem norm_invSqrt_one_sub_schemeS_one_sub_Sj (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) {τ : ℝ} (hτ : τ ≠ 0) (j : Fin m) (f : H) :
    ‖ContinuousLinearMap.invSqrt (1 - schemeS Aj η τ) ((1 - schemeSj Aj η τ j) f)‖ ≤
      (Real.sqrt (η j))⁻¹ * ‖f‖ := by
  have hSj := isStrictlyPositive_one_sub_schemeSj hs hη hτ j
  have h412 := norm_invSqrt_one_sub_schemeS_le_Sj hs hη hτ j ((1 - schemeSj Aj η τ j) f)
  have hcomp := DFunLike.congr_fun (ContinuousLinearMap.invSqrt_comp_self hSj) f
  rw [ContinuousLinearMap.comp_apply] at hcomp; rw [hcomp] at h412
  have hnorm_sqrt : ‖CFC.sqrt (1 - schemeSj Aj η τ j)‖ ≤ 1 := by
    have hle : 1 - schemeSj Aj η τ j ≤ (1 : ℝ) • (1 : H →L[ℝ] H) := by
      rw [one_smul]; exact sub_le_self 1 (schemeSj_nonneg hs hη τ j)
    simpa using ContinuousLinearMap.opNorm_cfcSqrt_le hle
  refine h412.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _)))
  exact (ContinuousLinearMap.le_opNorm _ f).trans (mul_le_of_le_one_left (norm_nonneg f) hnorm_sqrt)

/-- Lemma 4.5 `(4.8)` consequence:
`‖(I - S)^{-1/2} f‖ ≤ τ⁻¹ ‖A_j^{-1/2} f‖ + η_j^{-1/2} ‖f‖` for `0 < τ`. -/
theorem norm_invSqrt_one_sub_schemeS_le (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) {τ : ℝ} (hτ : 0 < τ) (j : Fin m) (f : H) :
    ‖ContinuousLinearMap.invSqrt (1 - schemeS Aj η τ) f‖ ≤
      τ⁻¹ * ‖LinearPMap.posDefInvSqrt (Aj j) f‖ + (Real.sqrt (η j))⁻¹ * ‖f‖ := by
  have hc_pos : 0 < τ ^ 2 * (η j)⁻¹ := mul_pos (sq_pos_of_pos hτ) (inv_pos.mpr (hη.eta_pos j))
  have hdamp := LinearPMap.norm_invSqrt_one_sub_dampedInv_le (hs.isSelfAdjoint_Aj j)
    (hs.hasLowerBound_Aj j) (hs.alphaj_pos j) hc_pos f
  rw [← schemeSj_def] at hdamp
  have hcoef : (Real.sqrt (η j))⁻¹ * (Real.sqrt (τ ^ 2 * (η j)⁻¹))⁻¹ = τ⁻¹ := by
    rw [Real.sqrt_mul (sq_nonneg τ), Real.sqrt_sq hτ.le, Real.sqrt_inv]
    field_simp [(Real.sqrt_pos.mpr (hη.eta_pos j)).ne', hτ.ne']
  calc ‖ContinuousLinearMap.invSqrt (1 - schemeS Aj η τ) f‖
      ≤ (Real.sqrt (η j))⁻¹ *
          ((Real.sqrt (τ ^ 2 * (η j)⁻¹))⁻¹ * ‖LinearPMap.posDefInvSqrt (Aj j) f‖ + ‖f‖) :=
        (norm_invSqrt_one_sub_schemeS_le_Sj hs hη hτ.ne' j f).trans
          (mul_le_mul_of_nonneg_left hdamp (inv_nonneg.mpr (Real.sqrt_nonneg _)))
    _ = τ⁻¹ * ‖LinearPMap.posDefInvSqrt (Aj j) f‖ + (Real.sqrt (η j))⁻¹ * ‖f‖ := by
        rw [mul_add, ← mul_assoc, hcoef]

/-- Lemma 4.5 `(4.4)`:
`‖(I - S)^{-1/2} A L f‖ ≤ τ⁻¹ (m ‖A^{1/2} L f‖ + c₀ ‖A^{1/2} L^{1/2} f‖)`. -/
theorem norm_invSqrt_one_sub_schemeS_A_L (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) {τ : ℝ} (hτ : 0 < τ) (f : H) :
    ‖ContinuousLinearMap.invSqrt (1 - schemeS Aj η τ)
        (A ⟨schemeL A τ f, schemeL_mem_domain hs.isSelfAdjoint_A hs.hasLowerBound_A
          hs.alpha_pos.le hτ.ne' f⟩)‖ ≤
      τ⁻¹ * ((m : ℝ) * ‖LinearPMap.posDefSqrt A
          ⟨schemeL A τ f, LinearPMap.domain_le_posDefSqrt_domain hs.isSelfAdjoint_A
            hs.hasLowerBound_A hs.alpha_pos (schemeL_mem_domain hs.isSelfAdjoint_A
              hs.hasLowerBound_A hs.alpha_pos.le hτ.ne' f)⟩‖ +
        schemeC0 hs η * ‖LinearPMap.posDefSqrt A
          ⟨CFC.sqrt (schemeL A τ) f, cfcSqrt_schemeL_mem_posDefSqrt_domain
            hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos hτ.ne' f⟩‖) := by
  let u : A.domain := ⟨schemeL A τ f, schemeL_mem_domain hs.isSelfAdjoint_A
    hs.hasLowerBound_A hs.alpha_pos.le hτ.ne' f⟩
  let uSqrt : (LinearPMap.posDefSqrt A).domain :=
    ⟨(u : H), LinearPMap.domain_le_posDefSqrt_domain hs.isSelfAdjoint_A hs.hasLowerBound_A
      hs.alpha_pos u.2⟩
  let vSqrt : (LinearPMap.posDefSqrt A).domain :=
    ⟨CFC.sqrt (schemeL A τ) f, cfcSqrt_schemeL_mem_posDefSqrt_domain
      hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos hτ.ne' f⟩
  have hterm : ∀ j : Fin m, ‖ContinuousLinearMap.invSqrt (1 - schemeS Aj η τ)
        (Aj j ⟨(u : H), hs.domain_le j u.2⟩)‖ ≤
        τ⁻¹ * ‖LinearPMap.posDefSqrt A uSqrt‖ +
          ((Real.sqrt (η j))⁻¹ * schemeAjBound hs j) * ‖A u‖ := fun j ↦ by
    have h42 := norm_posDefSqrt_Aj_le hs j uSqrt
    rw [LinearPMap.posDefSqrt_of_mem_domain (hs.isSelfAdjoint_Aj j) (hs.hasLowerBound_Aj j)
      (hs.alphaj_pos j) ⟨(u : H), hs.domain_le j u.2⟩] at h42
    refine (norm_invSqrt_one_sub_schemeS_le hs hη hτ j _).trans ?_
    rw [mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left h42 (inv_nonneg.mpr hτ.le))
      (mul_le_mul_of_nonneg_left (norm_Aj_apply_le_schemeAjBound hs j u)
        (inv_nonneg.mpr (Real.sqrt_nonneg _)))
  have hAu_v : ‖A u‖ ≤ τ⁻¹ * ‖LinearPMap.posDefSqrt A vSqrt‖ := by
    have hL_nn : 0 ≤ (1 : H →L[ℝ] H) - schemeL A τ :=
      sub_nonneg.mpr (schemeL_le_one hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos.le τ)
    have h1L_norm : ‖CFC.sqrt (1 - schemeL A τ)‖ ≤ 1 := by
      have h1L : (1 : H →L[ℝ] H) - schemeL A τ ≤ (1 : ℝ) • (1 : H →L[ℝ] H) := by
        rw [one_smul]; exact sub_le_self 1
          (schemeL_nonneg hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos.le τ)
      simpa using ContinuousLinearMap.opNorm_cfcSqrt_le h1L
    have hv_eq : LinearPMap.posDefSqrt A vSqrt = τ⁻¹ • CFC.sqrt (1 - schemeL A τ) f := by
      have hv := LinearPMap.posDefSqrt_cfcSqrt_dampedInv hs.isSelfAdjoint_A hs.hasLowerBound_A
        hs.alpha_pos (sq_pos_of_pos hτ) f
      simp only [RCLike.ofReal_real_eq_id, id_eq, Real.sqrt_sq hτ.le, ← schemeL_def] at hv
      exact hv
    have hsub_eq : f - schemeL A τ f =
        CFC.sqrt (1 - schemeL A τ) (CFC.sqrt (1 - schemeL A τ) f) := by
      simpa [sub_apply] using
        (DFunLike.congr_fun (ContinuousLinearMap.cfcSqrt_comp_cfcSqrt hL_nn) f).symm
    have hnorm_sub : ‖f - schemeL A τ f‖ ≤ ‖CFC.sqrt (1 - schemeL A τ) f‖ := by
      rw [hsub_eq]
      exact (ContinuousLinearMap.le_opNorm (CFC.sqrt (1 - schemeL A τ)) _).trans
        (mul_le_of_le_one_left (norm_nonneg _) h1L_norm)
    calc ‖A u‖ = (τ ^ 2)⁻¹ * ‖f - schemeL A τ f‖ := by
          rw [apply_schemeL_eq hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos.le hτ.ne' f,
            norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg τ))]
      _ ≤ (τ ^ 2)⁻¹ * ‖CFC.sqrt (1 - schemeL A τ) f‖ :=
          mul_le_mul_of_nonneg_left hnorm_sub (inv_nonneg.mpr (sq_nonneg τ))
      _ = τ⁻¹ * ‖LinearPMap.posDefSqrt A vSqrt‖ := by
          rw [hv_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hτ.le)]; ring
  calc ‖ContinuousLinearMap.invSqrt (1 - schemeS Aj η τ) (A u)‖
      = ‖∑ j : Fin m, ContinuousLinearMap.invSqrt (1 - schemeS Aj η τ)
          (Aj j ⟨(u : H), hs.domain_le j u.2⟩)‖ := by rw [hs.apply_eq_sum u, map_sum]
    _ ≤ ∑ j : Fin m, (τ⁻¹ * ‖LinearPMap.posDefSqrt A uSqrt‖ +
          ((Real.sqrt (η j))⁻¹ * schemeAjBound hs j) * ‖A u‖) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm j)
    _ = τ⁻¹ * ((m : ℝ) * ‖LinearPMap.posDefSqrt A uSqrt‖) + schemeC0 hs η * ‖A u‖ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          ← Finset.sum_mul, ← schemeC0_def]; ring
    _ ≤ τ⁻¹ * ((m : ℝ) * ‖LinearPMap.posDefSqrt A uSqrt‖ +
          schemeC0 hs η * ‖LinearPMap.posDefSqrt A vSqrt‖) := by
        nlinarith [mul_le_mul_of_nonneg_left hAu_v (schemeC0_nonneg hs η)]

/-- Lemma 4.5 `(4.5)`:
`‖(I - S)^{-1/2} (S - L) f‖ ≤ τ² c₁ ‖A L f‖`. -/
theorem norm_invSqrt_one_sub_schemeS_S_sub_L (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) {τ : ℝ} (hτ : τ ≠ 0) (f : H) :
    ‖ContinuousLinearMap.invSqrt (1 - schemeS Aj η τ) ((schemeS Aj η τ - schemeL A τ) f)‖ ≤
      τ ^ 2 * schemeC1 hs η * ‖A ⟨schemeL A τ f, schemeL_mem_domain hs.isSelfAdjoint_A
        hs.hasLowerBound_A hs.alpha_pos.le hτ f⟩‖ := by
  rw [schemeS_sub_schemeL_apply hs hη τ f, map_smul, map_sum, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg τ)]
  have hterm : ∀ j : Fin m,
      ‖ContinuousLinearMap.invSqrt (1 - schemeS Aj η τ)
        ((η j) • (((1 - schemeSj Aj η τ j) ∘L ((η j)⁻¹ • schemeAjOp hs j - 1) ∘L
          schemeAL A τ) f))‖ ≤
        ((Real.sqrt (η j))⁻¹ ^ 3 * ((η j)⁻¹ * schemeAjBound hs j + 1)) *
          ‖schemeAL A τ f‖ := fun j ↦ by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (hη.eta_pos j),
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    have hnorm_op : ‖(η j)⁻¹ • schemeAjOp hs j - (1 : H →L[ℝ] H)‖ ≤
        (η j)⁻¹ * schemeAjBound hs j + 1 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hη.eta_pos j)), ← schemeAjBound_def]
      exact add_le_add_right ContinuousLinearMap.norm_id_le _
    have hη_sq : η j * (Real.sqrt (η j))⁻¹ ≤ (Real.sqrt (η j))⁻¹ ^ 3 := by
      have hs_pos := Real.sqrt_pos.mpr (hη.eta_pos j)
      exact (mul_le_of_le_one_left (inv_nonneg.mpr hs_pos.le) (hη.eta_lt_one j).le).trans
        (le_self_pow₀ ((one_le_inv₀ hs_pos).mpr (Real.sqrt_le_one.mpr (hη.eta_lt_one j).le))
          (by norm_num))
    calc η j * ‖ContinuousLinearMap.invSqrt (1 - schemeS Aj η τ)
            ((1 - schemeSj Aj η τ j) (((η j)⁻¹ • schemeAjOp hs j - 1) (schemeAL A τ f)))‖
        ≤ (η j * (Real.sqrt (η j))⁻¹) *
            ‖((η j)⁻¹ • schemeAjOp hs j - 1) (schemeAL A τ f)‖ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (norm_invSqrt_one_sub_schemeS_one_sub_Sj hs hη hτ j _) (hη.eta_pos j).le
      _ ≤ (Real.sqrt (η j))⁻¹ ^ 3 * (((η j)⁻¹ * schemeAjBound hs j + 1) * ‖schemeAL A τ f‖) :=
          mul_le_mul hη_sq ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right hnorm_op (norm_nonneg _))) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  calc τ ^ 2 * ‖∑ j : Fin m, _‖
      ≤ τ ^ 2 * ∑ j : Fin m,
          ((Real.sqrt (η j))⁻¹ ^ 3 * ((η j)⁻¹ * schemeAjBound hs j + 1)) * ‖schemeAL A τ f‖ :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm j))
          (sq_nonneg τ)
    _ = _ := by
        rw [← Finset.sum_mul, ← schemeC1_def,
          norm_schemeAL_apply hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos.le hτ f]; ring

/-- Lemma 4.5 `(4.6)`:
`‖(I - S)^{-1/2} L (A u)‖ ≤ τ⁻¹ c₂ ‖A^{1/2} u‖` on `D(A)`. -/
theorem norm_invSqrt_one_sub_schemeS_L_A (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) {τ : ℝ} (hτ : 0 < τ) (u : A.domain) :
    ‖ContinuousLinearMap.invSqrt (1 - schemeS Aj η τ) (schemeL A τ (A u))‖ ≤
      τ⁻¹ * schemeC2 hs η * ‖LinearPMap.posDefSqrt A ⟨(u : H),
        LinearPMap.domain_le_posDefSqrt_domain hs.isSelfAdjoint_A hs.hasLowerBound_A
          hs.alpha_pos u.2⟩‖ := by
  have h44 := norm_invSqrt_one_sub_schemeS_A_L hs hη hτ (u : H)
  rw [apply_schemeL_comm hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos hτ.ne' u] at h44
  let uS : (LinearPMap.posDefSqrt A).domain := ⟨(u : H), LinearPMap.domain_le_posDefSqrt_domain
    hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos u.2⟩
  have hL_comm : ‖LinearPMap.posDefSqrt A ⟨schemeL A τ (u : H),
      LinearPMap.domain_le_posDefSqrt_domain hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos
        (schemeL_mem_domain hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos.le hτ.ne'
          (u : H))⟩‖ ≤ ‖LinearPMap.posDefSqrt A uS‖ := by
    have hc := LinearPMap.posDefSqrt_dampedInv_comm hs.isSelfAdjoint_A hs.hasLowerBound_A
      hs.alpha_pos (sq_nonneg τ) uS
    simp only [← schemeL_def] at hc
    change ‖LinearPMap.posDefSqrt A ⟨schemeL A τ (uS : H), _⟩‖ ≤ _; rw [hc]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
      (norm_schemeL_le_one hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos.le τ))
  have hLs_comm : ‖LinearPMap.posDefSqrt A ⟨CFC.sqrt (schemeL A τ) (u : H),
      cfcSqrt_schemeL_mem_posDefSqrt_domain hs.isSelfAdjoint_A hs.hasLowerBound_A
        hs.alpha_pos hτ.ne' (u : H)⟩‖ ≤ ‖LinearPMap.posDefSqrt A uS‖ := by
    have hc := LinearPMap.posDefSqrt_cfcSqrt_dampedInv_comm hs.isSelfAdjoint_A hs.hasLowerBound_A
      hs.alpha_pos (sq_nonneg τ) uS
    simp only [← schemeL_def] at hc
    change ‖LinearPMap.posDefSqrt A ⟨CFC.sqrt (schemeL A τ) (uS : H), _⟩‖ ≤ _; rw [hc]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (by
      rw [schemeL_def]; exact LinearPMap.norm_cfcSqrt_dampedInv_le_one hs.isSelfAdjoint_A
        hs.hasLowerBound_A hs.alpha_pos.le (sq_nonneg τ)))
  refine h44.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hL_comm (Nat.cast_nonneg m))
    (mul_le_mul_of_nonneg_left hLs_comm (schemeC0_nonneg hs η)))
    (inv_nonneg.mpr hτ.le)).trans_eq ?_)
  rw [schemeC2_def]; ring

/-- Lemma 4.5 `(4.7)`:
`‖(I - S)^{-1/2} L f‖ ≤ τ⁻¹ c₂ ‖A^{-1/2} f‖`. -/
theorem norm_invSqrt_one_sub_schemeS_L (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) {τ : ℝ} (hτ : 0 < τ) (f : H) :
    ‖ContinuousLinearMap.invSqrt (1 - schemeS Aj η τ) (schemeL A τ f)‖ ≤
      τ⁻¹ * schemeC2 hs η * ‖LinearPMap.posDefInvSqrt A f‖ := by
  let u : A.domain := ⟨LinearPMap.posDefInv A f,
    LinearPMap.posDefInv_mem_domain hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos f⟩
  have hAu : A u = f :=
    LinearPMap.apply_posDefInv hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos f
  have h46 := norm_invSqrt_one_sub_schemeS_L_A hs hη hτ u
  rwa [hAu, LinearPMap.posDefSqrt_of_mem_domain hs.isSelfAdjoint_A hs.hasLowerBound_A
    hs.alpha_pos u, hAu] at h46

end Lemma45

/-! ### 4. Lemma 4.6 (`B`/`R_k`), Section 5/6 Operator Bounds, and Constant Inequalities -/

section Lemma46AndSection56

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ} {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ}

/-- Lemma 4.6 `(4.14)`: `‖B U_k(B)‖ ≤ (τ √ν)⁻¹`. -/
theorem norm_schemeB_mul_chebyshevOpU_le (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) {τ : ℝ} (hτ : 0 < τ) (k : ℕ) :
    ‖schemeB Aj η τ * chebyshevOpU (schemeB Aj η τ) (k : ℤ)‖ ≤
      (τ * Real.sqrt (schemeNu hs.hm_pos αj))⁻¹ := by
  rw [schemeB_def]
  exact norm_mul_chebyshevOpU_le (schemeS_nonneg hs hη τ) hτ
    (schemeNu_pos hs.hm_pos fun j ↦ hs.alphaj_pos j) (schemeS_le_inv_smul_one hs hη τ) k

private lemma schemeB_bounds (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) (τ : ℝ) :
    0 ≤ schemeB Aj η τ ∧ schemeB Aj η τ ≤ (1 : H →L[ℝ] H) := by
  rw [schemeB_def]
  have hS1 : schemeS Aj η τ ≤ (1 : ℝ) • (1 : H →L[ℝ] H) := by
    rw [one_smul]; exact schemeS_le_one hs hη τ
  exact ⟨CFC.sqrt_nonneg _, by simpa using ContinuousLinearMap.cfcSqrt_le_sqrt_smul_one hS1⟩

/-- Lemma 4.6 `(4.15)`: `‖U_k(B)(I - B²)^{1/2}‖ ≤ 1`. -/
theorem norm_chebyshevOpU_schemeB_mul_sqrt_one_sub_sq_le (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) (τ : ℝ) (k : ℤ) :
    ‖chebyshevOpU (schemeB Aj η τ) k * CFC.sqrt (1 - schemeB Aj η τ ^ 2)‖ ≤ 1 :=
  have hb := schemeB_bounds hs hη τ
  norm_chebyshevOpU_mul_sqrt_one_sub_sq_le hb.1 hb.2 k

/-- Lemma 4.6 `(4.16)`: `‖U_k(B) - B U_{k-1}(B)‖ ≤ 1`. -/
theorem norm_chebyshevOpU_schemeB_sub_mul_le (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) (τ : ℝ) (k : ℕ) :
    ‖chebyshevOpU (schemeB Aj η τ) (k : ℤ) -
        schemeB Aj η τ * chebyshevOpU (schemeB Aj η τ) ((k : ℤ) - 1)‖ ≤ 1 :=
  have hb := schemeB_bounds hs hη τ
  norm_chebyshevOpU_sub_mul_le hb.1 hb.2 k

/-- Lemma 4.6 `(4.17)`: `‖B U_k(B) - U_{k-1}(B)‖ ≤ 1`. -/
theorem norm_mul_chebyshevOpU_schemeB_sub_le (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) (τ : ℝ) (k : ℕ) :
    ‖schemeB Aj η τ * chebyshevOpU (schemeB Aj η τ) (k : ℤ) -
        chebyshevOpU (schemeB Aj η τ) ((k : ℤ) - 1)‖ ≤ 1 :=
  have hb := schemeB_bounds hs hη τ
  norm_mul_chebyshevOpU_sub_le hb.1 hb.2 k

/-- Propagator energy bound `‖R_k x‖ ≤ ‖(I - S)^{-1/2} x‖`. -/
theorem norm_schemeRk_mul_invSqrt_one_sub_S_apply_le (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) {τ : ℝ} (hτ : τ ≠ 0) (k : ℤ) (x : H) :
    ‖schemeRk Aj η τ k x‖ ≤ ‖ContinuousLinearMap.invSqrt (1 - schemeS Aj η τ) x‖ := by
  have hx := (ContinuousLinearMap.cfcSqrt_apply_invSqrt
    (isStrictlyPositive_one_sub_schemeS hs hη hτ) x).symm
  rw [schemeRk_def, schemeB_def]; conv_lhs => rw [hx]
  change ‖(chebyshevPropOp (CFC.sqrt (schemeS Aj η τ)) k * CFC.sqrt (1 - schemeS Aj η τ))
      (ContinuousLinearMap.invSqrt (1 - schemeS Aj η τ) x)‖ ≤ _
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
    (norm_chebyshevPropOp_cfcSqrt_mul_sqrt_one_sub_le (schemeS_nonneg hs hη τ)
      (schemeS_le_one hs hη τ) k))

/-- Regrouped propagator norm bound `‖(2 R_n - R_{n-1})(I - S)^{1/2}‖ ≤ 1` for `n ≥ 1`. -/
theorem norm_two_smul_schemeRk_sub_mul_sqrt_le (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) (τ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ‖((2 : ℝ) • schemeRk Aj η τ (n : ℤ) - schemeRk Aj η τ ((n : ℤ) - 1)) *
        CFC.sqrt (1 - schemeS Aj η τ)‖ ≤ 1 := by
  have hb := schemeB_bounds hs hη τ
  rw [schemeRk_def, schemeRk_def, ← schemeB_sq hs hη τ]
  exact norm_two_smul_chebyshevPropOp_sub_mul_sqrt_le hb.1 hb.2 hn

/-- Operator composition bound `‖(2 R_n - R_{n-1}) ∘L Y‖ ≤ ‖(I - S)^{-1/2} ∘L Y‖`. -/
theorem norm_two_smul_schemeRk_sub_comp_Y_le (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) {τ : ℝ} (hτ : τ ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (Y : H →L[ℝ] H) :
    ‖((2 : ℝ) • schemeRk Aj η τ (n : ℤ) - schemeRk Aj η τ ((n : ℤ) - 1)) ∘L Y‖ ≤
      ‖ContinuousLinearMap.invSqrt (1 - schemeS Aj η τ) ∘L Y‖ := by
  have hsp := isStrictlyPositive_one_sub_schemeS hs hη hτ
  have hfac : ((2 : ℝ) • schemeRk Aj η τ (n : ℤ) - schemeRk Aj η τ ((n : ℤ) - 1)) ∘L Y =
      (((2 : ℝ) • schemeRk Aj η τ (n : ℤ) - schemeRk Aj η τ ((n : ℤ) - 1)) *
        CFC.sqrt (1 - schemeS Aj η τ)) ∘L
      (ContinuousLinearMap.invSqrt (1 - schemeS Aj η τ) ∘L Y) := by
    ext x
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.cfcSqrt_apply_invSqrt hsp]
  rw [hfac, ← ContinuousLinearMap.mul_def]
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
    (norm_two_smul_schemeRk_sub_mul_sqrt_le hs hη τ hn))

/-- Propagator first-difference norm bound `‖R_k - R_{k-1}‖ ≤ 1` for all `k : ℤ`. -/
theorem norm_schemeRk_sub_le (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) (τ : ℝ) (k : ℤ) :
    ‖schemeRk Aj η τ k - schemeRk Aj η τ (k - 1)‖ ≤ 1 := by
  have hb := schemeB_bounds hs hη τ
  rw [schemeRk_def, schemeRk_def]
  exact norm_chebyshevPropOp_int_sub_le hb.1 hb.2 k

/-- Second-difference norm bound `‖R_k + S R_{k-2} - (I + S) R_{k-1}‖ ≤ 1 / √k`. -/
theorem norm_schemeRk_second_diff_le (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) (τ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ‖schemeRk Aj η τ (k : ℤ) + schemeS Aj η τ * schemeRk Aj η τ ((k : ℤ) - 2) -
        (1 + schemeS Aj η τ) * schemeRk Aj η τ ((k : ℤ) - 1)‖ ≤
      1 / Real.sqrt (k : ℝ) := by
  have hb := schemeB_bounds hs hη τ
  rw [schemeRk_def, schemeRk_def, schemeRk_def, ← schemeB_sq hs hη τ]
  exact norm_chebyshevPropOp_second_diff_le hb.1 hb.2 hk

/-- Section 5 `(5.10)`: `‖(I - S)^{-1/2} S_0 h‖ ≤ (τ √ν)⁻¹ ‖h‖`. -/
theorem norm_invSqrt_one_sub_schemeS_Sj0_le (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) {τ : ℝ} (hτ : 0 < τ) (h : H) :
    ‖ContinuousLinearMap.invSqrt (1 - schemeS Aj η τ) (schemeSj Aj η τ ⟨0, hs.hm_pos⟩ h)‖ ≤
      (τ * Real.sqrt (schemeNu hs.hm_pos αj))⁻¹ * ‖h‖ := by
  let j0 : Fin m := ⟨0, hs.hm_pos⟩
  have hc_pos : 0 < τ ^ 2 * (η j0)⁻¹ := mul_pos (sq_pos_of_pos hτ) (inv_pos.mpr (hη.eta_pos j0))
  have hS0_sq : schemeSj Aj η τ j0 h =
      CFC.sqrt (schemeSj Aj η τ j0) (CFC.sqrt (schemeSj Aj η τ j0) h) := by
    simpa [ContinuousLinearMap.comp_apply] using (DFunLike.congr_fun
      (ContinuousLinearMap.cfcSqrt_comp_cfcSqrt (schemeSj_nonneg hs hη τ j0)) h).symm
  have hdamp := LinearPMap.norm_invSqrt_one_sub_dampedInv_dampedInv_le (hs.isSelfAdjoint_Aj j0)
    (hs.hasLowerBound_Aj j0) (hs.alphaj_pos j0) hc_pos (CFC.sqrt (schemeSj Aj η τ j0) h)
  rw [← schemeSj_def] at hdamp
  have hnorm_sqrt : ‖CFC.sqrt (schemeSj Aj η τ j0) h‖ ≤ ‖h‖ :=
    (ContinuousLinearMap.le_opNorm _ h).trans (mul_le_of_le_one_left (norm_nonneg h) (by
      rw [schemeSj_def]; exact LinearPMap.norm_cfcSqrt_dampedInv_le_one (hs.isSelfAdjoint_Aj j0)
        (hs.hasLowerBound_Aj j0) (hs.alphaj_pos j0).le hc_pos.le))
  have hcoef_eq : (Real.sqrt (η j0))⁻¹ * (Real.sqrt ((τ ^ 2 * (η j0)⁻¹) * αj j0))⁻¹ =
      (τ * Real.sqrt (αj j0))⁻¹ := by
    rw [← mul_inv, ← Real.sqrt_mul (hη.eta_pos j0).le,
      show η j0 * ((τ ^ 2 * (η j0)⁻¹) * αj j0) = τ ^ 2 * αj j0 by
        field_simp [(hη.eta_pos j0).ne'], Real.sqrt_mul (sq_nonneg τ), Real.sqrt_sq hτ.le]
  have hcoef_le : (τ * Real.sqrt (αj j0))⁻¹ ≤ (τ * Real.sqrt (schemeNu hs.hm_pos αj))⁻¹ :=
    inv_anti₀ (mul_pos hτ (Real.sqrt_pos.mpr (schemeNu_pos hs.hm_pos fun j ↦ hs.alphaj_pos j)))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (schemeNu_le hs.hm_pos αj j0)) hτ.le)
  calc ‖ContinuousLinearMap.invSqrt (1 - schemeS Aj η τ) (schemeSj Aj η τ j0 h)‖
      ≤ (Real.sqrt (η j0))⁻¹ * ((Real.sqrt ((τ ^ 2 * (η j0)⁻¹) * αj j0))⁻¹ *
          ‖CFC.sqrt (schemeSj Aj η τ j0) h‖) := by
        have h412 := norm_invSqrt_one_sub_schemeS_le_Sj hs hη hτ.ne' j0 (schemeSj Aj η τ j0 h)
        rw [hS0_sq] at h412 ⊢
        exact h412.trans (mul_le_mul_of_nonneg_left hdamp (inv_nonneg.mpr (Real.sqrt_nonneg _)))
    _ ≤ (τ * Real.sqrt (αj j0))⁻¹ * ‖h‖ := by
        rw [← mul_assoc, hcoef_eq]; exact mul_le_mul_of_nonneg_left hnorm_sqrt (by positivity)
    _ ≤ (τ * Real.sqrt (schemeNu hs.hm_pos αj))⁻¹ * ‖h‖ :=
        mul_le_mul_of_nonneg_right hcoef_le (norm_nonneg h)

/-- Section 5 `(5.12)`:
`τ² ‖(I - S)^{-1/2} A L f‖ ≤ (m + c₀) ‖f‖`. -/
theorem sq_tau_mul_norm_invSqrt_one_sub_schemeS_A_L_le (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) {τ : ℝ} (hτ : 0 < τ) (f : H) :
    τ ^ 2 * ‖ContinuousLinearMap.invSqrt (1 - schemeS Aj η τ)
        (A ⟨schemeL A τ f, schemeL_mem_domain hs.isSelfAdjoint_A hs.hasLowerBound_A
          hs.alpha_pos.le hτ.ne' f⟩)‖ ≤
      ((m : ℝ) + schemeC0 hs η) * ‖f‖ := by
  let a := ‖LinearPMap.posDefSqrt A ⟨schemeL A τ f, LinearPMap.domain_le_posDefSqrt_domain
    hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos (schemeL_mem_domain hs.isSelfAdjoint_A
      hs.hasLowerBound_A hs.alpha_pos.le hτ.ne' f)⟩‖
  let b := ‖LinearPMap.posDefSqrt A ⟨CFC.sqrt (schemeL A τ) f,
    cfcSqrt_schemeL_mem_posDefSqrt_domain hs.isSelfAdjoint_A hs.hasLowerBound_A
      hs.alpha_pos hτ.ne' f⟩‖
  have h44 : _ ≤ τ⁻¹ * ((m : ℝ) * a + schemeC0 hs η * b) :=
    norm_invSqrt_one_sub_schemeS_A_L hs hη hτ f
  have hL := LinearPMap.norm_posDefSqrt_dampedInv_le hs.isSelfAdjoint_A hs.hasLowerBound_A
    hs.alpha_pos (sq_pos_of_pos hτ) f
  simp only [← schemeL_def] at hL
  have hL_le : τ * a ≤ ‖f‖ := by
    have h1 : τ ^ 2 ≤ τ ^ 2 * (1 + τ ^ 2 * α) := by
      have : 0 ≤ τ ^ 2 * (τ ^ 2 * α) := mul_nonneg (sq_nonneg τ)
        (mul_nonneg (sq_nonneg τ) hs.alpha_pos.le)
      linarith
    have hsqrt_ge : τ ≤ Real.sqrt (τ ^ 2 * (1 + τ ^ 2 * α)) := by
      simpa [Real.sqrt_sq hτ.le] using Real.sqrt_le_sqrt h1
    calc τ * a ≤ τ * (τ⁻¹ * ‖f‖) := mul_le_mul_of_nonneg_left (hL.trans
          (mul_le_mul_of_nonneg_right (inv_anti₀ hτ hsqrt_ge) (norm_nonneg f))) hτ.le
      _ = ‖f‖ := by rw [← mul_assoc, mul_inv_cancel₀ hτ.ne', one_mul]
  have hLs := LinearPMap.norm_posDefSqrt_cfcSqrt_dampedInv_le hs.isSelfAdjoint_A
    hs.hasLowerBound_A hs.alpha_pos (sq_pos_of_pos hτ) f
  simp only [← schemeL_def, Real.sqrt_sq hτ.le] at hLs
  have hLs_le : τ * b ≤ ‖f‖ := by
    calc τ * b ≤ τ * (τ⁻¹ * ‖f‖) := mul_le_mul_of_nonneg_left hLs hτ.le
      _ = ‖f‖ := by rw [← mul_assoc, mul_inv_cancel₀ hτ.ne', one_mul]
  have htau2 : τ ^ 2 * (τ⁻¹ * ((m : ℝ) * a + schemeC0 hs η * b)) =
      (m : ℝ) * (τ * a) + schemeC0 hs η * (τ * b) := by field_simp [hτ.ne']
  exact (((mul_le_mul_of_nonneg_left h44 (sq_nonneg τ)).trans_eq htau2).trans
    (add_le_add (mul_le_mul_of_nonneg_left hL_le (Nat.cast_nonneg m))
      (mul_le_mul_of_nonneg_left hLs_le (schemeC0_nonneg hs η)))).trans_eq (by ring)

/-- Section 6 operator norm bound: `‖(S - L) ∘L A⁻¹‖ ≤ τ² c₄`. -/
theorem norm_schemeS_sub_schemeL_comp_posDefInv_le (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) (τ : ℝ) :
    ‖(schemeS Aj η τ - schemeL A τ) ∘L LinearPMap.posDefInv A‖ ≤ τ ^ 2 * schemeC4 hs η := by
  by_cases hτ : τ = 0
  · subst hτ; simp [schemeS_def, schemeSj_def, schemeL_def, ← Finset.sum_smul, hη.sum_eq_one]
  · have hc4_nn : 0 ≤ schemeC4 hs η := by
      rw [schemeC4_def]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (inv_nonneg.mpr (hη.eta_pos j).le)
        (add_nonneg (mul_nonneg (inv_nonneg.mpr (hη.eta_pos j).le) (schemeAjBound_nonneg hs j))
          zero_le_one)
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (sq_nonneg τ) hc4_nn) fun x ↦ ?_
    rw [ContinuousLinearMap.comp_apply, schemeS_sub_schemeL_eq hs hη τ, smul_apply, sum_apply,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg τ)]
    have hterm : ∀ j : Fin m, ‖((η j) • ((1 - schemeSj Aj η τ j) ∘L
        ((η j)⁻¹ • schemeAjOp hs j - 1) ∘L schemeAL A τ)) (LinearPMap.posDefInv A x)‖ ≤
        ((η j)⁻¹ * ((η j)⁻¹ * schemeAjBound hs j + 1)) * ‖x‖ := fun j ↦ by
      rw [smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (hη.eta_pos j),
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ← (schemeAL A τ).comp_apply (LinearPMap.posDefInv A) x,
        schemeAL_comp_posDefInv hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos hτ]
      have hAj : ‖(η j)⁻¹ • schemeAjOp hs j - (1 : H →L[ℝ] H)‖ ≤
          (η j)⁻¹ * schemeAjBound hs j + 1 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hη.eta_pos j)),
          ← schemeAjBound_def]
        exact add_le_add_right ContinuousLinearMap.norm_id_le _
      have hAj_nn : 0 ≤ (η j)⁻¹ * schemeAjBound hs j + 1 :=
        add_nonneg (mul_nonneg (inv_nonneg.mpr (hη.eta_pos j).le) (schemeAjBound_nonneg hs j))
          zero_le_one
      have hop : ‖(1 - schemeSj Aj η τ j) (((η j)⁻¹ • schemeAjOp hs j - 1) (schemeL A τ x))‖ ≤
          ((η j)⁻¹ * schemeAjBound hs j + 1) * ‖x‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans <|
          (mul_le_of_le_one_left (norm_nonneg _) (norm_one_sub_schemeSj_le_one hs hη τ j)).trans <|
          (ContinuousLinearMap.le_opNorm _ _).trans <|
          mul_le_mul hAj ((ContinuousLinearMap.le_opNorm _ x).trans <|
            mul_le_of_le_one_left (norm_nonneg x)
              (norm_schemeL_le_one hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos.le τ))
            (norm_nonneg _) hAj_nn
      have hη_le : η j ≤ (η j)⁻¹ :=
        (hη.eta_lt_one j).le.trans ((one_le_inv₀ (hη.eta_pos j)).mpr (hη.eta_lt_one j).le)
      exact (mul_le_mul_of_nonneg_left hop (hη.eta_pos j).le).trans (by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hη_le hAj_nn) (norm_nonneg x))
    calc τ ^ 2 * ‖∑ j : Fin m, _‖
        ≤ τ ^ 2 * ∑ j : Fin m, ((η j)⁻¹ * ((η j)⁻¹ * schemeAjBound hs j + 1)) * ‖x‖ :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun j _ ↦ hterm j)) (sq_nonneg τ)
      _ = (τ ^ 2 * schemeC4 hs η) * ‖x‖ := by rw [← Finset.sum_mul, ← schemeC4_def]; ring

/-- Section 6 operator norm bound: `‖(S - I) ∘L A⁻¹‖ ≤ τ² ∑ j, a_j`. -/
theorem norm_schemeS_sub_one_comp_posDefInv_le (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) (τ : ℝ) :
    ‖(schemeS Aj η τ - 1) ∘L LinearPMap.posDefInv A‖ ≤ τ ^ 2 * ∑ j : Fin m, schemeAjBound hs j := by
  rw [schemeS_sub_one_comp_posDefInv_eq hs hη τ, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (sq_nonneg τ)]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
    (sq_nonneg τ)
  have hSj : ‖schemeSj Aj η τ j‖ ≤ 1 := by
    rw [schemeSj_def]
    exact LinearPMap.norm_dampedInv_le_one (hs.isSelfAdjoint_Aj j) (hs.hasLowerBound_Aj j)
      (hs.alphaj_pos j).le (mul_nonneg (sq_nonneg τ) (inv_nonneg.mpr (hη.eta_pos j).le))
  rw [← ContinuousLinearMap.mul_def]
  exact (norm_mul_le _ _).trans (by
    rw [← schemeAjBound_def]; exact mul_le_of_le_one_left (schemeAjBound_nonneg hs j) hSj)

/-- Section 6 operator norm bound: `‖(I - S)^{-1/2} ∘L (I - L)‖ ≤ c₂`. -/
theorem norm_invSqrt_one_sub_schemeS_comp_one_sub_L_le (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) {τ : ℝ} (hτ : 0 < τ) :
    ‖ContinuousLinearMap.invSqrt (1 - schemeS Aj η τ) ∘L (1 - schemeL A τ)‖ ≤
      schemeC2 hs η := by
  have hc2_nn : 0 ≤ schemeC2 hs η := by
    rw [schemeC2_def]; exact add_nonneg (Nat.cast_nonneg m) (schemeC0_nonneg hs η)
  refine ContinuousLinearMap.opNorm_le_bound _ hc2_nn fun f ↦ ?_
  rw [ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self]
  have hL_eq : f - schemeL A τ f = (τ ^ 2) • A ⟨schemeL A τ f,
      schemeL_mem_domain hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos.le hτ.ne' f⟩ := by
    rw [apply_schemeL_eq hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos.le hτ.ne' f,
      smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hτ.ne'), one_smul]
  rw [hL_eq, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg τ), schemeC2_def]
  exact sq_tau_mul_norm_invSqrt_one_sub_schemeS_A_L_le hs hη hτ f

/-- Section 6 operator norm bound: `‖(I - S)^{-1/2} ∘L (S_0 - L)‖ ≤ c₆`. -/
theorem norm_invSqrt_one_sub_schemeS_comp_schemeSj0_sub_L_le (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) {τ : ℝ} (hτ : 0 < τ) :
    ‖ContinuousLinearMap.invSqrt (1 - schemeS Aj η τ) ∘L
        (schemeSj Aj η τ ⟨0, hs.hm_pos⟩ - schemeL A τ)‖ ≤ schemeC6 hs η := by
  have hsplit : schemeSj Aj η τ ⟨0, hs.hm_pos⟩ - schemeL A τ =
      (1 - schemeL A τ) - (1 - schemeSj Aj η τ ⟨0, hs.hm_pos⟩) := by abel
  rw [hsplit, ContinuousLinearMap.comp_sub]
  have h2 : ‖ContinuousLinearMap.invSqrt (1 - schemeS Aj η τ) ∘L
      (1 - schemeSj Aj η τ ⟨0, hs.hm_pos⟩)‖ ≤ (Real.sqrt (η ⟨0, hs.hm_pos⟩))⁻¹ :=
    ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (Real.sqrt_nonneg _)) fun f ↦
      norm_invSqrt_one_sub_schemeS_one_sub_Sj hs hη hτ.ne' ⟨0, hs.hm_pos⟩ f
  refine (norm_sub_le _ _).trans ((add_le_add
    (norm_invSqrt_one_sub_schemeS_comp_one_sub_L_le hs hη hτ) h2).trans_eq ?_)
  rw [schemeC6_def, schemeC2_def]; ring

/-- Helper for Section 6 cancellation bound:
`‖(I - S)^{-1/2} ∘L ((S - L) ∘L A⁻¹ + τ² (1 - L))‖ ≤ τ² c₀`. -/
theorem norm_invSqrt_one_sub_schemeS_comp_S_sub_L_inv_add_one_sub_L_le
    (hs : IsEllipticSplitting A α Aj αj) {η : Fin m → ℝ} (hη : IsSchemeWeights η)
    {τ : ℝ} (hτ : 0 < τ) :
    ‖ContinuousLinearMap.invSqrt (1 - schemeS Aj η τ) ∘L
        (((schemeS Aj η τ - schemeL A τ) ∘L LinearPMap.posDefInv A) +
          (τ ^ 2) • ((1 : H →L[ℝ] H) - schemeL A τ))‖ ≤ τ ^ 2 * schemeC0 hs η := by
  rw [schemeS_sub_schemeL_comp_posDefInv_add_eq hs hη τ]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (sq_nonneg τ) (schemeC0_nonneg hs η)) fun x ↦ ?_
  rw [ContinuousLinearMap.comp_apply, smul_apply, sum_apply, map_smul, map_sum, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg τ)]
  have hsum : ‖∑ j : Fin m, ContinuousLinearMap.invSqrt (1 - schemeS Aj η τ)
      (((1 - schemeSj Aj η τ j) ∘L schemeAjOp hs j) x)‖ ≤ schemeC0 hs η * ‖x‖ := by
    calc _ ≤ ∑ j : Fin m, ((Real.sqrt (η j))⁻¹ * schemeAjBound hs j) * ‖x‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
            rw [ContinuousLinearMap.comp_apply, mul_assoc]
            refine (norm_invSqrt_one_sub_schemeS_one_sub_Sj hs hη hτ.ne' j _).trans
              (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _)))
            exact (ContinuousLinearMap.le_opNorm _ x).trans_eq (by rw [schemeAjBound_def]))
      _ = schemeC0 hs η * ‖x‖ := by rw [← Finset.sum_mul, ← schemeC0_def]
  exact (mul_le_mul_of_nonneg_left hsum (sq_nonneg τ)).trans_eq (by ring)

/-- Section 6 cancellation bound:
`‖(I - S)^{-1/2} ∘L ((S - L) ∘L A⁻¹ + τ² (S_0 - L))‖ ≤ τ² (c₀ + η_0^{-1/2})`. -/
theorem norm_invSqrt_one_sub_schemeS_comp_S_sub_L_inv_add_le
    (hs : IsEllipticSplitting A α Aj αj) {η : Fin m → ℝ} (hη : IsSchemeWeights η)
    {τ : ℝ} (hτ : 0 < τ) :
    ‖ContinuousLinearMap.invSqrt (1 - schemeS Aj η τ) ∘L
        (((schemeS Aj η τ - schemeL A τ) ∘L LinearPMap.posDefInv A) +
          (τ ^ 2) • (schemeSj Aj η τ ⟨0, hs.hm_pos⟩ - schemeL A τ))‖ ≤
      τ ^ 2 * (schemeC0 hs η + (Real.sqrt (η ⟨0, hs.hm_pos⟩))⁻¹) := by
  have hsplit : ((schemeS Aj η τ - schemeL A τ) ∘L LinearPMap.posDefInv A) +
        (τ ^ 2) • (schemeSj Aj η τ ⟨0, hs.hm_pos⟩ - schemeL A τ) =
      (((schemeS Aj η τ - schemeL A τ) ∘L LinearPMap.posDefInv A) +
        (τ ^ 2) • ((1 : H →L[ℝ] H) - schemeL A τ)) -
      (τ ^ 2) • ((1 : H →L[ℝ] H) - schemeSj Aj η τ ⟨0, hs.hm_pos⟩) := by
    rw [smul_sub, smul_sub, smul_sub]; abel
  rw [hsplit, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_smul]
  have h2 : ‖(τ ^ 2) • (ContinuousLinearMap.invSqrt (1 - schemeS Aj η τ) ∘L
      (1 - schemeSj Aj η τ ⟨0, hs.hm_pos⟩))‖ ≤ τ ^ 2 * (Real.sqrt (η ⟨0, hs.hm_pos⟩))⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg τ)]
    exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_le_bound _
      (inv_nonneg.mpr (Real.sqrt_nonneg _)) fun x ↦
        norm_invSqrt_one_sub_schemeS_one_sub_Sj hs hη hτ.ne' ⟨0, hs.hm_pos⟩ x) (sq_nonneg τ)
  exact (norm_sub_le _ _).trans ((add_le_add
    (norm_invSqrt_one_sub_schemeS_comp_S_sub_L_inv_add_one_sub_L_le hs hη hτ) h2).trans_eq
    (by ring))

private lemma inv_sqrt_lt_inv_and_pow_three {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    1 < (Real.sqrt r)⁻¹ ∧ (Real.sqrt r)⁻¹ < r⁻¹ ∧ (Real.sqrt r)⁻¹ < (Real.sqrt r)⁻¹ ^ 3 := by
  have hs0 : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
  have hs1 : Real.sqrt r < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hr1)
  have h1 : 1 < (Real.sqrt r)⁻¹ := (one_lt_inv₀ hs0).mpr hs1
  have h2 : (Real.sqrt r)⁻¹ < r⁻¹ := inv_strictAnti₀ hr0 (by nlinarith [Real.mul_self_sqrt hr0.le])
  exact ⟨h1, h2, lt_self_pow₀ h1 (by norm_num)⟩

/-- Strict constant inequality `c₂ < c₁`. -/
theorem schemeC2_lt_schemeC1 (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) : schemeC2 hs η < schemeC1 hs η := by
  have hne := Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hs.hm_pos)
  rw [schemeC2_def, schemeC0_def, schemeC1_def,
    show (m : ℝ) = ∑ _j : Fin m, (1 : ℝ) by simp, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum_of_nonempty hne fun j _ ↦ ?_
  obtain ⟨h1, h2, h3⟩ := inv_sqrt_lt_inv_and_pow_three (hη.eta_pos j) (hη.eta_lt_one j)
  have ha := schemeAjBound_nonneg hs j
  have hprod : (Real.sqrt (η j))⁻¹ * schemeAjBound hs j ≤
      (Real.sqrt (η j))⁻¹ ^ 3 * ((η j)⁻¹ * schemeAjBound hs j) :=
    mul_le_mul h3.le (le_mul_of_one_le_left ha (h1.trans h2).le) ha
      (pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) 3)
  linarith [h1.trans h3]

/-- Strict constant inequality `c₂ < c₄`. -/
theorem schemeC2_lt_schemeC4 (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) : schemeC2 hs η < schemeC4 hs η := by
  have hne := Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hs.hm_pos)
  rw [schemeC2_def, schemeC0_def, schemeC4_def,
    show (m : ℝ) = ∑ _j : Fin m, (1 : ℝ) by simp, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum_of_nonempty hne fun j _ ↦ ?_
  obtain ⟨h1, h2, _⟩ := inv_sqrt_lt_inv_and_pow_three (hη.eta_pos j) (hη.eta_lt_one j)
  have ha := schemeAjBound_nonneg hs j
  have hprod : (Real.sqrt (η j))⁻¹ * schemeAjBound hs j ≤
      (η j)⁻¹ * ((η j)⁻¹ * schemeAjBound hs j) :=
    mul_le_mul h2.le (le_mul_of_one_le_left ha (h1.trans h2).le) ha
      (inv_nonneg.mpr (hη.eta_pos j).le)
  linarith [h1.trans h2]

/-- Strict constant inequality `c₀ + η_0^{-1/2} + 1 < c₆`. -/
theorem schemeC0_add_eta0_add_one_lt_schemeC6 (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) :
    schemeC0 hs η + (Real.sqrt (η ⟨0, hs.hm_pos⟩))⁻¹ + 1 < schemeC6 hs η := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hη.two_le
  rw [schemeC6_def]; linarith

/-- Constant inequality `2 c₀ + 2 m ≤ c₅`. -/
theorem two_mul_schemeC0_add_le_schemeC5 (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) :
    2 * schemeC0 hs η + 2 * (m : ℝ) ≤ schemeC5 hs η := by
  have h1 := (schemeC2_lt_schemeC1 hs hη).le; have h4 := (schemeC2_lt_schemeC4 hs hη).le
  rw [schemeC5_def]; rw [schemeC2_def] at h1 h4; linarith

end Lemma46AndSection56

end Papers.arxiv_2202_12381
