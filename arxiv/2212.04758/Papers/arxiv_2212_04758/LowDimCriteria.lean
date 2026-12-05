module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibragim A. Tlyustangelov, "On symmetries of
   3-dimensional algebraic continued fractions", arXiv:2212.04758 (arXiv:2212.04758v1),
   https://arxiv.org/abs/2212.04758. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.Trace.Basic
public import Papers.arxiv_2212_04758.Defs
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SplittingField.IsSplittingField
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2212_04758.AlgebraicEigenbasis
import Papers.arxiv_2212_04758.Dim2NormalForm
import Papers.arxiv_2212_04758.Dim2Splitting
import Papers.arxiv_2212_04758.SymmetryAction

/-!
# Low-Dimensional Palindromicity Criteria and Cubic Normality

This module establishes the criteria for the existence of proper (equivalently, proper cyclic)
symmetries of one-dimensional (`n = 2`) and two-dimensional (`n = 3`) algebraic continued
fractions, together with normality and Galoisness of the associated cubic extension `ℚ(α, β)` in
the two-dimensional case, for I. A. Tlyustangelov, *On symmetries of 3-dimensional algebraic
continued fractions* (`arXiv:2212.04758v1`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_04758.isProperSymmetry_iff_isProperCyclicSymmetry_dim1`
* `Papers.arxiv_2212_04758.exists_properSymmetry_dim1_iff`,
  `Papers.arxiv_2212_04758.exists_properCyclicSymmetry_dim1_iff`
* `Papers.arxiv_2212_04758.normal_adjoin_of_dim2_condition`,
  `Papers.arxiv_2212_04758.isGalois_adjoin_of_dim2_condition`
* `Papers.arxiv_2212_04758.exists_properSymmetry_dim2_iff`,
  `Papers.arxiv_2212_04758.exists_properCyclicSymmetry_dim2_iff`,
  `Papers.arxiv_2212_04758.normal_adjoin_of_exists_properSymmetry_dim2`,
  `Papers.arxiv_2212_04758.isGalois_adjoin_of_exists_properSymmetry_dim2`

## Source correspondence

* `main.tex` (`arXiv:2212.04758v1`):
  Section 2, Theorem 1 (, `main.tex:223-230`) and Theorem 2
  (, `main.tex:234-242`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_04758

open KleinPolyhedron Matrix IntermediateField Polynomial
open scoped IntermediateField Polynomial

private abbrev GLZ (m : ℕ) := Matrix.GeneralLinearGroup (Fin m) ℤ

/-! ### One-dimensional palindromicity criteria (`n = 2`) -/

/-- For one-dimensional continued fractions (`n = 2`), every proper symmetry acts as the unique
transposition on `Fin 2`, so proper symmetries and proper cyclic symmetries coincide. -/
theorem isProperSymmetry_iff_isProperCyclicSymmetry_dim1
    {l : Fin 2 → Submodule ℝ (Fin 2 → ℝ)}
    {G : Matrix.GeneralLinearGroup (Fin 2) ℤ} :
    IsProperSymmetry l G ↔ IsProperCyclicSymmetry l G := by
  rw [isProperCyclicSymmetry_iff]
  refine ⟨fun hG ↦ ⟨hG, ?_⟩, fun h ↦ h.1⟩
  rcases isPalindromicSymmetry_iff.mp ((isProperSymmetry_def l G).mp hG).1 with ⟨hGs, hne⟩
  rw [isCyclicSymmetry_iff]
  refine ⟨hGs, ?_⟩
  have hswap : symPerm l G = Equiv.swap 0 1 := by
    let σ := symPerm l G
    have hne' : σ ≠ 1 := hne
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
    have h0 : σ 0 ≠ 0 := fun h0 ↦ hne' (Equiv.Perm.ext fun j ↦ by
      fin_cases j
      · exact h0
      · have h1 := σ.injective.ne (by decide : (1 : Fin 2) ≠ 0)
        rw [h0] at h1
        exact (hfin2 (σ 1)).resolve_left h1)
    have h01 : σ 0 = 1 := (hfin2 (σ 0)).resolve_left h0
    have h10 : σ 1 = 0 := by
      have h1 := σ.injective.ne (by decide : (1 : Fin 2) ≠ 0)
      rw [h01] at h1
      exact (hfin2 (σ 1)).resolve_right h1
    exact Equiv.Perm.ext fun i ↦ by fin_cases i <;> [exact h01; exact h10]
  rw [hswap]
  exact ⟨Equiv.Perm.isCycle_swap (by decide), by decide⟩

private def modelSymDim1 (r : ℤ) : GLZ 2 :=
  ⟨of ![![1, 0], ![r, -1]], of ![![1, 0], ![r, -1]],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

private lemma trace_adjoin_eq_sum_dim1 {ω ω' : ℝ} (hdeg : (minpoly ℚ ω).degree = 2)
    (hne : ω' ≠ ω) (hroot' : Polynomial.aeval ω' (minpoly ℚ ω) = 0) :
    ((Algebra.trace ℚ (IntermediateField.adjoin ℚ ({ω} : Set ℝ))
      ⟨ω, IntermediateField.subset_adjoin ℚ ({ω} : Set ℝ) rfl⟩ : ℚ) : ℝ) = ω + ω' := by
  have hdeg' : (minpoly ℚ ω).degree = (2 : ℕ) := hdeg
  rcases isIntegral_and_natDegree_of_minpoly_degree (by decide) hdeg' with ⟨hint, hndeg⟩
  rw [trace_adjoin_singleton_eq_neg_coeff (by decide) hdeg']
  let P : ℚ[X] := minpoly ℚ ω
  let Q : ℝ[X] := P.map (algebraMap ℚ ℝ)
  have hQ_monic : Q.Monic := (minpoly.monic hint).map (algebraMap ℚ ℝ)
  have hQ_deg : Q.natDegree = 2 := ((minpoly.monic hint).natDegree_map (algebraMap ℚ ℝ)).trans hndeg
  have hr₀ : Q.IsRoot ω := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]; exact minpoly.aeval ℚ ω
  have hr₁ : Q.IsRoot ω' := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]; exact hroot'
  rcases Polynomial.dvd_iff_isRoot.mpr hr₀ with ⟨R, hQR⟩
  have hR_root : R.IsRoot ω' := by
    have hev : Q.eval ω' = 0 := hr₁
    rw [hQR, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hev
    exact (mul_eq_zero.mp hev).resolve_left (sub_ne_zero.mpr hne)
  rcases Polynomial.dvd_iff_isRoot.mpr hR_root with ⟨S, hRS⟩
  let F : ℝ[X] := (Polynomial.X - Polynomial.C ω) * (Polynomial.X - Polynomial.C ω')
  have hF_dvd : F ∣ Q := ⟨S, by dsimp only [F]; rw [hQR, hRS]; ring⟩
  have hF_monic : F.Monic := (Polynomial.monic_X_sub_C ω).mul (Polynomial.monic_X_sub_C ω')
  have hF_deg : F.natDegree = 2 := by
    dsimp only [F]; rw [(Polynomial.monic_X_sub_C ω).natDegree_mul (Polynomial.monic_X_sub_C ω'),
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  have hQF := Polynomial.eq_of_monic_of_dvd_of_natDegree_le hF_monic hQ_monic hF_dvd
    (by rw [hQ_deg, hF_deg])
  have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 1) hQF
  have hF_c1 : F.coeff 1 = -(ω + ω') := by
    have hF_exp : F = Polynomial.X ^ 2 - Polynomial.C (ω + ω') * Polynomial.X +
        Polynomial.C (ω * ω') := by dsimp only [F]; simp only [map_add, map_mul]; ring
    rw [hF_exp]; simp [Polynomial.coeff_X_pow]
  rw [hF_c1, show Q.coeff 1 = (P.coeff 1 : ℝ) by simp [Q]] at hc
  change ((-P.coeff 1 : ℚ) : ℝ) = ω + ω'
  push_cast; linarith

/-- Necessary and sufficient algebraic condition for a one-dimensional algebraic continued fraction
`CF(l₁, l₂) ∈ 𝔄₁` with `l₁ = ℝ ∙ (1, α)` to admit a proper symmetry. -/
theorem exists_properSymmetry_dim1_iff
    {l : Fin 2 → Submodule ℝ (Fin 2 → ℝ)} (hl : IsAlgebraicCF l)
    {α : ℝ} (hl0 : l 0 = ℝ ∙ ![1, α]) :
    (∃ G : Matrix.GeneralLinearGroup (Fin 2) ℤ, IsProperSymmetry l G) ↔
      ∃ ω ω' : ℝ, (minpoly ℚ ω).degree = 2 ∧ ω' ≠ ω ∧
        Polynomial.aeval ω' (minpoly ℚ ω) = 0 ∧
        VecEquiv ![1, α] ![1, ω] ∧
        (Algebra.trace ℚ (IntermediateField.adjoin ℚ ({ω} : Set ℝ))
            ⟨ω, IntermediateField.subset_adjoin ℚ ({ω} : Set ℝ) rfl⟩ = 0 ∧ ω + ω' = 0 ∨
         Algebra.trace ℚ (IntermediateField.adjoin ℚ ({ω} : Set ℝ))
            ⟨ω, IntermediateField.subset_adjoin ℚ ({ω} : Set ℝ) rfl⟩ = 1 ∧ ω + ω' = 1) := by
  constructor
  · rintro ⟨G, hG⟩
    have hpal : IsPalindromicSymmetry l G := ((isProperSymmetry_def l G).mp hG).1
    have htr0 : G.1.trace = 0 := trace_zero_of_palindromic hl hpal
    have hdet0 : (G.1.map (Int.castRingHom ℚ) - 1).det = 0 :=
      (isProperSymmetry_iff_det_sub_one_eq_zero hl hpal).mp hG
    obtain ⟨Q₁, hQ₁⟩ := exists_glZ_row_zero_one hdet0
    let M₁ : Matrix (Fin 2) (Fin 2) ℤ := Q₁.1 * G.1 * (Q₁⁻¹).1
    have hM₁_tr : M₁ 0 0 + M₁ 1 1 = 0 := by
      have ht : M₁.trace = G.1.trace := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
          show (Q₁⁻¹).1 * Q₁.1 = 1 from congrArg Units.val (inv_mul_cancel Q₁), Matrix.one_mul]
      simpa [M₁, Matrix.trace, Fin.sum_univ_two] using ht.trans htr0
    have hM₁_00 : M₁ 0 0 = 1 := by simpa [M₁] using hQ₁ 0
    have hM₁_01 : M₁ 0 1 = 0 := by simpa [M₁] using hQ₁ 1
    have hM₁_11 : M₁ 1 1 = -1 := by omega
    let c : ℤ := M₁ 1 0
    let q : ℤ := c / 2
    let r : ℤ := c % 2
    have hcr : c = 2 * q + r := by omega
    have hr_cases : r = 0 ∨ r = 1 := by omega
    let Q₂ : GLZ 2 := ⟨of ![![1, 0], ![-q, 1]], of ![![1, 0], ![q, 1]],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
    let X : GLZ 2 := Q₂ * Q₁
    let G' : GLZ 2 := X * G * X⁻¹
    have hG'_val : G'.1 = (modelSymDim1 r).1 := by
      have hmul : G'.1 = Q₂.1 * M₁ * (Q₂⁻¹).1 := by
        simp [G', X, M₁, Matrix.mul_assoc]
      have hM₁_eq : M₁ = of ![![1, 0], ![c, -1]] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          [exact hM₁_00; exact hM₁_01; rfl; exact hM₁_11]
      rw [hmul, hM₁_eq]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Q₂, modelSymDim1, Matrix.mul_apply, Fin.sum_univ_two]
      omega
    let l' : Fin 2 → Submodule ℝ (Fin 2 → ℝ) :=
      fun i ↦ Submodule.map (glZLinearEquiv X).toLinearMap (l i)
    have hl' : IsAlgebraicCF l' := hl.map_glZ X
    have hG' : IsProperSymmetry l' G' := (isProperSymmetry_map_glZ_iff hl X G).mpr hG
    have hpal' : IsPalindromicSymmetry l' G' := ((isProperSymmetry_def l' G').mp hG').1
    obtain ⟨βv, hl'0_cons, _⟩ := hl'.existsUnique_cons_one 0
    let ω : ℝ := βv 0
    have hcons_eq : Fin.cons (1 : ℝ) βv = ![1, ω] := by ext i; fin_cases i <;> rfl
    have hl'0 : l' 0 = ℝ ∙ ![1, ω] := hl'0_cons.trans (by rw [hcons_eq])
    have hequiv : VecEquiv ![1, α] ![1, ω] :=
      vecEquiv_of_map_span_eq rfl X ((congrArg _ hl0).symm.trans hl'0)
    have hfe := hl'.exists_field_embeddings hl'0_cons
    dsimp only at hfe
    rcases hfe with ⟨_, _, hli, hspan, σ, _, _, hl'_lines⟩
    let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (Set.range βv)
    have hrange_β : Set.range βv = ({ω} : Set ℝ) := by
      ext x; simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i; exact hi.symm, fun hx ↦ ⟨0, hx.symm⟩⟩
    let ωK : K := ⟨ω, IntermediateField.subset_adjoin ℚ (Set.range βv) ⟨0, rfl⟩⟩
    let ω' : ℝ := σ 1 ωK
    have hl'1 : l' 1 = ℝ ∙ ![1, ω'] := by
      refine (hl'_lines 1).trans (congrArg (ℝ ∙ ·) ?_)
      ext i; fin_cases i <;> rfl
    have hperm0 : symPerm l' G' 0 = 1 := by
      have hne0 := hpal'.symPerm_ne_self hl' 0
      have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
      exact (hfin2 (symPerm l' G' 0)).resolve_left hne0
    have hmap0 : Submodule.map (glZLinearEquiv G').toLinearMap (l' 0) = l' 1 := by
      have hm := map_line_eq_symPerm hl'.isIrrationalFrame (isPalindromicSymmetry_iff.mp hpal').1 0
      rwa [hperm0] at hm
    have hG'_vec : glZLinearEquiv G' ![1, ω] = ![1, (r : ℝ) - ω] := by
      ext i; fin_cases i <;>
        simp [glZLinearEquiv_apply, hG'_val, modelSymDim1, mulVec, dotProduct, Fin.sum_univ_two]
      ring
    have hmem1 : (![1, (r : ℝ) - ω] : Fin 2 → ℝ) ∈ ℝ ∙ ![1, ω'] := by
      rw [← hl'1, ← hmap0, hl'0]
      exact ⟨![1, ω], Submodule.mem_span_singleton_self _, hG'_vec⟩
    have hsum_r : ω + ω' = (r : ℝ) := by
      rcases Submodule.mem_span_singleton.mp hmem1 with ⟨μ, hμ⟩
      have hμ0 : μ = 1 := by simpa using congrFun hμ 0
      have hμ1 : ω' = (r : ℝ) - ω := by simpa [hμ0] using congrFun hμ 1
      linarith
    have hli' : LinearIndependent ℚ (![1, ω] : Fin 2 → ℝ) := hcons_eq ▸ hli
    have hne : ω' ≠ ω := fun heq ↦ by
      have hdep : ((-r : ℚ) • (1 : ℝ) + (2 : ℚ) • ω) = 0 := by
        simp only [Rat.smul_def]; push_cast; linarith [hsum_r, heq]
      have hc := Fintype.linearIndependent_iff.mp hli' ![(-r : ℚ), 2]
        (by simpa [Fin.sum_univ_two] using hdep) 1
      norm_num at hc
    have hminK : minpoly ℚ ωK = minpoly ℚ ω :=
      (minpoly.algHom_eq K.val K.val.injective ωK).symm
    have hroot' : Polynomial.aeval ω' (minpoly ℚ ω) = 0 := by
      rw [← hminK]
      change Polynomial.aeval ((σ 1).toRatAlgHom ωK) (minpoly ℚ ωK) = 0
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    have hint : IsIntegral ℚ ω :=
      (isIntegral_algHom_iff K.val K.val.injective (x := ωK)).mpr
        (Algebra.IsIntegral.isIntegral ωK)
    have hK_fin : Module.finrank ℚ K = 2 := by
      let bK : Fin 2 → K := fun k ↦ ⟨(![1, ω] : Fin 2 → ℝ) k, by
        have hm : (![1, ω] : Fin 2 → ℝ) k ∈ K.toSubmodule := by
          rw [← hspan, hcons_eq]; exact Submodule.subset_span ⟨k, rfl⟩
        exact hm⟩
      have hbK_li : LinearIndependent ℚ bK := Fintype.linearIndependent_iff.mpr fun c hc ↦
        Fintype.linearIndependent_iff.mp hli' c (by simpa [bK] using congrArg (K.val : K → ℝ) hc)
      have hbK_span : Submodule.span ℚ (Set.range bK) = ⊤ := by
        rw [eq_top_iff]; rintro ⟨x, hx⟩ _
        have hx' : x ∈ Submodule.span ℚ (Set.range (![1, ω] : Fin 2 → ℝ)) := by
          rwa [← hcons_eq, hspan]
        rw [Submodule.mem_span_range_iff_exists_fun] at hx'
        rcases hx' with ⟨c, rfl⟩
        rw [show (⟨∑ k : Fin 2, c k • (![1, ω] : Fin 2 → ℝ) k, hx⟩ : K) =
            ∑ k : Fin 2, c k • bK k from Subtype.ext (by simp [bK])]
        exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ (c k)
          (Submodule.subset_span (Set.mem_range_self k))
      exact (Module.finrank_eq_card_basis (Module.Basis.mk hbK_li hbK_span.ge)).trans
        (Fintype.card_fin 2)
    have hdeg : (minpoly ℚ ω).degree = 2 := by
      have hK_eq : K = IntermediateField.adjoin ℚ ({ω} : Set ℝ) := by
        dsimp only [K]; rw [hrange_β]
      have hndeg : (minpoly ℚ ω).natDegree = 2 := by
        rw [← IntermediateField.adjoin.finrank hint]
        exact (LinearEquiv.finrank_eq (IntermediateField.equivOfEq hK_eq).toLinearEquiv).symm.trans
          hK_fin
      rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hint), hndeg]; rfl
    have htr_eq := trace_adjoin_eq_sum_dim1 hdeg hne hroot'
    refine ⟨ω, ω', hdeg, hne, hroot', hequiv, ?_⟩
    rcases hr_cases with hr0 | hr1
    · left
      have hs0 : ω + ω' = 0 := by simpa [hr0] using hsum_r
      exact ⟨Rat.cast_injective (α := ℝ) (by simpa [hs0] using htr_eq), hs0⟩
    · right
      have hs1 : ω + ω' = 1 := by simpa [hr1] using hsum_r
      exact ⟨Rat.cast_injective (α := ℝ) (by simpa [hs1] using htr_eq), hs1⟩
  · rintro ⟨ω, ω', hdeg, hne, hroot', hvec, htr_cases⟩
    rcases (vecEquiv_def ![1, α] ![1, ω]).mp hvec with ⟨X, μ, hμ, hX⟩
    let r : ℤ := if ω + ω' = 0 then 0 else 1
    have hsum_r : ω + ω' = (r : ℝ) := by
      rcases htr_cases with ⟨_, h0⟩ | ⟨_, h1⟩
      · simp [r, h0]
      · simp [r, h1]
    let l' : Fin 2 → Submodule ℝ (Fin 2 → ℝ) :=
      fun i ↦ Submodule.map (glZLinearEquiv X).toLinearMap (l i)
    have hl' : IsAlgebraicCF l' := hl.map_glZ X
    have hl'0 : l' 0 = ℝ ∙ ![1, ω] :=
      (congrArg _ hl0).trans (map_span_eq_of_vecEquiv hμ hX)
    have hcons_eq : Fin.cons (1 : ℝ) ![ω] = ![1, ω] := by ext i; fin_cases i <;> rfl
    have hl'0_cons : l' 0 = ℝ ∙ Fin.cons (1 : ℝ) ![ω] := hl'0.trans (by rw [hcons_eq])
    have hfe := hl'.exists_field_embeddings hl'0_cons
    dsimp only at hfe
    rcases hfe with ⟨_, _, _, _, σ, hσ_bij, hσ0, hl'_lines⟩
    let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (Set.range (![ω] : Fin 1 → ℝ))
    let ωK : K := ⟨ω, IntermediateField.subset_adjoin ℚ (Set.range (![ω] : Fin 1 → ℝ)) ⟨0, rfl⟩⟩
    have hσ1_ne_ω : σ 1 ωK ≠ ω := fun heq ↦ by
      have hrange : Set.range (![ω] : Fin 1 → ℝ) = {ω} := by
        ext x; simp only [Set.mem_range, Set.mem_singleton_iff]
        exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i; exact hi.symm, fun hx ↦ ⟨0, hx.symm⟩⟩
      have halg : (σ 1).toRatAlgHom = (σ 0).toRatAlgHom := by
        have htop : IntermediateField.adjoin ℚ ({ωK} : Set K) = ⊤ := by
          rw [eq_top_iff]; rintro ⟨x, hx⟩ _
          have hx' : x ∈ IntermediateField.map K.val
              (IntermediateField.adjoin ℚ ({ωK} : Set K)) := by
            rw [IntermediateField.adjoin_map, Set.image_singleton]
            change x ∈ IntermediateField.adjoin ℚ ({ω} : Set ℝ)
            rwa [← hrange]
          rcases hx' with ⟨y, hy, hyx⟩
          exact (Subtype.ext hyx : y = ⟨x, hx⟩) ▸ hy
        have hadj : Algebra.adjoin ℚ ({ωK} : Set K) = ⊤ := by
          rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
            (Algebra.IsAlgebraic.isAlgebraic ωK), htop]; rfl
        have hmem_eq : ωK ∈ AlgHom.equalizer (σ 1).toRatAlgHom (σ 0).toRatAlgHom := by
          change σ 1 ωK = σ 0 ωK; rw [hσ0]; exact heq
        have hle := Algebra.adjoin_le (Set.singleton_subset_iff.mpr hmem_eq)
        rw [hadj] at hle
        exact AlgHom.ext fun z ↦ hle Algebra.mem_top
      have h10 : (1 : Fin 2) = 0 :=
        hσ_bij.1 (RingHom.ext fun z ↦ AlgHom.congr_fun halg z)
      exact absurd h10 (by decide)
    have hσ1_root : Polynomial.aeval (σ 1 ωK) (minpoly ℚ ω) = 0 := by
      have hminK : minpoly ℚ ωK = minpoly ℚ ω :=
        (minpoly.algHom_eq K.val K.val.injective ωK).symm
      rw [← hminK]
      change Polynomial.aeval ((σ 1).toRatAlgHom ωK) (minpoly ℚ ωK) = 0
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    have hσ1_eq : σ 1 ωK = ω' := by
      rcases isIntegral_and_natDegree_of_minpoly_degree (by decide) hdeg with ⟨hint, hndeg⟩
      let Q : ℝ[X] := (minpoly ℚ ω).map (algebraMap ℚ ℝ)
      have hQ_monic : Q.Monic := (minpoly.monic hint).map (algebraMap ℚ ℝ)
      have hQ_deg : Q.natDegree = 2 :=
        ((minpoly.monic hint).natDegree_map (algebraMap ℚ ℝ)).trans hndeg
      rcases Polynomial.dvd_iff_isRoot.mpr (show Q.IsRoot ω by
        rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
        exact minpoly.aeval ℚ ω) with ⟨R, hQR⟩
      have hR_ω' : R.IsRoot ω' := by
        have hev : Q.eval ω' = 0 := by
          rw [Polynomial.eval_map, ← Polynomial.aeval_def]; exact hroot'
        rw [hQR, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C] at hev
        exact (mul_eq_zero.mp hev).resolve_left (sub_ne_zero.mpr hne)
      rcases Polynomial.dvd_iff_isRoot.mpr hR_ω' with ⟨S, hRS⟩
      let F : ℝ[X] := (Polynomial.X - Polynomial.C ω) * (Polynomial.X - Polynomial.C ω')
      have hF_monic : F.Monic := (Polynomial.monic_X_sub_C ω).mul (Polynomial.monic_X_sub_C ω')
      have hQF := Polynomial.eq_of_monic_of_dvd_of_natDegree_le hF_monic hQ_monic
        ⟨S, by dsimp only [F]; rw [hQR, hRS]; ring⟩
        (by rw [hQ_deg, (Polynomial.monic_X_sub_C ω).natDegree_mul (Polynomial.monic_X_sub_C ω'),
          Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C])
      have hev1 : Q.eval (σ 1 ωK) = 0 := by
        rw [Polynomial.eval_map, ← Polynomial.aeval_def]; exact hσ1_root
      rw [hQF] at hev1
      simp only [F, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, mul_eq_zero, sub_eq_zero] at hev1
      exact hev1.resolve_left hσ1_ne_ω
    have hl'1 : l' 1 = ℝ ∙ ![1, ω'] := by
      refine (hl'_lines 1).trans (congrArg (ℝ ∙ ·) ?_)
      ext i; fin_cases i
      · rfl
      · exact hσ1_eq
    let H : GLZ 2 := modelSymDim1 r
    have hH0 : glZLinearEquiv H ![1, ω] = ![1, ω'] := by
      ext i; fin_cases i <;>
        simp [H, modelSymDim1, glZLinearEquiv_apply, mulVec, dotProduct, Fin.sum_univ_two]
      linarith
    have hH1 : glZLinearEquiv H ![1, ω'] = ![1, ω] := by
      ext i; fin_cases i <;>
        simp [H, modelSymDim1, glZLinearEquiv_apply, mulVec, dotProduct, Fin.sum_univ_two]
      linarith
    have hH_perm : ∀ i : Fin 2,
        Submodule.map (glZLinearEquiv H).toLinearMap (l' i) = l' (Equiv.swap 0 1 i) := fun i ↦ by
      fin_cases i
      · change Submodule.map (glZLinearEquiv H).toLinearMap (l' 0) = l' 1
        rw [hl'0, hl'1, Submodule.map_span, Set.image_singleton,
          show (glZLinearEquiv H).toLinearMap ![1, ω] = ![1, ω'] from hH0]
      · change Submodule.map (glZLinearEquiv H).toLinearMap (l' 1) = l' 0
        rw [hl'1, hl'0, Submodule.map_span, Set.image_singleton,
          show (glZLinearEquiv H).toLinearMap ![1, ω'] = ![1, ω] from hH1]
    have hlf' : IsLineFrame l' := (isIrrationalFrame_iff.mp hl'.isIrrationalFrame).1
    have hH_symZ : H ∈ symZ l' :=
      (mem_symZ_iff_existsUnique_perm hl'.isIrrationalFrame H).mpr
        ⟨Equiv.swap 0 1, hH_perm, fun τ hτ ↦
          Equiv.Perm.ext fun i ↦ hlf'.injective ((hτ i).symm.trans (hH_perm i))⟩
    have hH_pal : IsPalindromicSymmetry l' H := by
      rw [isPalindromicSymmetry_iff, symPerm_eq_of_map_eq hlf' hH_perm]
      exact ⟨hH_symZ, by decide⟩
    have hH_prop : IsProperSymmetry l' H := by
      rw [isProperSymmetry_iff_exists_int_fixed hl' hH_pal]
      refine ⟨![2, r], fun h0 ↦ ?_, ?_⟩
      · exact absurd (congrFun h0 0) (by simp)
      · ext i; fin_cases i <;>
          simp [H, modelSymDim1, mulVec, dotProduct, Fin.sum_univ_two]
        ring
    refine ⟨X⁻¹ * H * X, ?_⟩
    have hprop := (isProperSymmetry_map_glZ_iff hl X (X⁻¹ * H * X)).mp
    rw [show X * (X⁻¹ * H * X) * X⁻¹ = H by group] at hprop
    exact hprop hH_prop

/-- Necessary and sufficient algebraic condition for a one-dimensional algebraic continued fraction
`CF(l₁, l₂) ∈ 𝔄₁` with `l₁ = ℝ ∙ (1, α)` to admit a proper cyclic symmetry. -/
theorem exists_properCyclicSymmetry_dim1_iff
    {l : Fin 2 → Submodule ℝ (Fin 2 → ℝ)} (hl : IsAlgebraicCF l)
    {α : ℝ} (hl0 : l 0 = ℝ ∙ ![1, α]) :
    (∃ G : Matrix.GeneralLinearGroup (Fin 2) ℤ, IsProperCyclicSymmetry l G) ↔
      ∃ ω ω' : ℝ, (minpoly ℚ ω).degree = 2 ∧ ω' ≠ ω ∧
        Polynomial.aeval ω' (minpoly ℚ ω) = 0 ∧
        VecEquiv ![1, α] ![1, ω] ∧
        (Algebra.trace ℚ (IntermediateField.adjoin ℚ ({ω} : Set ℝ))
            ⟨ω, IntermediateField.subset_adjoin ℚ ({ω} : Set ℝ) rfl⟩ = 0 ∧ ω + ω' = 0 ∨
         Algebra.trace ℚ (IntermediateField.adjoin ℚ ({ω} : Set ℝ))
            ⟨ω, IntermediateField.subset_adjoin ℚ ({ω} : Set ℝ) rfl⟩ = 1 ∧ ω + ω' = 1) := by
  simp_rw [← isProperSymmetry_iff_isProperCyclicSymmetry_dim1]
  exact exists_properSymmetry_dim1_iff hl hl0

/-! ### Two-dimensional palindromicity criteria and cubic normality (`n = 3`) -/

/-- If the algebraic condition `(a)` or `(b)` of Theorem 2 holds, then `ℚ(α, β)` is a normal
extension of `ℚ`. -/
theorem normal_adjoin_of_dim2_condition
    {α β ω ω' ω'' : ℝ} (hdeg : (minpoly ℚ ω).degree = 3)
    (hne1 : ω' ≠ ω) (hne2 : ω'' ≠ ω) (hne3 : ω'' ≠ ω')
    (hr1 : Polynomial.aeval ω' (minpoly ℚ ω) = 0)
    (hr2 : Polynomial.aeval ω'' (minpoly ℚ ω) = 0)
    (hvec : VecEquiv ![1, α, β] ![1, ω, ω'])
    (htr : Algebra.trace ℚ (IntermediateField.adjoin ℚ ({ω} : Set ℝ))
        ⟨ω, IntermediateField.subset_adjoin ℚ ({ω} : Set ℝ) rfl⟩ = 0 ∧ ω + ω' + ω'' = 0 ∨
      Algebra.trace ℚ (IntermediateField.adjoin ℚ ({ω} : Set ℝ))
        ⟨ω, IntermediateField.subset_adjoin ℚ ({ω} : Set ℝ) rfl⟩ = 1 ∧ ω + ω' + ω'' = 1) :
    Normal ℚ (IntermediateField.adjoin ℚ ({α, β} : Set ℝ)) := by
  have _hSF := isSplittingField_of_dim2_condition hdeg hne1 hne2 hne3 hr1 hr2 htr
  have _hnorm : Normal ℚ (IntermediateField.adjoin ℚ ({ω, ω'} : Set ℝ)) :=
    Normal.of_isSplittingField (minpoly ℚ ω)
  exact Normal.of_algEquiv (IntermediateField.equivOfEq (adjoin_eq_of_vecEquiv_dim2 hvec)).symm

/-- If the algebraic condition `(a)` or `(b)` of Theorem 2 holds, then `ℚ(α, β)` is a Galois
extension of `ℚ`. -/
theorem isGalois_adjoin_of_dim2_condition
    {α β ω ω' ω'' : ℝ} (hdeg : (minpoly ℚ ω).degree = 3)
    (hne1 : ω' ≠ ω) (hne2 : ω'' ≠ ω) (hne3 : ω'' ≠ ω')
    (hr1 : Polynomial.aeval ω' (minpoly ℚ ω) = 0)
    (hr2 : Polynomial.aeval ω'' (minpoly ℚ ω) = 0)
    (hvec : VecEquiv ![1, α, β] ![1, ω, ω'])
    (htr : Algebra.trace ℚ (IntermediateField.adjoin ℚ ({ω} : Set ℝ))
        ⟨ω, IntermediateField.subset_adjoin ℚ ({ω} : Set ℝ) rfl⟩ = 0 ∧ ω + ω' + ω'' = 0 ∨
      Algebra.trace ℚ (IntermediateField.adjoin ℚ ({ω} : Set ℝ))
        ⟨ω, IntermediateField.subset_adjoin ℚ ({ω} : Set ℝ) rfl⟩ = 1 ∧ ω + ω' + ω'' = 1) :
    IsGalois ℚ (IntermediateField.adjoin ℚ ({α, β} : Set ℝ)) := by
  have _hSF := isSplittingField_of_dim2_condition hdeg hne1 hne2 hne3 hr1 hr2 htr
  have hdeg' : (minpoly ℚ ω).degree = ((3 : ℕ) : WithBot ℕ) := hdeg
  rcases isIntegral_and_natDegree_of_minpoly_degree (by decide) hdeg' with ⟨hint, _⟩
  have hsep : (minpoly ℚ ω).Separable := (minpoly.irreducible hint).separable
  have _hgal : IsGalois ℚ (IntermediateField.adjoin ℚ ({ω, ω'} : Set ℝ)) :=
    IsGalois.of_separable_splitting_field hsep
  exact IsGalois.of_algEquiv (IntermediateField.equivOfEq (adjoin_eq_of_vecEquiv_dim2 hvec)).symm

private lemma fin3_third {j m i : Fin 3} (hj0 : j ≠ 0) (hm0 : m ≠ 0) (hmj : m ≠ j)
    (hi0 : i ≠ 0) (hij : i ≠ j) : i = m := by
  revert j m i; decide

private lemma fin3_perm_bij {j m : Fin 3} (hj0 : j ≠ 0) (hm0 : m ≠ 0) (hmj : m ≠ j) :
    Function.Bijective (fun i : Fin 3 ↦ if i = 0 then j else if i = j then m else 0) := by
  revert j m; decide

/-- Necessary and sufficient algebraic condition for a two-dimensional algebraic continued fraction
`CF(l₁, l₂, l₃) ∈ 𝔄₂` with `l₁ = ℝ ∙ (1, α, β)` to admit a proper symmetry. -/
theorem exists_properSymmetry_dim2_iff
    {l : Fin 3 → Submodule ℝ (Fin 3 → ℝ)} (hl : IsAlgebraicCF l)
    {α β : ℝ} (hl0 : l 0 = ℝ ∙ ![1, α, β]) :
    (∃ G : Matrix.GeneralLinearGroup (Fin 3) ℤ, IsProperSymmetry l G) ↔
      ∃ ω ω' ω'' : ℝ, (minpoly ℚ ω).degree = 3 ∧
        ω' ≠ ω ∧ ω'' ≠ ω ∧ ω'' ≠ ω' ∧
        Polynomial.aeval ω' (minpoly ℚ ω) = 0 ∧
        Polynomial.aeval ω'' (minpoly ℚ ω) = 0 ∧
        VecEquiv ![1, α, β] ![1, ω, ω'] ∧
        (Algebra.trace ℚ (IntermediateField.adjoin ℚ ({ω} : Set ℝ))
            ⟨ω, IntermediateField.subset_adjoin ℚ ({ω} : Set ℝ) rfl⟩ = 0 ∧ ω + ω' + ω'' = 0 ∨
         Algebra.trace ℚ (IntermediateField.adjoin ℚ ({ω} : Set ℝ))
            ⟨ω, IntermediateField.subset_adjoin ℚ ({ω} : Set ℝ) rfl⟩ = 1 ∧ ω + ω' + ω'' = 1) := by
  constructor
  · rintro ⟨G, hG⟩
    have hchar := charpoly_eq_X_pow_three_sub_one_of_proper_dim2 hl hG
    obtain ⟨X, r, hr_cases, hXG_eq⟩ := exists_glZ_conj_modelSymDim2 hchar
    let G' : GLZ 3 := X * G * X⁻¹
    have hG'_val : G'.1 = (modelSymDim2 r).1 := hXG_eq
    let lX : Fin 3 → Submodule ℝ (Fin 3 → ℝ) :=
      fun i ↦ Submodule.map (glZLinearEquiv X).toLinearMap (l i)
    have hlX : IsAlgebraicCF lX := hl.map_glZ X
    have hGX : IsProperSymmetry lX G' := (isProperSymmetry_map_glZ_iff hl X G).mpr hG
    have hpalX : IsPalindromicSymmetry lX G' := ((isProperSymmetry_def lX G').mp hGX).1
    have hGsX : G' ∈ symZ lX := (isPalindromicSymmetry_iff.mp hpalX).1
    let π : Equiv.Perm (Fin 3) :=
      if symPerm lX G' = permThreeCycle then 1 else Equiv.swap 1 2
    have hπ : symPerm (lX ∘ π) G' = permThreeCycle := by
      rw [symPerm_comp_perm hlX.isIrrationalFrame hGsX π]
      rcases fixed_point_free_perm_fin3 (symPerm_ne_self_of_palindromic_dim2 hlX hpalX) with h | h
      · simp only [π, h, ↓reduceIte, inv_one, one_mul, mul_one]
      · have hne : permThreeCycle⁻¹ ≠ permThreeCycle := fun heq ↦ by
          have h0 := congrArg (fun p : Equiv.Perm (Fin 3) ↦ p 0) heq
          change permThreeCycle.symm 0 = permThreeCycle 0 at h0
          rw [permThreeCycle.symm_apply_eq.mpr permThreeCycle_two.symm,
            permThreeCycle_zero] at h0
          exact absurd h0 (by decide)
        have hπ_eq : π = Equiv.swap 1 2 := ite_eq_right_iff.mpr fun hc ↦ absurd hc (h ▸ hne)
        have hsw : (Equiv.swap (1 : Fin 3) 2)⁻¹ = Equiv.swap 1 2 := by decide
        have hinv0 : permThreeCycle⁻¹ 0 = 2 := by
          change permThreeCycle.symm 0 = 2
          exact permThreeCycle.symm_apply_eq.mpr permThreeCycle_two.symm
        have hinv1 : permThreeCycle⁻¹ 1 = 0 := by
          change permThreeCycle.symm 1 = 0
          exact permThreeCycle.symm_apply_eq.mpr permThreeCycle_zero.symm
        have hinv2 : permThreeCycle⁻¹ 2 = 1 := by
          change permThreeCycle.symm 2 = 1
          exact permThreeCycle.symm_apply_eq.mpr permThreeCycle_one.symm
        rw [hπ_eq, h, hsw]
        ext i; fin_cases i <;>
          simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def, hinv0, hinv1, hinv2]
    let l' : Fin 3 → Submodule ℝ (Fin 3 → ℝ) := lX ∘ π
    have hl' : IsAlgebraicCF l' := hlX.comp_perm π
    have hGs' : G' ∈ symZ l' := (mem_symZ_comp_perm_iff π G').mpr hGsX
    obtain ⟨m, hm_map⟩ : ∃ m : Fin 3, l' m = lX 0 := ⟨π.symm 0, by simp [l']⟩
    obtain ⟨γv, hl'0_cons, _⟩ := hl'.existsUnique_cons_one 0
    let ω : ℝ := γv 0; let ψ : ℝ := γv 1
    have hcons_eq : Fin.cons (1 : ℝ) γv = ![1, ω, ψ] := by ext i; fin_cases i <;> rfl
    have hl'0 : l' 0 = ℝ ∙ ![1, ω, ψ] := hl'0_cons.trans (by rw [hcons_eq])
    have hfe := hl'.exists_field_embeddings hl'0_cons
    dsimp only at hfe
    rcases hfe with ⟨_, _, hli, hspan, σ, _, hσ0, hl'_lines⟩
    let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (Set.range γv)
    let ωK : K := ⟨ω, subset_adjoin ℚ (Set.range γv) ⟨0, rfl⟩⟩
    let ψK : K := ⟨ψ, subset_adjoin ℚ (Set.range γv) ⟨1, rfl⟩⟩
    have hl'1 : l' 1 = ℝ ∙ ![1, σ 1 ωK, σ 1 ψK] := by
      refine (hl'_lines 1).trans (congrArg (ℝ ∙ ·) ?_)
      ext i; fin_cases i <;> rfl
    have hl'2 : l' 2 = ℝ ∙ ![1, σ 2 ωK, σ 2 ψK] := by
      refine (hl'_lines 2).trans (congrArg (ℝ ∙ ·) ?_)
      ext i; fin_cases i <;> rfl
    have hl'k : ∀ k : Fin 3, l' k = ℝ ∙ ![1, σ k ωK, σ k ψK] := fun k ↦ by
      fin_cases k
      · change l' 0 = _; rw [hl'0]; ext x; simp [hσ0, ωK, ψK, ω, ψ]
      · exact hl'1
      · exact hl'2
    have hG'_step : ∀ (a b : ℝ),
        glZLinearEquiv G' ![1, a, b] = ![1, b, (r : ℝ) - a - b] := fun a b ↦ by
      ext i; fin_cases i <;>
        simp [glZLinearEquiv_apply, hG'_val, modelSymDim2_val, mulVec, dotProduct,
          Fin.sum_univ_three]
      ring
    have hmap0 : Submodule.map (glZLinearEquiv G').toLinearMap (l' 0) = l' 1 := by
      have hm := map_line_eq_symPerm hl'.isIrrationalFrame hGs' 0
      rwa [hπ, permThreeCycle_zero] at hm
    have hmem1 : (![1, ψ, (r : ℝ) - ω - ψ] : Fin 3 → ℝ) ∈ ℝ ∙ ![1, σ 1 ωK, σ 1 ψK] := by
      rw [← hl'1, ← hmap0, hl'0]
      exact ⟨![1, ω, ψ], Submodule.mem_span_singleton_self _, hG'_step ω ψ⟩
    have hrel1 : ψ = σ 1 ωK ∧ σ 1 ψK = (r : ℝ) - ω - ψ := by
      rcases Submodule.mem_span_singleton.mp hmem1 with ⟨μ, hμ⟩
      have hμ0 : μ = 1 := by simpa using congrFun hμ 0
      have h1 : σ 1 ωK = ψ := by simpa [hμ0] using congrFun hμ 1
      have h2 : σ 1 ψK = (r : ℝ) - ω - ψ := by simpa [hμ0] using congrFun hμ 2
      exact ⟨h1.symm, h2⟩
    have hmap1 : Submodule.map (glZLinearEquiv G').toLinearMap (l' 1) = l' 2 := by
      have hm := map_line_eq_symPerm hl'.isIrrationalFrame hGs' 1
      rwa [hπ, permThreeCycle_one] at hm
    have hmem2 : (![1, σ 1 ψK, (r : ℝ) - σ 1 ωK - σ 1 ψK] : Fin 3 → ℝ) ∈
        ℝ ∙ ![1, σ 2 ωK, σ 2 ψK] := by
      rw [← hl'2, ← hmap1, hl'1]
      exact ⟨![1, σ 1 ωK, σ 1 ψK], Submodule.mem_span_singleton_self _, hG'_step (σ 1 ωK) (σ 1 ψK)⟩
    have hω2_eq : σ 2 ωK = (r : ℝ) - ω - ψ := by
      rcases Submodule.mem_span_singleton.mp hmem2 with ⟨μ, hμ⟩
      have hμ0 : μ = 1 := by simpa using congrFun hμ 0
      have h1 : σ 2 ωK = σ 1 ψK := by simpa [hμ0] using congrFun hμ 1
      exact h1.trans hrel1.2
    let ω' : ℝ := σ 1 ωK
    let ω'' : ℝ := σ 2 ωK
    have hψ_eq : ψ = ω' := hrel1.1
    have hsum_r : ω + ω' + ω'' = (r : ℝ) := by linarith [hω2_eq, hψ_eq]
    have hli' : LinearIndependent ℚ (![1, ω, ω'] : Fin 3 → ℝ) := by
      simpa [hcons_eq, hψ_eq] using hli
    have hne1 : ω' ≠ ω := fun heq ↦ by
      have hdep : (0 : ℚ) • (1 : ℝ) + (1 : ℚ) • ω + (-1 : ℚ) • ω' = 0 := by
        simp only [Rat.smul_def]; push_cast; linarith
      have hc := Fintype.linearIndependent_iff.mp hli' ![0, 1, -1]
        (by simpa [Fin.sum_univ_three] using hdep) 1
      norm_num at hc
    have hne2 : ω'' ≠ ω := fun heq ↦ by
      have hdep : (-r : ℚ) • (1 : ℝ) + (2 : ℚ) • ω + (1 : ℚ) • ω' = 0 := by
        simp only [Rat.smul_def]; push_cast; linarith
      have hc := Fintype.linearIndependent_iff.mp hli' ![(-r : ℚ), 2, 1]
        (by simpa [Fin.sum_univ_three] using hdep) 1
      norm_num at hc
    have hne3 : ω'' ≠ ω' := fun heq ↦ by
      have hdep : (-r : ℚ) • (1 : ℝ) + (1 : ℚ) • ω + (2 : ℚ) • ω' = 0 := by
        simp only [Rat.smul_def]; push_cast; linarith
      have hc := Fintype.linearIndependent_iff.mp hli' ![(-r : ℚ), 1, 2]
        (by simpa [Fin.sum_univ_three] using hdep) 1
      norm_num at hc
    have hminK : minpoly ℚ ωK = minpoly ℚ ω :=
      (minpoly.algHom_eq K.val K.val.injective ωK).symm
    have hr1 : Polynomial.aeval ω' (minpoly ℚ ω) = 0 := by
      rw [← hminK]; change Polynomial.aeval ((σ 1).toRatAlgHom ωK) (minpoly ℚ ωK) = 0
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    have hr2 : Polynomial.aeval ω'' (minpoly ℚ ω) = 0 := by
      rw [← hminK]; change Polynomial.aeval ((σ 2).toRatAlgHom ωK) (minpoly ℚ ωK) = 0
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    have hint : IsIntegral ℚ ω :=
      (isIntegral_algHom_iff K.val K.val.injective (x := ωK)).mpr
        (Algebra.IsIntegral.isIntegral ωK)
    have hK_fin : Module.finrank ℚ K = 3 := by
      let bK : Fin 3 → K := fun k ↦ ⟨(![1, ω, ω'] : Fin 3 → ℝ) k, by
        have hm' : (![1, ω, ω'] : Fin 3 → ℝ) k ∈ K.toSubmodule := by
          rw [← hspan, hcons_eq, hψ_eq]; exact Submodule.subset_span ⟨k, rfl⟩
        exact hm'⟩
      have hbK_li : LinearIndependent ℚ bK := Fintype.linearIndependent_iff.mpr fun c hc ↦
        Fintype.linearIndependent_iff.mp hli' c (by simpa [bK] using congrArg (K.val : K → ℝ) hc)
      have hbK_span : Submodule.span ℚ (Set.range bK) = ⊤ := by
        rw [eq_top_iff]; rintro ⟨x, hx⟩ _
        have hx₀ : x ∈ Submodule.span ℚ (Set.range (![1, ω, ψ] : Fin 3 → ℝ)) := by
          rwa [← hcons_eq, hspan]
        have hx' : x ∈ Submodule.span ℚ (Set.range (![1, ω, ω'] : Fin 3 → ℝ)) := by
          rwa [hψ_eq] at hx₀
        rw [Submodule.mem_span_range_iff_exists_fun] at hx'
        rcases hx' with ⟨c, rfl⟩
        rw [show (⟨∑ k : Fin 3, c k • (![1, ω, ω'] : Fin 3 → ℝ) k, hx⟩ : K) =
            ∑ k : Fin 3, c k • bK k from Subtype.ext (by simp [bK])]
        exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ (c k)
          (Submodule.subset_span (Set.mem_range_self k))
      exact (Module.finrank_eq_card_basis (Module.Basis.mk hbK_li hbK_span.ge)).trans
        (Fintype.card_fin 3)
    have hdeg : (minpoly ℚ ω).degree = 3 := by
      have hsub_le : IntermediateField.adjoin ℚ ({ω} : Set ℝ) ≤ K :=
        adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr ωK.2)
      have hdvd : Module.finrank ℚ (IntermediateField.adjoin ℚ ({ω} : Set ℝ)) ∣
          Module.finrank ℚ K := by
        have hFDK : FiniteDimensional ℚ K := Module.finite_of_finrank_eq_succ hK_fin
        exact IntermediateField.finrank_dvd_of_le_right hsub_le
      rw [IntermediateField.adjoin.finrank hint, hK_fin] at hdvd
      have h2_lt : 2 < (minpoly ℚ ω).natDegree := by
        let Q : ℝ[X] := (minpoly ℚ ω).map (algebraMap ℚ ℝ)
        have hQ_monic : Q.Monic := (minpoly.monic hint).map (algebraMap ℚ ℝ)
        rcases Polynomial.dvd_iff_isRoot.mpr (show Q.IsRoot ω by
          rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
          exact minpoly.aeval ℚ ω) with ⟨R₁, hQR₁⟩
        have hR₁_root : R₁.IsRoot ω' := by
          have hev : Q.eval ω' = 0 := by rw [Polynomial.eval_map, ← Polynomial.aeval_def]; exact hr1
          rw [hQR₁, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C] at hev
          exact (mul_eq_zero.mp hev).resolve_left (sub_ne_zero.mpr hne1)
        rcases Polynomial.dvd_iff_isRoot.mpr hR₁_root with ⟨R₂, hR₁R₂⟩
        have hR₂_root : R₂.IsRoot ω'' := by
          have hev : Q.eval ω'' = 0 := by
            rw [Polynomial.eval_map, ← Polynomial.aeval_def]; exact hr2
          rw [hQR₁, hR₁R₂, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_sub,
            Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C] at hev
          exact (mul_eq_zero.mp ((mul_eq_zero.mp hev).resolve_left
            (sub_ne_zero.mpr hne2))).resolve_left (sub_ne_zero.mpr hne3)
        rcases Polynomial.dvd_iff_isRoot.mpr hR₂_root with ⟨S, hR₂S⟩
        let F : ℝ[X] := (Polynomial.X - Polynomial.C ω) * (Polynomial.X - Polynomial.C ω') *
          (Polynomial.X - Polynomial.C ω'')
        have hF_deg : F.natDegree = 3 := by
          dsimp only [F]
          rw [((Polynomial.monic_X_sub_C ω).mul (Polynomial.monic_X_sub_C ω')).natDegree_mul
            (Polynomial.monic_X_sub_C ω''), (Polynomial.monic_X_sub_C ω).natDegree_mul
            (Polynomial.monic_X_sub_C ω'), Polynomial.natDegree_X_sub_C,
            Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
        have hle := Polynomial.natDegree_le_of_dvd
          (⟨S, by dsimp only [F]; rw [hQR₁, hR₁R₂, hR₂S]; ring⟩ : F ∣ Q) hQ_monic.ne_zero
        rw [hF_deg, (minpoly.monic hint).natDegree_map] at hle; omega
      have hle3 : (minpoly ℚ ω).natDegree ≤ 3 := Nat.le_of_dvd (by decide) hdvd
      have hndeg : (minpoly ℚ ω).natDegree = 3 := by omega
      rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hint), hndeg]; rfl
    have heq_list :
        ∃ Xm : GLZ 3, ∃ μ : ℝ, μ ≠ 0 ∧ glZLinearEquiv Xm ![1, α, β] = μ • ![1, ω, ω'] := by
      have hm_sub : l' m = ℝ ∙ ![1, σ m ωK, σ m ψK] := hl'k m
      have hm_eq : lX 0 = ℝ ∙ ![1, σ m ωK, σ m ψK] := hm_map.symm.trans hm_sub
      have hm_span : Submodule.map (glZLinearEquiv X).toLinearMap (ℝ ∙ ![1, α, β]) =
          ℝ ∙ ![1, σ m ωK, σ m ψK] := by rw [← hl0]; exact hm_eq
      rw [Submodule.map_span, Set.image_singleton] at hm_span
      have hmem : glZLinearEquiv X ![1, α, β] ∈ ℝ ∙ ![1, σ m ωK, σ m ψK] := by
        rw [← hm_span]; exact Submodule.mem_span_singleton_self _
      rcases Submodule.mem_span_singleton.mp hmem with ⟨μ, hμ⟩
      have hμ_ne : μ ≠ 0 := fun h0 ↦ by
        have hv0 : (![1, α, β] : Fin 3 → ℝ) = 0 :=
          (glZLinearEquiv X).injective (by rw [← hμ, h0, zero_smul, map_zero])
        exact (one_ne_zero : (1 : ℝ) ≠ 0) (congrFun hv0 0)
      have h_perm_mat : ∃ P : GLZ 3,
          glZLinearEquiv P ![1, σ m ωK, σ m ψK] = ![1, ω, ω'] := by
        have hstep1 : glZLinearEquiv G' ![1, ω, ω'] = ![1, ω', ω''] := by
          rw [hG'_step, show (r : ℝ) - ω - ω' = ω'' by linarith [hsum_r]]
        have hstep2 : glZLinearEquiv G' ![1, ω', ω''] = ![1, ω'', ω] := by
          rw [hG'_step, show (r : ℝ) - ω' - ω'' = ω by linarith [hsum_r]]
        have hstep3 : glZLinearEquiv G' ![1, ω'', ω] = ![1, ω, ω'] := by
          rw [hG'_step, show (r : ℝ) - ω'' - ω = ω' by linarith [hsum_r]]
        have hk0 : (![1, σ 0 ωK, σ 0 ψK] : Fin 3 → ℝ) = ![1, ω, ω'] := by
          simp [hσ0, ωK, ψK, ω, ψ, hψ_eq]
        have hk1 : (![1, σ 1 ωK, σ 1 ψK] : Fin 3 → ℝ) = ![1, ω', ω''] := by
          have hs1 : σ 1 ψK = ω'' := hrel1.2.trans (by linarith [hsum_r])
          simp [ω', hs1]
        have hk2 : (![1, σ 2 ωK, σ 2 ψK] : Fin 3 → ℝ) = ![1, ω'', ω] := by
          have hs2 : σ 2 ψK = ω := by
            rcases Submodule.mem_span_singleton.mp hmem2 with ⟨μ₂, hμ₂⟩
            have hμ₂0 : μ₂ = 1 := by simpa using congrFun hμ₂ 0
            have h2' : σ 2 ψK = (r : ℝ) - σ 1 ωK - σ 1 ψK := by
              simpa [hμ₂0] using congrFun hμ₂ 2
            linarith [hrel1.2, hsum_r]
          simp [ω'', hs2]
        have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 := by fin_cases m <;> simp
        rcases hm_cases with hm0 | hm1 | hm2
        · rw [hm0]; exact ⟨1, by rw [glZLinearEquiv_one, ContinuousLinearEquiv.refl_apply, hk0]⟩
        · rw [hm1]; refine ⟨G' ^ 2, ?_⟩
          rw [sq, glZLinearEquiv_mul, ContinuousLinearEquiv.trans_apply, hk1, hstep2, hstep3]
        · rw [hm2]; refine ⟨G', ?_⟩; rw [hk2, hstep3]
      rcases h_perm_mat with ⟨P, hP⟩
      refine ⟨P * X, μ, hμ_ne, ?_⟩
      rw [glZLinearEquiv_mul, ContinuousLinearEquiv.trans_apply, ← hμ, map_smul, hP]
    rcases heq_list with ⟨Xm, μ, hμ, hXm⟩
    have hvec : VecEquiv ![1, α, β] ![1, ω, ω'] := (vecEquiv_def _ _).mpr ⟨Xm, μ, hμ, hXm⟩
    have htr_eq := trace_adjoin_eq_sum_dim2 hdeg hne1 hne2 hne3 hr1 hr2
    refine ⟨ω, ω', ω'', hdeg, hne1, hne2, hne3, hr1, hr2, hvec, ?_⟩
    rcases hr_cases with hr0 | hr1'
    · left
      have hs0 : ω + ω' + ω'' = 0 := by simpa [hr0] using hsum_r
      exact ⟨Rat.cast_injective (α := ℝ) (by simpa [hs0] using htr_eq), hs0⟩
    · right
      have hs1 : ω + ω' + ω'' = 1 := by simpa [hr1'] using hsum_r
      exact ⟨Rat.cast_injective (α := ℝ) (by simpa [hs1] using htr_eq), hs1⟩
  · rintro ⟨ω, ω', ω'', hdeg, hne1, hne2, hne3, hr1, hr2, hvec, htr_cases⟩
    rcases (vecEquiv_def ![1, α, β] ![1, ω, ω']).mp hvec with ⟨X, μ, hμ, hX⟩
    let r : ℤ := if ω + ω' + ω'' = 0 then 0 else 1
    have hsum_r : ω + ω' + ω'' = (r : ℝ) := by
      rcases htr_cases with ⟨_, h0⟩ | ⟨_, h1⟩
      · simp [r, h0]
      · simp [r, h1]
    let l' : Fin 3 → Submodule ℝ (Fin 3 → ℝ) :=
      fun i ↦ Submodule.map (glZLinearEquiv X).toLinearMap (l i)
    have hl' : IsAlgebraicCF l' := hl.map_glZ X
    have hl'0 : l' 0 = ℝ ∙ ![1, ω, ω'] :=
      (congrArg _ hl0).trans (map_span_eq_of_vecEquiv hμ hX)
    have hcons_eq : Fin.cons (1 : ℝ) ![ω, ω'] = ![1, ω, ω'] := by ext i; fin_cases i <;> rfl
    have hl'0_cons : l' 0 = ℝ ∙ Fin.cons (1 : ℝ) ![ω, ω'] := hl'0.trans (by rw [hcons_eq])
    have hfe := hl'.exists_field_embeddings hl'0_cons
    dsimp only at hfe
    rcases hfe with ⟨_, _, hli, hspan, σ₀, hσ₀_bij, hσ₀0, hl'_lines⟩
    let K₀ : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (Set.range (![ω, ω'] : Fin 2 → ℝ))
    let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ ({ω, ω'} : Set ℝ)
    have hrange : Set.range (![ω, ω'] : Fin 2 → ℝ) = {ω, ω'} := by
      ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨j, hj⟩ ↦ by subst hj; fin_cases j <;> simp,
        fun h ↦ by rcases h with rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩]⟩
    have hK_eq : K₀ = K := congrArg (adjoin ℚ) hrange
    let eK : K₀ ≃ₐ[ℚ] K := IntermediateField.equivOfEq hK_eq
    let ePre : (K₀ →+* ℝ) ≃ (K →+* ℝ) :=
      { toFun := fun φ ↦ φ.comp eK.symm.toAlgHom.toRingHom
        invFun := fun ψ ↦ ψ.comp eK.toAlgHom.toRingHom
        left_inv := fun φ ↦ RingHom.ext fun y ↦ by simp
        right_inv := fun ψ ↦ RingHom.ext fun x ↦ by simp }
    let σ : Fin 3 → (K →+* ℝ) := ePre ∘ σ₀
    have hσ_bij : Function.Bijective σ := ePre.bijective.comp hσ₀_bij
    have hσ0 : σ 0 = K.val.toRingHom := by
      ext x; change σ₀ 0 (eK.symm x) = (x : ℝ); rw [hσ₀0]; rfl
    let ωK : K := ⟨ω, subset_adjoin ℚ _ (by simp)⟩
    let ω'K : K := ⟨ω', subset_adjoin ℚ _ (by simp)⟩
    have hl'k : ∀ k : Fin 3, l' k = ℝ ∙ ![1, σ k ωK, σ k ω'K] := fun k ↦ by
      refine (hl'_lines k).trans (congrArg (ℝ ∙ ·) ?_)
      ext i; fin_cases i <;> rfl
    have hK_fin : Module.finrank ℚ K = 3 := by
      have hli' : LinearIndependent ℚ (![1, ω, ω'] : Fin 3 → ℝ) := hcons_eq ▸ hli
      let bK : Fin 3 → K := fun k ↦ ⟨(![1, ω, ω'] : Fin 3 → ℝ) k, by
        have hm' : (![1, ω, ω'] : Fin 3 → ℝ) k ∈ K₀.toSubmodule := by
          rw [← hspan, hcons_eq]; exact Submodule.subset_span ⟨k, rfl⟩
        change (![1, ω, ω'] : Fin 3 → ℝ) k ∈ K
        rw [← hK_eq]; exact hm'⟩
      have hbK_li : LinearIndependent ℚ bK := Fintype.linearIndependent_iff.mpr fun c hc ↦
        Fintype.linearIndependent_iff.mp hli' c (by simpa [bK] using congrArg (K.val : K → ℝ) hc)
      have hbK_span : Submodule.span ℚ (Set.range bK) = ⊤ := by
        rw [eq_top_iff]; rintro ⟨x, hx⟩ _
        have hx₀ : x ∈ K₀ := by rw [hK_eq]; exact hx
        have hx' : x ∈ Submodule.span ℚ (Set.range (![1, ω, ω'] : Fin 3 → ℝ)) := by
          rwa [← hcons_eq, hspan]
        rw [Submodule.mem_span_range_iff_exists_fun] at hx'
        rcases hx' with ⟨c, rfl⟩
        rw [show (⟨∑ k : Fin 3, c k • (![1, ω, ω'] : Fin 3 → ℝ) k, hx⟩ : K) =
            ∑ k : Fin 3, c k • bK k from Subtype.ext (by simp [bK])]
        exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ (c k)
          (Submodule.subset_span (Set.mem_range_self k))
      exact (Module.finrank_eq_card_basis (Module.Basis.mk hbK_li hbK_span.ge)).trans
        (Fintype.card_fin 3)
    obtain ⟨j, m, hj0, hm0, hmj, hj_ω, hj_ω', hm_ω, hm_ω'⟩ :=
      exists_dim2_galois_orbit hdeg hne1 hne2 hne3 hr1 hr2 htr_cases hσ_bij hσ0 hK_fin
    have hlj : l' j = ℝ ∙ ![1, ω', ω''] := by
      refine (hl'k j).trans (congrArg (ℝ ∙ ·) ?_)
      ext i; fin_cases i <;> [rfl; exact hj_ω; exact hj_ω']
    have hlm : l' m = ℝ ∙ ![1, ω'', ω] := by
      refine (hl'k m).trans (congrArg (ℝ ∙ ·) ?_)
      ext i; fin_cases i <;> [rfl; exact hm_ω; exact hm_ω']
    let H : GLZ 3 := modelSymDim2 r
    have hH0 : glZLinearEquiv H ![1, ω, ω'] = ![1, ω', ω''] := by
      ext i; fin_cases i <;>
        simp [H, modelSymDim2_val, glZLinearEquiv_apply, mulVec, dotProduct, Fin.sum_univ_three]
      linarith
    have hH1 : glZLinearEquiv H ![1, ω', ω''] = ![1, ω'', ω] := by
      ext i; fin_cases i <;>
        simp [H, modelSymDim2_val, glZLinearEquiv_apply, mulVec, dotProduct, Fin.sum_univ_three]
      linarith
    have hH2 : glZLinearEquiv H ![1, ω'', ω] = ![1, ω, ω'] := by
      ext i; fin_cases i <;>
        simp [H, modelSymDim2_val, glZLinearEquiv_apply, mulVec, dotProduct, Fin.sum_univ_three]
      linarith
    let f : Fin 3 → Fin 3 := fun i ↦ if i = 0 then j else if i = j then m else 0
    have hperm_map : ∀ i : Fin 3,
        Submodule.map (glZLinearEquiv H).toLinearMap (l' i) = l' (f i) := fun i ↦ by
      by_cases hi0 : i = 0
      · subst hi0
        change Submodule.map (glZLinearEquiv H).toLinearMap (l' 0) = l' j
        rw [hl'0, hlj, Submodule.map_span, Set.image_singleton,
          show (glZLinearEquiv H).toLinearMap ![1, ω, ω'] = ![1, ω', ω''] from hH0]
      · by_cases hij : i = j
        · subst hij
          have hfi : f i = m := by simp [f, hi0]
          rw [hfi, hlj, hlm, Submodule.map_span, Set.image_singleton,
            show (glZLinearEquiv H).toLinearMap ![1, ω', ω''] = ![1, ω'', ω] from hH1]
        · have him : i = m := fin3_third hj0 hm0 hmj hi0 hij
          have hfi : f i = 0 := by simp [f, hi0, hij]
          rw [hfi, him, hlm, hl'0, Submodule.map_span, Set.image_singleton,
            show (glZLinearEquiv H).toLinearMap ![1, ω'', ω] = ![1, ω, ω'] from hH2]
    let permFn : Equiv.Perm (Fin 3) := Equiv.ofBijective f (fin3_perm_bij hj0 hm0 hmj)
    have hlf' : IsLineFrame l' := (isIrrationalFrame_iff.mp hl'.isIrrationalFrame).1
    have hH_symZ : H ∈ symZ l' :=
      (mem_symZ_iff_existsUnique_perm hl'.isIrrationalFrame H).mpr
        ⟨permFn, hperm_map, fun τ' hτ' ↦
          Equiv.Perm.ext fun i ↦ hlf'.injective ((hτ' i).symm.trans (hperm_map i))⟩
    have hperm_ne : permFn ≠ 1 := fun h1 ↦ by
      have h0 : permFn 0 = 0 := by rw [h1]; rfl
      exact hj0 (by simpa [permFn, f] using h0)
    have hH_pal : IsPalindromicSymmetry l' H := by
      rw [isPalindromicSymmetry_iff, symPerm_eq_of_map_eq (σ := permFn) hlf' hperm_map]
      exact ⟨hH_symZ, hperm_ne⟩
    have hH_prop : IsProperSymmetry l' H := by
      rw [isProperSymmetry_iff_exists_int_fixed hl' hH_pal]
      refine ⟨![3, r, r], fun h0 ↦ ?_, ?_⟩
      · exact absurd (congrFun h0 0) (by simp)
      · ext i; fin_cases i <;>
          simp [H, modelSymDim2_val, mulVec, dotProduct, Fin.sum_univ_three]
        ring
    refine ⟨X⁻¹ * H * X, ?_⟩
    have hprop := (isProperSymmetry_map_glZ_iff hl X (X⁻¹ * H * X)).mp
    rw [show X * (X⁻¹ * H * X) * X⁻¹ = H by group] at hprop
    exact hprop hH_prop

/-- Necessary and sufficient algebraic condition for a two-dimensional algebraic continued fraction
`CF(l₁, l₂, l₃) ∈ 𝔄₂` with `l₁ = ℝ ∙ (1, α, β)` to admit a proper cyclic symmetry. -/
theorem exists_properCyclicSymmetry_dim2_iff
    {l : Fin 3 → Submodule ℝ (Fin 3 → ℝ)} (hl : IsAlgebraicCF l)
    {α β : ℝ} (hl0 : l 0 = ℝ ∙ ![1, α, β]) :
    (∃ G : Matrix.GeneralLinearGroup (Fin 3) ℤ, IsProperCyclicSymmetry l G) ↔
      ∃ ω ω' ω'' : ℝ, (minpoly ℚ ω).degree = 3 ∧
        ω' ≠ ω ∧ ω'' ≠ ω ∧ ω'' ≠ ω' ∧
        Polynomial.aeval ω' (minpoly ℚ ω) = 0 ∧
        Polynomial.aeval ω'' (minpoly ℚ ω) = 0 ∧
        VecEquiv ![1, α, β] ![1, ω, ω'] ∧
        (Algebra.trace ℚ (IntermediateField.adjoin ℚ ({ω} : Set ℝ))
            ⟨ω, IntermediateField.subset_adjoin ℚ ({ω} : Set ℝ) rfl⟩ = 0 ∧ ω + ω' + ω'' = 0 ∨
         Algebra.trace ℚ (IntermediateField.adjoin ℚ ({ω} : Set ℝ))
            ⟨ω, IntermediateField.subset_adjoin ℚ ({ω} : Set ℝ) rfl⟩ = 1 ∧ ω + ω' + ω'' = 1) := by
  simp_rw [← isProperSymmetry_iff_isProperCyclicSymmetry_dim2 hl]
  exact exists_properSymmetry_dim2_iff hl hl0

/-- Whenever a two-dimensional algebraic continued fraction `CF(l₁, l₂, l₃) ∈ 𝔄₂` with
`l₁ = ℝ ∙ (1, α, β)` admits a proper symmetry, the cubic extension `ℚ(α, β)` is normal over `ℚ`. -/
theorem normal_adjoin_of_exists_properSymmetry_dim2
    {l : Fin 3 → Submodule ℝ (Fin 3 → ℝ)} (hl : IsAlgebraicCF l)
    {α β : ℝ} (hl0 : l 0 = ℝ ∙ ![1, α, β])
    (hex : ∃ G : Matrix.GeneralLinearGroup (Fin 3) ℤ, IsProperSymmetry l G) :
    Normal ℚ (IntermediateField.adjoin ℚ ({α, β} : Set ℝ)) := by
  rcases (exists_properSymmetry_dim2_iff hl hl0).mp hex with
    ⟨ω, ω', ω'', hdeg, hne1, hne2, hne3, hr1, hr2, hvec, htr⟩
  exact normal_adjoin_of_dim2_condition hdeg hne1 hne2 hne3 hr1 hr2 hvec htr

/-- Whenever a two-dimensional algebraic continued fraction `CF(l₁, l₂, l₃) ∈ 𝔄₂` with
`l₁ = ℝ ∙ (1, α, β)` admits a proper symmetry, the cubic extension `ℚ(α, β)` is Galois over `ℚ`. -/
theorem isGalois_adjoin_of_exists_properSymmetry_dim2
    {l : Fin 3 → Submodule ℝ (Fin 3 → ℝ)} (hl : IsAlgebraicCF l)
    {α β : ℝ} (hl0 : l 0 = ℝ ∙ ![1, α, β])
    (hex : ∃ G : Matrix.GeneralLinearGroup (Fin 3) ℤ, IsProperSymmetry l G) :
    IsGalois ℚ (IntermediateField.adjoin ℚ ({α, β} : Set ℝ)) := by
  rcases (exists_properSymmetry_dim2_iff hl hl0).mp hex with
    ⟨ω, ω', ω'', hdeg, hne1, hne2, hne3, hr1, hr2, hvec, htr⟩
  exact isGalois_adjoin_of_dim2_condition hdeg hne1 hne2 hne3 hr1 hr2 hvec htr

end Papers.arxiv_2212_04758
