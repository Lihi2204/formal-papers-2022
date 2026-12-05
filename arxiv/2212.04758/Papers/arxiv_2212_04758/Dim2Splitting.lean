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
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SplittingField.IsSplittingField
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2212_04758.Dim2NormalForm

/-!
# Cubic Splitting Fields and Galois Three-Cycle Orbits

This module proves the cubic factorization, trace sum, `GL_3(ℤ)`-invariance of `ℚ(ω, ω')`,
splitting-field, and Galois three-cycle orbit lemmas needed for Theorem 2 of I. A. Tlyustangelov,
*On symmetries of 3-dimensional algebraic continued fractions* (`arXiv:2212.04758v1`), verified
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_04758.minpoly_map_real_eq_cubic`
* `Papers.arxiv_2212_04758.trace_adjoin_eq_sum_dim2`
* `Papers.arxiv_2212_04758.adjoin_eq_of_vecEquiv_dim2`
* `Papers.arxiv_2212_04758.isSplittingField_of_dim2_condition`
* `Papers.arxiv_2212_04758.exists_dim2_galois_orbit`

## Source correspondence

* `main.tex` (`arXiv:2212.04758v1`):
  Section 2, Theorem 2 (, `main.tex:234-242`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_04758

open KleinPolyhedron Matrix IntermediateField Polynomial
open scoped IntermediateField Polynomial

/-- When `deg_ℚ(ω) = 3` and `ω, ω', ω'' ∈ ℝ` are three distinct roots of `minpoly ℚ ω`, the real
image of `minpoly ℚ ω` factors as `(X - ω)(X - ω')(X - ω'')`. -/
theorem minpoly_map_real_eq_cubic {ω ω' ω'' : ℝ} (hdeg : (minpoly ℚ ω).degree = 3)
    (hne1 : ω' ≠ ω) (hne2 : ω'' ≠ ω) (hne3 : ω'' ≠ ω')
    (hr1 : Polynomial.aeval ω' (minpoly ℚ ω) = 0)
    (hr2 : Polynomial.aeval ω'' (minpoly ℚ ω) = 0) :
    (minpoly ℚ ω).map (algebraMap ℚ ℝ) =
      (Polynomial.X - Polynomial.C ω) * (Polynomial.X - Polynomial.C ω') *
        (Polynomial.X - Polynomial.C ω'') := by
  have hdeg' : (minpoly ℚ ω).degree = ((3 : ℕ) : WithBot ℕ) := hdeg
  rcases isIntegral_and_natDegree_of_minpoly_degree (by decide) hdeg' with ⟨hint, hndeg⟩
  let Q : ℝ[X] := (minpoly ℚ ω).map (algebraMap ℚ ℝ)
  have hQ_monic : Q.Monic := (minpoly.monic hint).map (algebraMap ℚ ℝ)
  have hQ_deg : Q.natDegree = 3 := ((minpoly.monic hint).natDegree_map (algebraMap ℚ ℝ)).trans hndeg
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
    have hev : Q.eval ω'' = 0 := by rw [Polynomial.eval_map, ← Polynomial.aeval_def]; exact hr2
    rw [hQR₁, hR₁R₂, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C] at hev
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hev).resolve_left (sub_ne_zero.mpr hne2))).resolve_left
      (sub_ne_zero.mpr hne3)
  rcases Polynomial.dvd_iff_isRoot.mpr hR₂_root with ⟨S, hR₂S⟩
  let F : ℝ[X] := (Polynomial.X - Polynomial.C ω) * (Polynomial.X - Polynomial.C ω') *
    (Polynomial.X - Polynomial.C ω'')
  have hF_dvd : F ∣ Q := ⟨S, by dsimp only [F]; rw [hQR₁, hR₁R₂, hR₂S]; ring⟩
  have hF_monic : F.Monic :=
    ((Polynomial.monic_X_sub_C ω).mul (Polynomial.monic_X_sub_C ω')).mul
      (Polynomial.monic_X_sub_C ω'')
  have hF_deg : F.natDegree = 3 := by
    dsimp only [F]
    rw [((Polynomial.monic_X_sub_C ω).mul (Polynomial.monic_X_sub_C ω')).natDegree_mul
      (Polynomial.monic_X_sub_C ω''), (Polynomial.monic_X_sub_C ω).natDegree_mul
      (Polynomial.monic_X_sub_C ω'), Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C,
      Polynomial.natDegree_X_sub_C]
  change Q = F
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hF_monic hQ_monic hF_dvd
    (by rw [hQ_deg, hF_deg])

/-- For a cubic number `ω` with distinct conjugates `ω, ω', ω''`, `Tr_{ℚ(ω)/ℚ}(ω) = ω + ω' + ω''`.
-/
theorem trace_adjoin_eq_sum_dim2 {ω ω' ω'' : ℝ} (hdeg : (minpoly ℚ ω).degree = 3)
    (hne1 : ω' ≠ ω) (hne2 : ω'' ≠ ω) (hne3 : ω'' ≠ ω')
    (hr1 : Polynomial.aeval ω' (minpoly ℚ ω) = 0)
    (hr2 : Polynomial.aeval ω'' (minpoly ℚ ω) = 0) :
    ((Algebra.trace ℚ (IntermediateField.adjoin ℚ ({ω} : Set ℝ))
      ⟨ω, IntermediateField.subset_adjoin ℚ ({ω} : Set ℝ) rfl⟩ : ℚ) : ℝ) = ω + ω' + ω'' := by
  have hdeg' : (minpoly ℚ ω).degree = ((3 : ℕ) : WithBot ℕ) := hdeg
  rw [trace_adjoin_singleton_eq_neg_coeff (by decide) hdeg']
  have hQF := minpoly_map_real_eq_cubic hdeg hne1 hne2 hne3 hr1 hr2
  have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 2) hQF
  have hF_exp : (Polynomial.X - Polynomial.C ω) * (Polynomial.X - Polynomial.C ω') *
      (Polynomial.X - Polynomial.C ω'') =
      Polynomial.X ^ 3 - Polynomial.C (ω + ω' + ω'') * Polynomial.X ^ 2 +
        Polynomial.C (ω * ω' + ω * ω'' + ω' * ω'') * Polynomial.X -
        Polynomial.C (ω * ω' * ω'') := by
    simp only [map_add, map_mul]; ring
  rw [hF_exp, show ((minpoly ℚ ω).map (algebraMap ℚ ℝ)).coeff 2 =
    ((minpoly ℚ ω).coeff 2 : ℝ) by simp] at hc
  have hcoeff2 : (Polynomial.X ^ 3 - Polynomial.C (ω + ω' + ω'') * Polynomial.X ^ 2 +
      Polynomial.C (ω * ω' + ω * ω'' + ω' * ω'') * Polynomial.X -
      Polynomial.C (ω * ω' * ω'') : ℝ[X]).coeff 2 = -(ω + ω' + ω'') := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    norm_num
  rw [hcoeff2] at hc
  change ((-((minpoly ℚ ω).coeff 2) : ℚ) : ℝ) = ω + ω' + ω''
  push_cast; linarith

/-- Projective `GL_3(ℤ)`-equivalence `![1, a₁, b₁] ∼ ![1, a₂, b₂]` preserves `ℚ(aᵢ, bᵢ)`. -/
theorem adjoin_eq_of_vecEquiv_dim2 {a₁ b₁ a₂ b₂ : ℝ}
    (h : VecEquiv ![1, a₁, b₁] ![1, a₂, b₂]) :
    IntermediateField.adjoin ℚ ({a₁, b₁} : Set ℝ) =
      IntermediateField.adjoin ℚ ({a₂, b₂} : Set ℝ) := by
  have hle : ∀ u₁ v₁ u₂ v₂ : ℝ, VecEquiv ![1, u₁, v₁] ![1, u₂, v₂] →
      IntermediateField.adjoin ℚ ({u₂, v₂} : Set ℝ) ≤
        IntermediateField.adjoin ℚ ({u₁, v₁} : Set ℝ) := fun u₁ v₁ u₂ v₂ huv ↦ by
    let K₁ := IntermediateField.adjoin ℚ ({u₁, v₁} : Set ℝ)
    let w₁ : Fin 3 → ℝ := ![1, u₁, v₁]
    let w₂ : Fin 3 → ℝ := ![1, u₂, v₂]
    have hw₁ : ∀ c : Fin 3, w₁ c ∈ K₁ := fun c ↦ by
      fin_cases c
      · exact K₁.one_mem
      · exact subset_adjoin ℚ _ (by simp [w₁])
      · exact subset_adjoin ℚ _ (by simp [w₁])
    rcases (vecEquiv_def w₁ w₂).mp huv with ⟨X, μ, hμ, hX⟩
    have hμw : ∀ r : Fin 3, μ * w₂ r ∈ K₁ := fun r ↦ by
      have hr : ∑ c : Fin 3, (X.1 r c : ℝ) * w₁ c = μ * w₂ r := by
        simpa [glZLinearEquiv_apply, mulVec, dotProduct] using congrFun hX r
      rw [← hr]
      exact K₁.sum_mem fun c _ ↦ K₁.mul_mem (K₁.intCast_mem _) (hw₁ c)
    have hμK : μ ∈ K₁ := by simpa [w₂] using hμw 0
    have hw₂ : ∀ r : Fin 3, w₂ r ∈ K₁ := fun r ↦ by
      have hm := K₁.mul_mem (K₁.inv_mem hμK) (hμw r)
      rwa [inv_mul_cancel_left₀ hμ] at hm
    rw [adjoin_le_iff]
    rintro x (rfl | rfl)
    · exact hw₂ 1
    · exact hw₂ 2
  exact le_antisymm (hle _ _ _ _ h.symm) (hle _ _ _ _ h)

/-- Under the cubic trace condition of Theorem 2, `ℚ(ω, ω')` is a splitting field of `minpoly ℚ ω`
over `ℚ`. -/
theorem isSplittingField_of_dim2_condition
    {ω ω' ω'' : ℝ} (hdeg : (minpoly ℚ ω).degree = 3)
    (hne1 : ω' ≠ ω) (hne2 : ω'' ≠ ω) (hne3 : ω'' ≠ ω')
    (hr1 : Polynomial.aeval ω' (minpoly ℚ ω) = 0)
    (hr2 : Polynomial.aeval ω'' (minpoly ℚ ω) = 0)
    (htr : Algebra.trace ℚ (IntermediateField.adjoin ℚ ({ω} : Set ℝ))
        ⟨ω, IntermediateField.subset_adjoin ℚ ({ω} : Set ℝ) rfl⟩ = 0 ∧ ω + ω' + ω'' = 0 ∨
      Algebra.trace ℚ (IntermediateField.adjoin ℚ ({ω} : Set ℝ))
        ⟨ω, IntermediateField.subset_adjoin ℚ ({ω} : Set ℝ) rfl⟩ = 1 ∧ ω + ω' + ω'' = 1) :
    IsSplittingField ℚ (IntermediateField.adjoin ℚ ({ω, ω'} : Set ℝ)) (minpoly ℚ ω) := by
  let K' : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ ({ω, ω'} : Set ℝ)
  have hdeg' : (minpoly ℚ ω).degree = ((3 : ℕ) : WithBot ℕ) := hdeg
  rcases isIntegral_and_natDegree_of_minpoly_degree (by decide) hdeg' with ⟨hint, _⟩
  have hint' : IsIntegral ℚ ω' := ⟨minpoly ℚ ω, minpoly.monic hint, hr1⟩
  have hFD' : FiniteDimensional ℚ K' := IntermediateField.finiteDimensional_adjoin_pair hint hint'
  have hAlg' : Algebra.IsAlgebraic ℚ K' := Algebra.IsAlgebraic.of_finite ℚ K'
  have hωK' : ω ∈ K' := subset_adjoin ℚ _ (by simp)
  have hω'K' : ω' ∈ K' := subset_adjoin ℚ _ (by simp)
  have hω''K' : ω'' ∈ K' := by
    rcases htr with ⟨_, hs⟩ | ⟨_, hs⟩
    · have h_eq : ω'' = -ω - ω' := by linarith
      rw [h_eq]; exact K'.sub_mem (K'.neg_mem hωK') hω'K'
    · have h_eq : ω'' = 1 - ω - ω' := by linarith
      rw [h_eq]; exact K'.sub_mem (K'.sub_mem K'.one_mem hωK') hω'K'
  let ωK : K' := ⟨ω, hωK'⟩
  let ω'K : K' := ⟨ω', hω'K'⟩
  let ω''K : K' := ⟨ω'', hω''K'⟩
  have hsplits : Polynomial.Splits ((minpoly ℚ ω).map (algebraMap ℚ K')) := by
    have hfac : (minpoly ℚ ω).map (algebraMap ℚ K') =
        (Polynomial.X - Polynomial.C ωK) * (Polynomial.X - Polynomial.C ω'K) *
          (Polynomial.X - Polynomial.C ω''K) := by
      apply Polynomial.map_injective K'.val.toRingHom K'.val.injective
      have hcomp : K'.val.toRingHom.comp (algebraMap ℚ K') = algebraMap ℚ ℝ :=
        RingHom.ext fun q ↦ K'.val.commutes q
      rw [Polynomial.map_map, hcomp]
      simpa [map_mul, map_sub, Polynomial.map_X, Polynomial.map_C] using
        minpoly_map_real_eq_cubic hdeg hne1 hne2 hne3 hr1 hr2
    rw [hfac]
    exact ((Polynomial.Splits.X_sub_C ωK).mul (Polynomial.Splits.X_sub_C ω'K)).mul
      (Polynomial.Splits.X_sub_C ω''K)
  have hadjoin : Algebra.adjoin ℚ ((minpoly ℚ ω).rootSet K') = ⊤ := by
    have htop : IntermediateField.adjoin ℚ ({ωK, ω'K} : Set K') = ⊤ := by
      rw [eq_top_iff]; rintro ⟨x, hx⟩ _
      have hx' : x ∈ IntermediateField.map K'.val
          (IntermediateField.adjoin ℚ ({ωK, ω'K} : Set K')) := by
        rw [IntermediateField.adjoin_map, Set.image_pair]
        exact hx
      rcases hx' with ⟨y, hy, hyx⟩
      exact (Subtype.ext hyx : y = ⟨x, hx⟩) ▸ hy
    have hsub : ({ωK, ω'K} : Set K') ⊆ (minpoly ℚ ω).rootSet K' := by
      rintro z (rfl | rfl)
      · rw [Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hint)]
        change Polynomial.aeval ωK (minpoly ℚ ω) = 0
        have hval : K'.val (Polynomial.aeval ωK (minpoly ℚ ω)) = 0 := by
          rw [← Polynomial.aeval_algHom_apply]
          exact minpoly.aeval ℚ ω
        exact K'.val.injective (hval.trans (map_zero K'.val).symm)
      · rw [Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hint)]
        change Polynomial.aeval ω'K (minpoly ℚ ω) = 0
        have hval : K'.val (Polynomial.aeval ω'K (minpoly ℚ ω)) = 0 := by
          rw [← Polynomial.aeval_algHom_apply]
          exact hr1
        exact K'.val.injective (hval.trans (map_zero K'.val).symm)
    rw [eq_top_iff, ← IntermediateField.top_toSubalgebra, ← htop,
      IntermediateField.adjoin_toSubalgebra]
    exact Algebra.adjoin_mono hsub
  exact ⟨hsplits, hadjoin⟩

/-- On the cubic splitting field `K = ℚ(ω, ω')` with real embedding enumeration `σ`, there exist
distinct nonzero indices `j, m : Fin 3` such that `σ j` sends `(ω, ω') ↦ (ω', ω'')` and `σ m`
sends `(ω, ω') ↦ (ω'', ω)`. -/
theorem exists_dim2_galois_orbit
    {ω ω' ω'' : ℝ} (hdeg : (minpoly ℚ ω).degree = 3)
    (hne1 : ω' ≠ ω) (hne2 : ω'' ≠ ω) (hne3 : ω'' ≠ ω')
    (hr1 : Polynomial.aeval ω' (minpoly ℚ ω) = 0)
    (hr2 : Polynomial.aeval ω'' (minpoly ℚ ω) = 0)
    (htr : Algebra.trace ℚ (IntermediateField.adjoin ℚ ({ω} : Set ℝ))
        ⟨ω, IntermediateField.subset_adjoin ℚ ({ω} : Set ℝ) rfl⟩ = 0 ∧ ω + ω' + ω'' = 0 ∨
      Algebra.trace ℚ (IntermediateField.adjoin ℚ ({ω} : Set ℝ))
        ⟨ω, IntermediateField.subset_adjoin ℚ ({ω} : Set ℝ) rfl⟩ = 1 ∧ ω + ω' + ω'' = 1)
    {σ : Fin 3 → (IntermediateField.adjoin ℚ ({ω, ω'} : Set ℝ) →+* ℝ)}
    (hσ_bij : Function.Bijective σ)
    (hσ0 : σ 0 = (IntermediateField.adjoin ℚ ({ω, ω'} : Set ℝ)).val.toRingHom)
    (hK_fin : Module.finrank ℚ (IntermediateField.adjoin ℚ ({ω, ω'} : Set ℝ)) = 3) :
    let K := IntermediateField.adjoin ℚ ({ω, ω'} : Set ℝ)
    let ωK : K := ⟨ω, subset_adjoin ℚ _ (by simp)⟩
    let ω'K : K := ⟨ω', subset_adjoin ℚ _ (by simp)⟩
    ∃ j m : Fin 3, j ≠ 0 ∧ m ≠ 0 ∧ m ≠ j ∧
      σ j ωK = ω' ∧ σ j ω'K = ω'' ∧ σ m ωK = ω'' ∧ σ m ω'K = ω := by
  dsimp only
  let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ ({ω, ω'} : Set ℝ)
  let ωK : K := ⟨ω, subset_adjoin ℚ _ (by simp)⟩
  let ω'K : K := ⟨ω', subset_adjoin ℚ _ (by simp)⟩
  have hSF := isSplittingField_of_dim2_condition hdeg hne1 hne2 hne3 hr1 hr2 htr
  have hnorm : Normal ℚ K := Normal.of_isSplittingField (minpoly ℚ ω)
  have hFD : FiniteDimensional ℚ K := Polynomial.IsSplittingField.finiteDimensional K (minpoly ℚ ω)
  have hdeg' : (minpoly ℚ ω).degree = ((3 : ℕ) : WithBot ℕ) := hdeg
  rcases isIntegral_and_natDegree_of_minpoly_degree (by decide) hdeg' with ⟨hint, hndeg⟩
  have hgal : IsGalois ℚ K :=
    IsGalois.of_separable_splitting_field (minpoly.irreducible hint).separable
  have hω_top : IntermediateField.adjoin ℚ ({ωK} : Set K) = ⊤ := by
    apply IntermediateField.eq_of_le_of_finrank_eq le_top
    have hmin_eq : minpoly ℚ ωK = minpoly ℚ ω :=
      (minpoly.algHom_eq K.val K.val.injective ωK).symm
    have hintK : IsIntegral ℚ ωK := Algebra.IsIntegral.isIntegral ωK
    rw [IntermediateField.adjoin.finrank hintK, hmin_eq, hndeg,
      IntermediateField.topEquiv.toLinearEquiv.finrank_eq, hK_fin]
  have hσ_inj_ω : ∀ j k : Fin 3, σ j ωK = σ k ωK → j = k := fun j k heq ↦ by
    apply hσ_bij.1
    have halg : (σ j).toRatAlgHom = (σ k).toRatAlgHom := by
      have hadj : Algebra.adjoin ℚ ({ωK} : Set K) = ⊤ := by
        rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
          (Algebra.IsAlgebraic.isAlgebraic ωK), hω_top]; rfl
      have hle := Algebra.adjoin_le (Set.singleton_subset_iff.mpr
        (show ωK ∈ AlgHom.equalizer (σ j).toRatAlgHom (σ k).toRatAlgHom from heq))
      rw [hadj] at hle
      exact AlgHom.ext fun z ↦ hle Algebra.mem_top
    exact RingHom.ext fun z ↦ AlgHom.congr_fun halg z
  have hσ_roots : ∀ k : Fin 3, σ k ωK = ω ∨ σ k ωK = ω' ∨ σ k ωK = ω'' := fun k ↦ by
    have hev : ((minpoly ℚ ω).map (algebraMap ℚ ℝ)).eval (σ k ωK) = 0 := by
      change ((minpoly ℚ (K.val ωK)).map (algebraMap ℚ ℝ)).eval (σ k ωK) = 0
      rw [minpoly.algHom_eq K.val K.val.injective ωK, Polynomial.eval_map, ← Polynomial.aeval_def]
      change Polynomial.aeval ((σ k).toRatAlgHom ωK) (minpoly ℚ ωK) = 0
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    rw [minpoly_map_real_eq_cubic hdeg hne1 hne2 hne3 hr1 hr2] at hev
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      mul_eq_zero, sub_eq_zero] at hev
    rcases hev with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hσ_surj_ω : ∃ j : Fin 3, σ j ωK = ω' := by
    have h10 : σ 1 ωK ≠ ω := fun h ↦ by
      have h0 : σ 0 ωK = ω := by simp [hσ0, ωK]
      exact absurd (hσ_inj_ω 1 0 (h.trans h0.symm)) (by decide)
    have h20 : σ 2 ωK ≠ ω := fun h ↦ by
      have h0 : σ 0 ωK = ω := by simp [hσ0, ωK]
      exact absurd (hσ_inj_ω 2 0 (h.trans h0.symm)) (by decide)
    have h12 : σ 1 ωK ≠ σ 2 ωK := fun h ↦ absurd (hσ_inj_ω 1 2 h) (by decide)
    rcases hσ_roots 1 with h | h | h
    · exact absurd h h10
    · exact ⟨1, h⟩
    · rcases hσ_roots 2 with h' | h' | h'
      · exact absurd h' h20
      · exact ⟨2, h'⟩
      · exact absurd (h.trans h'.symm) h12
  obtain ⟨j, hj⟩ := hσ_surj_ω
  have hj_mem : ∀ x : K, σ j x ∈ K := fun x ↦ by
    have hm : (σ j).toRatAlgHom x ∈ (σ j).toRatAlgHom.fieldRange := ⟨x, rfl⟩
    rwa [AlgHom.fieldRange_of_normal] at hm
  let τHom : K →ₐ[ℚ] K := (σ j).toRatAlgHom.codRestrict K.toSubalgebra hj_mem
  let τ : K ≃ₐ[ℚ] K := AlgEquiv.ofBijective τHom
    ⟨τHom.toRingHom.injective,
      (LinearMap.injective_iff_surjective (f := τHom.toLinearMap)).mp τHom.toRingHom.injective⟩
  have hτ_val : ∀ x : K, (τ x : ℝ) = σ j x := fun _ ↦ rfl
  have hτ_ne1 : τ ≠ 1 := fun h1 ↦ hne1 (by
    have := congrArg (fun e : K ≃ₐ[ℚ] K ↦ (e ωK : ℝ)) h1
    simpa [hτ_val, hj] using this)
  have hord_τ : orderOf τ = 3 := by
    let instF : Fintype (K ≃ₐ[ℚ] K) := Fintype.ofFinite (K ≃ₐ[ℚ] K)
    have hdvd : orderOf τ ∣ @Fintype.card (K ≃ₐ[ℚ] K) instF :=
      @orderOf_dvd_card _ _ instF τ
    rw [← @Nat.card_eq_fintype_card (K ≃ₐ[ℚ] K) instF, IsGalois.card_aut_eq_finrank,
      hK_fin] at hdvd
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdvd with h1 | h3
    · exact absurd (orderOf_eq_one_iff.mp h1) hτ_ne1
    · exact h3
  have hτ_pow3 : τ ^ 3 = 1 := hord_τ ▸ pow_orderOf_eq_one τ
  have hτ_sq_ne : τ ^ 2 ≠ 1 := fun h2 ↦ by
    have hd := orderOf_dvd_iff_pow_eq_one.mpr h2
    rw [hord_τ] at hd; revert hd; decide
  have hω'K_eq : τ ωK = ω'K := Subtype.ext (by simpa [hτ_val] using hj)
  have hτ_ω'K : (τ ω'K : ℝ) = ω'' := by
    have hτ_root : (τ ω'K : ℝ) = ω ∨ (τ ω'K : ℝ) = ω' ∨ (τ ω'K : ℝ) = ω'' := by
      have hev : ((minpoly ℚ ω).map (algebraMap ℚ ℝ)).eval (τ ω'K : ℝ) = 0 := by
        rw [Polynomial.eval_map, ← Polynomial.aeval_def,
          show (τ ω'K : ℝ) = (K.val.comp τ.toAlgHom) ω'K from rfl,
          Polynomial.aeval_algHom_apply]
        have h1 : Polynomial.aeval ω'K (minpoly ℚ ω) = 0 := by
          apply K.val.injective
          change K.val (Polynomial.aeval ω'K (minpoly ℚ ω)) = K.val 0
          rw [map_zero, ← Polynomial.aeval_algHom_apply K.val ω'K (minpoly ℚ ω)]
          exact hr1
        rw [h1, map_zero]
      rw [minpoly_map_real_eq_cubic hdeg hne1 hne2 hne3 hr1 hr2] at hev
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        mul_eq_zero, sub_eq_zero] at hev
      rcases hev with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hne_ω : (τ ω'K : ℝ) ≠ ω := fun h ↦ hτ_sq_ne <| by
      have h2ω : (τ ^ 2) ωK = ωK := by
        rw [sq]; exact (congrArg τ hω'K_eq).trans (Subtype.ext h)
      have halg : ((τ ^ 2 : K ≃ₐ[ℚ] K) : K →ₐ[ℚ] K) = AlgHom.id ℚ K := by
        have hadj : Algebra.adjoin ℚ ({ωK} : Set K) = ⊤ := by
          rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
            (Algebra.IsAlgebraic.isAlgebraic ωK), hω_top]; rfl
        have hle := Algebra.adjoin_le (Set.singleton_subset_iff.mpr
          (show ωK ∈ AlgHom.equalizer ((τ ^ 2 : K ≃ₐ[ℚ] K) : K →ₐ[ℚ] K) (AlgHom.id ℚ K) from h2ω))
        rw [hadj] at hle
        exact AlgHom.ext fun z ↦ hle Algebra.mem_top
      exact AlgEquiv.ext fun z ↦ AlgHom.congr_fun halg z
    have hne_ω' : (τ ω'K : ℝ) ≠ ω' := fun h ↦ hne1 <| by
      have heq : τ ω'K = τ ωK := Subtype.ext (h.trans hj.symm)
      exact congrArg Subtype.val (τ.injective heq)
    rcases hτ_root with h | h | h
    · exact absurd h hne_ω
    · exact absurd h hne_ω'
    · exact h
  obtain ⟨m, hm⟩ := hσ_bij.2 (K.val.toRingHom.comp (τ ^ 2).toAlgHom.toRingHom)
  have hm0 : m ≠ 0 := fun h0 ↦ hτ_sq_ne <| by
    subst h0
    have hring : K.val.toRingHom.comp (τ ^ 2).toAlgHom.toRingHom = K.val.toRingHom :=
      hm.symm.trans hσ0
    ext x; exact RingHom.congr_fun hring x
  have hmj : m ≠ j := fun hmj ↦ hτ_ne1 <| by
    subst hmj
    have hring : K.val.toRingHom.comp (τ ^ 2).toAlgHom.toRingHom =
        K.val.toRingHom.comp τ.toAlgHom.toRingHom := by
      rw [← hm]; ext x; exact (hτ_val x).symm
    have h21 : τ ^ 2 = τ := AlgEquiv.ext fun x ↦ Subtype.ext (RingHom.congr_fun hring x)
    exact mul_left_cancel (by simpa [sq] using h21 : τ * τ = τ * 1)
  have hj0 : j ≠ 0 := fun hj0 ↦ hne1 (by
    have h0 : σ 0 ωK = ω := by simp [hσ0, ωK]
    rw [hj0, h0] at hj; exact hj.symm)
  have hσm : ∀ x : K, σ m x = ((τ ^ 2) x : ℝ) := fun x ↦ RingHom.congr_fun hm x
  have hm_ω : σ m ωK = ω'' := by
    rw [hσm, sq, AlgEquiv.mul_apply, hω'K_eq, hτ_ω'K]
  have hm_ω' : σ m ω'K = ω := by
    have hcube : τ (τ (τ ωK)) = ωK := by
      change (τ ^ 3) ωK = ωK; rw [hτ_pow3]; rfl
    rw [hω'K_eq] at hcube
    rw [hσm, sq, AlgEquiv.mul_apply]
    exact congrArg Subtype.val hcube
  exact ⟨j, m, hj0, hm0, hmj, hj, hτ_ω'K, hm_ω, hm_ω'⟩

end Papers.arxiv_2212_04758
