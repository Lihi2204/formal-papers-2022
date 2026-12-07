module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wayne A. Johnson, "Exponential Hilbert series
and hierarchical log-linear models", arXiv:2211.03765 (v2), https://arxiv.org/abs/2211.03765v2.
Original paper copyright (c) 2022 Wayne A. Johnson, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2211_03765.ExponentialHilbertSeries

import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Real-Analytic Evaluation of Exponential Hilbert Series

This module formalizes the real-analytic evaluation, unconditional summability, and closed-form
exponential identities for the coarse and fine exponential Hilbert series of finite abstract
simplicial complexes from Sections 3–4 of Wayne A. Johnson's *Exponential Hilbert series and
hierarchical log-linear models* (`arXiv:2211.03765v2`):

1. **Coarse real evaluation**: `evalCoarseExpHilbertSeries` evaluates the multivariate Taylor
   series of `coarseExpHilbertSeries ℝ Γ` at `x : ι → ℝ`, establishing unconditional convergence
   (`hasSum_coarseExpHilbertSeries`, `summable_coarseExpHilbertSeries`) and the face-sum formula
   `evalCoarseExpHilbertSeries_eq_sum_faces`.
2. **Fine real evaluation**: `evalFineExpHilbertSeries` evaluates the univariate Taylor series of
   `fineExpHilbertSeries ℝ Γ` at `t : ℝ`, establishing unconditional convergence
   (`hasSum_fineExpHilbertSeries`, `summable_fineExpHilbertSeries`), the `e`-vector polynomial
   identity `evalFineExpHilbertSeries_eq_sum_eCoeff`, face-sum and face-dimension formulas
   (`evalFineExpHilbertSeries_eq_sum_faces`, `evalFineExpHilbertSeries_eq_sum_faceDim`), agreement
   with constant-vector coarse evaluation (`evalFineExpHilbertSeries_eq_evalCoarse_const`), and
   logarithmic evaluation `evalFineExpHilbertSeries_log_eq_sum_eCoeff`.

## Main declarations

- `Papers.arxiv_2211_03765.evalCoarseExpHilbertSeries`,
  `Papers.arxiv_2211_03765.evalCoarseExpHilbertSeries_def`,
  `Papers.arxiv_2211_03765.hasSum_coarseExpHilbertSeries`,
  `Papers.arxiv_2211_03765.summable_coarseExpHilbertSeries`,
  `Papers.arxiv_2211_03765.evalCoarseExpHilbertSeries_eq_sum_faces`.
- `Papers.arxiv_2211_03765.evalFineExpHilbertSeries`,
  `Papers.arxiv_2211_03765.evalFineExpHilbertSeries_def`,
  `Papers.arxiv_2211_03765.hasSum_fineExpHilbertSeries`,
  `Papers.arxiv_2211_03765.evalFineExpHilbertSeries_eq_sum_eCoeff`,
  `Papers.arxiv_2211_03765.evalFineExpHilbertSeries_eq_sum_faces`,
  `Papers.arxiv_2211_03765.evalFineExpHilbertSeries_eq_sum_faceDim`,
  `Papers.arxiv_2211_03765.evalFineExpHilbertSeries_eq_evalCoarse_const`,
  `Papers.arxiv_2211_03765.evalFineExpHilbertSeries_log_eq_sum_eCoeff`,
  `Papers.arxiv_2211_03765.summable_fineExpHilbertSeries`.

## Source correspondence

- `arXiv:2211.03765v2`, Section 3 (real-analytic coarse and fine exponential Hilbert series):
  `evalCoarseExpHilbertSeries`, `hasSum_coarseExpHilbertSeries`,
  `summable_coarseExpHilbertSeries`, `evalCoarseExpHilbertSeries_eq_sum_faces`,
  `evalFineExpHilbertSeries`, `hasSum_fineExpHilbertSeries`, `summable_fineExpHilbertSeries`,
  `evalFineExpHilbertSeries_eq_sum_eCoeff`, `evalFineExpHilbertSeries_eq_sum_faces`,
  `evalFineExpHilbertSeries_eq_sum_faceDim`, `evalFineExpHilbertSeries_eq_evalCoarse_const`.
- `arXiv:2211.03765v2`, Section 4 (logarithmic evaluation at positive integer state counts):
  `evalFineExpHilbertSeries_log_eq_sum_eCoeff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_03765

open AbstractSimplicialComplex

section AnalyticHelpers
variable {ι : Type*}

private noncomputable def singleExpTerm (y : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else y ^ n / (n.factorial : ℝ)

private theorem hasSum_singleExpTerm (y : ℝ) : HasSum (singleExpTerm y) (Real.exp y - 1) := by
  have hexp : HasSum (fun n : ℕ ↦ y ^ n / (n.factorial : ℝ)) (Real.exp y) :=
    Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp y
  refine (hexp.sub (hasSum_ite_eq 0 (1 : ℝ))).congr_fun fun n ↦ ?_
  by_cases hn : n = 0 <;> simp [singleExpTerm, hn]

private noncomputable def faceExpTerm [DecidableEq ι] (F : Finset ι) (x : ι → ℝ)
    (a : ι →₀ ℕ) : ℝ :=
  if a.support = F then ∏ i ∈ F, (x i ^ a i / ((a i).factorial : ℝ)) else 0

private theorem norm_faceExpTerm [DecidableEq ι] (F : Finset ι) (x : ι → ℝ) (a : ι →₀ ℕ) :
    ‖faceExpTerm F x a‖ = faceExpTerm F (fun i ↦ |x i|) a := by
  by_cases ha : a.support = F
  · simp only [faceExpTerm, ite_eq_left_iff.mpr fun h ↦ absurd ha h,
      Real.norm_eq_abs, Finset.abs_prod, abs_div, abs_pow]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [Nat.abs_cast]
  · simp [faceExpTerm, ite_eq_right_iff.mpr fun h ↦ absurd h ha]

private theorem hasSum_faceExpTerm [DecidableEq ι] (F : Finset ι) (x : ι → ℝ) :
    HasSum (faceExpTerm F x) (∏ f ∈ F, (Real.exp (x f) - 1)) := by
  induction F using Finset.induction generalizing x with
  | empty =>
    rw [Finset.prod_empty, show faceExpTerm ∅ x = fun a : ι →₀ ℕ ↦ if a = 0 then (1 : ℝ) else 0 by
      ext a; simp [faceExpTerm, Finsupp.support_eq_empty]]
    exact hasSum_ite_eq 0 1
  | insert v s hv ih =>
    rw [Finset.prod_insert hv]
    have hv_norm : Summable (fun n : ℕ ↦ ‖singleExpTerm (x v) n‖) := by
      have hn : ∀ n, ‖singleExpTerm (x v) n‖ = singleExpTerm |x v| n := fun n ↦ by
        by_cases h0 : n = 0 <;> simp [singleExpTerm, h0, Real.norm_eq_abs]
      simp_rw [hn]; exact (hasSum_singleExpTerm |x v|).summable
    have hs_norm : Summable (fun c : ι →₀ ℕ ↦ ‖faceExpTerm s x c‖) := by
      simp_rw [norm_faceExpTerm]; exact (ih (fun i ↦ |x i|)).summable
    have hprod : HasSum (fun p : ℕ × (ι →₀ ℕ) ↦ singleExpTerm (x v) p.1 * faceExpTerm s x p.2)
        ((Real.exp (x v) - 1) * ∏ f ∈ s, (Real.exp (x f) - 1)) :=
      (hasSum_singleExpTerm (x v)).mul (ih x) (summable_mul_of_summable_norm hv_norm hs_norm)
    let S₁ : Set (ℕ × (ι →₀ ℕ)) := {p | p.1 ≠ 0 ∧ p.2.support = s}
    let S₂ : Set (ι →₀ ℕ) := {a | a.support = insert v s}
    have hsub1 : Function.support
        (fun p : ℕ × (ι →₀ ℕ) ↦ singleExpTerm (x v) p.1 * faceExpTerm s x p.2) ⊆ S₁ := by
      intro p hp; rw [Function.mem_support] at hp
      refine ⟨fun h0 ↦ hp (by simp [singleExpTerm, h0]), ?_⟩
      by_contra hns; exact hp (by rw [faceExpTerm, ite_eq_right_iff.mpr fun h ↦ absurd h hns,
        mul_zero])
    have hsub2 : Function.support (faceExpTerm (insert v s) x) ⊆ S₂ := by
      intro a ha; rw [Function.mem_support] at ha
      by_contra hns; have hns' : a.support ≠ insert v s := hns
      exact ha (by rw [faceExpTerm, ite_eq_right_iff.mpr fun h ↦ absurd h hns'])
    let e : S₁ ≃ S₂ :=
      { toFun := fun p ↦ ⟨Finsupp.single v p.1.1 + p.1.2, by
          change (Finsupp.single v p.1.1 + p.1.2).support = insert v s
          have hp1 : (Finsupp.single v p.1.1).support = {v} := Finsupp.support_single v p.2.1
          rw [Finsupp.support_add_eq, hp1, p.2.2, Finset.singleton_union]
          rw [hp1, p.2.2, Finset.disjoint_singleton_left]; exact hv⟩
        invFun := fun a ↦ ⟨(a.1 v, a.1 - Finsupp.single v (a.1 v)), by
          refine ⟨Finsupp.mem_support_iff.mp (a.2 ▸ Finset.mem_insert_self v s), ?_⟩
          ext j; dsimp only; rw [Finsupp.mem_support_iff, Finsupp.tsub_apply]
          by_cases hj : j = v; · subst hj; simp [hv]
          · rw [Finsupp.single_apply, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Ne.symm hj),
              Nat.sub_zero, ← Finsupp.mem_support_iff, a.2, Finset.mem_insert, or_iff_right hj]⟩
        left_inv := fun p ↦ by
          apply Subtype.ext; dsimp only
          have hp2v : p.1.2 v = 0 := Finsupp.notMem_support_iff.mp (p.2.2 ▸ hv)
          have h1 : (Finsupp.single v p.1.1 + p.1.2) v = p.1.1 := by simp [hp2v]
          refine Prod.ext h1 (Finsupp.ext fun j ↦ ?_)
          rw [h1]; simp only [Finsupp.tsub_apply, Finsupp.add_apply]; omega
        right_inv := fun a ↦ Subtype.ext <| Finsupp.ext fun j ↦ by
          simp only [Finsupp.add_apply, Finsupp.tsub_apply]
          by_cases hj : j = v; · subst hj; simp
          · rw [Finsupp.single_apply, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Ne.symm hj),
              zero_add, Nat.sub_zero] }
    rw [← hasSum_subtype_iff_of_support_subset hsub1] at hprod
    rw [← hasSum_subtype_iff_of_support_subset hsub2, ← e.hasSum_iff]
    refine hprod.congr_fun fun p ↦ ?_
    have hp2v : p.1.2 v = 0 := Finsupp.notMem_support_iff.mp (p.2.2 ▸ hv)
    have hesupp : (e p).1.support = insert v s := (e p).2
    simp only [Function.comp_apply, faceExpTerm, ite_eq_left_iff.mpr fun h ↦ absurd hesupp h,
      ite_eq_left_iff.mpr fun h ↦ absurd p.2.2 h, singleExpTerm,
      ite_eq_right_iff.mpr fun h ↦ absurd h p.2.1, Finset.prod_insert hv]
    congr 1; · simp [e, hp2v]
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjv : j ≠ v := fun h ↦ hv (h ▸ hj)
      have hej : (e p).1 j = p.1.2 j := by
        change (Finsupp.single v p.1.1 + p.1.2) j = p.1.2 j
        rw [Finsupp.add_apply, Finsupp.single_apply,
          ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Ne.symm hjv), zero_add]
      rw [hej]

end AnalyticHelpers

section AnalyticCoarse
variable {ι : Type*} [Fintype ι]

/-- Real analytic evaluation `E(Γ; x)` of the coarse exponential Hilbert series at `x : ι → ℝ`. -/
noncomputable def evalCoarseExpHilbertSeries (Γ : AbstractSimplicialComplex ι) (x : ι → ℝ) : ℝ :=
  ∑' a : ι →₀ ℕ, MvPowerSeries.coeff a (coarseExpHilbertSeries ℝ Γ) * ∏ i : ι, x i ^ a i

/-- Unfolding formula for `evalCoarseExpHilbertSeries`. -/
theorem evalCoarseExpHilbertSeries_def (Γ : AbstractSimplicialComplex ι) (x : ι → ℝ) :
    evalCoarseExpHilbertSeries Γ x = ∑' a : ι →₀ ℕ,
      MvPowerSeries.coeff a (coarseExpHilbertSeries ℝ Γ) * ∏ i : ι, x i ^ a i := by
  rfl

/-- The Taylor series of `coarseExpHilbertSeries ℝ Γ` at `x : ι → ℝ` has sum
`∑ F ∈ Γ.faceIdeal.ofSetLowerSet.facesFinset, ∏ f ∈ F, (Real.exp (x f) - 1)`. -/
theorem hasSum_coarseExpHilbertSeries (Γ : AbstractSimplicialComplex ι) (x : ι → ℝ) :
    HasSum
      (fun a : ι →₀ ℕ ↦ MvPowerSeries.coeff a (coarseExpHilbertSeries ℝ Γ) * ∏ i : ι, x i ^ a i)
      (∑ F ∈ Γ.faceIdeal.ofSetLowerSet.facesFinset, ∏ f ∈ F, (Real.exp (x f) - 1)) := by
  classical
  refine (hasSum_sum fun F (_ : F ∈ Γ.faceIdeal.ofSetLowerSet.facesFinset) ↦
    hasSum_faceExpTerm F x).congr_fun fun a ↦ ?_
  have hprod_eq : (∏ i : ι, x i ^ a i) = ∏ i ∈ a.support, x i ^ a i :=
    (Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by
      rw [Finsupp.notMem_support_iff.mp hi, pow_zero]).symm
  by_cases ha : (a.support : Set ι) ∈ Γ.faceIdeal
  · rw [Finset.sum_eq_single a.support]
    · rw [faceExpTerm, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        coeff_coarseExpHilbertSeries_of_mem ℝ ha, map_div₀, map_one,
        map_prod, hprod_eq, one_div_mul_eq_div, Finset.prod_div_distrib]; simp
    · exact fun _ _ hFa ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hFa.symm
    · exact fun hnot ↦
        absurd (LowerSet.mem_facesFinset.mpr (LowerSet.mem_ofSetLowerSet.mpr ha)) hnot
  · rw [coeff_coarseExpHilbertSeries_of_notMem ℝ ha, zero_mul, Finset.sum_eq_zero]
    intro F hF; refine ite_eq_right_iff.mpr fun hsupp ↦ absurd ?_ ha
    rw [hsupp]; exact LowerSet.mem_ofSetLowerSet.mp (LowerSet.mem_facesFinset.mp hF)

/-- Unconditional summability of the Taylor series defining `evalCoarseExpHilbertSeries Γ x`. -/
theorem summable_coarseExpHilbertSeries (Γ : AbstractSimplicialComplex ι) (x : ι → ℝ) :
    Summable (fun a : ι →₀ ℕ ↦
      MvPowerSeries.coeff a (coarseExpHilbertSeries ℝ Γ) * ∏ i : ι, x i ^ a i) :=
  (hasSum_coarseExpHilbertSeries Γ x).summable

/-- **Analytic coarse exponential Hilbert series face-sum theorem**:
`evalCoarseExpHilbertSeries Γ x = ∑_{F ∈ Γ} ∏_{f ∈ F} (Real.exp (x f) - 1)`. -/
theorem evalCoarseExpHilbertSeries_eq_sum_faces (Γ : AbstractSimplicialComplex ι) (x : ι → ℝ) :
    evalCoarseExpHilbertSeries Γ x =
      ∑ F ∈ Γ.faceIdeal.ofSetLowerSet.facesFinset, ∏ f ∈ F, (Real.exp (x f) - 1) :=
  (hasSum_coarseExpHilbertSeries Γ x).tsum_eq

end AnalyticCoarse

section AnalyticFineDefs
variable {ι : Type*}

/-- Real analytic evaluation `E(Γ; t)` of the fine exponential Hilbert series at `t : ℝ`. -/
noncomputable def evalFineExpHilbertSeries (Γ : AbstractSimplicialComplex ι) (t : ℝ) : ℝ :=
  ∑' n : ℕ, PowerSeries.coeff n (fineExpHilbertSeries ℝ Γ) * t ^ n

/-- Unfolding formula for `evalFineExpHilbertSeries`. -/
theorem evalFineExpHilbertSeries_def (Γ : AbstractSimplicialComplex ι) (t : ℝ) :
    evalFineExpHilbertSeries Γ t =
      ∑' n : ℕ, PowerSeries.coeff n (fineExpHilbertSeries ℝ Γ) * t ^ n := by
  rfl

end AnalyticFineDefs

section AnalyticFineFintype
variable {ι : Type*} [Fintype ι]

/-- The univariate Taylor series of `fineExpHilbertSeries ℝ Γ` at `t : ℝ` has sum
`∑ k ∈ Finset.range (Γ.maxFaceCard + 1), (Γ.eCoeff k : ℝ) * (Real.exp t) ^ k`. -/
theorem hasSum_fineExpHilbertSeries (Γ : AbstractSimplicialComplex ι) (t : ℝ) :
    HasSum (fun n : ℕ ↦ PowerSeries.coeff n (fineExpHilbertSeries ℝ Γ) * t ^ n)
      (∑ k ∈ Finset.range (Γ.maxFaceCard + 1), (Γ.eCoeff k : ℝ) * (Real.exp t) ^ k) := by
  refine (hasSum_sum fun k (_ : k ∈ Finset.range (Γ.maxFaceCard + 1)) ↦ by
    rw [← Real.exp_nat_mul]
    exact (Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp ((k : ℝ) * t)).mul_left
      (Γ.eCoeff k : ℝ)).congr_fun fun n ↦ ?_
  rw [fineExpHilbertSeries_eq_sum_eCoeff ℝ Γ, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show algebraMap ℤ (PowerSeries ℝ) (Γ.eCoeff k) = PowerSeries.C (Γ.eCoeff k : ℝ) by
      rw [eq_intCast, ← map_intCast (PowerSeries.C : ℝ →+* PowerSeries ℝ)],
    PowerSeries.coeff_C_mul, PowerSeries.exp_pow_eq_rescale_exp, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp, map_div₀, map_one, map_natCast]
  ring

/-- **Analytic `e`-vector expansion of the fine exponential Hilbert series**:
`evalFineExpHilbertSeries Γ t = ∑ k ∈ Finset.range (Γ.maxFaceCard + 1), E_k * (Real.exp t) ^ k`. -/
theorem evalFineExpHilbertSeries_eq_sum_eCoeff (Γ : AbstractSimplicialComplex ι) (t : ℝ) :
    evalFineExpHilbertSeries Γ t =
      ∑ k ∈ Finset.range (Γ.maxFaceCard + 1), (Γ.eCoeff k : ℝ) * (Real.exp t) ^ k :=
  (hasSum_fineExpHilbertSeries Γ t).tsum_eq

/-- **Analytic fine exponential Hilbert series face-sum theorem**:
`evalFineExpHilbertSeries Γ t = ∑ F ∈ Γ.faceIdeal.ofSetLowerSet.facesFinset, (Real.exp t - 1)^|F|`.
-/
theorem evalFineExpHilbertSeries_eq_sum_faces (Γ : AbstractSimplicialComplex ι) (t : ℝ) :
    evalFineExpHilbertSeries Γ t =
      ∑ F ∈ Γ.faceIdeal.ofSetLowerSet.facesFinset, (Real.exp t - 1) ^ F.card := by
  let ψ : Polynomial ℤ →+* ℝ := Polynomial.eval₂RingHom (Int.castRingHom ℝ) (Real.exp t)
  have hψX : ψ Polynomial.X = Real.exp t := Polynomial.eval₂_X _ _
  have hψC : ∀ z : ℤ, ψ (Polynomial.C z) = (z : ℝ) := fun z ↦ Polynomial.eval₂_C _ _
  rw [evalFineExpHilbertSeries_eq_sum_eCoeff]
  have hrhs : ψ (∑ k ∈ Finset.range (Γ.maxFaceCard + 1),
      Polynomial.C (Γ.eCoeff k) * Polynomial.X ^ k) =
      ∑ k ∈ Finset.range (Γ.maxFaceCard + 1), (Γ.eCoeff k : ℝ) * (Real.exp t) ^ k := by
    rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [map_mul, hψC, map_pow, hψX]
  rw [← hrhs, ← congrArg ψ Γ.ePolynomial_eq_sum_eCoeff,
    LowerSet.sum_facesFinset_eq_sum_range_of_card_le
      (fun F hF ↦ Γ.card_le_maxFaceCard hF) (fun i ↦ (Real.exp t - 1) ^ i),
    ePolynomial_def, LowerSet.ePolynomial_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, hψC, map_pow, map_sub, hψX, map_one, nsmul_eq_mul, Int.cast_natCast]

/-- Analytic fine exponential Hilbert series written in terms of `faceDim F + 1`:
`E(Γ; t) = ∑ F ∈ Γ.faceIdeal.ofSetLowerSet.facesFinset, (Real.exp t - 1) ^ (faceDim F + 1).toNat`.
-/
theorem evalFineExpHilbertSeries_eq_sum_faceDim (Γ : AbstractSimplicialComplex ι) (t : ℝ) :
    evalFineExpHilbertSeries Γ t = ∑ F ∈ Γ.faceIdeal.ofSetLowerSet.facesFinset,
      (Real.exp t - 1) ^ (faceDim F + 1).toNat := by
  rw [evalFineExpHilbertSeries_eq_sum_faces]
  exact Finset.sum_congr rfl fun F _ ↦ by rw [faceDim_add_one, Int.toNat_natCast]

/-- Evaluating the fine exponential Hilbert series at `t : ℝ` coincides with evaluating the coarse
exponential Hilbert series at the constant vector `fun _ ↦ t`. -/
theorem evalFineExpHilbertSeries_eq_evalCoarse_const (Γ : AbstractSimplicialComplex ι) (t : ℝ) :
    evalFineExpHilbertSeries Γ t = evalCoarseExpHilbertSeries Γ (fun _ ↦ t) := by
  rw [evalFineExpHilbertSeries_eq_sum_faces, evalCoarseExpHilbertSeries_eq_sum_faces]
  exact Finset.sum_congr rfl fun F _ ↦ by rw [Finset.prod_const]

/-- At `Real.log r` for a positive natural number `r`, the fine exponential Hilbert series of `Γ`
evaluates to the polynomial sum `∑ k ∈ Finset.range (Γ.maxFaceCard + 1), E_k * r ^ k` in `ℝ`. -/
theorem evalFineExpHilbertSeries_log_eq_sum_eCoeff (Γ : AbstractSimplicialComplex ι)
    {r : ℕ} (hr_pos : 0 < r) :
    evalFineExpHilbertSeries Γ (Real.log r) =
      ∑ k ∈ Finset.range (Γ.maxFaceCard + 1), (Γ.eCoeff k : ℝ) * (r : ℝ) ^ k := by
  rw [evalFineExpHilbertSeries_eq_sum_eCoeff, Real.exp_log (Nat.cast_pos.mpr hr_pos)]

end AnalyticFineFintype

section AnalyticFineSummable
variable {ι : Type*} [Finite ι]

/-- Unconditional summability of the Taylor series defining `evalFineExpHilbertSeries Γ t`. -/
theorem summable_fineExpHilbertSeries (Γ : AbstractSimplicialComplex ι) (t : ℝ) :
    Summable (fun n : ℕ ↦ PowerSeries.coeff n (fineExpHilbertSeries ℝ Γ) * t ^ n) := by
  let _ := Fintype.ofFinite ι; exact (hasSum_fineExpHilbertSeries Γ t).summable

end AnalyticFineSummable

end Papers.arxiv_2211_03765
end
