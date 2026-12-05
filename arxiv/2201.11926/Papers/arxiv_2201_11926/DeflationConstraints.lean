module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Tarek, Yijiang Huang, "Simplifying
   deflation for non-convex optimization with applications in Bayesian inference and topology
   optimization", arXiv:2201.11926 (arXiv:2201.11926v1), https://arxiv.org/abs/2201.11926. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_11926.BoxOptimality
public import Papers.arxiv_2201_11926.DistanceMeasures
public import Papers.arxiv_2201_11926.GeneralDeflation

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Deflation Constraints for Box-Constrained Nonlinear Programs

Formalization of the box-constrained nonlinear programming deflation formulations and optimality
transfer results from Sections 4.1, 4.2, 4.4, and 4.6 of Mohamed Tarek and Yijiang Huang,
*"Simplifying deflation for non-convex optimization with applications in Bayesian inference and
topology optimization"* (`arXiv:2201.11926v1`,
`arxiv_version.tex`):

1. **Slack-variable box-NLP deflation**: `deflatedVarBoxNLP` (specializing `deflateVarNLP` to
   `boxNLP`), explicit first-order KKT predicate `IsDeflatedVarBoxKKTPoint`, exact KKT and LICQ
   bridges (`isDeflatedVarBoxKKTPoint_iff_isKKTPoint`, `hasLICQ_deflatedVarBoxNLP_iff`), local
   germ invariance (`isDeflatedVarBoxKKTPoint_congr`, `hasLICQ_deflatedVarBoxNLP_congr`), the
   unified extended-real KKT/LICQ transfer theorem `lemma_deflatedVarBoxNLP` on a single lower-
   bounded extended-real deflation functional `mExt : EuclideanSpace ℝ (Fin n) → EReal`, and
   concrete specializations to `powerDeflation`, `sumPowerDeflation`, `hyperballDeflation`, and
   `sumHyperballDeflation`.
2. **Constant-bound box-NLP deflation**: `deflatedConstBoxNLP` (specializing `deflateConstNLP` to
   `boxNLP`), explicit first-order KKT predicate `IsDeflatedConstBoxKKTPoint`, exact KKT and
   strict-inactivity LICQ bridges (`isDeflatedConstBoxKKTPoint_iff_isKKTPoint`,
   `hasLICQ_deflatedConstBoxNLP_iff_of_strict`), local germ invariance
   (`isDeflatedConstBoxKKTPoint_congr`, `hasLICQ_deflatedConstBoxNLP_congr`), the unified
   extended-real KKT/LICQ transfer theorem `lemma_deflatedConstBoxNLP` under strict extended-real
   feasibility `mExt x < (M : EReal)`, and concrete specializations to `powerDeflation` and
   `hyperballDeflation`.

All declarations in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2201_11926.deflatedVarBoxNLP`,
  `Papers.arxiv_2201_11926.IsDeflatedVarBoxKKTPoint`,
  `Papers.arxiv_2201_11926.isDeflatedVarBoxKKTPoint_iff_isKKTPoint`,
  `Papers.arxiv_2201_11926.hasLICQ_deflatedVarBoxNLP_iff`,
  `Papers.arxiv_2201_11926.isDeflatedVarBoxKKTPoint_congr`,
  `Papers.arxiv_2201_11926.hasLICQ_deflatedVarBoxNLP_congr`,
  `Papers.arxiv_2201_11926.lemma_deflatedVarBoxNLP`,
  `Papers.arxiv_2201_11926.lemma_deflatedVarBoxNLP_power`,
  `Papers.arxiv_2201_11926.lemma_deflatedVarBoxNLP_sumPower`,
  `Papers.arxiv_2201_11926.lemma_deflatedVarBoxNLP_hyperball`,
  `Papers.arxiv_2201_11926.lemma_deflatedVarBoxNLP_sumHyperball`,
  `Papers.arxiv_2201_11926.exists_deflatedVarBoxNLP_kkt_not_plus_zMinus`.
- `Papers.arxiv_2201_11926.deflatedConstBoxNLP`,
  `Papers.arxiv_2201_11926.IsDeflatedConstBoxKKTPoint`,
  `Papers.arxiv_2201_11926.isDeflatedConstBoxKKTPoint_iff_isKKTPoint`,
  `Papers.arxiv_2201_11926.hasLICQ_deflatedConstBoxNLP_iff_of_strict`,
  `Papers.arxiv_2201_11926.isDeflatedConstBoxKKTPoint_congr`,
  `Papers.arxiv_2201_11926.hasLICQ_deflatedConstBoxNLP_congr`,
  `Papers.arxiv_2201_11926.lemma_deflatedConstBoxNLP`,
  `Papers.arxiv_2201_11926.lemma_deflatedConstBoxNLP_power`,
  `Papers.arxiv_2201_11926.lemma_deflatedConstBoxNLP_hyperball`.

## Source correspondence

Anchored to `arxiv_version.tex` (`arXiv:2201.11926v1`):

- Section 4.1 (, , lines 249–289):
  `deflatedVarBoxNLP`, `IsDeflatedVarBoxKKTPoint`, `isDeflatedVarBoxKKTPoint_iff_isKKTPoint`,
  `hasLICQ_deflatedVarBoxNLP_iff`, `lemma_deflatedVarBoxNLP`, `lemma_deflatedVarBoxNLP_power`,
  `exists_deflatedVarBoxNLP_kkt_not_plus_zMinus`.
- Section 4.2 (, lines 290–315):
  `deflatedConstBoxNLP`, `IsDeflatedConstBoxKKTPoint`,
  `isDeflatedConstBoxKKTPoint_iff_isKKTPoint`, `hasLICQ_deflatedConstBoxNLP_iff_of_strict`,
  `lemma_deflatedConstBoxNLP`, `lemma_deflatedConstBoxNLP_power`.
- Section 4.4 (, lines 324–331):
  `lemma_deflatedVarBoxNLP_sumPower`, `lemma_deflatedVarBoxNLP_sumHyperball`.
- Section 4.6, Item 4 (, lines 351–355):
  `lemma_deflatedVarBoxNLP_hyperball`, `lemma_deflatedConstBoxNLP_hyperball`.

## Formalization Notes

- **Proof of Lemma 4.1 (`arxiv_version.tex` in `arXiv:2201.11926v1`, line 272)**: The first
  displayed stationarity equation in the proof of  writes `+ z_-` instead of
  `- z_-` for the lower-bound multiplier term (`exists_deflatedVarBoxNLP_kkt_not_plus_zMinus`). Line
  279 in the same proof immediately restores the consistent sign `- z_-` matching
   (`BoxOptimality.lean`) and line 309 of the second lemma's proof;
  `IsDeflatedVarBoxKKTPoint` uses `- WithLp.toLp 2 zMinus`.
-/

public section

open Filter Set Optimization
open scoped Topology BigOperators Gradient InnerProductSpace RealInnerProductSpace ContDiff

namespace Papers.arxiv_2201_11926

/-! ### 1. Shared Calculus and Extended-Real Helpers -/

section Helpers

private lemma differentiableAt_boxNLP_ineqCon {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (l u : Fin n → ℝ) (j : Fin n ⊕ Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    DifferentiableAt ℝ ((boxNLP f c l u).ineqCon j) x :=
  (contDiffAt_boxNLP_ineqCon (k := 1) f c l u j x).differentiableAt one_ne_zero

private lemma differentiableAt_boxNLP_eqCon {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (l u : Fin n → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hc : ∀ i, DifferentiableAt ℝ (fun z ↦ c z i) x) (i : Fin m) :
    DifferentiableAt ℝ ((boxNLP f c l u).eqCon i) x := by
  have hfun : (boxNLP f c l u).eqCon i = fun z ↦ c z i :=
    funext fun z ↦ boxNLP_eqCon f c l u i z
  rw [hfun]
  exact hc i

private lemma gradient_eq_of_eventuallyEq {n : ℕ}
    {m₁ m₂ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hm : m₁ =ᶠ[𝓝 x] m₂) :
    ∇ m₁ x = ∇ m₂ x := by
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
  rw [toDual_gradient, toDual_gradient]
  exact hm.fderiv_eq

private lemma coe_toReal_of_bdd_of_le {α : Type*} {mExt : α → EReal} {x : α} {y : ℝ}
    (hbdd : ∃ B : ℝ, ∀ z, (B : EReal) ≤ mExt z) (hm_le : mExt x ≤ (y : EReal)) :
    ((mExt x).toReal : EReal) = mExt x := by
  rcases hbdd with ⟨B, hB⟩
  have hne_top : mExt x ≠ ⊤ := fun ht ↦ EReal.coe_ne_top y (top_unique (ht ▸ hm_le))
  have hne_bot : mExt x ≠ ⊥ := fun hb ↦ EReal.coe_ne_bot B (eq_bot_iff.mpr (hb ▸ hB x))
  exact EReal.coe_toReal hne_top hne_bot

private lemma fderiv_comp_fst_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {x : E} (y : ℝ) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun p : E × ℝ ↦ g p.1) (x, y) =
      (fderiv ℝ g x).comp (ContinuousLinearMap.fst ℝ E ℝ) :=
  (hg.hasFDerivAt.comp (x, y) (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt).fderiv

private lemma isKKTPoint_deflateVarNLP_of_zero_inr {E ιEq ιIneq : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιEq] [Fintype ιIneq]
    {P : NonlinearProgram E ιEq ιIneq} {m : E → ℝ} {x : E} {y : ℝ}
    {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (hkkt : P.IsKKTPoint x μ lam) (hmy : m x ≤ y)
    (hf : DifferentiableAt ℝ P.obj x)
    (hEq : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x) :
    (deflateVarNLP P m).IsKKTPoint (x, y) μ (Sum.elim lam (fun _ ↦ 0)) := by
  rw [P.isKKTPoint_iff] at hkkt
  rcases hkkt with ⟨hfeas, hdual, hcompl, hstat⟩
  rw [(deflateVarNLP P m).isKKTPoint_iff, isFeasible_deflateVarNLP_iff]
  refine ⟨⟨hfeas, hmy⟩, ?_, ?_, ?_⟩
  · rintro (j | ⟨⟩)
    · exact hdual j
    · exact le_rfl
  · rintro (j | ⟨⟩)
    · simpa using hcompl j
    · simp
  · have hobj_fun : (deflateVarNLP P m).obj = fun p : E × ℝ ↦ P.obj p.1 :=
      funext fun p ↦ deflateVarNLP_obj P m p
    have heq_fun : ∀ i, (deflateVarNLP P m).eqCon i = fun p : E × ℝ ↦ P.eqCon i p.1 :=
      fun i ↦ funext fun p ↦ deflateVarNLP_eqCon P m i p
    have hineq_fun : ∀ j, (deflateVarNLP P m).ineqCon (Sum.inl j) =
        fun p : E × ℝ ↦ P.ineqCon j p.1 :=
      fun j ↦ funext fun p ↦ deflateVarNLP_ineqCon_inl P m j p
    rw [Fintype.sum_sum_type]
    have hunit : (∑ a : Unit, (Sum.elim lam (fun _ : Unit ↦ (0 : ℝ))) (Sum.inr a) •
        fderiv ℝ ((deflateVarNLP P m).ineqCon (Sum.inr a)) (x, y)) = 0 := by
      rw [Fintype.sum_unique, Sum.elim_inr, zero_smul]
    rw [hunit, add_zero, hobj_fun, fderiv_comp_fst_prod y hf]
    refine ContinuousLinearMap.ext fun ⟨v, w⟩ ↦ ?_
    have hv := congr_arg (fun L : StrongDual ℝ E ↦ L v) hstat
    simp only [sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', FunLike.coe_sum, Finset.sum_apply,
      smul_apply, smul_eq_mul, zero_apply, Sum.elim_inl] at hv ⊢
    have heq_sum : (∑ i : ιEq, μ i * (fderiv ℝ ((deflateVarNLP P m).eqCon i) (x, y)) (v, w)) =
        ∑ i : ιEq, μ i * (fderiv ℝ (P.eqCon i) x) v :=
      Finset.sum_congr rfl fun i _ ↦ by rw [heq_fun i, fderiv_comp_fst_prod y (hEq i)]; rfl
    have hineq_sum : (∑ j : ιIneq, lam j *
        (fderiv ℝ ((deflateVarNLP P m).ineqCon (Sum.inl j)) (x, y)) (v, w)) =
        ∑ j : ιIneq, lam j * (fderiv ℝ (P.ineqCon j) x) v :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hineq_fun j, fderiv_comp_fst_prod y (hIneq j)]; rfl
    rw [heq_sum, hineq_sum]
    exact hv

private lemma compl_sum_iff_forall_box {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} {l u : Fin n → ℝ}
    {zPlus zMinus : Fin n → ℝ}
    (hbox : ∀ j, l j ≤ x j ∧ x j ≤ u j)
    (hzP : ∀ j, 0 ≤ zPlus j) (hzM : ∀ j, 0 ≤ zMinus j) :
    ((∑ j, (x j - u j) * zPlus j = 0) ∧ (∑ j, (x j - l j) * zMinus j = 0)) ↔
      (∀ j, zPlus j * (u j - x j) = 0) ∧ (∀ j, zMinus j * (x j - l j) = 0) := by
  constructor
  · rintro ⟨hP, hM⟩
    have h1 : ∀ j, zPlus j * (u j - x j) = 0 := fun j ↦ by
      have hnn : ∀ k ∈ (Finset.univ : Finset (Fin n)), 0 ≤ zPlus k * (u k - x k) := fun k _ ↦
        mul_nonneg (hzP k) (sub_nonneg.2 (hbox k).2)
      have hsum : ∑ k : Fin n, zPlus k * (u k - x k) = 0 := by
        have hneg : ∑ k : Fin n, zPlus k * (u k - x k) = -∑ k : Fin n, (x k - u k) * zPlus k := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hneg, hP, neg_zero]
      exact (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum j (Finset.mem_univ j)
    have h2 : ∀ j, zMinus j * (x j - l j) = 0 := fun j ↦ by
      have hnn : ∀ k ∈ (Finset.univ : Finset (Fin n)), 0 ≤ zMinus k * (x k - l k) := fun k _ ↦
        mul_nonneg (hzM k) (sub_nonneg.2 (hbox k).1)
      have hsum : ∑ k : Fin n, zMinus k * (x k - l k) = 0 := by
        have heq : ∑ k : Fin n, zMinus k * (x k - l k) = ∑ k : Fin n, (x k - l k) * zMinus k :=
          Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
        rw [heq, hM]
      exact (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum j (Finset.mem_univ j)
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨Finset.sum_eq_zero fun j _ ↦ by linarith [h1 j],
      Finset.sum_eq_zero fun j _ ↦ by linarith [h2 j]⟩

private lemma gradient_const_sub {n : ℕ} (mFun : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun z ↦ M - mFun z) x = -∇ mFun x := by
  have h1 : fderiv ℝ (fun z ↦ M - mFun z) x = -fderiv ℝ mFun x := by
    by_cases hm : DifferentiableAt ℝ mFun x
    · have h0 := ((hasFDerivAt_const M x).fun_sub hm.hasFDerivAt).fderiv
      rwa [zero_sub] at h0
    · have hnd : ¬ DifferentiableAt ℝ (fun z ↦ M - mFun z) x := fun hd ↦ by
        have hsub : (fun z ↦ M - (M - mFun z)) = mFun := funext fun z ↦ by ring
        rw [← hsub] at hm
        exact hm ((differentiableAt_const M).sub hd)
      simp [fderiv_zero_of_not_differentiableAt hm, fderiv_zero_of_not_differentiableAt hnd]
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
  rw [map_neg, toDual_gradient, toDual_gradient]
  exact h1

private lemma sumPowerDeflationExt_eq_top_of_mem {E : Type*} [NormedAddCommGroup E] {k : ℕ}
    (p σ : ℝ) (xs : Fin k → E) (j : Fin k) :
    sumPowerDeflationExt p σ xs (xs j) = ⊤ := by
  by_contra hne_top
  obtain ⟨y, hy⟩ := EReal.lt_iff_exists_real_btwn.mp (lt_top_iff_ne_top.mpr hne_top)
  exact ((sumPowerDeflationExt_le_coe_iff p σ y xs (xs j)).mp hy.1.le).1 j rfl

private lemma sumHyperballDeflationExt_eq_top_of_mem {E : Type*} [NormedAddCommGroup E] {k : ℕ}
    {r : ℝ} (hr : 0 ≤ r) (p : ℝ) (xs : Fin k → E) (j : Fin k) :
    sumHyperballDeflationExt r p xs (xs j) = ⊤ := by
  by_contra hne_top
  obtain ⟨y, hy⟩ := EReal.lt_iff_exists_real_btwn.mp (lt_top_iff_ne_top.mpr hne_top)
  have hj := ((sumHyperballDeflationExt_le_coe_iff r p y xs (xs j)).mp hy.1.le).1 j
  rw [sub_self, norm_zero] at hj
  linarith

end Helpers

/-! ### 2. Slack-Variable Box-Constrained Deflation -/

section DeflatedVarBoxNLP

/-- Embed the slack-variable deflated box-constrained nonlinear program into
`Optimization.NonlinearProgram` by applying `deflateVarNLP` to `boxNLP f c l u`. -/
def deflatedVarBoxNLP {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (l u : Fin n → ℝ)
    (mFun : EuclideanSpace ℝ (Fin n) → ℝ) :
    NonlinearProgram (EuclideanSpace ℝ (Fin n) × ℝ) (Fin m) ((Fin n ⊕ Fin n) ⊕ Unit) :=
  deflateVarNLP (boxNLP f c l u) mFun

/-- Definitional unfolding of `deflatedVarBoxNLP`. -/
theorem deflatedVarBoxNLP_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (l u : Fin n → ℝ)
    (mFun : EuclideanSpace ℝ (Fin n) → ℝ) :
    deflatedVarBoxNLP f c l u mFun = deflateVarNLP (boxNLP f c l u) mFun := by rfl

/-- Objective evaluation for `deflatedVarBoxNLP`. -/
@[simp, grind =] theorem deflatedVarBoxNLP_obj {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (l u : Fin n → ℝ)
    (mFun : EuclideanSpace ℝ (Fin n) → ℝ) (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    (deflatedVarBoxNLP f c l u mFun).obj p = f p.1 := by
  rw [deflatedVarBoxNLP_def, deflateVarNLP_obj, boxNLP_obj]

/-- Equality-constraint evaluation for `deflatedVarBoxNLP`. -/
@[simp, grind =] theorem deflatedVarBoxNLP_eqCon {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (l u : Fin n → ℝ)
    (mFun : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin m) (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    (deflatedVarBoxNLP f c l u mFun).eqCon i p = c p.1 i := by
  rw [deflatedVarBoxNLP_def, deflateVarNLP_eqCon, boxNLP_eqCon]

/-- Upper-bound inequality evaluation `u j - p.1 j` for `deflatedVarBoxNLP`. -/
@[simp, grind =] theorem deflatedVarBoxNLP_ineqCon_inl_inl {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (l u : Fin n → ℝ) (mFun : EuclideanSpace ℝ (Fin n) → ℝ) (j : Fin n)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    (deflatedVarBoxNLP f c l u mFun).ineqCon (Sum.inl (Sum.inl j)) p = u j - p.1 j := by
  rw [deflatedVarBoxNLP_def, deflateVarNLP_ineqCon_inl, boxNLP_ineqCon_inl]

/-- Lower-bound inequality evaluation `p.1 j - l j` for `deflatedVarBoxNLP`. -/
@[simp, grind =] theorem deflatedVarBoxNLP_ineqCon_inl_inr {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (l u : Fin n → ℝ) (mFun : EuclideanSpace ℝ (Fin n) → ℝ) (j : Fin n)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    (deflatedVarBoxNLP f c l u mFun).ineqCon (Sum.inl (Sum.inr j)) p = p.1 j - l j := by
  rw [deflatedVarBoxNLP_def, deflateVarNLP_ineqCon_inl, boxNLP_ineqCon_inr]

/-- Slack deflation inequality evaluation `p.2 - mFun p.1` for `deflatedVarBoxNLP`. -/
@[simp, grind =] theorem deflatedVarBoxNLP_ineqCon_inr {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (l u : Fin n → ℝ) (mFun : EuclideanSpace ℝ (Fin n) → ℝ) (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    (deflatedVarBoxNLP f c l u mFun).ineqCon (Sum.inr ()) p = p.2 - mFun p.1 := by
  rw [deflatedVarBoxNLP_def, deflateVarNLP_ineqCon_inr]

/-- Feasibility for `deflatedVarBoxNLP` at `(x, y)` is equivalent to `c x = 0`, `l ≤ x ≤ u`, and
`mFun x ≤ y`. -/
theorem isFeasible_deflatedVarBoxNLP_iff {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (l u : Fin n → ℝ)
    (mFun : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (y : ℝ) :
    (deflatedVarBoxNLP f c l u mFun).IsFeasible (x, y) ↔
      (∀ i, c x i = 0) ∧ (∀ j, l j ≤ x j ∧ x j ≤ u j) ∧ mFun x ≤ y := by
  rw [deflatedVarBoxNLP_def, isFeasible_deflateVarNLP_iff, isFeasible_boxNLP_iff, and_assoc]

/-- First-order Karush–Kuhn–Tucker conditions for the slack-variable deflated box-constrained
nonlinear program at `(x, y)` with multipliers `(lam, zPlus, zMinus, η)`. -/
def IsDeflatedVarBoxKKTPoint {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (l u : Fin n → ℝ)
    (mFun : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (y : ℝ)
    (lam : Fin m → ℝ) (zPlus zMinus : Fin n → ℝ) (η : ℝ) : Prop :=
  (∇ f x + (∑ i, lam i • ∇ (fun z ↦ c z i) x) +
    WithLp.toLp 2 zPlus - WithLp.toLp 2 zMinus + η • ∇ mFun x = 0) ∧
  η = 0 ∧ (∀ i, c x i = 0) ∧ mFun x ≤ y ∧ (∀ j, l j ≤ x j ∧ x j ≤ u j) ∧
  (∀ j, 0 ≤ zPlus j) ∧ (∀ j, 0 ≤ zMinus j) ∧ 0 ≤ η ∧
  (∑ j, (x j - u j) * zPlus j = 0) ∧ (∑ j, (x j - l j) * zMinus j = 0) ∧ η * (y - mFun x) = 0

/-- Definitional unfolding of `IsDeflatedVarBoxKKTPoint`. -/
theorem isDeflatedVarBoxKKTPoint_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (l u : Fin n → ℝ)
    (mFun : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (y : ℝ)
    (lam : Fin m → ℝ) (zPlus zMinus : Fin n → ℝ) (η : ℝ) :
    IsDeflatedVarBoxKKTPoint f c l u mFun x y lam zPlus zMinus η =
      ((∇ f x + (∑ i, lam i • ∇ (fun z ↦ c z i) x) +
        WithLp.toLp 2 zPlus - WithLp.toLp 2 zMinus + η • ∇ mFun x = 0) ∧
      η = 0 ∧ (∀ i, c x i = 0) ∧ mFun x ≤ y ∧ (∀ j, l j ≤ x j ∧ x j ≤ u j) ∧
      (∀ j, 0 ≤ zPlus j) ∧ (∀ j, 0 ≤ zMinus j) ∧ 0 ≤ η ∧
      (∑ j, (x j - u j) * zPlus j = 0) ∧ (∑ j, (x j - l j) * zMinus j = 0) ∧
      η * (y - mFun x) = 0) := by rfl

/-- Logical equivalence unfolding `IsDeflatedVarBoxKKTPoint`. -/
@[simp, grind =] theorem isDeflatedVarBoxKKTPoint_iff {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (l u : Fin n → ℝ) (mFun : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : ℝ) (lam : Fin m → ℝ)
    (zPlus zMinus : Fin n → ℝ) (η : ℝ) :
    IsDeflatedVarBoxKKTPoint f c l u mFun x y lam zPlus zMinus η ↔
      (∇ f x + (∑ i, lam i • ∇ (fun z ↦ c z i) x) +
        WithLp.toLp 2 zPlus - WithLp.toLp 2 zMinus + η • ∇ mFun x = 0) ∧
      η = 0 ∧ (∀ i, c x i = 0) ∧ mFun x ≤ y ∧ (∀ j, l j ≤ x j ∧ x j ≤ u j) ∧
      (∀ j, 0 ≤ zPlus j) ∧ (∀ j, 0 ≤ zMinus j) ∧ 0 ≤ η ∧
      (∑ j, (x j - u j) * zPlus j = 0) ∧ (∑ j, (x j - l j) * zMinus j = 0) ∧
      η * (y - mFun x) = 0 := Iff.rfl

/-- Local germ invariance of `IsDeflatedVarBoxKKTPoint` under `m₁ =ᶠ[𝓝 x] m₂`. -/
theorem isDeflatedVarBoxKKTPoint_congr {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {l u : Fin n → ℝ} {m₁ m₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {y : ℝ} {lam : Fin m → ℝ}
    {zPlus zMinus : Fin n → ℝ} {η : ℝ} (hm : m₁ =ᶠ[𝓝 x] m₂) :
    IsDeflatedVarBoxKKTPoint f c l u m₁ x y lam zPlus zMinus η ↔
      IsDeflatedVarBoxKKTPoint f c l u m₂ x y lam zPlus zMinus η := by
  rw [isDeflatedVarBoxKKTPoint_iff, isDeflatedVarBoxKKTPoint_iff,
    hm.eq_of_nhds, gradient_eq_of_eventuallyEq hm]

/-- Local germ invariance of LICQ for `deflatedVarBoxNLP` under `m₁ =ᶠ[𝓝 x] m₂`. -/
theorem hasLICQ_deflatedVarBoxNLP_congr {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {l u : Fin n → ℝ} {m₁ m₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {y : ℝ} (hm : m₁ =ᶠ[𝓝 x] m₂) :
    (deflatedVarBoxNLP f c l u m₁).HasLICQ (x, y) ↔
      (deflatedVarBoxNLP f c l u m₂).HasLICQ (x, y) := by
  rw [deflatedVarBoxNLP_def, deflatedVarBoxNLP_def]
  exact hasLICQ_deflateVarNLP_congr hm

/-- Two-way LICQ equivalence between `deflatedVarBoxNLP f c l u mFun` at `(x, y)` and
`boxNLP f c l u` at `x` whenever `c` and `mFun` are differentiable at `x`. -/
theorem hasLICQ_deflatedVarBoxNLP_iff {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {l u : Fin n → ℝ} {mFun : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {y : ℝ}
    (hc : ∀ i, DifferentiableAt ℝ (fun z ↦ c z i) x)
    (hm : DifferentiableAt ℝ mFun x) :
    (deflatedVarBoxNLP f c l u mFun).HasLICQ (x, y) ↔ (boxNLP f c l u).HasLICQ x := by
  rw [deflatedVarBoxNLP_def]
  exact hasLICQ_deflateVarNLP_iff
    (differentiableAt_boxNLP_eqCon f l u hc)
    (fun j ↦ differentiableAt_boxNLP_ineqCon f c l u j x) hm

/-- Exact equivalence between `IsDeflatedVarBoxKKTPoint` and `NonlinearProgram.IsKKTPoint` on
`deflatedVarBoxNLP f c l u mFun` when `f`, `c`, and `mFun` are differentiable at `x`. -/
theorem isDeflatedVarBoxKKTPoint_iff_isKKTPoint {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (l u : Fin n → ℝ) (mFun : EuclideanSpace ℝ (Fin n) → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (y : ℝ) (lam : Fin m → ℝ)
    (zPlus zMinus : Fin n → ℝ) (η : ℝ)
    (hf : DifferentiableAt ℝ f x) (hc : ∀ i, DifferentiableAt ℝ (fun z ↦ c z i) x)
    (hm : DifferentiableAt ℝ mFun x) :
    IsDeflatedVarBoxKKTPoint f c l u mFun x y lam zPlus zMinus η ↔
      (deflatedVarBoxNLP f c l u mFun).IsKKTPoint (x, y) (-lam)
        (Sum.elim (Sum.elim zPlus zMinus) (fun _ ↦ η)) := by
  have hf_box : DifferentiableAt ℝ (boxNLP f c l u).obj x := by rw [boxNLP_obj]; exact hf
  constructor
  · rintro ⟨hstat, rfl, hc0, hm_le, hbox, hzP, hzM, _, hcU, hcL, _⟩
    rw [zero_smul, add_zero] at hstat
    have hkkt_box : (boxNLP f c l u).IsKKTPoint x (-lam) (Sum.elim zPlus zMinus) :=
      (isBoxKKTPoint_iff_isKKTPoint f c l u x lam zPlus zMinus).mp
        ((isBoxKKTPoint_iff f c l u x lam zPlus zMinus).mpr
          ⟨hstat, hc0, hbox, hzP, hzM, hcU, hcL⟩)
    rw [deflatedVarBoxNLP_def]
    exact isKKTPoint_deflateVarNLP_of_zero_inr hkkt_box hm_le hf_box
      (differentiableAt_boxNLP_eqCon f l u hc)
      (fun j ↦ differentiableAt_boxNLP_ineqCon f c l u j x)
  · intro hkkt
    rw [deflatedVarBoxNLP_def] at hkkt
    have hfeas_y : mFun x ≤ y := ((isFeasible_deflateVarNLP_iff _ mFun (x, y)).mp hkkt.1).2
    obtain ⟨hη, hkkt_box⟩ := isKKTPoint_of_isKKTPoint_deflateVarNLP hkkt hf_box
      (differentiableAt_boxNLP_eqCon f l u hc)
      (fun j ↦ differentiableAt_boxNLP_ineqCon f c l u j x) hm
    simp only [Sum.elim_inr] at hη
    have hsub : (fun j ↦ Sum.elim (Sum.elim zPlus zMinus) (fun _ : Unit ↦ η) (Sum.inl j)) =
        Sum.elim zPlus zMinus := funext fun j ↦ rfl
    rw [hsub] at hkkt_box
    have hbox_kkt :=
      (isBoxKKTPoint_iff f c l u x lam zPlus zMinus).mp
        ((isBoxKKTPoint_iff_isKKTPoint f c l u x lam zPlus zMinus).mpr hkkt_box)
    rcases hbox_kkt with ⟨hstat, hc0, hbox, hzP, hzM, hcU, hcL⟩
    rw [isDeflatedVarBoxKKTPoint_iff]
    refine ⟨?_, hη, hc0, hfeas_y, hbox, hzP, hzM, by linarith, hcU, hcL, by simp [hη]⟩
    rw [hη, zero_smul, add_zero]
    exact hstat

private lemma kkt_and_licq_of_deflatedVarBoxNLP {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {l u : Fin n → ℝ} {mFun : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {y : ℝ}
    {lam : Fin m → ℝ} {zPlus zMinus : Fin n → ℝ} {η : ℝ}
    (hkkt : IsDeflatedVarBoxKKTPoint f c l u mFun x y lam zPlus zMinus η)
    (hlicq : (deflatedVarBoxNLP f c l u mFun).HasLICQ (x, y))
    (hf : DifferentiableAt ℝ f x) (hc : ∀ i, DifferentiableAt ℝ (fun z ↦ c z i) x)
    (hm : DifferentiableAt ℝ mFun x) :
    η = 0 ∧ IsBoxKKTPoint f c l u x lam zPlus zMinus ∧ (boxNLP f c l u).HasLICQ x := by
  have hkkt_nlp :=
    (isDeflatedVarBoxKKTPoint_iff_isKKTPoint f c l u mFun y lam zPlus zMinus η hf hc hm).mp hkkt
  rw [deflatedVarBoxNLP_def] at hkkt_nlp hlicq
  have hf_box : DifferentiableAt ℝ (boxNLP f c l u).obj x := by rw [boxNLP_obj]; exact hf
  obtain ⟨hη, hkkt_box⟩ := isKKTPoint_of_isKKTPoint_deflateVarNLP hkkt_nlp hf_box
    (differentiableAt_boxNLP_eqCon f l u hc)
    (fun j ↦ differentiableAt_boxNLP_ineqCon f c l u j x) hm
  have hsub : (fun j ↦ Sum.elim (Sum.elim zPlus zMinus) (fun _ : Unit ↦ η) (Sum.inl j)) =
      Sum.elim zPlus zMinus := funext fun j ↦ rfl
  rw [hsub] at hkkt_box
  exact ⟨hη, (isBoxKKTPoint_iff_isKKTPoint f c l u x lam zPlus zMinus).mpr hkkt_box,
    hasLICQ_of_hasLICQ_deflateVarNLP hlicq (differentiableAt_boxNLP_eqCon f l u hc)
      (fun j ↦ differentiableAt_boxNLP_ineqCon f c l u j x)⟩

/-- **Slack-variable KKT and LICQ transfer on an extended-real deflation functional**:
if `(x, y)` is a regular KKT point of `deflatedVarBoxNLP` for `z ↦ (mExt z).toReal` with `f`, `c`,
and `z ↦ (mExt z).toReal` differentiable at `x`, `mExt` is bounded below by a finite constant `B`,
`mExt x₁ = ⊤`, and `mExt x ≤ (y : EReal)` for finite `y : ℝ`, then `η = 0`, `mExt x` is finite
(`((mExt x).toReal : EReal) = mExt x`), `x` is a KKT point of `boxNLP f c l u`, LICQ holds for
`boxNLP f c l u` at `x`, and `x ≠ x₁`. -/
theorem lemma_deflatedVarBoxNLP {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {l u : Fin n → ℝ} {mExt : EuclideanSpace ℝ (Fin n) → EReal}
    {x x₁ : EuclideanSpace ℝ (Fin n)} {y : ℝ}
    {lam : Fin m → ℝ} {zPlus zMinus : Fin n → ℝ} {η : ℝ}
    (hkkt : IsDeflatedVarBoxKKTPoint f c l u (fun z ↦ (mExt z).toReal) x y lam zPlus zMinus η)
    (hlicq : (deflatedVarBoxNLP f c l u (fun z ↦ (mExt z).toReal)).HasLICQ (x, y))
    (hf : DifferentiableAt ℝ f x) (hc : ∀ i, DifferentiableAt ℝ (fun z ↦ c z i) x)
    (hm : DifferentiableAt ℝ (fun z ↦ (mExt z).toReal) x)
    (hbdd : ∃ B : ℝ, ∀ z, (B : EReal) ≤ mExt z)
    (hm_top : mExt x₁ = ⊤) (hm_le : mExt x ≤ (y : EReal)) :
    η = 0 ∧ ((mExt x).toReal : EReal) = mExt x ∧
      IsBoxKKTPoint f c l u x lam zPlus zMinus ∧
      (boxNLP f c l u).HasLICQ x ∧ x ≠ x₁ := by
  obtain ⟨hη, hkkt_orig, hlicq_orig⟩ := kkt_and_licq_of_deflatedVarBoxNLP hkkt hlicq hf hc hm
  have hfin : ((mExt x).toReal : EReal) = mExt x := coe_toReal_of_bdd_of_le hbdd hm_le
  have hne : x ≠ x₁ := fun heq ↦ by
    rw [heq, hm_top] at hfin
    exact EReal.coe_ne_top _ hfin
  exact ⟨hη, hfin, hkkt_orig, hlicq_orig, hne⟩

/-- **Power-law specialization of slack-variable box-NLP deflation**:
using `powerDeflation p σ x₁` and `powerDeflationExt p σ x₁` with `0 < p` and `σ < y`, any regular
KKT point `(x, y)` of `deflatedVarBoxNLP` satisfies `η = 0`, `IsBoxKKTPoint`,
`(boxNLP f c l u).HasLICQ x`, `x ≠ x₁`, and the minimum-distance bound
`(y - σ) ^ (-p⁻¹) ≤ ‖x - x₁‖`. -/
theorem lemma_deflatedVarBoxNLP_power {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {l u : Fin n → ℝ} {p σ : ℝ} {x₁ x : EuclideanSpace ℝ (Fin n)} {y : ℝ}
    {lam : Fin m → ℝ} {zPlus zMinus : Fin n → ℝ} {η : ℝ}
    (hp : 0 < p) (hσy : σ < y)
    (hkkt : IsDeflatedVarBoxKKTPoint f c l u (powerDeflation p σ x₁) x y lam zPlus zMinus η)
    (hlicq : (deflatedVarBoxNLP f c l u (powerDeflation p σ x₁)).HasLICQ (x, y))
    (hf : DifferentiableAt ℝ f x) (hc : ∀ i, DifferentiableAt ℝ (fun z ↦ c z i) x)
    (hm_le : powerDeflationExt p σ x₁ x ≤ (y : EReal)) :
    η = 0 ∧ IsBoxKKTPoint f c l u x lam zPlus zMinus ∧ (boxNLP f c l u).HasLICQ x ∧
      x ≠ x₁ ∧ (y - σ) ^ (-p⁻¹) ≤ ‖x - x₁‖ := by
  have hne : x ≠ x₁ := ((powerDeflationExt_le_coe_iff p σ y x₁ x).mp hm_le).1
  have hev := eventuallyEq_toReal_powerDeflationExt p σ hne
  have hm_diff : DifferentiableAt ℝ (fun z ↦ (powerDeflationExt p σ x₁ z).toReal) x :=
    (hasFDerivAt_powerDeflation p σ hne).differentiableAt.congr_of_eventuallyEq hev
  obtain ⟨hη, _, hkkt_orig, hlicq_orig, hne'⟩ :=
    lemma_deflatedVarBoxNLP ((isDeflatedVarBoxKKTPoint_congr hev.symm).mp hkkt)
      ((hasLICQ_deflatedVarBoxNLP_congr hev.symm).mp hlicq) hf hc hm_diff
      ⟨σ, coe_le_powerDeflationExt p σ x₁⟩ (powerDeflationExt_self p σ x₁) hm_le
  exact ⟨hη, hkkt_orig, hlicq_orig, hne', (powerDeflationExt_le_iff_dist_ge hp hσy x₁ x).mp hm_le⟩

/-- **Multi-point power-law specialization of slack-variable box-NLP deflation**:
using `sumPowerDeflation p σ xs` and `sumPowerDeflationExt p σ xs`, any regular KKT point `(x, y)`
of `deflatedVarBoxNLP` satisfies `η = 0`, `IsBoxKKTPoint`, `(boxNLP f c l u).HasLICQ x`, and
avoids all deflated points (`∀ j, x ≠ xs j`). -/
theorem lemma_deflatedVarBoxNLP_sumPower {n m k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {l u : Fin n → ℝ} {p σ : ℝ} {xs : Fin k → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {y : ℝ}
    {lam : Fin m → ℝ} {zPlus zMinus : Fin n → ℝ} {η : ℝ}
    (hkkt : IsDeflatedVarBoxKKTPoint f c l u (sumPowerDeflation p σ xs) x y lam zPlus zMinus η)
    (hlicq : (deflatedVarBoxNLP f c l u (sumPowerDeflation p σ xs)).HasLICQ (x, y))
    (hf : DifferentiableAt ℝ f x) (hc : ∀ i, DifferentiableAt ℝ (fun z ↦ c z i) x)
    (hm_le : sumPowerDeflationExt p σ xs x ≤ (y : EReal)) :
    η = 0 ∧ IsBoxKKTPoint f c l u x lam zPlus zMinus ∧ (boxNLP f c l u).HasLICQ x ∧
      ∀ j, x ≠ xs j := by
  have hall : ∀ j, x ≠ xs j := ((sumPowerDeflationExt_le_coe_iff p σ y xs x).mp hm_le).1
  have hm_real : DifferentiableAt ℝ (sumPowerDeflation p σ xs) x := by
    have hfun : sumPowerDeflation p σ xs = fun z ↦ ∑ j : Fin k, powerDeflation p σ (xs j) z :=
      funext fun z ↦ sumPowerDeflation_def p σ xs z
    rw [hfun]
    exact DifferentiableAt.fun_sum fun j _ ↦
      (hasFDerivAt_powerDeflation p σ (hall j)).differentiableAt
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨hη, hkkt_orig, hlicq_orig⟩ :=
      kkt_and_licq_of_deflatedVarBoxNLP hkkt hlicq hf hc hm_real
    exact ⟨hη, hkkt_orig, hlicq_orig, fun j ↦ Fin.elim0 j⟩
  · have hev := eventuallyEq_toReal_sumPowerDeflationExt p σ hall
    obtain ⟨hη, _, hkkt_orig, hlicq_orig, _⟩ :=
      lemma_deflatedVarBoxNLP ((isDeflatedVarBoxKKTPoint_congr hev.symm).mp hkkt)
        ((hasLICQ_deflatedVarBoxNLP_congr hev.symm).mp hlicq) hf hc
        (hm_real.congr_of_eventuallyEq hev) ⟨(k : ℝ) * σ, coe_le_sumPowerDeflationExt p σ xs⟩
        (sumPowerDeflationExt_eq_top_of_mem p σ xs ⟨0, hk⟩) hm_le
    exact ⟨hη, hkkt_orig, hlicq_orig, hall⟩

/-- **Hyper-ball specialization of slack-variable box-NLP deflation**:
using `hyperballDeflation r p x₁` and `hyperballDeflationExt r p x₁` with `0 ≤ r`, any regular KKT
point `(x, y)` of `deflatedVarBoxNLP` satisfies `η = 0`, `IsBoxKKTPoint`,
`(boxNLP f c l u).HasLICQ x`, `r < ‖x - x₁‖`, and `x ≠ x₁`. -/
theorem lemma_deflatedVarBoxNLP_hyperball {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {l u : Fin n → ℝ} {r p : ℝ} (hr : 0 ≤ r) {x₁ x : EuclideanSpace ℝ (Fin n)} {y : ℝ}
    {lam : Fin m → ℝ} {zPlus zMinus : Fin n → ℝ} {η : ℝ}
    (hkkt : IsDeflatedVarBoxKKTPoint f c l u (hyperballDeflation r p x₁) x y lam zPlus zMinus η)
    (hlicq : (deflatedVarBoxNLP f c l u (hyperballDeflation r p x₁)).HasLICQ (x, y))
    (hf : DifferentiableAt ℝ f x) (hc : ∀ i, DifferentiableAt ℝ (fun z ↦ c z i) x)
    (hm_le : hyperballDeflationExt r p x₁ x ≤ (y : EReal)) :
    η = 0 ∧ IsBoxKKTPoint f c l u x lam zPlus zMinus ∧ (boxNLP f c l u).HasLICQ x ∧
      r < ‖x - x₁‖ ∧ x ≠ x₁ := by
  have hgt : r < ‖x - x₁‖ := ((hyperballDeflationExt_le_coe_iff r p y x₁ x).mp hm_le).1
  have hev := eventuallyEq_toReal_hyperballDeflationExt r p hgt
  have hm_diff : DifferentiableAt ℝ (fun z ↦ (hyperballDeflationExt r p x₁ z).toReal) x :=
    (hasFDerivAt_hyperballDeflation hr p hgt).differentiableAt.congr_of_eventuallyEq hev
  obtain ⟨hη, _, hkkt_orig, hlicq_orig, hne⟩ :=
    lemma_deflatedVarBoxNLP ((isDeflatedVarBoxKKTPoint_congr hev.symm).mp hkkt)
      ((hasLICQ_deflatedVarBoxNLP_congr hev.symm).mp hlicq) hf hc hm_diff
      ⟨0, zero_le_hyperballDeflationExt r p x₁⟩
      ((hyperballDeflationExt_eq_top_iff r p x₁ x₁).mpr (by simpa using hr)) hm_le
  exact ⟨hη, hkkt_orig, hlicq_orig, hgt, hne⟩

/-- **Multi-point hyper-ball specialization of slack-variable box-NLP deflation**:
using `sumHyperballDeflation r p xs` and `sumHyperballDeflationExt r p xs` with `0 ≤ r`, any
regular KKT point `(x, y)` of `deflatedVarBoxNLP` satisfies `η = 0`, `IsBoxKKTPoint`,
`(boxNLP f c l u).HasLICQ x`, and lies strictly outside every hyper-ball (`∀ j, r < ‖x - xs j‖`). -/
theorem lemma_deflatedVarBoxNLP_sumHyperball {n m k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {l u : Fin n → ℝ} {r p : ℝ} (hr : 0 ≤ r) {xs : Fin k → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {y : ℝ}
    {lam : Fin m → ℝ} {zPlus zMinus : Fin n → ℝ} {η : ℝ}
    (hkkt : IsDeflatedVarBoxKKTPoint f c l u (sumHyperballDeflation r p xs) x y lam zPlus zMinus η)
    (hlicq : (deflatedVarBoxNLP f c l u (sumHyperballDeflation r p xs)).HasLICQ (x, y))
    (hf : DifferentiableAt ℝ f x) (hc : ∀ i, DifferentiableAt ℝ (fun z ↦ c z i) x)
    (hm_le : sumHyperballDeflationExt r p xs x ≤ (y : EReal)) :
    η = 0 ∧ IsBoxKKTPoint f c l u x lam zPlus zMinus ∧ (boxNLP f c l u).HasLICQ x ∧
      ∀ j, r < ‖x - xs j‖ := by
  have hall : ∀ j, r < ‖x - xs j‖ := ((sumHyperballDeflationExt_le_coe_iff r p y xs x).mp hm_le).1
  have hm_real : DifferentiableAt ℝ (sumHyperballDeflation r p xs) x := by
    have hfun : sumHyperballDeflation r p xs =
        fun z ↦ ∑ j : Fin k, hyperballDeflation r p (xs j) z :=
      funext fun z ↦ sumHyperballDeflation_def r p xs z
    rw [hfun]
    exact DifferentiableAt.fun_sum fun j _ ↦
      (hasFDerivAt_hyperballDeflation hr p (hall j)).differentiableAt
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨hη, hkkt_orig, hlicq_orig⟩ :=
      kkt_and_licq_of_deflatedVarBoxNLP hkkt hlicq hf hc hm_real
    exact ⟨hη, hkkt_orig, hlicq_orig, fun j ↦ Fin.elim0 j⟩
  · have hev := eventuallyEq_toReal_sumHyperballDeflationExt r p hall
    have hbdd : ∃ B : ℝ, ∀ z, (B : EReal) ≤ sumHyperballDeflationExt r p xs z :=
      ⟨0, fun z ↦ by
        rw [sumHyperballDeflationExt_def]
        exact Finset.sum_nonneg fun j _ ↦ zero_le_hyperballDeflationExt r p (xs j) z⟩
    obtain ⟨hη, _, hkkt_orig, hlicq_orig, _⟩ :=
      lemma_deflatedVarBoxNLP ((isDeflatedVarBoxKKTPoint_congr hev.symm).mp hkkt)
        ((hasLICQ_deflatedVarBoxNLP_congr hev.symm).mp hlicq) hf hc
        (hm_real.congr_of_eventuallyEq hev) hbdd
        (sumHyperballDeflationExt_eq_top_of_mem hr p xs ⟨0, hk⟩) hm_le
    exact ⟨hη, hkkt_orig, hlicq_orig, hall⟩

/-- **Counterexample to the `+ z_-` sign in the first stationarity display of Lemma 4.1's proof
(`arxiv_version.tex`, line 272)**:
on the 1D deflated box-NLP with $f(x) = x_0$, $c = \emptyset$, $l = (0)$, $u = (2)$, $x_1 = (1)$,
and $m(x) = \Vert x - x_1 \Vert^{-2}$ at $(x^*, y^*) = ((0), 2)$, $(x^*, y^*)$ is a $C^2$ local
minimizer and regular KKT point (`HasLICQ` and `IsDeflatedVarBoxKKTPoint` hold with $-z_-$), yet no
nonnegative multipliers $(z_+, z_-, \eta)$ with $\eta = 0$ satisfy the $+z_-$ stationarity display
$\nabla f(x^*) + \sum_i \lambda_i \nabla c_i(x^*) + z_+ + z_- + \eta \nabla m(x^*) = 0$. -/
theorem exists_deflatedVarBoxNLP_kkt_not_plus_zMinus :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (c : EuclideanSpace ℝ (Fin 1) → Fin 0 → ℝ)
      (l u : Fin 1 → ℝ) (x₁ x : EuclideanSpace ℝ (Fin 1)) (y : ℝ),
      ContDiff ℝ 2 f ∧ ContDiffAt ℝ 2 (powerDeflation 2 0 x₁) x ∧
      (deflatedVarBoxNLP f c l u (powerDeflation 2 0 x₁)).IsFeasible (x, y) ∧
      IsLocalMinOn (deflatedVarBoxNLP f c l u (powerDeflation 2 0 x₁)).obj
        {p | (deflatedVarBoxNLP f c l u (powerDeflation 2 0 x₁)).IsFeasible p} (x, y) ∧
      (deflatedVarBoxNLP f c l u (powerDeflation 2 0 x₁)).HasLICQ (x, y) ∧
      IsDeflatedVarBoxKKTPoint f c l u (powerDeflation 2 0 x₁) x y Fin.elim0 0 (fun _ ↦ 1) 0 ∧
      ∀ (lam : Fin 0 → ℝ) (zPlus zMinus : Fin 1 → ℝ) (η : ℝ),
        (∀ j, 0 ≤ zPlus j) → (∀ j, 0 ≤ zMinus j) → η = 0 →
        ∇ f x + (∑ i, lam i • ∇ (fun z ↦ c z i) x) +
          WithLp.toLp 2 zPlus + WithLp.toLp 2 zMinus +
          η • ∇ (powerDeflation 2 0 x₁) x ≠ 0 := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ z 0
  let c : EuclideanSpace ℝ (Fin 1) → Fin 0 → ℝ := fun _ i ↦ Fin.elim0 i
  let l : Fin 1 → ℝ := fun _ ↦ 0
  let u : Fin 1 → ℝ := fun _ ↦ 2
  let x₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let x : EuclideanSpace ℝ (Fin 1) := 0
  let mFun := powerDeflation 2 0 x₁
  have hne : x ≠ x₁ := fun heq ↦ by
    have h0 := congr_fun (congr_arg WithLp.ofLp heq) 0
    simp [x, x₁] at h0
  have hf_cd : ContDiff ℝ 2 f := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hm_cd : ContDiffAt ℝ 2 mFun x :=
    ((contDiffOn_powerDeflation 2 0 x₁).contDiffAt (isOpen_ne.mem_nhds hne)).of_le le_top
  have hgf : HasGradientAt f (EuclideanSpace.single 0 (1 : ℝ)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt).congr_fderiv ?_
    ext v
    simp [PiLp.proj_apply, EuclideanSpace.inner_single_left]
  have hmx : mFun x = 1 := by
    have hnorm : ‖x - x₁‖ = 1 := by simp [x, x₁]
    simp [mFun, powerDeflation_apply, hnorm]
  have hfeas : (deflatedVarBoxNLP f c l u mFun).IsFeasible (x, 2) := by
    rw [isFeasible_deflatedVarBoxNLP_iff]
    refine ⟨fun i ↦ Fin.elim0 i, fun _ ↦ ?_, by linarith [hmx]⟩
    simp [x, l, u]
  have hmin : IsLocalMinOn (deflatedVarBoxNLP f c l u mFun).obj
      {p | (deflatedVarBoxNLP f c l u mFun).IsFeasible p} (x, 2) := by
    refine Filter.eventually_of_mem self_mem_nhdsWithin fun p hp ↦ ?_
    rw [Set.mem_ofPred_eq, isFeasible_deflatedVarBoxNLP_iff] at hp
    simpa [f, x, l] using (hp.2.1 0).1
  have hbox_licq : (boxNLP f c l u).HasLICQ x := by
    rw [(boxNLP f c l u).hasLICQ_iff_forall_sum_eq_zero x]
    intro μEq z hzero hsum
    have hzl : z (Sum.inl 0) = 0 := hzero (Sum.inl 0) fun hact ↦ by
      rw [(boxNLP f c l u).mem_activeSet_iff, boxNLP_ineqCon_inl] at hact
      simp [x, u] at hact
    have hzr : z (Sum.inr 0) = 0 := by
      have h0 := congr_arg (fun L ↦ L (EuclideanSpace.single 0 (1 : ℝ))) hsum
      simpa [Fintype.sum_sum_type, hzl, fderiv_boxNLP_ineqCon_inr] using h0
    exact ⟨funext fun i ↦ Fin.elim0 i, funext fun k ↦ by
      rcases k with k | k <;> fin_cases k <;> [exact hzl; exact hzr]⟩
  have hlicq : (deflatedVarBoxNLP f c l u mFun).HasLICQ (x, 2) :=
    (hasLICQ_deflatedVarBoxNLP_iff (fun i ↦ Fin.elim0 i)
      (hasFDerivAt_powerDeflation 2 0 hne).differentiableAt).mpr hbox_licq
  have hkkt : IsDeflatedVarBoxKKTPoint f c l u mFun x 2 Fin.elim0 0 (fun _ ↦ 1) 0 := by
    rw [isDeflatedVarBoxKKTPoint_iff, hgf.gradient, hmx]
    refine ⟨?_, rfl, fun i ↦ Fin.elim0 i, by norm_num, fun _ ↦ by simp [x, l, u],
      fun _ ↦ le_rfl, fun _ ↦ zero_le_one, le_rfl, by simp, by simp [x, l], by norm_num⟩
    ext j; fin_cases j; simp
  refine ⟨f, c, l, u, x₁, x, 2, hf_cd, hm_cd, hfeas, hmin, hlicq, hkkt, ?_⟩
  intro lam zPlus zMinus η hzP hzM hη heq
  have h0 := congr_fun (congr_arg WithLp.ofLp heq) 0
  rw [hgf.gradient, hη] at h0
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, zero_smul,
    PiLp.add_apply, PiLp.zero_apply] at h0
  have hs0 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp 0 = 1 := by simp
  rw [hs0] at h0
  linarith [hzP 0, hzM 0]

end DeflatedVarBoxNLP

/-! ### 3. Constant-Bound Box-Constrained Deflation -/

section DeflatedConstBoxNLP

/-- Embed the constant-bound deflated box-constrained nonlinear program into
`Optimization.NonlinearProgram` by applying `deflateConstNLP` to `boxNLP f c l u`. -/
def deflatedConstBoxNLP {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (l u : Fin n → ℝ)
    (mFun : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ) :
    NonlinearProgram (EuclideanSpace ℝ (Fin n)) (Fin m) ((Fin n ⊕ Fin n) ⊕ Unit) :=
  deflateConstNLP (boxNLP f c l u) mFun M

/-- Definitional unfolding of `deflatedConstBoxNLP`. -/
theorem deflatedConstBoxNLP_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (l u : Fin n → ℝ)
    (mFun : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ) :
    deflatedConstBoxNLP f c l u mFun M = deflateConstNLP (boxNLP f c l u) mFun M := by rfl

/-- Objective projection for `deflatedConstBoxNLP`. -/
@[simp, grind =] theorem deflatedConstBoxNLP_obj {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (l u : Fin n → ℝ)
    (mFun : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ) :
    (deflatedConstBoxNLP f c l u mFun M).obj = f := by
  rw [deflatedConstBoxNLP_def, deflateConstNLP_obj, boxNLP_obj]

/-- Equality-constraint evaluation for `deflatedConstBoxNLP`. -/
@[simp, grind =] theorem deflatedConstBoxNLP_eqCon {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (l u : Fin n → ℝ)
    (mFun : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin n)) :
    (deflatedConstBoxNLP f c l u mFun M).eqCon i x = c x i := by
  rw [deflatedConstBoxNLP_def, deflateConstNLP_eqCon, boxNLP_eqCon]

/-- Upper-bound inequality evaluation `u j - x j` for `deflatedConstBoxNLP`. -/
@[simp, grind =] theorem deflatedConstBoxNLP_ineqCon_inl_inl {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (l u : Fin n → ℝ) (mFun : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ) (j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    (deflatedConstBoxNLP f c l u mFun M).ineqCon (Sum.inl (Sum.inl j)) x = u j - x j := by
  rw [deflatedConstBoxNLP_def, deflateConstNLP_ineqCon_inl, boxNLP_ineqCon_inl]

/-- Lower-bound inequality evaluation `x j - l j` for `deflatedConstBoxNLP`. -/
@[simp, grind =] theorem deflatedConstBoxNLP_ineqCon_inl_inr {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (l u : Fin n → ℝ) (mFun : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ) (j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    (deflatedConstBoxNLP f c l u mFun M).ineqCon (Sum.inl (Sum.inr j)) x = x j - l j := by
  rw [deflatedConstBoxNLP_def, deflateConstNLP_ineqCon_inl, boxNLP_ineqCon_inr]

/-- Constant-bound deflation inequality evaluation `M - mFun x` for `deflatedConstBoxNLP`. -/
@[simp, grind =] theorem deflatedConstBoxNLP_ineqCon_inr {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (l u : Fin n → ℝ) (mFun : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (deflatedConstBoxNLP f c l u mFun M).ineqCon (Sum.inr ()) x = M - mFun x := by
  rw [deflatedConstBoxNLP_def, deflateConstNLP_ineqCon_inr]

/-- Feasibility for `deflatedConstBoxNLP` at `x` is equivalent to `c x = 0`, `l ≤ x ≤ u`, and
`mFun x ≤ M`. -/
theorem isFeasible_deflatedConstBoxNLP_iff {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (l u : Fin n → ℝ)
    (mFun : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (deflatedConstBoxNLP f c l u mFun M).IsFeasible x ↔
      (∀ i, c x i = 0) ∧ (∀ j, l j ≤ x j ∧ x j ≤ u j) ∧ mFun x ≤ M := by
  rw [deflatedConstBoxNLP_def, isFeasible_deflateConstNLP_iff, isFeasible_boxNLP_iff, and_assoc]

/-- First-order Karush–Kuhn–Tucker conditions for the constant-bound deflated box-constrained
nonlinear program at `x` with multipliers `(lam, zPlus, zMinus, η)`. -/
def IsDeflatedConstBoxKKTPoint {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (l u : Fin n → ℝ)
    (mFun : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (lam : Fin m → ℝ) (zPlus zMinus : Fin n → ℝ) (η : ℝ) : Prop :=
  (∇ f x + (∑ i, lam i • ∇ (fun z ↦ c z i) x) +
    WithLp.toLp 2 zPlus - WithLp.toLp 2 zMinus + η • ∇ mFun x = 0) ∧
  (∀ i, c x i = 0) ∧ mFun x ≤ M ∧ (∀ j, l j ≤ x j ∧ x j ≤ u j) ∧
  (∀ j, 0 ≤ zPlus j) ∧ (∀ j, 0 ≤ zMinus j) ∧ 0 ≤ η ∧
  (∑ j, (x j - u j) * zPlus j = 0) ∧ (∑ j, (x j - l j) * zMinus j = 0) ∧ η * (M - mFun x) = 0

/-- Definitional unfolding of `IsDeflatedConstBoxKKTPoint`. -/
theorem isDeflatedConstBoxKKTPoint_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (l u : Fin n → ℝ)
    (mFun : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (lam : Fin m → ℝ) (zPlus zMinus : Fin n → ℝ) (η : ℝ) :
    IsDeflatedConstBoxKKTPoint f c l u mFun M x lam zPlus zMinus η =
      ((∇ f x + (∑ i, lam i • ∇ (fun z ↦ c z i) x) +
        WithLp.toLp 2 zPlus - WithLp.toLp 2 zMinus + η • ∇ mFun x = 0) ∧
      (∀ i, c x i = 0) ∧ mFun x ≤ M ∧ (∀ j, l j ≤ x j ∧ x j ≤ u j) ∧
      (∀ j, 0 ≤ zPlus j) ∧ (∀ j, 0 ≤ zMinus j) ∧ 0 ≤ η ∧
      (∑ j, (x j - u j) * zPlus j = 0) ∧ (∑ j, (x j - l j) * zMinus j = 0) ∧
      η * (M - mFun x) = 0) := by rfl

/-- Logical equivalence unfolding `IsDeflatedConstBoxKKTPoint`. -/
@[simp, grind =] theorem isDeflatedConstBoxKKTPoint_iff {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (l u : Fin n → ℝ) (mFun : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) (zPlus zMinus : Fin n → ℝ) (η : ℝ) :
    IsDeflatedConstBoxKKTPoint f c l u mFun M x lam zPlus zMinus η ↔
      (∇ f x + (∑ i, lam i • ∇ (fun z ↦ c z i) x) +
        WithLp.toLp 2 zPlus - WithLp.toLp 2 zMinus + η • ∇ mFun x = 0) ∧
      (∀ i, c x i = 0) ∧ mFun x ≤ M ∧ (∀ j, l j ≤ x j ∧ x j ≤ u j) ∧
      (∀ j, 0 ≤ zPlus j) ∧ (∀ j, 0 ≤ zMinus j) ∧ 0 ≤ η ∧
      (∑ j, (x j - u j) * zPlus j = 0) ∧ (∑ j, (x j - l j) * zMinus j = 0) ∧
      η * (M - mFun x) = 0 := Iff.rfl

/-- Local germ invariance of `IsDeflatedConstBoxKKTPoint` under `m₁ =ᶠ[𝓝 x] m₂`. -/
theorem isDeflatedConstBoxKKTPoint_congr {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {l u : Fin n → ℝ} {m₁ m₂ : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {lam : Fin m → ℝ}
    {zPlus zMinus : Fin n → ℝ} {η : ℝ} (hm : m₁ =ᶠ[𝓝 x] m₂) :
    IsDeflatedConstBoxKKTPoint f c l u m₁ M x lam zPlus zMinus η ↔
      IsDeflatedConstBoxKKTPoint f c l u m₂ M x lam zPlus zMinus η := by
  rw [isDeflatedConstBoxKKTPoint_iff, isDeflatedConstBoxKKTPoint_iff,
    hm.eq_of_nhds, gradient_eq_of_eventuallyEq hm]

/-- Local germ invariance of LICQ for `deflatedConstBoxNLP` under `m₁ =ᶠ[𝓝 x] m₂`. -/
theorem hasLICQ_deflatedConstBoxNLP_congr {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {l u : Fin n → ℝ} {m₁ m₂ : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hm : m₁ =ᶠ[𝓝 x] m₂) :
    (deflatedConstBoxNLP f c l u m₁ M).HasLICQ x ↔
      (deflatedConstBoxNLP f c l u m₂ M).HasLICQ x := by
  rw [deflatedConstBoxNLP_def, deflatedConstBoxNLP_def]
  exact hasLICQ_deflateConstNLP_congr hm

/-- When the constant-bound deflation inequality is strictly inactive (`mFun x < M`), LICQ for
`deflatedConstBoxNLP f c l u mFun M` at `x` is equivalent to LICQ for `boxNLP f c l u` at `x`. -/
theorem hasLICQ_deflatedConstBoxNLP_iff_of_strict {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (l u : Fin n → ℝ) (mFun : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hlt : mFun x < M) :
    (deflatedConstBoxNLP f c l u mFun M).HasLICQ x ↔ (boxNLP f c l u).HasLICQ x := by
  rw [deflatedConstBoxNLP_def]
  exact hasLICQ_deflateConstNLP_iff_of_strict (boxNLP f c l u) mFun M hlt

/-- Exact equivalence between `IsDeflatedConstBoxKKTPoint` and `NonlinearProgram.IsKKTPoint` on
`deflatedConstBoxNLP f c l u mFun M`. -/
theorem isDeflatedConstBoxKKTPoint_iff_isKKTPoint {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (l u : Fin n → ℝ) (mFun : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) (zPlus zMinus : Fin n → ℝ) (η : ℝ) :
    IsDeflatedConstBoxKKTPoint f c l u mFun M x lam zPlus zMinus η ↔
      (deflatedConstBoxNLP f c l u mFun M).IsKKTPoint x (-lam)
        (Sum.elim (Sum.elim zPlus zMinus) (fun _ ↦ η)) := by
  let P := deflatedConstBoxNLP f c l u mFun M
  rw [P.isKKTPoint_iff_gradient, isFeasible_deflatedConstBoxNLP_iff,
    isDeflatedConstBoxKKTPoint_iff]
  have hstat_eq :
      ∇ P.obj x - (∑ i, (-lam) i • ∇ (P.eqCon i) x) -
        (∑ j, Sum.elim (Sum.elim zPlus zMinus) (fun _ ↦ η) j • ∇ (P.ineqCon j) x) =
      ∇ f x + (∑ i, lam i • ∇ (fun z ↦ c z i) x) +
        WithLp.toLp 2 zPlus - WithLp.toLp 2 zMinus + η • ∇ mFun x := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hunit : (∑ a : Unit, Sum.elim (Sum.elim zPlus zMinus) (fun _ ↦ η) (Sum.inr a) •
        ∇ (P.ineqCon (Sum.inr a)) x) = η • ∇ (P.ineqCon (Sum.inr ())) x :=
      Fintype.sum_unique _
    rw [hunit]
    have h1 : (∑ i : Fin m, (-lam) i • ∇ (P.eqCon i) x) =
        -(∑ i : Fin m, lam i • ∇ (fun z ↦ c z i) x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have heq_i : P.eqCon i = fun z ↦ c z i :=
        funext fun z ↦ deflatedConstBoxNLP_eqCon f c l u mFun M i z
      rw [heq_i, Pi.neg_apply, neg_smul]
    have h2 : (∑ j : Fin n,
        (Sum.elim (Sum.elim zPlus zMinus) (fun (_ : Unit) ↦ η) (Sum.inl (Sum.inl j))) •
        ∇ (P.ineqCon (Sum.inl (Sum.inl j))) x) = -WithLp.toLp 2 zPlus := by
      have hsum : (∑ j : Fin n, zPlus j • EuclideanSpace.single j (1 : ℝ)) =
          WithLp.toLp 2 zPlus := by ext k; simp [Pi.single_apply]
      rw [← hsum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hinl : P.ineqCon (Sum.inl (Sum.inl j)) = (boxNLP f c l u).ineqCon (Sum.inl j) :=
        funext fun z ↦ by rw [deflatedConstBoxNLP_ineqCon_inl_inl, boxNLP_ineqCon_inl]
      rw [Sum.elim_inl, Sum.elim_inl, hinl, gradient_boxNLP_ineqCon_inl, smul_neg]
    have h3 : (∑ j : Fin n,
        (Sum.elim (Sum.elim zPlus zMinus) (fun (_ : Unit) ↦ η) (Sum.inl (Sum.inr j))) •
        ∇ (P.ineqCon (Sum.inl (Sum.inr j))) x) = WithLp.toLp 2 zMinus := by
      have hsum : (∑ j : Fin n, zMinus j • EuclideanSpace.single j (1 : ℝ)) =
          WithLp.toLp 2 zMinus := by ext k; simp [Pi.single_apply]
      rw [← hsum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hinr : P.ineqCon (Sum.inl (Sum.inr j)) = (boxNLP f c l u).ineqCon (Sum.inr j) :=
        funext fun z ↦ by rw [deflatedConstBoxNLP_ineqCon_inl_inr, boxNLP_ineqCon_inr]
      rw [Sum.elim_inl, Sum.elim_inr, hinr, gradient_boxNLP_ineqCon_inr]
    have h4 : η • ∇ (P.ineqCon (Sum.inr ())) x = -(η • ∇ mFun x) := by
      have hdef : P.ineqCon (Sum.inr ()) = fun z ↦ M - mFun z :=
        funext fun z ↦ deflatedConstBoxNLP_ineqCon_inr f c l u mFun M z
      rw [hdef, gradient_const_sub, smul_neg]
    have hobj : P.obj = f := deflatedConstBoxNLP_obj f c l u mFun M
    rw [hobj, h1, h2, h3, h4]
    abel
  rw [hstat_eq]
  constructor
  · rintro ⟨hG, hc0, hmM, hbox, hzP, hzM, hη0, hcU, hcL, hcD⟩
    refine ⟨⟨hc0, hbox, hmM⟩, ?_, ?_, hG⟩
    · rintro ((j | j) | ⟨⟩)
      · exact hzP j
      · exact hzM j
      · exact hη0
    · rintro ((j | j) | u)
      · simp only [P, deflatedConstBoxNLP_ineqCon_inl_inl, Sum.elim_inl]
        exact ((compl_sum_iff_forall_box hbox hzP hzM).1 ⟨hcU, hcL⟩).1 j
      · simp only [P, deflatedConstBoxNLP_ineqCon_inl_inr, Sum.elim_inl, Sum.elim_inr]
        exact ((compl_sum_iff_forall_box hbox hzP hzM).1 ⟨hcU, hcL⟩).2 j
      · cases u
        simp only [P, deflatedConstBoxNLP_ineqCon_inr, Sum.elim_inr]
        exact hcD
  · rintro ⟨⟨hc0, hbox, hmM⟩, hdual, hcompl, hG⟩
    have hzP : ∀ j, 0 ≤ zPlus j := fun j ↦ hdual (Sum.inl (Sum.inl j))
    have hzM : ∀ j, 0 ≤ zMinus j := fun j ↦ hdual (Sum.inl (Sum.inr j))
    have hη0 : 0 ≤ η := hdual (Sum.inr ())
    have hU : ∀ j, zPlus j * (u j - x j) = 0 := fun j ↦ by
      simpa [P] using hcompl (Sum.inl (Sum.inl j))
    have hL : ∀ j, zMinus j * (x j - l j) = 0 := fun j ↦ by
      simpa [P] using hcompl (Sum.inl (Sum.inr j))
    have hcUL := (compl_sum_iff_forall_box hbox hzP hzM).2 ⟨hU, hL⟩
    refine ⟨hG, hc0, hmM, hbox, hzP, hzM, hη0, hcUL.1, hcUL.2, ?_⟩
    simpa [P] using hcompl (Sum.inr ())

/-- **Constant-bound KKT and LICQ transfer on an extended-real deflation functional**:
if `x` is a regular KKT point of `deflatedConstBoxNLP` for `z ↦ (mExt z).toReal` and finite
threshold `M`, `mExt` is bounded below by a finite constant `B`, `mExt x₁ = ⊤`, and the deflation
constraint holds strictly (`mExt x < (M : EReal)`), then `η = 0`, `mExt x` is finite
(`((mExt x).toReal : EReal) = mExt x`), `x` is a KKT point of `boxNLP f c l u`, LICQ holds for
`boxNLP f c l u` at `x`, and `x ≠ x₁`. -/
theorem lemma_deflatedConstBoxNLP {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {l u : Fin n → ℝ} {mExt : EuclideanSpace ℝ (Fin n) → EReal} {M : ℝ}
    {x x₁ : EuclideanSpace ℝ (Fin n)} {lam : Fin m → ℝ} {zPlus zMinus : Fin n → ℝ} {η : ℝ}
    (hkkt : IsDeflatedConstBoxKKTPoint f c l u (fun z ↦ (mExt z).toReal) M x lam zPlus zMinus η)
    (hlicq : (deflatedConstBoxNLP f c l u (fun z ↦ (mExt z).toReal) M).HasLICQ x)
    (hbdd : ∃ B : ℝ, ∀ z, (B : EReal) ≤ mExt z)
    (hm_top : mExt x₁ = ⊤) (hm_lt : mExt x < (M : EReal)) :
    η = 0 ∧ ((mExt x).toReal : EReal) = mExt x ∧
      IsBoxKKTPoint f c l u x lam zPlus zMinus ∧
      (boxNLP f c l u).HasLICQ x ∧ x ≠ x₁ := by
  let mFun : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (mExt z).toReal
  have hfin : ((mExt x).toReal : EReal) = mExt x := coe_toReal_of_bdd_of_le hbdd hm_lt.le
  have hlt : mFun x < M := EReal.coe_lt_coe_iff.mp (by simpa [mFun, hfin] using hm_lt)
  have hkkt_nlp :=
    (isDeflatedConstBoxKKTPoint_iff_isKKTPoint f c l u mFun M x lam zPlus zMinus η).mp hkkt
  rw [deflatedConstBoxNLP_def] at hkkt_nlp hlicq
  obtain ⟨hη, hkkt_box⟩ := isKKTPoint_of_isKKTPoint_deflateConstNLP_strict hkkt_nlp hlt
  have hsub : (fun j ↦ Sum.elim (Sum.elim zPlus zMinus) (fun _ : Unit ↦ η) (Sum.inl j)) =
      Sum.elim zPlus zMinus := funext fun j ↦ rfl
  rw [hsub] at hkkt_box
  exact ⟨hη, hfin, (isBoxKKTPoint_iff_isKKTPoint f c l u x lam zPlus zMinus).mpr hkkt_box,
    (hasLICQ_deflateConstNLP_iff_of_strict (boxNLP f c l u) mFun M hlt).mp hlicq,
    fun heq ↦ by rw [heq, hm_top] at hm_lt; exact not_top_lt hm_lt⟩

/-- **Power-law specialization of constant-bound box-NLP deflation**:
when `powerDeflationExt p σ x₁ x < (M : EReal)` with `0 < p` and `σ < M`, any regular KKT point of
`deflatedConstBoxNLP f c l u (powerDeflation p σ x₁) M` satisfies `η = 0`, `IsBoxKKTPoint`,
`(boxNLP f c l u).HasLICQ x`, `x ≠ x₁`, and the strict minimum-distance bound
`(M - σ)⁻¹ < ‖x - x₁‖ ^ p`. -/
theorem lemma_deflatedConstBoxNLP_power {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {l u : Fin n → ℝ} {p σ M : ℝ} {x₁ x : EuclideanSpace ℝ (Fin n)}
    {lam : Fin m → ℝ} {zPlus zMinus : Fin n → ℝ} {η : ℝ}
    (hp : 0 < p) (hσM : σ < M)
    (hkkt : IsDeflatedConstBoxKKTPoint f c l u (powerDeflation p σ x₁) M x lam zPlus zMinus η)
    (hlicq : (deflatedConstBoxNLP f c l u (powerDeflation p σ x₁) M).HasLICQ x)
    (hm_lt : powerDeflationExt p σ x₁ x < (M : EReal)) :
    η = 0 ∧ IsBoxKKTPoint f c l u x lam zPlus zMinus ∧ (boxNLP f c l u).HasLICQ x ∧
      x ≠ x₁ ∧ (M - σ)⁻¹ < ‖x - x₁‖ ^ p := by
  have hne : x ≠ x₁ := ((powerDeflationExt_lt_coe_iff p σ M x₁ x).mp hm_lt).1
  have hev := eventuallyEq_toReal_powerDeflationExt p σ hne
  obtain ⟨hη, _, hkkt_orig, hlicq_orig, hne'⟩ :=
    lemma_deflatedConstBoxNLP ((isDeflatedConstBoxKKTPoint_congr hev.symm).mp hkkt)
      ((hasLICQ_deflatedConstBoxNLP_congr hev.symm).mp hlicq)
      ⟨σ, coe_le_powerDeflationExt p σ x₁⟩ (powerDeflationExt_self p σ x₁) hm_lt
  exact ⟨hη, hkkt_orig, hlicq_orig, hne', (powerDeflationExt_lt_iff_pow_gt hp hσM x₁ x).mp hm_lt⟩

/-- **Hyper-ball specialization of constant-bound box-NLP deflation**:
when `hyperballDeflationExt r p x₁ x < (M : EReal)` with `0 ≤ r`, any regular KKT point of
`deflatedConstBoxNLP f c l u (hyperballDeflation r p x₁) M` satisfies `η = 0`, `IsBoxKKTPoint`,
`(boxNLP f c l u).HasLICQ x`, `r < ‖x - x₁‖`, and `x ≠ x₁`. -/
theorem lemma_deflatedConstBoxNLP_hyperball {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {l u : Fin n → ℝ} {r p M : ℝ} (hr : 0 ≤ r) {x₁ x : EuclideanSpace ℝ (Fin n)}
    {lam : Fin m → ℝ} {zPlus zMinus : Fin n → ℝ} {η : ℝ}
    (hkkt : IsDeflatedConstBoxKKTPoint f c l u (hyperballDeflation r p x₁) M x lam zPlus zMinus η)
    (hlicq : (deflatedConstBoxNLP f c l u (hyperballDeflation r p x₁) M).HasLICQ x)
    (hm_lt : hyperballDeflationExt r p x₁ x < (M : EReal)) :
    η = 0 ∧ IsBoxKKTPoint f c l u x lam zPlus zMinus ∧ (boxNLP f c l u).HasLICQ x ∧
      r < ‖x - x₁‖ ∧ x ≠ x₁ := by
  have hgt : r < ‖x - x₁‖ := ((hyperballDeflationExt_lt_coe_iff r p M x₁ x).mp hm_lt).1
  have hev := eventuallyEq_toReal_hyperballDeflationExt r p hgt
  obtain ⟨hη, _, hkkt_orig, hlicq_orig, hne⟩ :=
    lemma_deflatedConstBoxNLP ((isDeflatedConstBoxKKTPoint_congr hev.symm).mp hkkt)
      ((hasLICQ_deflatedConstBoxNLP_congr hev.symm).mp hlicq)
      ⟨0, zero_le_hyperballDeflationExt r p x₁⟩
      ((hyperballDeflationExt_eq_top_iff r p x₁ x₁).mpr (by simpa using hr)) hm_lt
  exact ⟨hη, hkkt_orig, hlicq_orig, hgt, hne⟩

end DeflatedConstBoxNLP

end Papers.arxiv_2201_11926
