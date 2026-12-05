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

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# General Nonlinear Program Deflation Constraints

Formalization of the general inequality-constrained nonlinear programming deflation constructions
from Section 4 of Mohamed Tarek and Yijiang Huang, *"Simplifying deflation for non-convex
optimization with applications in Bayesian inference and topology optimization"*
(`arXiv:2201.11926v1`, `arxiv_version.tex`, lines 251 and 286).

Given an arbitrary smooth nonlinear program `P : Optimization.NonlinearProgram E ιEq ιIneq` and a
deflation functional `m : E → ℝ`, we formalize:

1. **Slack-variable deflation (`deflateVarNLP`)**: adjoins a scalar slack variable `y : ℝ` and the
   inequality constraint `0 ≤ y - m x`, proving KKT projection
   (`isKKTPoint_of_isKKTPoint_deflateVarNLP`), two-way LICQ equivalence
   (`hasLICQ_deflateVarNLP_iff`), and local germ invariance under `m₁ =ᶠ[𝓝 x] m₂`
   (`isKKTPoint_deflateVarNLP_congr`, `hasLICQ_deflateVarNLP_congr`).
2. **Constant-bound deflation (`deflateConstNLP`)**: adjoins the inequality constraint
   `0 ≤ M - m x` for a finite threshold `M : ℝ`, proving KKT projection and LICQ equivalence when
   the deflation bound is strictly inactive (`isKKTPoint_of_isKKTPoint_deflateConstNLP_strict`,
   `hasLICQ_deflateConstNLP_iff_of_strict`), together with local germ invariance
   (`isKKTPoint_deflateConstNLP_congr`, `hasLICQ_deflateConstNLP_congr`).
3. **Nonnegativity-constrained slack-variable deflation (`deflateNonnegVarNLP`)**: adjoins both
   `0 ≤ y - m x` and `0 ≤ y`, proving that both deflation multipliers vanish at any KKT point and
   that LICQ projects to `P` (`isKKTPoint_of_isKKTPoint_deflateNonnegVarNLP`,
   `hasLICQ_of_hasLICQ_deflateNonnegVarNLP`).

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2201_11926.deflateVarNLP`,
  `Papers.arxiv_2201_11926.isFeasible_deflateVarNLP_iff`,
  `Papers.arxiv_2201_11926.isKKTPoint_of_isKKTPoint_deflateVarNLP`,
  `Papers.arxiv_2201_11926.hasLICQ_of_hasLICQ_deflateVarNLP`,
  `Papers.arxiv_2201_11926.hasLICQ_deflateVarNLP_iff`,
  `Papers.arxiv_2201_11926.isKKTPoint_deflateVarNLP_congr`,
  `Papers.arxiv_2201_11926.hasLICQ_deflateVarNLP_congr`.
- `Papers.arxiv_2201_11926.deflateConstNLP`,
  `Papers.arxiv_2201_11926.isFeasible_deflateConstNLP_iff`,
  `Papers.arxiv_2201_11926.isKKTPoint_of_isKKTPoint_deflateConstNLP_strict`,
  `Papers.arxiv_2201_11926.hasLICQ_deflateConstNLP_iff_of_strict`,
  `Papers.arxiv_2201_11926.isKKTPoint_deflateConstNLP_congr`,
  `Papers.arxiv_2201_11926.hasLICQ_deflateConstNLP_congr`.
- `Papers.arxiv_2201_11926.deflateNonnegVarNLP`,
  `Papers.arxiv_2201_11926.isFeasible_deflateNonnegVarNLP_iff`,
  `Papers.arxiv_2201_11926.isKKTPoint_of_isKKTPoint_deflateNonnegVarNLP`,
  `Papers.arxiv_2201_11926.hasLICQ_of_hasLICQ_deflateNonnegVarNLP`.

## Source correspondence

Anchored to `arxiv_version.tex` (`arXiv:2201.11926v1`), Section 4:

- Nonnegativity slack formulation `y \ge 0` (line 251): `deflateNonnegVarNLP`,
  `isKKTPoint_of_isKKTPoint_deflateNonnegVarNLP`, `hasLICQ_of_hasLICQ_deflateNonnegVarNLP`.
- General inequality/conic NLP deflation remark (line 286) and constant-bound counterpart
  (lines 292–315): `deflateVarNLP`, `deflateConstNLP`, `isKKTPoint_of_isKKTPoint_deflateVarNLP`,
  `hasLICQ_of_hasLICQ_deflateVarNLP`, `hasLICQ_deflateVarNLP_iff`,
  `isKKTPoint_of_isKKTPoint_deflateConstNLP_strict`, `hasLICQ_deflateConstNLP_iff_of_strict`, and
  local germ congruence lemmas `isKKTPoint_deflateVarNLP_congr`, `hasLICQ_deflateVarNLP_congr`,
  `isKKTPoint_deflateConstNLP_congr`, `hasLICQ_deflateConstNLP_congr`.

## Formalization Notes

None.
-/

public section

open Filter Set Optimization
open scoped Topology BigOperators

namespace Papers.arxiv_2201_11926

/-- Adjoin a slack variable `y : ℝ` and the deflation inequality `m x ≤ y` (encoded as
`0 ≤ y - m x`) to an arbitrary nonlinear program `P`. -/
def deflateVarNLP {E ιEq ιIneq : Type*} (P : NonlinearProgram E ιEq ιIneq)
    (m : E → ℝ) : NonlinearProgram (E × ℝ) ιEq (ιIneq ⊕ Unit) where
  obj p := P.obj p.1
  eqCon i p := P.eqCon i p.1
  ineqCon := Sum.elim (fun j p ↦ P.ineqCon j p.1) (fun _ p ↦ p.2 - m p.1)

/-- Definitional unfolding of `deflateVarNLP`. -/
theorem deflateVarNLP_def {E ιEq ιIneq : Type*} (P : NonlinearProgram E ιEq ιIneq)
    (m : E → ℝ) :
    deflateVarNLP P m =
      { obj := fun p ↦ P.obj p.1
        eqCon := fun i p ↦ P.eqCon i p.1
        ineqCon := Sum.elim (fun j p ↦ P.ineqCon j p.1) (fun _ p ↦ p.2 - m p.1) } := by
  rfl

@[simp, grind =] theorem deflateVarNLP_obj {E ιEq ιIneq : Type*}
    (P : NonlinearProgram E ιEq ιIneq) (m : E → ℝ) (p : E × ℝ) :
    (deflateVarNLP P m).obj p = P.obj p.1 := by
  rfl

@[simp, grind =] theorem deflateVarNLP_eqCon {E ιEq ιIneq : Type*}
    (P : NonlinearProgram E ιEq ιIneq) (m : E → ℝ) (i : ιEq) (p : E × ℝ) :
    (deflateVarNLP P m).eqCon i p = P.eqCon i p.1 := by
  rfl

@[simp, grind =] theorem deflateVarNLP_ineqCon_inl {E ιEq ιIneq : Type*}
    (P : NonlinearProgram E ιEq ιIneq) (m : E → ℝ) (j : ιIneq) (p : E × ℝ) :
    (deflateVarNLP P m).ineqCon (Sum.inl j) p = P.ineqCon j p.1 := by
  rfl

@[simp, grind =] theorem deflateVarNLP_ineqCon_inr {E ιEq ιIneq : Type*}
    (P : NonlinearProgram E ιEq ιIneq) (m : E → ℝ) (p : E × ℝ) :
    (deflateVarNLP P m).ineqCon (Sum.inr ()) p = p.2 - m p.1 := by
  rfl

/-- Feasibility for `deflateVarNLP P m` at `p` is equivalent to `P.IsFeasible p.1` together with
`m p.1 ≤ p.2`. -/
theorem isFeasible_deflateVarNLP_iff {E ιEq ιIneq : Type*}
    (P : NonlinearProgram E ιEq ιIneq) (m : E → ℝ) (p : E × ℝ) :
    (deflateVarNLP P m).IsFeasible p ↔ P.IsFeasible p.1 ∧ m p.1 ≤ p.2 := by
  rw [(deflateVarNLP P m).isFeasible_iff, P.isFeasible_iff]
  constructor
  · rintro ⟨heq, hineq⟩
    refine ⟨⟨heq, fun j ↦ hineq (Sum.inl j)⟩, sub_nonneg.1 (hineq (Sum.inr ()))⟩
  · rintro ⟨⟨heq, hineq⟩, hmy⟩
    refine ⟨heq, ?_⟩
    rintro (j | ⟨⟩)
    · exact hineq j
    · exact sub_nonneg.2 hmy

/-- Adjoin a constant-bound deflation inequality `m x ≤ M` (encoded as `0 ≤ M - m x`) to an
arbitrary nonlinear program `P`. -/
def deflateConstNLP {E ιEq ιIneq : Type*} (P : NonlinearProgram E ιEq ιIneq)
    (m : E → ℝ) (M : ℝ) : NonlinearProgram E ιEq (ιIneq ⊕ Unit) where
  obj := P.obj
  eqCon := P.eqCon
  ineqCon := Sum.elim P.ineqCon (fun _ x ↦ M - m x)

/-- Definitional unfolding of `deflateConstNLP`. -/
theorem deflateConstNLP_def {E ιEq ιIneq : Type*} (P : NonlinearProgram E ιEq ιIneq)
    (m : E → ℝ) (M : ℝ) :
    deflateConstNLP P m M =
      { obj := P.obj
        eqCon := P.eqCon
        ineqCon := Sum.elim P.ineqCon (fun _ x ↦ M - m x) } := by
  rfl

@[simp, grind =] theorem deflateConstNLP_obj {E ιEq ιIneq : Type*}
    (P : NonlinearProgram E ιEq ιIneq) (m : E → ℝ) (M : ℝ) :
    (deflateConstNLP P m M).obj = P.obj := by
  rfl

@[simp, grind =] theorem deflateConstNLP_eqCon {E ιEq ιIneq : Type*}
    (P : NonlinearProgram E ιEq ιIneq) (m : E → ℝ) (M : ℝ) (i : ιEq) :
    (deflateConstNLP P m M).eqCon i = P.eqCon i := by
  rfl

@[simp, grind =] theorem deflateConstNLP_ineqCon_inl {E ιEq ιIneq : Type*}
    (P : NonlinearProgram E ιEq ιIneq) (m : E → ℝ) (M : ℝ) (j : ιIneq) :
    (deflateConstNLP P m M).ineqCon (Sum.inl j) = P.ineqCon j := by
  rfl

@[simp, grind =] theorem deflateConstNLP_ineqCon_inr {E ιEq ιIneq : Type*}
    (P : NonlinearProgram E ιEq ιIneq) (m : E → ℝ) (M : ℝ) (x : E) :
    (deflateConstNLP P m M).ineqCon (Sum.inr ()) x = M - m x := by
  rfl

/-- Feasibility for `deflateConstNLP P m M` at `x` is equivalent to `P.IsFeasible x` together with
`m x ≤ M`. -/
theorem isFeasible_deflateConstNLP_iff {E ιEq ιIneq : Type*}
    (P : NonlinearProgram E ιEq ιIneq) (m : E → ℝ) (M : ℝ) (x : E) :
    (deflateConstNLP P m M).IsFeasible x ↔ P.IsFeasible x ∧ m x ≤ M := by
  rw [(deflateConstNLP P m M).isFeasible_iff, P.isFeasible_iff]
  constructor
  · rintro ⟨heq, hineq⟩
    exact ⟨⟨heq, fun j ↦ hineq (Sum.inl j)⟩, sub_nonneg.1 (hineq (Sum.inr ()))⟩
  · rintro ⟨⟨heq, hineq⟩, hmM⟩
    refine ⟨heq, ?_⟩
    rintro (j | ⟨⟩)
    · exact hineq j
    · exact sub_nonneg.2 hmM

/-- Nonnegativity-constrained variant of `deflateVarNLP`, adjoining both `m x ≤ y` and `0 ≤ y`. -/
def deflateNonnegVarNLP {E ιEq ιIneq : Type*} (P : NonlinearProgram E ιEq ιIneq)
    (m : E → ℝ) : NonlinearProgram (E × ℝ) ιEq ((ιIneq ⊕ Unit) ⊕ Unit) where
  obj p := P.obj p.1
  eqCon i p := P.eqCon i p.1
  ineqCon :=
    Sum.elim (Sum.elim (fun j p ↦ P.ineqCon j p.1) (fun _ p ↦ p.2 - m p.1)) (fun _ p ↦ p.2)

/-- Definitional unfolding of `deflateNonnegVarNLP`. -/
theorem deflateNonnegVarNLP_def {E ιEq ιIneq : Type*}
    (P : NonlinearProgram E ιEq ιIneq) (m : E → ℝ) :
    deflateNonnegVarNLP P m =
      { obj := fun p ↦ P.obj p.1
        eqCon := fun i p ↦ P.eqCon i p.1
        ineqCon := Sum.elim (Sum.elim (fun j p ↦ P.ineqCon j p.1) (fun _ p ↦ p.2 - m p.1))
          (fun _ p ↦ p.2) } := by
  rfl

@[simp, grind =] theorem deflateNonnegVarNLP_obj {E ιEq ιIneq : Type*}
    (P : NonlinearProgram E ιEq ιIneq) (m : E → ℝ) (p : E × ℝ) :
    (deflateNonnegVarNLP P m).obj p = P.obj p.1 := by
  rfl

@[simp, grind =] theorem deflateNonnegVarNLP_eqCon {E ιEq ιIneq : Type*}
    (P : NonlinearProgram E ιEq ιIneq) (m : E → ℝ) (i : ιEq) (p : E × ℝ) :
    (deflateNonnegVarNLP P m).eqCon i p = P.eqCon i p.1 := by
  rfl

@[simp, grind =] theorem deflateNonnegVarNLP_ineqCon_inl_inl {E ιEq ιIneq : Type*}
    (P : NonlinearProgram E ιEq ιIneq) (m : E → ℝ) (j : ιIneq) (p : E × ℝ) :
    (deflateNonnegVarNLP P m).ineqCon (Sum.inl (Sum.inl j)) p = P.ineqCon j p.1 := by
  rfl

@[simp, grind =] theorem deflateNonnegVarNLP_ineqCon_inl_inr {E ιEq ιIneq : Type*}
    (P : NonlinearProgram E ιEq ιIneq) (m : E → ℝ) (p : E × ℝ) :
    (deflateNonnegVarNLP P m).ineqCon (Sum.inl (Sum.inr ())) p = p.2 - m p.1 := by
  rfl

@[simp, grind =] theorem deflateNonnegVarNLP_ineqCon_inr {E ιEq ιIneq : Type*}
    (P : NonlinearProgram E ιEq ιIneq) (m : E → ℝ) (p : E × ℝ) :
    (deflateNonnegVarNLP P m).ineqCon (Sum.inr ()) p = p.2 := by
  rfl

/-- Feasibility for `deflateNonnegVarNLP P m` at `p` is equivalent to `P.IsFeasible p.1`,
`m p.1 ≤ p.2`, and `0 ≤ p.2`. -/
theorem isFeasible_deflateNonnegVarNLP_iff {E ιEq ιIneq : Type*}
    (P : NonlinearProgram E ιEq ιIneq) (m : E → ℝ) (p : E × ℝ) :
    (deflateNonnegVarNLP P m).IsFeasible p ↔ P.IsFeasible p.1 ∧ m p.1 ≤ p.2 ∧ 0 ≤ p.2 := by
  rw [(deflateNonnegVarNLP P m).isFeasible_iff, P.isFeasible_iff]
  constructor
  · rintro ⟨heq, hineq⟩
    refine ⟨⟨heq, fun j ↦ hineq (Sum.inl (Sum.inl j))⟩,
      sub_nonneg.1 (hineq (Sum.inl (Sum.inr ()))), hineq (Sum.inr ())⟩
  · rintro ⟨⟨heq, hineq⟩, hmy, hy0⟩
    refine ⟨heq, ?_⟩
    rintro ((j | ⟨⟩) | ⟨⟩)
    · exact hineq j
    · exact sub_nonneg.2 hmy
    · exact hy0

private lemma fderiv_comp_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {x : E} (y : ℝ) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun p : E × ℝ ↦ g p.1) (x, y) =
      (fderiv ℝ g x).comp (ContinuousLinearMap.fst ℝ E ℝ) :=
  (hg.hasFDerivAt.comp (x, y) (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt).fderiv

private lemma fderiv_snd_sub_comp_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : E → ℝ} {x : E} (y : ℝ) (hm : DifferentiableAt ℝ m x) :
    fderiv ℝ (fun p : E × ℝ ↦ p.2 - m p.1) (x, y) =
      ContinuousLinearMap.snd ℝ E ℝ -
        (fderiv ℝ m x).comp (ContinuousLinearMap.fst ℝ E ℝ) :=
  ((ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt.fun_sub
    (hm.hasFDerivAt.comp (x, y) (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt)).fderiv

private lemma fderiv_snd_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (y : ℝ) :
    fderiv ℝ (fun p : E × ℝ ↦ p.2) (x, y) = ContinuousLinearMap.snd ℝ E ℝ :=
  (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt.fderiv

private lemma compLeft_fst_linearIndependent {E κ ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : κ → StrongDual ℝ E) (g : ι → StrongDual ℝ (E × ℝ))
    (e : κ → ι) (he : Function.Injective e)
    (hg : LinearIndependent ℝ g)
    (hcomm : ∀ k, (f k).comp (ContinuousLinearMap.fst ℝ E ℝ) = g (e k)) :
    LinearIndependent ℝ f := by
  let Φ : StrongDual ℝ E →ₗ[ℝ] StrongDual ℝ (E × ℝ) :=
    { toFun := fun L ↦ L.comp (ContinuousLinearMap.fst ℝ E ℝ)
      map_add' := fun L₁ L₂ ↦ ContinuousLinearMap.ext fun p ↦ rfl
      map_smul' := fun c L ↦ ContinuousLinearMap.ext fun p ↦ rfl }
  have hcomp : Φ ∘ f = g ∘ e := funext hcomm
  have hlin : LinearIndependent ℝ (Φ ∘ f) := hcomp ▸ hg.comp e he
  exact hlin.of_comp Φ

/-- **KKT transfer for `deflateVarNLP`**: if `(x, y)` is a KKT point of `deflateVarNLP P m` and
`P.obj`, `P.eqCon`, `P.ineqCon`, `m` are differentiable at `x`, then the deflation multiplier
`lam (Sum.inr ())` vanishes and `x` is a KKT point of `P` with restricted multipliers
`(μ, fun j ↦ lam (Sum.inl j))`. -/
theorem isKKTPoint_of_isKKTPoint_deflateVarNLP {E ιEq ιIneq : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιEq] [Fintype ιIneq]
    {P : NonlinearProgram E ιEq ιIneq} {m : E → ℝ}
    {x : E} {y : ℝ} {μ : ιEq → ℝ} {lam : ιIneq ⊕ Unit → ℝ}
    (hkkt : (deflateVarNLP P m).IsKKTPoint (x, y) μ lam)
    (hf : DifferentiableAt ℝ P.obj x)
    (hEq : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x)
    (hm : DifferentiableAt ℝ m x) :
    lam (Sum.inr ()) = 0 ∧ P.IsKKTPoint x μ (fun j ↦ lam (Sum.inl j)) := by
  rw [(deflateVarNLP P m).isKKTPoint_iff] at hkkt
  rcases hkkt with ⟨hfeas, hdual, hcompl, hstat⟩
  have hobj_d : fderiv ℝ (deflateVarNLP P m).obj (x, y) =
      (fderiv ℝ P.obj x).comp (ContinuousLinearMap.fst ℝ E ℝ) := fderiv_comp_fst y hf
  have heq_d : ∀ i, fderiv ℝ ((deflateVarNLP P m).eqCon i) (x, y) =
      (fderiv ℝ (P.eqCon i) x).comp (ContinuousLinearMap.fst ℝ E ℝ) := fun i ↦
    fderiv_comp_fst y (hEq i)
  have hineq_inl_d : ∀ j, fderiv ℝ ((deflateVarNLP P m).ineqCon (Sum.inl j)) (x, y) =
      (fderiv ℝ (P.ineqCon j) x).comp (ContinuousLinearMap.fst ℝ E ℝ) := fun j ↦
    fderiv_comp_fst y (hIneq j)
  have hineq_inr_d : fderiv ℝ ((deflateVarNLP P m).ineqCon (Sum.inr ())) (x, y) =
      ContinuousLinearMap.snd ℝ E ℝ -
        (fderiv ℝ m x).comp (ContinuousLinearMap.fst ℝ E ℝ) :=
    fderiv_snd_sub_comp_fst y hm
  have hstat_eval : ∀ v : E, ∀ w : ℝ,
      (fderiv ℝ (deflateVarNLP P m).obj (x, y) -
        (∑ i, μ i • fderiv ℝ ((deflateVarNLP P m).eqCon i) (x, y)) -
        (∑ j, lam j • fderiv ℝ ((deflateVarNLP P m).ineqCon j) (x, y))) (v, w) =
      (fderiv ℝ P.obj x - (∑ i, μ i • fderiv ℝ (P.eqCon i) x) -
        (∑ j, lam (Sum.inl j) • fderiv ℝ (P.ineqCon j) x) +
        lam (Sum.inr ()) • fderiv ℝ m x) v - lam (Sum.inr ()) * w := by
    intro v w
    rw [Fintype.sum_sum_type]
    have hunit : (∑ a : Unit, lam (Sum.inr a) •
        fderiv ℝ ((deflateVarNLP P m).ineqCon (Sum.inr a)) (x, y)) =
        lam (Sum.inr ()) • fderiv ℝ ((deflateVarNLP P m).ineqCon (Sum.inr ())) (x, y) :=
      Fintype.sum_unique _
    rw [hunit]
    simp only [sub_apply, add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      hobj_d, heq_d, hineq_inl_d, hineq_inr_d, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    ring
  have hy_eval := congr_arg (fun L : StrongDual ℝ (E × ℝ) ↦ L ((0 : E), (1 : ℝ))) hstat
  rw [hstat_eval, map_zero, mul_one, zero_sub, zero_apply] at hy_eval
  have hη : lam (Sum.inr ()) = 0 := neg_eq_zero.1 hy_eval
  refine ⟨hη, ?_⟩
  rw [P.isKKTPoint_iff]
  refine ⟨((isFeasible_deflateVarNLP_iff P m (x, y)).1 hfeas).1, fun j ↦ hdual (Sum.inl j),
    fun j ↦ hcompl (Sum.inl j), ?_⟩
  ext v
  have hv_eval := congr_arg (fun L : StrongDual ℝ (E × ℝ) ↦ L (v, (0 : ℝ))) hstat
  rw [hstat_eval, hη, zero_smul, zero_mul, sub_zero, add_zero, zero_apply] at hv_eval
  exact hv_eval

/-- **LICQ projection for `deflateVarNLP`**: if `(deflateVarNLP P m).HasLICQ (x, y)` and
`P.eqCon`, `P.ineqCon` are differentiable at `x`, then `P.HasLICQ x`. -/
theorem hasLICQ_of_hasLICQ_deflateVarNLP {E ιEq ιIneq : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : NonlinearProgram E ιEq ιIneq} {m : E → ℝ} {x : E} {y : ℝ}
    (hlicq : (deflateVarNLP P m).HasLICQ (x, y))
    (hEq : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x) :
    P.HasLICQ x := by
  rw [(deflateVarNLP P m).hasLICQ_iff] at hlicq
  rw [P.hasLICQ_iff]
  let e : ιEq ⊕ {j : ιIneq // P.ineqCon j x = 0} →
      ιEq ⊕ {j : ιIneq ⊕ Unit // (deflateVarNLP P m).ineqCon j (x, y) = 0} :=
    Sum.map id fun j ↦ ⟨Sum.inl j.1, j.2⟩
  have he : Function.Injective e :=
    Function.injective_id.sumMap fun _ _ h ↦ Subtype.ext (Sum.inl.inj (Subtype.mk.inj h))
  refine compLeft_fst_linearIndependent _ _ e he hlicq ?_
  rintro (i | j)
  · exact (fderiv_comp_fst y (hEq i)).symm
  · exact (fderiv_comp_fst y (hIneq j.1)).symm

/-- **Two-way LICQ equivalence for `deflateVarNLP`**: when `P.eqCon`, `P.ineqCon`, and `m` are
differentiable at `x`, `(deflateVarNLP P m).HasLICQ (x, y)` holds if and only if `P.HasLICQ x`
holds, regardless of whether the slack deflation inequality `m x ≤ y` is active at `(x, y)`. -/
theorem hasLICQ_deflateVarNLP_iff {E ιEq ιIneq : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : NonlinearProgram E ιEq ιIneq} {m : E → ℝ} {x : E} {y : ℝ}
    (hEq : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x)
    (hm : DifferentiableAt ℝ m x) :
    (deflateVarNLP P m).HasLICQ (x, y) ↔ P.HasLICQ x := by
  refine ⟨fun hlicq ↦ hasLICQ_of_hasLICQ_deflateVarNLP hlicq hEq hIneq, fun hlicq ↦ ?_⟩
  classical
  rw [P.hasLICQ_iff] at hlicq
  rw [(deflateVarNLP P m).hasLICQ_iff, linearIndependent_iff']
  let vOrig : ιEq ⊕ {j : ιIneq // P.ineqCon j x = 0} → StrongDual ℝ E :=
    Sum.elim (fun i ↦ fderiv ℝ (P.eqCon i) x) (fun j ↦ fderiv ℝ (P.ineqCon j.1) x)
  let vDefl : ιEq ⊕ {j : ιIneq ⊕ Unit // (deflateVarNLP P m).ineqCon j (x, y) = 0} →
      StrongDual ℝ (E × ℝ) :=
    Sum.elim (fun i ↦ fderiv ℝ ((deflateVarNLP P m).eqCon i) (x, y))
      (fun j ↦ fderiv ℝ ((deflateVarNLP P m).ineqCon j.1) (x, y))
  have heq_d : ∀ i, fderiv ℝ ((deflateVarNLP P m).eqCon i) (x, y) =
      (fderiv ℝ (P.eqCon i) x).comp (ContinuousLinearMap.fst ℝ E ℝ) := fun i ↦
    fderiv_comp_fst y (hEq i)
  have hineq_inl_d : ∀ j,
      fderiv ℝ ((deflateVarNLP P m).ineqCon (Sum.inl j)) (x, y) =
        (fderiv ℝ (P.ineqCon j) x).comp (ContinuousLinearMap.fst ℝ E ℝ) := fun j ↦
    fderiv_comp_fst y (hIneq j)
  have hineq_inr_d : fderiv ℝ ((deflateVarNLP P m).ineqCon (Sum.inr ())) (x, y) =
      ContinuousLinearMap.snd ℝ E ℝ -
        (fderiv ℝ m x).comp (ContinuousLinearMap.fst ℝ E ℝ) :=
    fderiv_snd_sub_comp_fst y hm
  intro s g hsum
  have h_inr_zero : ∀ (hj : (deflateVarNLP P m).ineqCon (Sum.inr ()) (x, y) = 0),
      Sum.inr ⟨Sum.inr (), hj⟩ ∈ s → g (Sum.inr ⟨Sum.inr (), hj⟩) = 0 := by
    intro hj hmem
    have hy_eval := congr_arg (fun L : StrongDual ℝ (E × ℝ) ↦ L ((0 : E), (1 : ℝ))) hsum
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, zero_apply] at hy_eval
    rw [Finset.sum_eq_single (Sum.inr ⟨Sum.inr (), hj⟩)] at hy_eval
    · simp only [Sum.elim_inr, hineq_inr_d, sub_apply, ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', map_zero, sub_zero,
        mul_one] at hy_eval
      exact hy_eval
    · rintro (i | ⟨j | ⟨⟩, hj'⟩) _ hne
      · simp [heq_d i]
      · simp [hineq_inl_d j]
      · exact False.elim (hne rfl)
    · intro hnot
      exact False.elim (hnot hmem)
  let e : ιEq ⊕ {j : ιIneq // P.ineqCon j x = 0} →
      ιEq ⊕ {j : ιIneq ⊕ Unit // (deflateVarNLP P m).ineqCon j (x, y) = 0} :=
    Sum.map id fun j ↦ ⟨Sum.inl j.1, j.2⟩
  have he : Function.Injective e :=
    Function.injective_id.sumMap fun _ _ h ↦ Subtype.ext (Sum.inl.inj (Subtype.mk.inj h))
  let s' := s.preimage e he.injOn
  have hsum_orig : ∑ q ∈ s', g (e q) • vOrig q = 0 := by
    ext v
    have hv_eval := congr_arg (fun L : StrongDual ℝ (E × ℝ) ↦ L (v, (0 : ℝ))) hsum
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      zero_apply] at hv_eval ⊢
    have hpre : ∑ q ∈ s', g (e q) * vDefl (e q) (v, 0) =
        ∑ k ∈ s, g k * vDefl k (v, 0) := by
      refine Finset.sum_preimage e s he.injOn (fun k ↦ g k * vDefl k (v, 0)) ?_
      rintro (i | ⟨j | ⟨⟩, hj⟩) hks hnot
      · exact False.elim (hnot ⟨Sum.inl i, rfl⟩)
      · exact False.elim (hnot ⟨Sum.inr ⟨j, hj⟩, rfl⟩)
      · rw [h_inr_zero hj hks, zero_mul]
    have hterm : ∑ q ∈ s', g (e q) * vOrig q v =
        ∑ q ∈ s', g (e q) * vDefl (e q) (v, 0) := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rcases q with i | ⟨j, hj⟩
      · simp [vOrig, vDefl, e, heq_d i]
      · simp [vOrig, vDefl, e, hineq_inl_d j]
    rw [hterm, hpre, hv_eval]
  have hg_orig := linearIndependent_iff'.1 hlicq s' (g ∘ e) hsum_orig
  rintro (i | ⟨j | ⟨⟩, hj⟩) hks
  · exact hg_orig (Sum.inl i) (Finset.mem_preimage.2 hks)
  · exact hg_orig (Sum.inr ⟨j, hj⟩) (Finset.mem_preimage.2 hks)
  · exact h_inr_zero hj hks

/-- **KKT transfer for `deflateConstNLP` under strict inequality**: if `x` is a KKT point of
`deflateConstNLP P m M` and `m x < M`, then the deflation multiplier vanishes and `x` is a KKT
point of `P`. -/
theorem isKKTPoint_of_isKKTPoint_deflateConstNLP_strict {E ιEq ιIneq : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιEq] [Fintype ιIneq]
    {P : NonlinearProgram E ιEq ιIneq} {m : E → ℝ} {M : ℝ}
    {x : E} {μ : ιEq → ℝ} {lam : ιIneq ⊕ Unit → ℝ}
    (hkkt : (deflateConstNLP P m M).IsKKTPoint x μ lam) (hlt : m x < M) :
    lam (Sum.inr ()) = 0 ∧ P.IsKKTPoint x μ (fun j ↦ lam (Sum.inl j)) := by
  rw [(deflateConstNLP P m M).isKKTPoint_iff] at hkkt
  rcases hkkt with ⟨hfeas, hdual, hcompl, hstat⟩
  have hc_inr := hcompl (Sum.inr ())
  rw [deflateConstNLP_ineqCon_inr] at hc_inr
  have hη : lam (Sum.inr ()) = 0 := (mul_eq_zero.1 hc_inr).resolve_right (sub_pos.2 hlt).ne'
  refine ⟨hη, ?_⟩
  rw [P.isKKTPoint_iff]
  refine ⟨((isFeasible_deflateConstNLP_iff P m M x).1 hfeas).1, fun j ↦ hdual (Sum.inl j),
    fun j ↦ hcompl (Sum.inl j), ?_⟩
  rw [Fintype.sum_sum_type] at hstat
  have hunit : (∑ a : Unit, lam (Sum.inr a) •
      fderiv ℝ ((deflateConstNLP P m M).ineqCon (Sum.inr a)) x) = 0 := by
    rw [Fintype.sum_unique, hη, zero_smul]
  rw [hunit, add_zero] at hstat
  simpa [deflateConstNLP_obj, deflateConstNLP_eqCon, deflateConstNLP_ineqCon_inl] using hstat

/-- **LICQ equivalence for `deflateConstNLP` under strict inequality**: when `m x < M`, the
deflation constraint is inactive at `x`, so `(deflateConstNLP P m M).HasLICQ x ↔ P.HasLICQ x`. -/
theorem hasLICQ_deflateConstNLP_iff_of_strict {E ιEq ιIneq : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (P : NonlinearProgram E ιEq ιIneq) (m : E → ℝ) (M : ℝ) {x : E}
    (hlt : m x < M) :
    (deflateConstNLP P m M).HasLICQ x ↔ P.HasLICQ x := by
  rw [(deflateConstNLP P m M).hasLICQ_iff, P.hasLICQ_iff]
  have hinact : (deflateConstNLP P m M).ineqCon (Sum.inr ()) x ≠ 0 := by
    rw [deflateConstNLP_ineqCon_inr]
    exact (sub_pos.2 hlt).ne'
  let e : ιEq ⊕ {j : ιIneq // P.ineqCon j x = 0} ≃
      ιEq ⊕ {j : ιIneq ⊕ Unit // (deflateConstNLP P m M).ineqCon j x = 0} :=
    { toFun := Sum.map id fun j ↦ ⟨Sum.inl j.1, j.2⟩
      invFun := Sum.map id fun k ↦ match k with
        | ⟨Sum.inl j, hj⟩ => ⟨j, hj⟩
        | ⟨Sum.inr (), hj⟩ => False.elim (hinact hj)
      left_inv := fun x ↦ by rcases x with i | ⟨j, hj⟩ <;> rfl
      right_inv := fun y ↦ by
        rcases y with i | ⟨j | ⟨⟩, hj⟩
        · rfl
        · rfl
        · exact False.elim (hinact hj) }
  have hcomp :
      Sum.elim (fun i ↦ fderiv ℝ ((deflateConstNLP P m M).eqCon i) x)
          (fun j ↦ fderiv ℝ ((deflateConstNLP P m M).ineqCon j.1) x) ∘ e =
        Sum.elim (fun i ↦ fderiv ℝ (P.eqCon i) x) (fun j ↦ fderiv ℝ (P.ineqCon j.1) x) := by
    funext k
    rcases k with i | ⟨j, hj⟩ <;> rfl
  exact (linearIndependent_equiv' (R := ℝ) e hcomp).symm

/-- **KKT transfer for `deflateNonnegVarNLP`**: when `0 ≤ y` is also enforced explicitly,
stationarity in `y` gives `-η - ν = 0` with `0 ≤ η` and `0 ≤ ν`, forcing both deflation multipliers
to vanish and yielding a KKT point of `P`. -/
theorem isKKTPoint_of_isKKTPoint_deflateNonnegVarNLP {E ιEq ιIneq : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιEq] [Fintype ιIneq]
    {P : NonlinearProgram E ιEq ιIneq} {m : E → ℝ}
    {x : E} {y : ℝ} {μ : ιEq → ℝ} {lam : (ιIneq ⊕ Unit) ⊕ Unit → ℝ}
    (hkkt : (deflateNonnegVarNLP P m).IsKKTPoint (x, y) μ lam)
    (hf : DifferentiableAt ℝ P.obj x)
    (hEq : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x)
    (hm : DifferentiableAt ℝ m x) :
    lam (Sum.inl (Sum.inr ())) = 0 ∧ lam (Sum.inr ()) = 0 ∧
      P.IsKKTPoint x μ (fun j ↦ lam (Sum.inl (Sum.inl j))) := by
  rw [(deflateNonnegVarNLP P m).isKKTPoint_iff] at hkkt
  rcases hkkt with ⟨hfeas, hdual, hcompl, hstat⟩
  have hobj_d : fderiv ℝ (deflateNonnegVarNLP P m).obj (x, y) =
      (fderiv ℝ P.obj x).comp (ContinuousLinearMap.fst ℝ E ℝ) := fderiv_comp_fst y hf
  have heq_d : ∀ i, fderiv ℝ ((deflateNonnegVarNLP P m).eqCon i) (x, y) =
      (fderiv ℝ (P.eqCon i) x).comp (ContinuousLinearMap.fst ℝ E ℝ) := fun i ↦
    fderiv_comp_fst y (hEq i)
  have hineq_inl_d : ∀ j,
      fderiv ℝ ((deflateNonnegVarNLP P m).ineqCon (Sum.inl (Sum.inl j))) (x, y) =
        (fderiv ℝ (P.ineqCon j) x).comp (ContinuousLinearMap.fst ℝ E ℝ) := fun j ↦
    fderiv_comp_fst y (hIneq j)
  have hineq_mid_d :
      fderiv ℝ ((deflateNonnegVarNLP P m).ineqCon (Sum.inl (Sum.inr ()))) (x, y) =
        ContinuousLinearMap.snd ℝ E ℝ -
          (fderiv ℝ m x).comp (ContinuousLinearMap.fst ℝ E ℝ) :=
    fderiv_snd_sub_comp_fst y hm
  have hineq_inr_d : fderiv ℝ ((deflateNonnegVarNLP P m).ineqCon (Sum.inr ())) (x, y) =
      ContinuousLinearMap.snd ℝ E ℝ := fderiv_snd_apply x y
  have hstat_eval : ∀ v : E, ∀ w : ℝ,
      (fderiv ℝ (deflateNonnegVarNLP P m).obj (x, y) -
        (∑ i, μ i • fderiv ℝ ((deflateNonnegVarNLP P m).eqCon i) (x, y)) -
        (∑ j, lam j • fderiv ℝ ((deflateNonnegVarNLP P m).ineqCon j) (x, y))) (v, w) =
      (fderiv ℝ P.obj x - (∑ i, μ i • fderiv ℝ (P.eqCon i) x) -
        (∑ j, lam (Sum.inl (Sum.inl j)) • fderiv ℝ (P.ineqCon j) x) +
        lam (Sum.inl (Sum.inr ())) • fderiv ℝ m x) v -
        (lam (Sum.inl (Sum.inr ())) + lam (Sum.inr ())) * w := by
    intro v w
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hunit1 : (∑ a : Unit, lam (Sum.inl (Sum.inr a)) •
        fderiv ℝ ((deflateNonnegVarNLP P m).ineqCon (Sum.inl (Sum.inr a))) (x, y)) =
        lam (Sum.inl (Sum.inr ())) •
          fderiv ℝ ((deflateNonnegVarNLP P m).ineqCon (Sum.inl (Sum.inr ()))) (x, y) :=
      Fintype.sum_unique _
    have hunit2 : (∑ a : Unit, lam (Sum.inr a) •
        fderiv ℝ ((deflateNonnegVarNLP P m).ineqCon (Sum.inr a)) (x, y)) =
        lam (Sum.inr ()) • fderiv ℝ ((deflateNonnegVarNLP P m).ineqCon (Sum.inr ())) (x, y) :=
      Fintype.sum_unique _
    rw [hunit1, hunit2]
    simp only [sub_apply, add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      hobj_d, heq_d, hineq_inl_d, hineq_mid_d, hineq_inr_d, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    ring
  have hy_eval := congr_arg (fun L : StrongDual ℝ (E × ℝ) ↦ L ((0 : E), (1 : ℝ))) hstat
  rw [hstat_eval, map_zero, mul_one, zero_sub, zero_apply] at hy_eval
  have hη_nonneg : 0 ≤ lam (Sum.inl (Sum.inr ())) := hdual (Sum.inl (Sum.inr ()))
  have hν_nonneg : 0 ≤ lam (Sum.inr ()) := hdual (Sum.inr ())
  have hsum0 : lam (Sum.inl (Sum.inr ())) + lam (Sum.inr ()) = 0 := neg_eq_zero.1 hy_eval
  have hη : lam (Sum.inl (Sum.inr ())) = 0 := by linarith
  have hν : lam (Sum.inr ()) = 0 := by linarith
  refine ⟨hη, hν, ?_⟩
  rw [P.isKKTPoint_iff]
  refine ⟨((isFeasible_deflateNonnegVarNLP_iff P m (x, y)).1 hfeas).1,
    fun j ↦ hdual (Sum.inl (Sum.inl j)), fun j ↦ hcompl (Sum.inl (Sum.inl j)), ?_⟩
  ext v
  have hv_eval := congr_arg (fun L : StrongDual ℝ (E × ℝ) ↦ L (v, (0 : ℝ))) hstat
  rw [hstat_eval, hη, hν, zero_smul, add_zero, mul_zero, sub_zero, zero_apply] at hv_eval
  exact hv_eval

/-- **LICQ projection for `deflateNonnegVarNLP`**: if `(deflateNonnegVarNLP P m).HasLICQ (x, y)`
and `P.eqCon`, `P.ineqCon` are differentiable at `x`, then `P.HasLICQ x`. -/
theorem hasLICQ_of_hasLICQ_deflateNonnegVarNLP {E ιEq ιIneq : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : NonlinearProgram E ιEq ιIneq} {m : E → ℝ} {x : E} {y : ℝ}
    (hlicq : (deflateNonnegVarNLP P m).HasLICQ (x, y))
    (hEq : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x) :
    P.HasLICQ x := by
  rw [(deflateNonnegVarNLP P m).hasLICQ_iff] at hlicq
  rw [P.hasLICQ_iff]
  let e : ιEq ⊕ {j : ιIneq // P.ineqCon j x = 0} →
      ιEq ⊕ {j : (ιIneq ⊕ Unit) ⊕ Unit // (deflateNonnegVarNLP P m).ineqCon j (x, y) = 0} :=
    Sum.map id fun j ↦ ⟨Sum.inl (Sum.inl j.1), j.2⟩
  have he : Function.Injective e :=
    Function.injective_id.sumMap fun _ _ h ↦
      Subtype.ext (Sum.inl.inj (Sum.inl.inj (Subtype.mk.inj h)))
  refine compLeft_fst_linearIndependent _ _ e he hlicq ?_
  rintro (i | j)
  · exact (fderiv_comp_fst y (hEq i)).symm
  · exact (fderiv_comp_fst y (hIneq j.1)).symm

private lemma deflateVarNLP_ineqCon_eq_of_eventuallyEq {E ιEq ιIneq : Type*} [TopologicalSpace E]
    (P : NonlinearProgram E ιEq ιIneq) {m₁ m₂ : E → ℝ} {x : E} (y : ℝ)
    (hm : m₁ =ᶠ[𝓝 x] m₂) (j : ιIneq ⊕ Unit) :
    (deflateVarNLP P m₁).ineqCon j (x, y) = (deflateVarNLP P m₂).ineqCon j (x, y) := by
  rcases j with k | ⟨⟩
  · rfl
  · rw [deflateVarNLP_ineqCon_inr, deflateVarNLP_ineqCon_inr, hm.eq_of_nhds]

private lemma fderiv_deflateVarNLP_ineqCon_eq_of_eventuallyEq {E ιEq ιIneq : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (P : NonlinearProgram E ιEq ιIneq) {m₁ m₂ : E → ℝ} {x : E} (y : ℝ)
    (hm : m₁ =ᶠ[𝓝 x] m₂) (j : ιIneq ⊕ Unit) :
    fderiv ℝ ((deflateVarNLP P m₁).ineqCon j) (x, y) =
      fderiv ℝ ((deflateVarNLP P m₂).ineqCon j) (x, y) := by
  rcases j with k | ⟨⟩
  · rfl
  · have hev : (deflateVarNLP P m₁).ineqCon (Sum.inr ()) =ᶠ[𝓝 (x, y)]
        (deflateVarNLP P m₂).ineqCon (Sum.inr ()) :=
      (EventuallyEq.refl (𝓝 (x, y)) Prod.snd).sub (hm.comp_tendsto continuous_fst.continuousAt)
    exact hev.fderiv_eq

/-- **Local germ invariance of KKT points for `deflateVarNLP`**: if `m₁ =ᶠ[𝓝 x] m₂`, then
`(x, y)` is a KKT point of `deflateVarNLP P m₁` with multipliers `(μ, lam)` if and only if it is a
KKT point of `deflateVarNLP P m₂` with the same multipliers. -/
theorem isKKTPoint_deflateVarNLP_congr {E ιEq ιIneq : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιEq] [Fintype ιIneq]
    {P : NonlinearProgram E ιEq ιIneq} {m₁ m₂ : E → ℝ}
    {x : E} {y : ℝ} {μ : ιEq → ℝ} {lam : ιIneq ⊕ Unit → ℝ}
    (hm : m₁ =ᶠ[𝓝 x] m₂) :
    (deflateVarNLP P m₁).IsKKTPoint (x, y) μ lam ↔
      (deflateVarNLP P m₂).IsKKTPoint (x, y) μ lam := by
  rw [(deflateVarNLP P m₁).isKKTPoint_iff, (deflateVarNLP P m₂).isKKTPoint_iff,
    isFeasible_deflateVarNLP_iff, isFeasible_deflateVarNLP_iff, hm.eq_of_nhds]
  have hcompl : (∀ j, lam j * (deflateVarNLP P m₁).ineqCon j (x, y) = 0) ↔
      (∀ j, lam j * (deflateVarNLP P m₂).ineqCon j (x, y) = 0) :=
    forall_congr' fun j ↦ by rw [deflateVarNLP_ineqCon_eq_of_eventuallyEq P y hm j]
  have hsum : (∑ j, lam j • fderiv ℝ ((deflateVarNLP P m₁).ineqCon j) (x, y)) =
      (∑ j, lam j • fderiv ℝ ((deflateVarNLP P m₂).ineqCon j) (x, y)) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [fderiv_deflateVarNLP_ineqCon_eq_of_eventuallyEq P y hm j]
  rw [hcompl, hsum]
  rfl

/-- **Local germ invariance of LICQ for `deflateVarNLP`**: if `m₁ =ᶠ[𝓝 x] m₂`, then
`(deflateVarNLP P m₁).HasLICQ (x, y)` holds if and only if `(deflateVarNLP P m₂).HasLICQ (x, y)`
holds. -/
theorem hasLICQ_deflateVarNLP_congr {E ιEq ιIneq : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {P : NonlinearProgram E ιEq ιIneq} {m₁ m₂ : E → ℝ} {x : E} {y : ℝ}
    (hm : m₁ =ᶠ[𝓝 x] m₂) :
    (deflateVarNLP P m₁).HasLICQ (x, y) ↔ (deflateVarNLP P m₂).HasLICQ (x, y) := by
  rw [(deflateVarNLP P m₁).hasLICQ_iff, (deflateVarNLP P m₂).hasLICQ_iff]
  let e : ιEq ⊕ {j : ιIneq ⊕ Unit // (deflateVarNLP P m₁).ineqCon j (x, y) = 0} ≃
      ιEq ⊕ {j : ιIneq ⊕ Unit // (deflateVarNLP P m₂).ineqCon j (x, y) = 0} :=
    Equiv.refl ιEq |>.sumCongr
      (Equiv.subtypeEquivRight fun j ↦ by rw [deflateVarNLP_ineqCon_eq_of_eventuallyEq P y hm j])
  have hcomp :
      Sum.elim (fun i ↦ fderiv ℝ ((deflateVarNLP P m₂).eqCon i) (x, y))
          (fun j ↦ fderiv ℝ ((deflateVarNLP P m₂).ineqCon j.1) (x, y)) ∘ e =
        Sum.elim (fun i ↦ fderiv ℝ ((deflateVarNLP P m₁).eqCon i) (x, y))
          (fun j ↦ fderiv ℝ ((deflateVarNLP P m₁).ineqCon j.1) (x, y)) := by
    funext k
    rcases k with i | ⟨j, hj⟩
    · rfl
    · exact (fderiv_deflateVarNLP_ineqCon_eq_of_eventuallyEq P y hm j).symm
  exact linearIndependent_equiv' (R := ℝ) e hcomp

private lemma deflateConstNLP_ineqCon_eq_of_eventuallyEq {E ιEq ιIneq : Type*}
    [TopologicalSpace E] (P : NonlinearProgram E ιEq ιIneq) {m₁ m₂ : E → ℝ} (M : ℝ) {x : E}
    (hm : m₁ =ᶠ[𝓝 x] m₂) (j : ιIneq ⊕ Unit) :
    (deflateConstNLP P m₁ M).ineqCon j x = (deflateConstNLP P m₂ M).ineqCon j x := by
  rcases j with k | ⟨⟩
  · rfl
  · rw [deflateConstNLP_ineqCon_inr, deflateConstNLP_ineqCon_inr, hm.eq_of_nhds]

private lemma fderiv_deflateConstNLP_ineqCon_eq_of_eventuallyEq {E ιEq ιIneq : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (P : NonlinearProgram E ιEq ιIneq) {m₁ m₂ : E → ℝ} (M : ℝ) {x : E}
    (hm : m₁ =ᶠ[𝓝 x] m₂) (j : ιIneq ⊕ Unit) :
    fderiv ℝ ((deflateConstNLP P m₁ M).ineqCon j) x =
      fderiv ℝ ((deflateConstNLP P m₂ M).ineqCon j) x := by
  rcases j with k | ⟨⟩
  · rfl
  · have hev : (deflateConstNLP P m₁ M).ineqCon (Sum.inr ()) =ᶠ[𝓝 x]
        (deflateConstNLP P m₂ M).ineqCon (Sum.inr ()) :=
      (EventuallyEq.refl (𝓝 x) fun _ ↦ M).sub hm
    exact hev.fderiv_eq

/-- **Local germ invariance of KKT points for `deflateConstNLP`**: if `m₁ =ᶠ[𝓝 x] m₂`, then `x`
is a KKT point of `deflateConstNLP P m₁ M` with multipliers `(μ, lam)` if and only if it is a KKT
point of `deflateConstNLP P m₂ M` with the same multipliers. -/
theorem isKKTPoint_deflateConstNLP_congr {E ιEq ιIneq : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιEq] [Fintype ιIneq]
    {P : NonlinearProgram E ιEq ιIneq} {m₁ m₂ : E → ℝ} {M : ℝ}
    {x : E} {μ : ιEq → ℝ} {lam : ιIneq ⊕ Unit → ℝ}
    (hm : m₁ =ᶠ[𝓝 x] m₂) :
    (deflateConstNLP P m₁ M).IsKKTPoint x μ lam ↔
      (deflateConstNLP P m₂ M).IsKKTPoint x μ lam := by
  rw [(deflateConstNLP P m₁ M).isKKTPoint_iff, (deflateConstNLP P m₂ M).isKKTPoint_iff,
    isFeasible_deflateConstNLP_iff, isFeasible_deflateConstNLP_iff, hm.eq_of_nhds]
  have hcompl : (∀ j, lam j * (deflateConstNLP P m₁ M).ineqCon j x = 0) ↔
      (∀ j, lam j * (deflateConstNLP P m₂ M).ineqCon j x = 0) :=
    forall_congr' fun j ↦ by rw [deflateConstNLP_ineqCon_eq_of_eventuallyEq P M hm j]
  have hsum : (∑ j, lam j • fderiv ℝ ((deflateConstNLP P m₁ M).ineqCon j) x) =
      (∑ j, lam j • fderiv ℝ ((deflateConstNLP P m₂ M).ineqCon j) x) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [fderiv_deflateConstNLP_ineqCon_eq_of_eventuallyEq P M hm j]
  rw [hcompl, hsum]
  rfl

/-- **Local germ invariance of LICQ for `deflateConstNLP`**: if `m₁ =ᶠ[𝓝 x] m₂`, then
`(deflateConstNLP P m₁ M).HasLICQ x` holds if and only if `(deflateConstNLP P m₂ M).HasLICQ x`
holds. -/
theorem hasLICQ_deflateConstNLP_congr {E ιEq ιIneq : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {P : NonlinearProgram E ιEq ιIneq} {m₁ m₂ : E → ℝ} {M : ℝ} {x : E}
    (hm : m₁ =ᶠ[𝓝 x] m₂) :
    (deflateConstNLP P m₁ M).HasLICQ x ↔ (deflateConstNLP P m₂ M).HasLICQ x := by
  rw [(deflateConstNLP P m₁ M).hasLICQ_iff, (deflateConstNLP P m₂ M).hasLICQ_iff]
  let e : ιEq ⊕ {j : ιIneq ⊕ Unit // (deflateConstNLP P m₁ M).ineqCon j x = 0} ≃
      ιEq ⊕ {j : ιIneq ⊕ Unit // (deflateConstNLP P m₂ M).ineqCon j x = 0} :=
    Equiv.refl ιEq |>.sumCongr
      (Equiv.subtypeEquivRight fun j ↦ by
        rw [deflateConstNLP_ineqCon_eq_of_eventuallyEq P M hm j])
  have hcomp :
      Sum.elim (fun i ↦ fderiv ℝ ((deflateConstNLP P m₂ M).eqCon i) x)
          (fun j ↦ fderiv ℝ ((deflateConstNLP P m₂ M).ineqCon j.1) x) ∘ e =
        Sum.elim (fun i ↦ fderiv ℝ ((deflateConstNLP P m₁ M).eqCon i) x)
          (fun j ↦ fderiv ℝ ((deflateConstNLP P m₁ M).ineqCon j.1) x) := by
    funext k
    rcases k with i | ⟨j, hj⟩
    · rfl
    · exact (fderiv_deflateConstNLP_ineqCon_eq_of_eventuallyEq P M hm j).symm
  exact linearIndependent_equiv' (R := ℝ) e hcomp

end Papers.arxiv_2201_11926
