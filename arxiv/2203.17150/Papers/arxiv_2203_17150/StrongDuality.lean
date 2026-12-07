module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devansh Jalota, Karthik Gopalakrishnan,
   Navid Azizan, Ramesh Johari, Marco Pavone, "Online Learning for Traffic Routing under Unknown
   Preferences", arXiv:2203.17150 (v1), https://arxiv.org/abs/2203.17150. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_17150.Duality

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Optimization.LinearProgramming.StrongDuality

/-!
# Strong Linear Programming Duality, Complementary Slackness, and Dual Supergradients

This module establishes unconditional strong linear programming duality for the system-optimum
traffic routing LP relaxation (both in joint `(τ, μ)` form and in toll-only concave dual form),
proves that every primal-dual optimal pair forms a non-atomic user equilibrium satisfying edgewise
complementary slackness, and proves the concave dual supergradient inequality motivating projected
dual gradient ascent/descent from Sections 4.1–4.2 of Jalota, Gopalakrishnan, Azizan, Johari, and
Pavone, *Online Learning for Traffic Routing under Unknown Preferences* (`arXiv:2203.17150v1`).

## Main declarations

* `Papers.arxiv_2203_17150.exists_lpOptimal_and_dualLPOptimal`,
  `Papers.arxiv_2203_17150.exists_lpOptimal_and_tollDualOptimal`: unconditional strong LP
  duality in joint and toll-only dual forms.
* `Papers.arxiv_2203_17150.isNonAtomicEquilibrium_of_lpOptimal_and_dualOptimal`: non-atomic user
  equilibrium and edgewise complementary slackness of optimal primal-dual pairs.
* `Papers.arxiv_2203_17150.tollDualObj_subgradient`: supergradient inequality for `tollDualObj`
  at any non-atomic user equilibrium.

## Source correspondence

Formalizes Sections 4.1–4.2 of `Arxiv_March_2022.tex`
(`arXiv:2203.17150v1`):

* Section 4.1: `exists_lpOptimal_and_dualLPOptimal`,
  `exists_lpOptimal_and_tollDualOptimal`, `isNonAtomicEquilibrium_of_lpOptimal_and_dualOptimal`.
* Section 4.2: `tollDualObj_subgradient`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_17150

open Finset
open scoped Matrix

/-! ### Unconditional strong LP duality and complementary slackness -/

section StrongDuality

private abbrev lpRow (V : Type*) (Q : V → V → Type*) (U : Type*) : Type _ :=
  (U ⊕ U) ⊕ (Σ a b : V, Q a b)

private abbrev lpCol {V : Type*} (Q : V → V → Type*) {U : Type*} (od : U → V × V) : Type _ :=
  (Σ u : U, TauCeti.SimplePath Q (od u).1 (od u).2) ⊕ U

private noncomputable def lpMatrix {V : Type*} (Q : V → V → Type*)
    {U : Type*} (od : U → V × V) :
    Matrix (lpRow V Q U) (lpCol Q od) ℝ := by
  classical
  exact Matrix.of fun r col ↦
    match r, col with
    | .inl (.inl u), .inl ⟨u', _⟩ => if u = u' then 1 else 0
    | .inl (.inl u), .inr u' => if u = u' then 1 else 0
    | .inl (.inr u), .inl ⟨u', _⟩ => if u = u' then -1 else 0
    | .inl (.inr u), .inr u' => if u = u' then -1 else 0
    | .inr ⟨a, b, e⟩, .inl ⟨_, P⟩ =>
      if (⟨a, b, e⟩ : Σ x y, Q x y) ∈ P.1.arrows then -1 else 0
    | .inr ⟨_, _, _⟩, .inr _ => 0

private def lpRHS {V : Type*} {Q : V → V → Type*} {U : Type*}
    (N : RoadNetwork V Q) : lpRow V Q U → ℝ
  | .inl (.inl _) => 1
  | .inl (.inr _) => -1
  | .inr ⟨_, _, e⟩ => -N.capacity e

private noncomputable def lpCost {V : Type*} {Q : V → V → Type*} {U : Type*}
    (N : RoadNetwork V Q) (v lam : U → ℝ) (od : U → V × V) : lpCol Q od → ℝ
  | .inl ⟨u, P⟩ => v u * TauCeti.walkCost N.latency P.1
  | .inr u => lam u

private lemma sum_simplePath_eq {V : Type*} {Q : V → V → Type*}
    [Finite V] [∀ a b, Finite (Q a b)]
    (s t : V) [inst : Fintype (TauCeti.SimplePath Q s t)]
    (g : TauCeti.SimplePath Q s t → ℝ) :
    @Finset.sum _ _ _ (@Finset.univ _ inst) g =
      ∑ P ∈ TauCeti.simplePathFinset Q s t, g P := by
  rw [TauCeti.simplePathFinset_def]
  have huniv :
      @Finset.univ _ inst = @Finset.univ _ (Fintype.ofFinite (TauCeti.SimplePath Q s t)) :=
    Finset.ext fun P ↦ by simp [@Finset.mem_univ]
  rw [huniv]

private lemma walkAssignment_simplePath_one {V : Type*} {Q : V → V → Type*}
    {s t : V} (P : TauCeti.SimplePath Q s t) {a b : V} (e : Q a b) :
    TauCeti.walkAssignment P.1 (1 : ℝ) e =
      (by classical exact if (⟨a, b, e⟩ : Σ x y, Q x y) ∈ P.1.arrows then (1 : ℝ) else 0) := by
  classical
  split_ifs with he
  · exact TauCeti.walkAssignment_eq_of_mem P.2.nodup_arrows 1 he
  · exact TauCeti.walkAssignment_eq_zero_of_notMem P.1 1 he

private lemma sum_ite_mem_arrows_mul {V : Type*} {Q : V → V → Type*}
    [Fintype V] [∀ a b, Fintype (Q a b)]
    (τ : TauCeti.Assignment Q ℝ) {s t : V} (P : TauCeti.SimplePath Q s t) :
    (by classical exact ∑ a : V, ∑ b : V, ∑ e : Q a b,
      (if (⟨a, b, e⟩ : Σ x y, Q x y) ∈ P.1.arrows then (1 : ℝ) else 0) * τ e) =
      TauCeti.walkCost τ P.1 := by
  classical
  have hcost := TauCeti.assignmentCost_walkAssignment τ P.1 (1 : ℝ)
  rw [TauCeti.assignmentCost_def] at hcost
  simp only [smul_eq_mul, one_mul] at hcost
  rw [← hcost]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun e _ ↦ ?_
  rw [walkAssignment_simplePath_one P e]

private lemma sum_ite_mem_arrows_neg_mul {V : Type*} {Q : V → V → Type*}
    [Finite V] [∀ a b, Finite (Q a b)] {U : Type*} [Fintype U]
    {od : U → V × V} [∀ u, Fintype (TauCeti.SimplePath Q (od u).1 (od u).2)]
    (f : PathFlow V Q U od) {a b : V} (e : Q a b) :
    (by classical exact ∑ u : U, ∑ P : TauCeti.SimplePath Q (od u).1 (od u).2,
      (if (⟨a, b, e⟩ : Σ x y, Q x y) ∈ P.1.arrows then (-1 : ℝ) else 0) * f u P) =
      -edgeFlow f e := by
  classical
  rw [edgeFlow_apply_eq_sum_filter, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [sum_simplePath_eq (od u).1 (od u).2, Finset.sum_filter, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  split_ifs <;> ring

private lemma lpMatrix_mulVec_inl_inl {V : Type*} {Q : V → V → Type*}
    [Finite V] [∀ a b, Finite (Q a b)] {U : Type*} [Fintype U]
    {od : U → V × V} [∀ u, Fintype (TauCeti.SimplePath Q (od u).1 (od u).2)]
    (x : lpCol Q od → ℝ) (u : U) :
    (lpMatrix Q od *ᵥ x) (.inl (.inl u)) =
      (∑ P ∈ TauCeti.simplePathFinset Q (od u).1 (od u).2, x (.inl ⟨u, P⟩)) + x (.inr u) := by
  classical
  simp only [lpMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
    Fintype.sum_sigma]
  have h1 :
      (∑ u' : U, ∑ P : TauCeti.SimplePath Q (od u').1 (od u').2,
        (if u = u' then (1 : ℝ) else 0) * x (.inl ⟨u', P⟩)) =
        ∑ P ∈ TauCeti.simplePathFinset Q (od u).1 (od u).2, x (.inl ⟨u, P⟩) := by
    have hcomm :
        (∑ u' : U, ∑ P : TauCeti.SimplePath Q (od u').1 (od u').2,
          (if u = u' then (1 : ℝ) else 0) * x (.inl ⟨u', P⟩)) =
          ∑ u' : U, if u = u' then
            ∑ P : TauCeti.SimplePath Q (od u').1 (od u').2, x (.inl ⟨u', P⟩) else 0 := by
      refine Finset.sum_congr rfl fun u' _ ↦ ?_
      split_ifs <;> simp
    rw [hcomm, Finset.sum_ite_eq]
    simp [sum_simplePath_eq]
  have h2 : (∑ u' : U, (if u = u' then (1 : ℝ) else 0) * x (.inr u')) = x (.inr u) := by
    simp
  rw [h1, h2]

private lemma lpMatrix_mulVec_inl_inr {V : Type*} {Q : V → V → Type*}
    [Finite V] [∀ a b, Finite (Q a b)] {U : Type*} [Fintype U]
    {od : U → V × V} [∀ u, Fintype (TauCeti.SimplePath Q (od u).1 (od u).2)]
    (x : lpCol Q od → ℝ) (u : U) :
    (lpMatrix Q od *ᵥ x) (.inl (.inr u)) =
      -((∑ P ∈ TauCeti.simplePathFinset Q (od u).1 (od u).2, x (.inl ⟨u, P⟩)) + x (.inr u)) := by
  classical
  simp only [lpMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
    Fintype.sum_sigma]
  have h1 :
      (∑ u' : U, ∑ P : TauCeti.SimplePath Q (od u').1 (od u').2,
        (if u = u' then (-1 : ℝ) else 0) * x (.inl ⟨u', P⟩)) =
        -∑ P ∈ TauCeti.simplePathFinset Q (od u).1 (od u).2, x (.inl ⟨u, P⟩) := by
    have hcomm :
        (∑ u' : U, ∑ P : TauCeti.SimplePath Q (od u').1 (od u').2,
          (if u = u' then (-1 : ℝ) else 0) * x (.inl ⟨u', P⟩)) =
          ∑ u' : U, if u = u' then
            -∑ P : TauCeti.SimplePath Q (od u').1 (od u').2, x (.inl ⟨u', P⟩) else 0 := by
      refine Finset.sum_congr rfl fun u' _ ↦ ?_
      split_ifs <;> simp [Finset.sum_neg_distrib]
    rw [hcomm, Finset.sum_ite_eq]
    simp [sum_simplePath_eq]
  have h2 : (∑ u' : U, (if u = u' then (-1 : ℝ) else 0) * x (.inr u')) = -x (.inr u) := by
    simp
  rw [h1, h2]
  ring

private lemma lpMatrix_mulVec_inr {V : Type*} {Q : V → V → Type*}
    [Finite V] [∀ a b, Finite (Q a b)] {U : Type*} [Fintype U]
    {od : U → V × V} [∀ u, Fintype (TauCeti.SimplePath Q (od u).1 (od u).2)]
    (x : lpCol Q od → ℝ) {a b : V} (e : Q a b) :
    (lpMatrix Q od *ᵥ x) (.inr ⟨a, b, e⟩) = -edgeFlow (fun u P ↦ x (.inl ⟨u, P⟩)) e := by
  classical
  simp only [lpMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
    Fintype.sum_sigma, zero_mul, Finset.sum_const_zero, add_zero]
  exact sum_ite_mem_arrows_neg_mul (fun u P ↦ x (.inl ⟨u, P⟩)) e

private lemma lpMatrix_transpose_mulVec_inr {V : Type*} {Q : V → V → Type*}
    [Fintype V] [∀ a b, Fintype (Q a b)] {U : Type*} [Fintype U]
    {od : U → V × V} (y : lpRow V Q U → ℝ) (u : U) :
    ((lpMatrix Q od)ᵀ *ᵥ y) (.inr u) = y (.inl (.inl u)) - y (.inl (.inr u)) := by
  classical
  simp only [lpMatrix, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
    Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, add_zero]
  simp [sub_eq_add_neg]

private lemma lpMatrix_transpose_mulVec_inl {V : Type*} {Q : V → V → Type*}
    [Fintype V] [∀ a b, Fintype (Q a b)] {U : Type*} [Fintype U]
    {od : U → V × V} (y : lpRow V Q U → ℝ) (u : U)
    (P : TauCeti.SimplePath Q (od u).1 (od u).2) :
    ((lpMatrix Q od)ᵀ *ᵥ y) (.inl ⟨u, P⟩) =
      (y (.inl (.inl u)) - y (.inl (.inr u))) -
        TauCeti.walkCost (fun a b e ↦ y (.inr ⟨a, b, e⟩)) P.1 := by
  classical
  simp only [lpMatrix, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
    Fintype.sum_sum_type, Fintype.sum_sigma]
  have h1 : (∑ u' : U, (if u' = u then (1 : ℝ) else 0) * y (.inl (.inl u'))) =
      y (.inl (.inl u)) := by
    simp
  have h2 : (∑ u' : U, (if u' = u then (-1 : ℝ) else 0) * y (.inl (.inr u'))) =
      -y (.inl (.inr u)) := by
    simp
  have h3 :
      (∑ a : V, ∑ b : V, ∑ e : Q a b,
        (if (⟨a, b, e⟩ : Σ x y, Q x y) ∈ P.1.arrows then (-1 : ℝ) else 0) *
          y (.inr ⟨a, b, e⟩)) =
        -TauCeti.walkCost (fun a b e ↦ y (.inr ⟨a, b, e⟩)) P.1 := by
    rw [← sum_ite_mem_arrows_mul (fun a b e ↦ y (.inr ⟨a, b, e⟩)) P, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> ring
  rw [h1, h2, h3]
  ring

private lemma lpCost_dotProduct {V : Type*} {Q : V → V → Type*}
    [Finite V] [∀ a b, Finite (Q a b)] {U : Type*} [Fintype U]
    {N : RoadNetwork V Q} {v lam : U → ℝ} {od : U → V × V}
    [∀ u, Fintype (TauCeti.SimplePath Q (od u).1 (od u).2)] (x : lpCol Q od → ℝ) :
    lpCost N v lam od ⬝ᵥ x =
      systemCost N.latency v lam (fun u P ↦ x (.inl ⟨u, P⟩)) (fun u ↦ x (.inr u)) := by
  rw [systemCost_def]
  simp only [lpCost, dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma]
  have h1 :
      (∑ u : U, ∑ P : TauCeti.SimplePath Q (od u).1 (od u).2,
        (v u * TauCeti.walkCost N.latency P.1) * x (.inl ⟨u, P⟩)) =
        ∑ u : U, v u * ∑ P ∈ TauCeti.simplePathFinset Q (od u).1 (od u).2,
          TauCeti.walkCost N.latency P.1 * x (.inl ⟨u, P⟩) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [sum_simplePath_eq (od u).1 (od u).2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    ring
  rw [h1, ← Finset.sum_add_distrib]

private lemma lpRHS_dotProduct {V : Type*} {Q : V → V → Type*}
    [Fintype V] [∀ a b, Fintype (Q a b)] {U : Type*} [Fintype U]
    (N : RoadNetwork V Q) (y : lpRow V Q U → ℝ) :
    lpRHS N ⬝ᵥ y =
      dualLPObj N (fun a b e ↦ y (.inr ⟨a, b, e⟩))
        (fun u ↦ y (.inl (.inl u)) - y (.inl (.inr u))) := by
  rw [dualLPObj_def, TauCeti.assignmentCost_def]
  simp only [lpRHS, dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma, one_mul, neg_mul,
    smul_eq_mul, Finset.sum_neg_distrib]
  have h1 :
      (∑ u : U, y (.inl (.inl u))) + -∑ u : U, y (.inl (.inr u)) =
        ∑ u : U, (y (.inl (.inl u)) - y (.inl (.inr u))) := by
    rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  rw [h1]
  ring

private lemma isIneqPrimalFeasible_lpMatrix_iff {V : Type*} {Q : V → V → Type*}
    [Finite V] [∀ a b, Finite (Q a b)] {U : Type*} [Fintype U]
    {N : RoadNetwork V Q} {od : U → V × V}
    [∀ u, Fintype (TauCeti.SimplePath Q (od u).1 (od u).2)]
    (x : lpCol Q od → ℝ) :
    LinearProgramming.IsIneqPrimalFeasible (lpMatrix Q od) (lpRHS N) x ↔
      IsLPFeasible N od (fun u P ↦ x (.inl ⟨u, P⟩)) (fun u ↦ x (.inr u)) := by
  rw [LinearProgramming.isIneqPrimalFeasible_iff, isLPFeasible_iff, isUnitSumFlow_iff]
  refine ⟨fun ⟨hAx, hx0⟩ ↦ ⟨fun u ↦ ?_, fun u P ↦ hx0 (.inl ⟨u, P⟩), fun u ↦ hx0 (.inr u),
      fun a b e ↦ ?_⟩,
    fun ⟨hunit, hf, hf₀, hcap⟩ ↦ ⟨fun r ↦ ?_, fun col ↦ ?_⟩⟩
  · have hge := hAx (.inl (.inl u))
    have hle := hAx (.inl (.inr u))
    rw [lpMatrix_mulVec_inl_inl] at hge
    rw [lpMatrix_mulVec_inl_inr] at hle
    change (1 : ℝ) ≤ _ at hge
    change (-1 : ℝ) ≤ _ at hle
    linarith
  · have hle := hAx (.inr ⟨a, b, e⟩)
    rw [lpMatrix_mulVec_inr] at hle
    change -N.capacity e ≤ _ at hle
    linarith
  · rcases r with (u | u) | ⟨a, b, e⟩
    · rw [lpMatrix_mulVec_inl_inl]
      change (1 : ℝ) ≤ _
      linarith [hunit u]
    · rw [lpMatrix_mulVec_inl_inr]
      change (-1 : ℝ) ≤ _
      linarith [hunit u]
    · rw [lpMatrix_mulVec_inr]
      change -N.capacity e ≤ _
      linarith [hcap e]
  · rcases col with ⟨u, P⟩ | u
    · exact hf u P
    · exact hf₀ u

private lemma isDualLPFeasible_of_isIneqDualFeasible {V : Type*} {Q : V → V → Type*}
    [Fintype V] [∀ a b, Fintype (Q a b)] {U : Type*} [Fintype U]
    {N : RoadNetwork V Q} {od : U → V × V} {v lam : U → ℝ}
    {y : lpRow V Q U → ℝ}
    (hy : LinearProgramming.IsIneqDualFeasible (lpMatrix Q od) (lpCost N v lam od) y) :
    IsDualLPFeasible N od v lam
      (fun a b e ↦ y (.inr ⟨a, b, e⟩))
      (fun u ↦ y (.inl (.inl u)) - y (.inl (.inr u))) := by
  refine ⟨fun a b e ↦ hy.nonneg (.inr ⟨a, b, e⟩), fun u P ↦ ?_, fun u ↦ ?_⟩
  · have hle := hy.le (.inl ⟨u, P⟩)
    rw [lpMatrix_transpose_mulVec_inl] at hle
    change _ ≤ v u * TauCeti.walkCost N.latency P.1 at hle
    rw [pathCost_def]
    linarith
  · have hle := hy.le (.inr u)
    rw [lpMatrix_transpose_mulVec_inr] at hle
    exact hle

private lemma exists_isIneqDualFeasible_of_isDualLPFeasible {V : Type*} {Q : V → V → Type*}
    [Fintype V] [∀ a b, Fintype (Q a b)] {U : Type*} [Fintype U]
    {N : RoadNetwork V Q} {od : U → V × V} {v lam : U → ℝ}
    {τ : TauCeti.Assignment Q ℝ} {μ : U → ℝ}
    (hdual : IsDualLPFeasible N od v lam τ μ) :
    ∃ y : lpRow V Q U → ℝ,
      LinearProgramming.IsIneqDualFeasible (lpMatrix Q od) (lpCost N v lam od) y ∧
        lpRHS N ⬝ᵥ y = dualLPObj N τ μ := by
  let y : lpRow V Q U → ℝ := fun r ↦
    match r with
    | .inl (.inl u) => max (μ u) 0
    | .inl (.inr u) => max (-μ u) 0
    | .inr ⟨_, _, e⟩ => τ e
  have hdiff : ∀ u, y (.inl (.inl u)) - y (.inl (.inr u)) = μ u := fun u ↦ by
    rcases le_total (μ u) 0 with hu | hu <;> simp [y, hu]
  refine ⟨y, ⟨fun col ↦ ?_, fun r ↦ ?_⟩, ?_⟩
  · rcases col with ⟨u, P⟩ | u
    · rw [lpMatrix_transpose_mulVec_inl, hdiff u]
      have hτ_eq : (fun a b e ↦ y (.inr ⟨a, b, e⟩)) = τ := rfl
      rw [hτ_eq]
      have hP := hdual.le_pathCost u P
      rw [pathCost_def] at hP
      change _ ≤ v u * TauCeti.walkCost N.latency P.1
      linarith
    · rw [lpMatrix_transpose_mulVec_inr, hdiff u]
      exact hdual.le_outside u
  · rcases r with (u | u) | ⟨a, b, e⟩
    · exact le_max_right _ 0
    · exact le_max_right _ 0
    · exact hdual.toll_nonneg e
  · rw [lpRHS_dotProduct]
    have hτ_eq : (fun a b e ↦ y (.inr ⟨a, b, e⟩)) = τ := rfl
    have hμ_eq : (fun u ↦ y (.inl (.inl u)) - y (.inl (.inr u))) = μ := funext hdiff
    rw [hτ_eq, hμ_eq]

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ a b, Fintype (Q a b)]
  {U : Type*} [Fintype U]

/-- Unconditional strong LP duality in joint dual form: for any road network `N`, user O-D
assignment `od`, values of time `v`, and outside-option costs `lam`, there exist primal LP-optimal
flows `(f*, f₀*)` and dual LP-optimal `(τ*, μ*)` attaining zero duality gap. -/
theorem exists_lpOptimal_and_dualLPOptimal
    (N : RoadNetwork V Q) (od : U → V × V) (v lam : U → ℝ) :
    ∃ (f : PathFlow V Q U od) (f₀ : U → ℝ) (τ : TauCeti.Assignment Q ℝ) (μ : U → ℝ),
      IsLPOptimal N od v lam f f₀ ∧
        IsDualLPOptimal N od v lam τ μ ∧
        systemCost N.latency v lam f f₀ = dualLPObj N τ μ := by
  classical
  let _ : ∀ s t, Fintype (TauCeti.SimplePath Q s t) :=
    fun s t ↦ Fintype.ofFinite (TauCeti.SimplePath Q s t)
  have hP : ∃ x : lpCol Q od → ℝ,
      LinearProgramming.IsIneqPrimalFeasible (lpMatrix Q od) (lpRHS N) x := by
    obtain ⟨f, f₀, hfeas⟩ := exists_isIPFeasible N od
    refine ⟨Sum.elim (fun p ↦ f p.1 p.2) f₀, (isIneqPrimalFeasible_lpMatrix_iff _).mpr ?_⟩
    exact hfeas.to_isLPFeasible
  have hD : ∃ y : lpRow V Q U → ℝ,
      LinearProgramming.IsIneqDualFeasible (lpMatrix Q od) (lpCost N v lam od) y := by
    have hdual0 : IsDualLPFeasible N od v lam 0
        (fun u ↦ minUserCost N.latency 0 (v u) (lam u) (od u)) :=
      isDualLPFeasible_iff_minUserCost.mpr ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    obtain ⟨y, hy, -⟩ := exists_isIneqDualFeasible_of_isDualLPFeasible hdual0
    exact ⟨y, hy⟩
  obtain ⟨xOpt, yOpt, hxOpt, hyOpt, hEq⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP hD
  let fOpt : PathFlow V Q U od := fun u P ↦ xOpt (.inl ⟨u, P⟩)
  let f₀Opt : U → ℝ := fun u ↦ xOpt (.inr u)
  let τOpt : TauCeti.Assignment Q ℝ := fun a b e ↦ yOpt (.inr ⟨a, b, e⟩)
  let μOpt : U → ℝ := fun u ↦ yOpt (.inl (.inl u)) - yOpt (.inl (.inr u))
  have hfOpt : IsLPOptimal N od v lam fOpt f₀Opt := by
    refine ⟨(isIneqPrimalFeasible_lpMatrix_iff xOpt).mp hxOpt.isIneqPrimalFeasible,
      fun f' f₀' hf' ↦ ?_⟩
    let x' : lpCol Q od → ℝ := Sum.elim (fun p ↦ f' p.1 p.2) f₀'
    have hx' : LinearProgramming.IsIneqPrimalFeasible (lpMatrix Q od) (lpRHS N) x' :=
      (isIneqPrimalFeasible_lpMatrix_iff x').mpr hf'
    have hle := hxOpt.le_dotProduct hx'
    rw [lpCost_dotProduct, lpCost_dotProduct] at hle
    exact hle
  have hdualOpt : IsDualLPOptimal N od v lam τOpt μOpt := by
    refine ⟨isDualLPFeasible_of_isIneqDualFeasible hyOpt.isIneqDualFeasible,
      fun τ' μ' hdual' ↦ ?_⟩
    obtain ⟨y', hy', hobj'⟩ := exists_isIneqDualFeasible_of_isDualLPFeasible hdual'
    have hle := hyOpt.dotProduct_le hy'
    rw [hobj', lpRHS_dotProduct] at hle
    exact hle
  rw [lpCost_dotProduct, lpRHS_dotProduct] at hEq
  exact ⟨fOpt, f₀Opt, τOpt, μOpt, hfOpt, hdualOpt, hEq⟩

/-- Unconditional strong LP duality in toll-only dual form: for any road network `N`, user O-D
assignment `od`, values of time `v`, and outside-option costs `lam`, there exist primal LP-optimal
flows `(f*, f₀*)` and toll-dual optimal `τ*` attaining zero duality gap. -/
theorem exists_lpOptimal_and_tollDualOptimal
    (N : RoadNetwork V Q) (od : U → V × V) (v lam : U → ℝ) :
    ∃ (f : PathFlow V Q U od) (f₀ : U → ℝ) (τ : TauCeti.Assignment Q ℝ),
      IsLPOptimal N od v lam f f₀ ∧
        IsTollDualOptimal N od v lam τ ∧
        systemCost N.latency v lam f f₀ = tollDualObj N od v lam τ := by
  obtain ⟨f, f₀, τ, μ, hf, hdual, hEq⟩ := exists_lpOptimal_and_dualLPOptimal N od v lam
  obtain ⟨htoll, hμ⟩ := isDualLPOptimal_iff_isTollDualOptimal.mp hdual
  refine ⟨f, f₀, τ, hf, htoll, ?_⟩
  rw [hEq, dualLPObj_def, tollDualObj_def]
  have hsum : ∑ u : U, μ u = ∑ u : U, minUserCost N.latency τ (v u) (lam u) (od u) :=
    Finset.sum_congr rfl fun u _ ↦ hμ u
  rw [hsum]

/-- Equilibrium and complementary slackness at LP optimality: for any primal LP-optimal `(f, f₀)`
and dual LP-optimal `(τ, μ)`:
1. `(f, f₀)` is a non-atomic user equilibrium under tolls `τ`;
2. every user's dual potential `μ u` equals `minUserCost N.latency τ (v u) (lam u) (od u)`;
3. complementary slackness holds on every edge: `edgeFlow f e < N.capacity e → τ e = 0`. -/
theorem isNonAtomicEquilibrium_of_lpOptimal_and_dualOptimal
    {N : RoadNetwork V Q} {od : U → V × V} {v lam : U → ℝ}
    {f : PathFlow V Q U od} {f₀ : U → ℝ}
    {τ : TauCeti.Assignment Q ℝ} {μ : U → ℝ}
    (hf : IsLPOptimal N od v lam f f₀)
    (hdual : IsDualLPOptimal N od v lam τ μ) :
    IsNonAtomicEquilibrium N.latency od v lam τ f f₀ ∧
      (∀ u, μ u = minUserCost N.latency τ (v u) (lam u) (od u)) ∧
      ∀ ⦃a b : V⦄ (e : Q a b), edgeFlow f e < N.capacity e → τ e = 0 := by
  have hμ_eq : ∀ u, μ u = minUserCost N.latency τ (v u) (lam u) (od u) :=
    (isDualLPOptimal_iff_isTollDualOptimal.mp hdual).2
  have hgap : systemCost N.latency v lam f f₀ = dualLPObj N τ μ := by
    obtain ⟨f', f₀', τ', μ', hf', hdual', hEq'⟩ :=
      exists_lpOptimal_and_dualLPOptimal N od v lam
    have h1 := dualLP_weak_duality hf.to_isLPFeasible hdual.to_isDualLPFeasible
    have h2 := hf.systemCost_le hf'.to_isLPFeasible
    have h3 := hdual.dualLPObj_le hdual'.to_isDualLPFeasible
    linarith
  have hf_feas := hf.to_isLPFeasible
  have hd_feas := hdual.to_isDualLPFeasible
  let pathSlack : U → ℝ := fun u ↦
    (∑ P ∈ TauCeti.simplePathFinset Q (od u).1 (od u).2,
      (pathCost N.latency τ (v u) P - μ u) * f u P) + (lam u - μ u) * f₀ u
  have hpathSlack_nonneg : ∀ u, 0 ≤ pathSlack u := fun u ↦
    add_nonneg
      (Finset.sum_nonneg fun P _ ↦
        mul_nonneg (sub_nonneg.mpr (hd_feas.le_pathCost u P)) (hf_feas.nonneg u P))
      (mul_nonneg (sub_nonneg.mpr (hd_feas.le_outside u)) (hf_feas.outside_nonneg u))
  have hsum_pathSlack :
      ∑ u : U, pathSlack u =
        systemCost N.latency v lam f f₀ + TauCeti.assignmentCost τ (edgeFlow f) -
          ∑ u : U, μ u := by
    rw [systemCost_add_toll_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hμ_u :
        μ u = (∑ P ∈ TauCeti.simplePathFinset Q (od u).1 (od u).2, μ u * f u P) +
          μ u * f₀ u := by
      calc
        μ u = μ u * ((∑ P ∈ TauCeti.simplePathFinset Q (od u).1 (od u).2, f u P) + f₀ u) := by
          rw [hf_feas.unitSum u, mul_one]
        _ = (∑ P ∈ TauCeti.simplePathFinset Q (od u).1 (od u).2, μ u * f u P) +
              μ u * f₀ u := by
          rw [mul_add, Finset.mul_sum]
    rw [hμ_u]
    have hsub_paths :
        (∑ P ∈ TauCeti.simplePathFinset Q (od u).1 (od u).2,
          pathCost N.latency τ (v u) P * f u P) -
        (∑ P ∈ TauCeti.simplePathFinset Q (od u).1 (od u).2, μ u * f u P) =
        ∑ P ∈ TauCeti.simplePathFinset Q (od u).1 (od u).2,
          (pathCost N.latency τ (v u) P - μ u) * f u P := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      ring
    dsimp only [pathSlack]
    linarith
  have hcapSlack_nonneg :
      0 ≤ TauCeti.assignmentCost τ N.capacity - TauCeti.assignmentCost τ (edgeFlow f) :=
    sub_nonneg.mpr (assignmentCost_le_capacity_of_isLPFeasible hd_feas.toll_nonneg hf_feas)
  have hdecomp :
      (∑ u : U, pathSlack u) +
        (TauCeti.assignmentCost τ N.capacity - TauCeti.assignmentCost τ (edgeFlow f)) = 0 := by
    rw [hsum_pathSlack]
    rw [dualLPObj_def] at hgap
    linarith
  obtain ⟨hsum_ps_zero, hcap_zero⟩ :=
    (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun u _ ↦ hpathSlack_nonneg u)
      hcapSlack_nonneg).mp hdecomp
  have hps_zero : ∀ u, pathSlack u = 0 := fun u ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun u' _ ↦ hpathSlack_nonneg u').mp
      hsum_ps_zero u (Finset.mem_univ u)
  have hterm_nonneg : ∀ u,
      0 ≤ ∑ P' ∈ TauCeti.simplePathFinset Q (od u).1 (od u).2,
        (pathCost N.latency τ (v u) P' - μ u) * f u P' := fun u ↦
    Finset.sum_nonneg fun P' _ ↦
      mul_nonneg (sub_nonneg.mpr (hd_feas.le_pathCost u P')) (hf_feas.nonneg u P')
  have hout_nonneg : ∀ u, 0 ≤ (lam u - μ u) * f₀ u := fun u ↦
    mul_nonneg (sub_nonneg.mpr (hd_feas.le_outside u)) (hf_feas.outside_nonneg u)
  refine ⟨⟨hf_feas.unitSum, hf_feas.nonneg, hf_feas.outside_nonneg, ?_, ?_⟩, hμ_eq, ?_⟩
  · intro u P hpos
    have hpaths_zero :=
      (add_eq_zero_iff_of_nonneg (hterm_nonneg u) (hout_nonneg u)).mp (hps_zero u) |>.1
    have hP_zero := (Finset.sum_eq_zero_iff_of_nonneg fun P' _ ↦
      mul_nonneg (sub_nonneg.mpr (hd_feas.le_pathCost u P')) (hf_feas.nonneg u P')).mp
      hpaths_zero P (TauCeti.mem_simplePathFinset P)
    have hsub : pathCost N.latency τ (v u) P - μ u = 0 :=
      (mul_eq_zero.mp hP_zero).resolve_right hpos.ne'
    linarith [hμ_eq u]
  · intro u hpos
    have hout_zero :=
      (add_eq_zero_iff_of_nonneg (hterm_nonneg u) (hout_nonneg u)).mp (hps_zero u) |>.2
    have hsub : lam u - μ u = 0 := (mul_eq_zero.mp hout_zero).resolve_right hpos.ne'
    linarith [hμ_eq u]
  · intro a b e hlt
    have hdiff_eq :
        TauCeti.assignmentCost τ N.capacity - TauCeti.assignmentCost τ (edgeFlow f) =
          ∑ x : V, ∑ y : V, ∑ e' : Q x y, (N.capacity e' - edgeFlow f e') * τ e' := by
      simp only [TauCeti.assignmentCost_def, smul_eq_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
        Finset.sum_congr rfl fun e' _ ↦ ?_
      ring
    rw [hdiff_eq] at hcap_zero
    have hnonneg : ∀ x y (e' : Q x y), 0 ≤ (N.capacity e' - edgeFlow f e') * τ e' :=
      fun x y e' ↦ mul_nonneg (sub_nonneg.mpr (hf_feas.capacity_le e')) (hd_feas.toll_nonneg e')
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
      Finset.sum_nonneg fun y _ ↦ Finset.sum_nonneg fun e' _ ↦ hnonneg x y e').mp
      hcap_zero a (Finset.mem_univ a)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
      Finset.sum_nonneg fun e' _ ↦ hnonneg a y e').mp
      h1 b (Finset.mem_univ b)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun e' _ ↦ hnonneg a b e').mp
      h2 e (Finset.mem_univ e)
    exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hlt.ne')

end StrongDuality

/-! ### Dual supergradient identity -/

section Subgradient

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ a b, Fintype (Q a b)]
  {U : Type*} [Fintype U]

/-- Concave dual supergradient inequality: for any toll vector `τ` and any non-atomic user
equilibrium `(f, f₀)` under `τ`, the excess edge flow `edgeFlow f - N.capacity` is a supergradient
of the concave toll-only dual objective `tollDualObj N od v lam` at `τ`. -/
theorem tollDualObj_subgradient
    {N : RoadNetwork V Q} {od : U → V × V} {v lam : U → ℝ}
    {τ : TauCeti.Assignment Q ℝ} {f : PathFlow V Q U od} {f₀ : U → ℝ}
    (heq : IsNonAtomicEquilibrium N.latency od v lam τ f f₀)
    (τ' : TauCeti.Assignment Q ℝ) :
    tollDualObj N od v lam τ' - tollDualObj N od v lam τ ≤
      TauCeti.assignmentCost (τ' - τ) (edgeFlow f - N.capacity) := by
  rw [tollDualObj_def, tollDualObj_def,
    TauCeti.assignmentCost_sub_right, TauCeti.assignmentCost_sub_left,
    TauCeti.assignmentCost_sub_left]
  have heq_cost := heq.cost_eq_minUserCost
  have hle_cost := sum_minUserCost_le N.latency v lam τ' heq.unitSum heq.nonneg heq.outside_nonneg
  linarith

end Subgradient

end Papers.arxiv_2203_17150
