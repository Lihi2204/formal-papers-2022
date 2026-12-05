module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Descartes's "Rule of
   Signs'' and Poincar\'e's Positivstellensatz", arXiv:2209.15599,
   https://arxiv.org/abs/2209.15599. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2209_15599.PositiveCoeffs
public import Papers.arxiv_2209_15599.SignVariations
public import Papers.arxiv_2209_15599.TrigIdentity

import PaperLib.Algebra.Polynomial.RealNonnegative
import PaperLib.FieldTheory.IsRealClosed.Polynomial
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Algebra.Polynomial.Eval.Infinity

/-!
# Poincaré's Positivstellensatz and Descartes-Defect Elimination

This module formalizes the two main theorems (Section 1 and Section 2) of Melvyn B. Nathanson,
*Descartes's "Rule of Signs'' and Poincaré's Positivstellensatz* (`arXiv:2209.15599`):

1. **Poincaré's Positivstellensatz** (`\label{Poincare:theorem:no-p}`): a monic polynomial
   `F : ℝ[X]` satisfies `∀ x > 0, 0 < F.eval x` if and only if there exists a nonzero polynomial
   `G : ℝ[X]` with nonnegative coefficients such that `F * G` has nonnegative coefficients
   (equivalently `V(F * G) = ν(F * G) = 0`).
2. **Descartes-defect elimination** (`\label{Poincare:theorem:yes-p}`): if a monic polynomial
   `F : ℝ[X]` has `p = posRootCount F` positive roots (counted with multiplicity), so that
   `V(F) = p + ν(F)` with `Even (ν(F))`, then there exists a nonzero polynomial `K : ℝ[X]` such
   that `V(F * K) = Z(F * K) = p` and `ν(F * K) = 0`.

Following Section 2 of the paper, any monic `F : ℝ[X]` splits as `F = F₁ * F₂ * F₃ * F₄` via
`Polynomial.exists_prod_linear_mul_quadratics_of_isRealClosed`, where `F₁` collects nonpositive
real roots, `F₂` collects left/imaginary-axis irreducible quadratics `X^2 - 2α X + β^2`
(`α ≤ 0`), `F₃` collects right-half-plane irreducible quadratics (`α > 0`), and `F₄` collects
positive real roots. Multiplying `F₃` by `G = ∏ rootPairMultiplier α γ` yields `L = F₁ F₂ F₃ G`
with nonnegative coefficients, and when `F₄ ≠ 1`, multiplying `F₄` by `H = ∏ (X^q - α^q)/(X - α)`
for `q = L.natDegree + 1` produces `M = ∏ (X^q - α^q)` with `V(M) = p`, so `K = G * H` gives
`V(F * K) = V(L * M) = V(M) = p`.

## Main declarations

* `Papers.«arxiv-2209.15599».poincare_positivstellensatz_exists_multiplier`: helper constructing
  nonzero `G` with `G.HasNonnegCoeffs` and `(F * G).HasNonnegCoeffs` when `F` has no positive
  roots.
* `Papers.«arxiv-2209.15599».poincare_positivstellensatz`:
  Theorem `\label{Poincare:theorem:no-p}` (positivity equivalence).
* `Papers.«arxiv-2209.15599».poincare_positivstellensatz_rule_of_signs`:
  equivalent `V(FG) = ν(FG) = 0` formulation after `\label{Poincare:theorem:no-p}`.
* `Papers.«arxiv-2209.15599».poincare_remove_descartesDefect`:
  Theorem `\label{Poincare:theorem:yes-p}` (Descartes-defect elimination).
* `Papers.«arxiv-2209.15599».example_no_pos_roots_certificate`,
  `Papers.«arxiv-2209.15599».example_remove_descartesDefect_cubic`: concrete non-vacuity and
  joint-satisfiability witnesses.

## Source correspondence

* `main.tex` (`arXiv:2209.15599`):
  - `\label{Poincare:theorem:no-p}`: `poincare_positivstellensatz`,
    `poincare_positivstellensatz_rule_of_signs`.
  - `\label{Poincare:theorem:yes-p}`: `poincare_remove_descartesDefect`.
  - Section 2 decomposition (`F = F₁ F₂ F₃ F₄`, `G`, `L`, `H`, `M`): private decomposition lemmas
    and `poincare_positivstellensatz_exists_multiplier`.
-/

public section

namespace Papers.arxiv_2209_15599

open Polynomial

section Decomposition

private lemma monic_irreducible_quadratic_eq_rootPair {q : ℝ[X]}
    (hqm : q.Monic) (hqi : Irreducible q) (hqd : q.natDegree = 2) :
    ∃ α γ : ℝ, γ ≠ 0 ∧ q = rootPairQuadratic α γ := by
  obtain ⟨α, s, hs_pos, rfl⟩ :=
    isMonicIrreducibleQuadratic_iff_exists_sq_add_C_pos.mp
      (isMonicIrreducibleQuadratic_iff.mpr ⟨hqm, hqd, hqi⟩)
  refine ⟨α, Real.sqrt s, (Real.sqrt_pos.mpr hs_pos).ne', ?_⟩
  rw [rootPairQuadratic_def, Real.sq_sqrt hs_pos.le]
  calc
    (X - C α) ^ 2 + C s = X ^ 2 - 2 * C α * X + C α ^ 2 + C s := by ring
    _ = X ^ 2 - C (2 * α) * X + C (α ^ 2 + s) := by
      simp only [C_mul, C_add, C_pow, C_ofNat]
      ring

private lemma rootPairQuadratic_hasNonnegCoeffs_of_nonpos {α γ : ℝ} (hα : α ≤ 0) :
    (rootPairQuadratic α γ).HasNonnegCoeffs := by
  have heq : rootPairQuadratic α γ = X ^ 2 + C (-2 * α) * X + C (α ^ 2 + γ ^ 2) := by
    rw [rootPairQuadratic_def]
    simp only [C_neg, C_mul, neg_mul, sub_eq_add_neg]
  rw [heq]
  exact hasNonnegCoeffs_quadratic_of_coeff_nonneg (by linarith)
    (add_nonneg (sq_nonneg α) (sq_nonneg γ))

private noncomputable def quadraticMultiplier (q : ℝ[X]) : ℝ[X] := by
  classical
  exact if h : ∃ α γ : ℝ, 0 < α ∧ γ ≠ 0 ∧ q = rootPairQuadratic α γ then
    rootPairMultiplier h.choose h.choose_spec.choose
  else 1

private lemma quadraticMultiplier_ne_zero {q : ℝ[X]} : quadraticMultiplier q ≠ 0 := by
  classical
  rw [quadraticMultiplier]
  split_ifs with h
  · obtain ⟨hα, hγ, _⟩ := h.choose_spec.choose_spec
    exact rootPairMultiplier_ne_zero hα hγ
  · exact one_ne_zero

private lemma hasNonnegCoeffs_quadraticMultiplier {q : ℝ[X]} :
    (quadraticMultiplier q).HasNonnegCoeffs := by
  classical
  rw [quadraticMultiplier]
  split_ifs with h
  · obtain ⟨hα, hγ, _⟩ := h.choose_spec.choose_spec
    rw [Polynomial.hasNonnegCoeffs_iff]
    exact coeff_rootPairMultiplier_nonneg hα hγ
  · exact Polynomial.hasNonnegCoeffs_one

private lemma hasNonnegCoeffs_mul_quadraticMultiplier {q : ℝ[X]}
    (hqm : q.Monic) (hqi : Irreducible q) (hqd : q.natDegree = 2) :
    (q * quadraticMultiplier q).HasNonnegCoeffs := by
  classical
  rw [quadraticMultiplier]
  split_ifs with h
  · obtain ⟨hα, hγ, hq_eq⟩ := h.choose_spec.choose_spec
    rw [Polynomial.hasNonnegCoeffs_iff]
    intro k
    have hmul : q * rootPairMultiplier h.choose h.choose_spec.choose =
        rootPairQuadratic h.choose h.choose_spec.choose *
          rootPairMultiplier h.choose h.choose_spec.choose := by
      nth_rw 1 [hq_eq]
    rw [hmul]
    exact coeff_rootPairQuadratic_mul_rootPairMultiplier_nonneg hα hγ k
  · obtain ⟨α, γ, hγ, hq_eq⟩ := monic_irreducible_quadratic_eq_rootPair hqm hqi hqd
    have hα_nonpos : α ≤ 0 := by
      by_contra hα_pos
      push Not at hα_pos
      exact h ⟨α, γ, hα_pos, hγ, hq_eq⟩
    rw [mul_one, hq_eq]
    exact rootPairQuadratic_hasNonnegCoeffs_of_nonpos hα_nonpos

private lemma prod_mul_prod_map {α β : Type*} [CommMonoid β] (S : Multiset α) (f g : α → β) :
    (S.map f).prod * (S.map g).prod = (S.map fun a ↦ f a * g a).prod := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_cons, Multiset.prod_cons, mul_mul_mul_comm, ih]

private lemma exists_multiplier_for_nonpos_linear_and_quadratics
    {S : Multiset ℝ} (hS : ∀ r ∈ S, r ≤ 0)
    {Q : Multiset ℝ[X]} (hQ : ∀ q ∈ Q, q.Monic ∧ Irreducible q ∧ q.natDegree = 2) :
    ∃ G : ℝ[X], G ≠ 0 ∧ G.HasNonnegCoeffs ∧
      ((S.map fun r ↦ X - C r).prod * Q.prod * G).HasNonnegCoeffs := by
  refine ⟨(Q.map quadraticMultiplier).prod, ?_, ?_, ?_⟩
  · refine Multiset.prod_ne_zero fun h0 ↦ ?_
    rw [Multiset.mem_map] at h0
    obtain ⟨q, _, hq0⟩ := h0
    exact quadraticMultiplier_ne_zero hq0
  · refine hasNonnegCoeffs_multisetProd ?_
    intro g hg
    rw [Multiset.mem_map] at hg
    obtain ⟨q, _, rfl⟩ := hg
    exact hasNonnegCoeffs_quadraticMultiplier
  · have hlin : ((S.map fun r ↦ X - C r).prod).HasNonnegCoeffs := by
      refine hasNonnegCoeffs_multisetProd ?_
      intro p hp
      rw [Multiset.mem_map] at hp
      obtain ⟨r, hrS, rfl⟩ := hp
      exact hasNonnegCoeffs_X_sub_C_of_nonpos (hS r hrS)
    have hprod_mul : Q.prod * (Q.map quadraticMultiplier).prod =
        (Q.map fun q ↦ q * quadraticMultiplier q).prod := by
      have := prod_mul_prod_map Q id quadraticMultiplier
      simp only [Multiset.map_id', id_eq] at this
      exact this
    have hquad_pos : (Q.prod * (Q.map quadraticMultiplier).prod).HasNonnegCoeffs := by
      rw [hprod_mul]
      refine hasNonnegCoeffs_multisetProd ?_
      intro p hp
      rw [Multiset.mem_map] at hp
      obtain ⟨q, hqQ, rfl⟩ := hp
      obtain ⟨hqm, hqi, hqd⟩ := hQ q hqQ
      exact hasNonnegCoeffs_mul_quadraticMultiplier hqm hqi hqd
    rw [mul_assoc]
    exact hlin.mul hquad_pos

private noncomputable def rootGeomMultiplier (α : ℝ) (q : ℕ) : ℝ[X] :=
  ∑ i ∈ Finset.range q, monomial i (α ^ (q - 1 - i))

private lemma rootGeomMultiplier_mul_X_sub_C (α : ℝ) (q : ℕ) :
    (X - C α) * rootGeomMultiplier α q = X ^ q - C (α ^ q) := by
  rw [rootGeomMultiplier]
  induction q with
  | zero => simp
  | succ q ih =>
    by_cases hq0 : q = 0
    · subst hq0
      simp
    · have hsum_split :
          ∑ i ∈ Finset.range (q + 1), monomial i (α ^ (q + 1 - 1 - i)) =
            monomial q 1 +
              C α * ∑ i ∈ Finset.range q, monomial i (α ^ (q - 1 - i)) := by
        rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Finset.mul_sum,
          add_comm]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_lt : i < q := Finset.mem_range.mp hi
        have hexp : q - i = (q - 1 - i) + 1 := by omega
        rw [C_mul_monomial, hexp, pow_succ']
      rw [hsum_split, mul_add]
      have ih' : (X - C α) * (C α * ∑ i ∈ Finset.range q, monomial i (α ^ (q - 1 - i))) =
          C α * (X ^ q - C (α ^ q)) := by
        calc
          (X - C α) * (C α * ∑ i ∈ Finset.range q, monomial i (α ^ (q - 1 - i)))
            = C α * ((X - C α) * ∑ i ∈ Finset.range q, monomial i (α ^ (q - 1 - i))) := by ring
          _ = C α * (X ^ q - C (α ^ q)) := by rw [ih]
      have hlead : (X - C α) * monomial q (1 : ℝ) = X ^ (q + 1) - C α * X ^ q := by
        rw [monomial_one_right_eq_X_pow, sub_mul, ← pow_succ']
      rw [hlead, ih', mul_sub, ← C_mul, ← pow_succ']
      ring

private lemma rootGeomMultiplier_ne_zero (α : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    rootGeomMultiplier α q ≠ 0 := by
  intro hzero
  have hmul := congrArg ((X - C α) * ·) hzero
  rw [mul_zero, rootGeomMultiplier_mul_X_sub_C] at hmul
  have hcoeff := congrArg (fun P : ℝ[X] ↦ P.coeff q) hmul
  rw [coeff_sub, coeff_X_pow_self, coeff_C, ite_eq_right_iff.mpr (by omega), sub_zero,
    coeff_zero] at hcoeff
  norm_num at hcoeff

private lemma multisetProd_X_sub_C_filter_split (S : Multiset ℝ) :
    (S.map fun r ↦ X - C r).prod =
      ((S.filter (· ≤ 0)).map fun r ↦ X - C r).prod *
        ((S.filter (0 < ·)).map fun r ↦ X - C r).prod := by
  have hpart : S = S.filter (· ≤ 0) + S.filter (0 < ·) := by
    ext r
    simp only [Multiset.count_add, Multiset.count_filter]
    split_ifs with h1 h2
    · linarith
    · simp
    · simp
    · linarith
  conv_lhs => rw [hpart, Multiset.map_add, Multiset.prod_add]

private lemma expand_prod_X_sub_C_pow (S : Multiset ℝ) (q : ℕ) :
    ((S.map fun α ↦ X - C (α ^ q)).prod).expand ℝ q =
      (S.map fun α ↦ X ^ q - C (α ^ q)).prod := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons α S ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      map_mul, map_sub, expand_X, expand_C, ih]

end Decomposition

section Positivstellensatz

/-- Given any monic `F : ℝ[X]` with no positive roots, constructs a nonzero polynomial `G` with
nonnegative coefficients such that `F * G` has nonnegative coefficients. -/
theorem poincare_positivstellensatz_exists_multiplier {F : ℝ[X]} (hF_monic : F.Monic)
    (hF_pos : ∀ x : ℝ, 0 < x → 0 < F.eval x) :
    ∃ G : ℝ[X], G ≠ 0 ∧ G.HasNonnegCoeffs ∧ (F * G).HasNonnegCoeffs := by
  obtain ⟨Q, hQ, hFfac⟩ := exists_prod_linear_mul_quadratics_of_isRealClosed hF_monic.ne_zero
  have hS_nonpos : ∀ r ∈ F.roots, r ≤ 0 := by
    intro r hr
    by_contra hr_pos
    push Not at hr_pos
    exact (hF_pos r hr_pos).ne' (isRoot_of_mem_roots hr)
  obtain ⟨G, hG0, hGpos, hFGpos⟩ :=
    exists_multiplier_for_nonpos_linear_and_quadratics hS_nonpos hQ
  have hF_eq : F = (F.roots.map fun r ↦ X - C r).prod * Q.prod := by
    simpa [hF_monic.leadingCoeff] using hFfac
  refine ⟨G, hG0, hGpos, ?_⟩
  rw [hF_eq]
  exact hFGpos

/-- **Poincaré's Positivstellensatz** (`\label{Poincare:theorem:no-p}`): a monic polynomial
`F : ℝ[X]` is strictly positive for all `x > 0` if and only if there exists a nonzero polynomial
`G : ℝ[X]` with nonnegative coefficients such that `F * G` has nonnegative coefficients. -/
theorem poincare_positivstellensatz {F : ℝ[X]} (hF_monic : F.Monic) :
    (∀ x : ℝ, 0 < x → 0 < F.eval x) ↔
      ∃ G : ℝ[X], G ≠ 0 ∧ G.HasNonnegCoeffs ∧ (F * G).HasNonnegCoeffs := by
  refine ⟨poincare_positivstellensatz_exists_multiplier hF_monic, ?_⟩
  rintro ⟨G, hG0, hGpos, hFGpos⟩ x hx
  have hG_eval : 0 < G.eval x := hasNonnegCoeffs_eval_pos_of_pos hGpos hG0 hx
  have hFG0 : F * G ≠ 0 := mul_ne_zero hF_monic.ne_zero hG0
  have hFG_eval : 0 < (F * G).eval x := hasNonnegCoeffs_eval_pos_of_pos hFGpos hFG0 hx
  rw [eval_mul] at hFG_eval
  exact (mul_pos_iff_of_pos_right hG_eval).mp hFG_eval

private lemma eval_pos_of_monic_of_posRootCount_eq_zero {F : ℝ[X]} (hF_monic : F.Monic)
    (hZ : posRootCount F = 0) {x : ℝ} (hx : 0 < x) :
    0 < F.eval x := by
  have hnot_root : ∀ y : ℝ, 0 < y → ¬ F.IsRoot y := by
    intro y hy hroot
    have hmem : y ∈ F.roots := (mem_roots hF_monic.ne_zero).mpr hroot
    have hpos : 0 < posRootCount F := by
      rw [posRootCount_def, Multiset.countP_pos]
      exact ⟨y, hmem, hy⟩
    omega
  by_contra hle
  push Not at hle
  have hlt : F.eval x < 0 := lt_of_le_of_ne hle (hnot_root x hx)
  obtain ⟨B, hB⟩ := exists_sign_atTop F
  set M := max (x + 1) (B + 1)
  have hxM : x ≤ M := by linarith [le_max_left (x + 1) (B + 1)]
  have hBM : B < M := by linarith [le_max_right (x + 1) (B + 1)]
  have hsignM : SignType.sign (F.eval M) = 1 := by
    rw [hB M hBM, hF_monic.leadingCoeff, sign_one]
  have hMpos : 0 < F.eval M := sign_eq_one_iff.mp hsignM
  have hcont : ContinuousOn (fun t : ℝ ↦ F.eval t) (Set.Icc x M) := F.continuous.continuousOn
  obtain ⟨z, hz_mem, hz_zero⟩ := intermediate_value_Icc hxM hcont ⟨hlt.le, hMpos.le⟩
  have hz_pos : 0 < z := lt_of_lt_of_le hx hz_mem.1
  exact hnot_root z hz_pos hz_zero

/-- Equivalent Descartes formulation of `\label{Poincare:theorem:no-p}`: a monic polynomial `F` is
strictly positive for all `x > 0` if and only if there exists a nonzero polynomial `G` with
nonnegative coefficients such that `V(F * G) = 0` and `ν(F * G) = 0`. -/
theorem poincare_positivstellensatz_rule_of_signs {F : ℝ[X]} (hF_monic : F.Monic) :
    (∀ x : ℝ, 0 < x → 0 < F.eval x) ↔
      ∃ G : ℝ[X], G ≠ 0 ∧ G.HasNonnegCoeffs ∧
        (F * G).signVariations = 0 ∧ descartesDefect (F * G) = 0 := by
  refine ⟨fun hF ↦ ?_, fun ⟨G, hG0, _, hV, _⟩ x hx ↦ ?_⟩
  · obtain ⟨G, hG0, hGpos, hFGpos⟩ := poincare_positivstellensatz_exists_multiplier hF_monic hF
    refine ⟨G, hG0, hGpos, hasNonnegCoeffs_signVariations_eq_zero hFGpos, ?_⟩
    simp [descartesDefect_def, hasNonnegCoeffs_signVariations_eq_zero hFGpos]
  · have hZ_le := posRootCount_le_signVariations (F * G)
    rw [hV, Nat.le_zero] at hZ_le
    have hZ_F : posRootCount F = 0 := by
      have hmul := posRootCount_mul hF_monic.ne_zero hG0
      omega
    exact eval_pos_of_monic_of_posRootCount_eq_zero hF_monic hZ_F hx

/-- **Poincaré's Descartes-defect elimination theorem** (`\label{Poincare:theorem:yes-p}`):
for any monic polynomial `F : ℝ[X]` with `p = posRootCount F` positive roots (counted with
multiplicity), there exists a nonzero polynomial `K : ℝ[X]` such that
`V(F * K) = Z(F * K) = p` and `ν(F * K) = 0`. -/
theorem poincare_remove_descartesDefect {F : ℝ[X]} (hF_monic : F.Monic) :
    ∃ K : ℝ[X], K ≠ 0 ∧
      (F * K).signVariations = posRootCount F ∧
      posRootCount (F * K) = posRootCount F ∧
      descartesDefect (F * K) = 0 := by
  obtain ⟨Q, hQ, hFfac⟩ := exists_prod_linear_mul_quadratics_of_isRealClosed hF_monic.ne_zero
  have hF_eq : F = (F.roots.map fun r ↦ X - C r).prod * Q.prod := by
    simpa [hF_monic.leadingCoeff] using hFfac
  set S_nonpos := F.roots.filter (· ≤ 0)
  set S_pos := F.roots.filter (0 < ·)
  set F12 := (S_nonpos.map fun r ↦ X - C r).prod * Q.prod
  set F4 := (S_pos.map fun α ↦ X - C α).prod
  have hF_split : F = F12 * F4 := by
    rw [hF_eq, multisetProd_X_sub_C_filter_split F.roots]
    ring
  have hS_nonpos : ∀ r ∈ S_nonpos, r ≤ 0 := fun r hr ↦ (Multiset.mem_filter.mp hr).2
  have hS_pos : ∀ α ∈ S_pos, 0 < α := fun α hα ↦ (Multiset.mem_filter.mp hα).2
  obtain ⟨G, hG0, _, hLpos⟩ :=
    exists_multiplier_for_nonpos_linear_and_quadratics hS_nonpos hQ
  set L := F12 * G
  have hF12_ne : F12 ≠ 0 := by
    have hQmon : Q.prod.Monic := monic_multisetProd (fun q hq ↦ (hQ q hq).1)
    exact mul_ne_zero (monic_multisetProd_X_sub_C S_nonpos).ne_zero hQmon.ne_zero
  have hL0 : L ≠ 0 := mul_ne_zero hF12_ne hG0
  set q := L.natDegree + 1
  have hq : 1 ≤ q := Nat.succ_le_succ (Nat.zero_le _)
  have hLdeg : L.natDegree < q := Nat.lt_succ_self _
  set H := (S_pos.map fun α ↦ rootGeomMultiplier α q).prod
  have hH0 : H ≠ 0 := by
    refine Multiset.prod_ne_zero fun h0 ↦ ?_
    rw [Multiset.mem_map] at h0
    obtain ⟨α, _, hα0⟩ := h0
    exact rootGeomMultiplier_ne_zero α hq hα0
  have hHpos : H.HasNonnegCoeffs := by
    refine hasNonnegCoeffs_multisetProd ?_
    intro h hh
    rw [Multiset.mem_map] at hh
    obtain ⟨α, hα, rfl⟩ := hh
    exact hasNonnegCoeffs_geomSum (hS_pos α hα).le q
  have hH_posRoot : posRootCount H = 0 := hasNonnegCoeffs_posRootCount_eq_zero hHpos
  have hG_posRoot : posRootCount G = 0 := by
    have hL_posRoot : posRootCount L = 0 := hasNonnegCoeffs_posRootCount_eq_zero hLpos
    rw [posRootCount_mul hF12_ne hG0] at hL_posRoot
    omega
  have hF4_H : F4 * H = ((S_pos.map fun α ↦ α ^ q).map fun a ↦ X - C a).prod.expand ℝ q := by
    have hmul_prod : F4 * H = (S_pos.map fun α ↦ X ^ q - C (α ^ q)).prod := by
      have hlin_H :
          (S_pos.map fun α ↦ X - C α).prod * (S_pos.map fun α ↦ rootGeomMultiplier α q).prod =
            (S_pos.map fun α ↦ (X - C α) * rootGeomMultiplier α q).prod :=
        prod_mul_prod_map S_pos (fun α ↦ X - C α) (fun α ↦ rootGeomMultiplier α q)
      change (S_pos.map fun α ↦ X - C α).prod * (S_pos.map fun α ↦ rootGeomMultiplier α q).prod = _
      rw [hlin_H]
      congr 1
      refine Multiset.map_congr rfl fun α _ ↦ rootGeomMultiplier_mul_X_sub_C α q
    rw [hmul_prod, ← expand_prod_X_sub_C_pow S_pos q, Multiset.map_map]
    rfl
  set M_base := ((S_pos.map fun α ↦ α ^ q).map fun a ↦ X - C a).prod
  have hM_alt : M_base.signVariations = (S_pos.map fun α ↦ α ^ q).card := by
    refine signVariations_prod_X_sub_C ?_
    intro a ha
    rw [Multiset.mem_map] at ha
    obtain ⟨α, hα, rfl⟩ := ha
    exact pow_pos (hS_pos α hα) q
  have hS_pos_card : S_pos.card = posRootCount F := by
    rw [posRootCount_def]
    exact (Multiset.countP_eq_card_filter _ _).symm
  have hV_FK : (F * (G * H)).signVariations = posRootCount F := by
    have hFK_eq : F * (G * H) = L * M_base.expand ℝ q := by
      rw [hF_split, ← hF4_H]
      ring
    rw [hFK_eq, poincare_signVariations_mul_expand hq hL0 hLdeg hLpos M_base, hM_alt,
      Multiset.card_map, hS_pos_card]
  have hK0 : G * H ≠ 0 := mul_ne_zero hG0 hH0
  have hZ_FK : posRootCount (F * (G * H)) = posRootCount F := by
    rw [posRootCount_mul hF_monic.ne_zero hK0, posRootCount_mul hG0 hH0, hG_posRoot, hH_posRoot]
    omega
  refine ⟨G * H, hK0, hV_FK, hZ_FK, ?_⟩
  simp [descartesDefect_def, hV_FK, hZ_FK]

end Positivstellensatz

section Examples

/-- Concrete non-vacuity check for Theorem `\label{Poincare:theorem:no-p}` on
`F(X) = X^2 - 3X + 5` (which has `V(F) = ν(F) = 2` and `F(x) > 0` for all `x > 0`), verified via
`poincare_positivstellensatz`. -/
theorem example_no_pos_roots_certificate :
    ((X ^ 2 - C 3 * X + C 5 : ℝ[X]).Monic ∧
      ∀ x : ℝ, 0 < x → 0 < (X ^ 2 - C 3 * X + C 5 : ℝ[X]).eval x) ∧
      ∃ G : ℝ[X], G ≠ 0 ∧ G.HasNonnegCoeffs ∧
        ((X ^ 2 - C 3 * X + C 5 : ℝ[X]) * G).HasNonnegCoeffs := by
  have hmon : (X ^ 2 - C 3 * X + C 5 : ℝ[X]).Monic := by
    rw [sub_eq_add_neg, add_assoc]
    exact monic_X_pow_add (by compute_degree!)
  have hpos : ∀ x : ℝ, 0 < x → 0 < (X ^ 2 - C 3 * X + C 5 : ℝ[X]).eval x := by
    intro x _
    simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
    nlinarith [sq_nonneg (x - 3 / 2)]
  exact ⟨⟨hmon, hpos⟩, (poincare_positivstellensatz hmon).mp hpos⟩

/-- Concrete non-vacuity check for Theorem `\label{Poincare:theorem:yes-p}` on the cubic
`F(X) = (X - 1) * (X^2 - 2 X + 2)` (`V(F) = 3`, `Z(F) = 1`, `ν(F) = 2`), verified via
`poincare_remove_descartesDefect`. -/
theorem example_remove_descartesDefect_cubic :
    let F : ℝ[X] := (X - 1) * (X ^ 2 - C 2 * X + C 2)
    F.Monic ∧ posRootCount F = 1 ∧
      ∃ K : ℝ[X], K ≠ 0 ∧
        (F * K).signVariations = 1 ∧
        posRootCount (F * K) = 1 ∧
        descartesDefect (F * K) = 0 := by
  intro F
  have hmon : F.Monic := by
    refine Monic.mul ?_ ?_
    · exact monic_X_sub_C 1
    · rw [sub_eq_add_neg, add_assoc]
      exact monic_X_pow_add (by compute_degree!)
  have hquad_ne : (X ^ 2 - C 2 * X + C 2 : ℝ[X]) ≠ 0 := by
    have hm : (X ^ 2 - C 2 * X + C 2 : ℝ[X]).Monic := by
      rw [sub_eq_add_neg, add_assoc]
      exact monic_X_pow_add (by compute_degree!)
    exact hm.ne_zero
  have hquad_roots : (X ^ 2 - C 2 * X + C 2 : ℝ[X]).roots = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro r hr
    have h0 := (mem_roots hquad_ne).mp hr
    simp only [IsRoot.def, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C] at h0
    nlinarith [sq_nonneg (r - 1)]
  have hF_roots : F.roots = {1} := by
    have hF_eq : F = (X - C 1) * (X ^ 2 - C 2 * X + C 2) := by simp [F]
    have hmul_ne : (X - C 1 : ℝ[X]) * (X ^ 2 - C 2 * X + C 2) ≠ 0 :=
      mul_ne_zero (X_sub_C_ne_zero 1) hquad_ne
    rw [hF_eq, roots_mul hmul_ne, roots_X_sub_C, hquad_roots, add_zero]
  have hZ : posRootCount F = 1 := by
    rw [posRootCount_def]
    dsimp only
    rw [hF_roots, ← Multiset.cons_zero 1, Multiset.countP_cons_of_pos _ (by norm_num : (0 : ℝ) < 1),
      Multiset.countP_zero]
  refine ⟨hmon, hZ, ?_⟩
  simpa [hZ] using poincare_remove_descartesDefect hmon

end Examples

end Papers.arxiv_2209_15599
