module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ngoc Hoang Anh Mai, "A symbolic algorithm
   for exact polynomial optimization strengthened with Fritz John conditions", arXiv:2206.02643,
   https://arxiv.org/abs/2206.02643. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.FritzJohn
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import PaperLib.Optimization.NonlinearProgramming.MFCQ
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2206_02643.Defs
public import TauCeti.Geometry.Convex.Cone.Alternative

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Order.Lattice.Nat

/-!
# Fritz John Optimality Conditions and Critical Point Projections

Formalizes the zero-locus characterizations of the lifted optimality and singular systems, the
polynomial calculus bridge, multiplier equivalences (Eqs. 3–4), canonical bridges to
`Optimization.NonlinearProgram`, first-order Fritz John and KKT optimality conditions, optimal
value preservation across `W_1, …, W_4` (Eq. 11), exponential-multiplier Jacobian rank invariance
(Remark 4), singularities of `S(g)`, the Gordan characterization of positive matrix rank, and the
critical-set projection identities (Lemma 11) from `arXiv:2206.02643v2` (Sections 1, 2.4, and 5.1)
under standard Lean axioms.

## Formalization notes

None.
-/

public section

open MvPolynomial Set Filter Topology

namespace Papers.arxiv_2206_02643

/-! ### 1. Zero-Locus Characterizations of Lifted Polynomial Systems -/

/-- Real zero locus of `h_FJ` (Eq. 6). -/
theorem mem_zeroLocus_polyFJ_iff {n m : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {z : Fin n ⊕ Fin (m + 1) → ℝ} :
    z ∈ zeroLocus ℝ (Ideal.span (polyFJ f g)) ↔
      (∀ i : Fin n, z (Sum.inr 0) * polyGrad f (z ∘ Sum.inl) i =
        ∑ j : Fin m, z (Sum.inr j.succ) * polyGrad (g j) (z ∘ Sum.inl) i) ∧
      (∀ j : Fin m, z (Sum.inr j.succ) * eval (z ∘ Sum.inl) (g j) = 0) ∧
      ∑ j : Fin (m + 1), z (Sum.inr j) ^ 2 = 1 := by
  rw [polyFJ_def]
  simp only [zeroLocus_span, Set.mem_ofPred_eq, mem_union, mem_range,
    mem_singleton_iff, or_imp, forall_and, forall_exists_index, forall_apply_eq_imp_iff,
    forall_eq, map_sub, map_mul, map_sum, map_one, map_pow, aeval_varLam,
    aeval_liftX, sub_eq_zero, eq_comm (a := (1 : ℝ)), and_assoc]
  rfl

/-- Real zero locus of `h_FJ^+` (Eq. 7). -/
theorem mem_zeroLocus_polyFJPlus_iff {n m : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {z : Fin n ⊕ Fin (m + 1) → ℝ} :
    z ∈ zeroLocus ℝ (Ideal.span (polyFJPlus f g)) ↔
      (∀ i : Fin n, z (Sum.inr 0) ^ 2 * polyGrad f (z ∘ Sum.inl) i =
        ∑ j : Fin m, z (Sum.inr j.succ) ^ 2 * polyGrad (g j) (z ∘ Sum.inl) i) ∧
      (∀ j : Fin m, z (Sum.inr j.succ) ^ 2 * eval (z ∘ Sum.inl) (g j) = 0) ∧
      ∑ j : Fin (m + 1), z (Sum.inr j) ^ 2 = 1 := by
  rw [polyFJPlus_def]
  simp only [zeroLocus_span, Set.mem_ofPred_eq, mem_union, mem_range,
    mem_singleton_iff, or_imp, forall_and, forall_exists_index, forall_apply_eq_imp_iff,
    forall_eq, map_sub, map_mul, map_sum, map_one, map_pow, aeval_varLam,
    aeval_liftX, sub_eq_zero, eq_comm (a := (1 : ℝ)), and_assoc]
  rfl

/-- Real zero locus of `h_KKT` (Eq. 8). -/
theorem mem_zeroLocus_polyKKT_iff {n m : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {z : Fin n ⊕ Fin m → ℝ} :
    z ∈ zeroLocus ℝ (Ideal.span (polyKKT f g)) ↔
      (∀ i : Fin n, polyGrad f (z ∘ Sum.inl) i =
        ∑ j : Fin m, z (Sum.inr j) * polyGrad (g j) (z ∘ Sum.inl) i) ∧
      (∀ j : Fin m, z (Sum.inr j) * eval (z ∘ Sum.inl) (g j) = 0) := by
  rw [polyKKT_def]
  simp only [zeroLocus_span, Set.mem_ofPred_eq, mem_union, mem_range,
    or_imp, forall_and, forall_exists_index, forall_apply_eq_imp_iff,
    map_sub, map_mul, map_sum, aeval_varLam, aeval_liftX, sub_eq_zero]
  rfl

/-- Real zero locus of `h_KKT^+` (Eq. 9). -/
theorem mem_zeroLocus_polyKKTPlus_iff {n m : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {z : Fin n ⊕ Fin m → ℝ} :
    z ∈ zeroLocus ℝ (Ideal.span (polyKKTPlus f g)) ↔
      (∀ i : Fin n, polyGrad f (z ∘ Sum.inl) i =
        ∑ j : Fin m, z (Sum.inr j) ^ 2 * polyGrad (g j) (z ∘ Sum.inl) i) ∧
      (∀ j : Fin m, z (Sum.inr j) ^ 2 * eval (z ∘ Sum.inl) (g j) = 0) := by
  rw [polyKKTPlus_def]
  simp only [zeroLocus_span, Set.mem_ofPred_eq, mem_union, mem_range,
    or_imp, forall_and, forall_exists_index, forall_apply_eq_imp_iff,
    map_sub, map_mul, map_sum, map_pow, aeval_varLam, aeval_liftX, sub_eq_zero]
  rfl

/-- Real zero locus of `h_sing` (Eq. 36). -/
theorem mem_zeroLocus_polySing_iff {n m : ℕ} {g : Fin m → MvPolynomial (Fin n) ℝ}
    {z : Fin n ⊕ Fin m → ℝ} :
    z ∈ zeroLocus ℝ (Ideal.span (polySing g)) ↔
      (∀ i : Fin n, ∑ j : Fin m, z (Sum.inr j) * polyGrad (g j) (z ∘ Sum.inl) i = 0) ∧
      (∀ j : Fin m, z (Sum.inr j) * eval (z ∘ Sum.inl) (g j) = 0) ∧
      ∑ j : Fin m, z (Sum.inr j) ^ 2 = 1 := by
  rw [polySing_def]
  simp only [zeroLocus_span, Set.mem_ofPred_eq, mem_union, mem_range,
    mem_singleton_iff, or_imp, forall_and, forall_exists_index, forall_apply_eq_imp_iff,
    forall_eq, map_sub, map_mul, map_sum, map_one, map_pow, aeval_varLam,
    aeval_liftX, sub_eq_zero, and_assoc]
  rfl

/-- Real zero locus of `h_sing^+` (Eq. 37). -/
theorem mem_zeroLocus_polySingPlus_iff {n m : ℕ} {g : Fin m → MvPolynomial (Fin n) ℝ}
    {z : Fin n ⊕ Fin m → ℝ} :
    z ∈ zeroLocus ℝ (Ideal.span (polySingPlus g)) ↔
      (∀ i : Fin n, ∑ j : Fin m, z (Sum.inr j) ^ 2 * polyGrad (g j) (z ∘ Sum.inl) i = 0) ∧
      (∀ j : Fin m, z (Sum.inr j) ^ 2 * eval (z ∘ Sum.inl) (g j) = 0) ∧
      ∑ j : Fin m, z (Sum.inr j) ^ 2 = 1 := by
  rw [polySingPlus_def]
  simp only [zeroLocus_span, Set.mem_ofPred_eq, mem_union, mem_range,
    mem_singleton_iff, or_imp, forall_and, forall_exists_index, forall_apply_eq_imp_iff,
    forall_eq, map_sub, map_mul, map_sum, map_one, map_pow, aeval_varLam,
    aeval_liftX, sub_eq_zero, and_assoc]
  rfl

/-! ### 2. Polynomial Calculus Bridge -/

private noncomputable def coordProj {ι : Type*} (i : ι) : (ι → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i

/-- The Fréchet derivative of `y ↦ eval y p` at `x : Fin n → ℝ` is
`∑ i, polyGrad p x i • proj i`. -/
theorem hasFDerivAt_eval {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ ↦ eval y p)
      (∑ i : Fin n, polyGrad p x i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) x := by
  change HasFDerivAt (fun y : Fin n → ℝ ↦ eval y p)
    (∑ i : Fin n, polyGrad p x i • coordProj i) x
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hzero : (∑ i : Fin n, polyGrad (C a) x i • coordProj i) = 0 := by
      simp [polyGrad_apply]
    rw [hzero]
    simpa only [eval_C] using hasFDerivAt_const a x
  | add p q ihp ihq =>
    have hfun : (fun y : Fin n → ℝ ↦ eval y (p + q)) =
        (fun y ↦ eval y p) + (fun y ↦ eval y q) := by
      ext y; simp
    have hder : (∑ i : Fin n, polyGrad (p + q) x i • coordProj i) =
        (∑ i : Fin n, polyGrad p x i • coordProj i) +
          (∑ i : Fin n, polyGrad q x i • coordProj i) := by
      simp only [polyGrad_apply, map_add, add_smul, Finset.sum_add_distrib]
    rw [hfun, hder]
    exact ihp.add ihq
  | mul_X p i ihp =>
    have hfun : (fun y : Fin n → ℝ ↦ eval y (p * X i)) =
        (fun y ↦ eval y p * y i) := by
      ext y; simp
    have hxi : HasFDerivAt (fun y : Fin n → ℝ ↦ y i) (coordProj i) x :=
      (coordProj i).hasFDerivAt
    have hder : (∑ k : Fin n, polyGrad (p * X i) x k • coordProj k) =
        eval x p • coordProj i + x i • (∑ k : Fin n, polyGrad p x k • coordProj k) := by
      ext v
      simp only [polyGrad_apply, pderiv_mul, pderiv_X, map_add, map_mul, eval_X, coordProj,
        add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        Pi.single_apply]
      rw [Finset.mul_sum]
      simp_rw [add_mul, Finset.sum_add_distrib]
      rw [add_comm ((eval x) p * v i)]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ by ring
      · rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki
          simp [Ne.symm hki]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
    rw [hfun, hder]
    exact ihp.mul hxi

/-- Directional derivative of `t ↦ eval (x + t • d) p` at `t = 0`. -/
theorem hasDerivAt_eval_line {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x d : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ ↦ eval (x + t • d) p) (∑ i : Fin n, polyGrad p x i * d i) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
  have hx0 : x + (0 : ℝ) • d = x := by simp
  have hf : HasFDerivAt (fun y : Fin n → ℝ ↦ eval y p)
      (∑ i : Fin n, polyGrad p x i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ))
      (x + (0 : ℝ) • d) := by
    rw [hx0]; exact hasFDerivAt_eval p x
  have hcomp := hf.comp_hasDerivAt 0 hline
  have hval : (∑ i : Fin n, polyGrad p x i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) d =
      ∑ i : Fin n, polyGrad p x i * d i := by
    simp [sum_apply, smul_eq_mul]
  rwa [hval] at hcomp

/-! ### 3. Multiplier Equivalences and `Optimization.NonlinearProgram` Bridges -/

private lemma sum_sq_pos_of_sum_sq_sq_eq_one {k : ℕ} {w : Fin k → ℝ}
    (hw : ∑ j : Fin k, w j ^ 2 = 1) : 0 < ∑ j : Fin k, (w j ^ 2) ^ 2 := by
  have hex : ∃ j₀ : Fin k, w j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    simp [hall] at hw
  obtain ⟨j₀, hj₀⟩ := hex
  exact lt_of_lt_of_le (sq_pos_of_ne_zero (pow_ne_zero 2 hj₀))
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (w j ^ 2)) (Finset.mem_univ j₀))

/-- Equivalence between nonnegative-multiplier and squared-multiplier Fritz John conditions
(Eq. 3). -/
theorem satisfiesFritzJohn_iff_satisfiesFritzJohnSq {n m : ℕ}
    (f : MvPolynomial (Fin n) ℝ) (g : Fin m → MvPolynomial (Fin n) ℝ) (u : Fin n → ℝ) :
    SatisfiesFritzJohn f g u ↔ SatisfiesFritzJohnSq f g u := by
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨lam, hnn, hgrad, hcomp, hnorm⟩
    have hex : ∃ j₀ : Fin (m + 1), 0 < lam j₀ := by
      by_contra hall
      push Not at hall
      have h0 : ∀ j, lam j = 0 := fun j ↦ le_antisymm (hall j) (hnn j)
      simp [h0] at hnorm
    obtain ⟨j₀, hj₀⟩ := hex
    set S₁ : ℝ := ∑ j : Fin (m + 1), lam j
    have hS₁_pos : 0 < S₁ :=
      lt_of_lt_of_le hj₀ (Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ j₀))
    refine ⟨fun j ↦ Real.sqrt (lam j / S₁), fun i ↦ ?_, fun j ↦ ?_, ?_⟩
    · have hsq : ∀ j : Fin (m + 1), Real.sqrt (lam j / S₁) ^ 2 = lam j / S₁ :=
        fun j ↦ Real.sq_sqrt (div_nonneg (hnn j) hS₁_pos.le)
      have hdiv := congrArg (· / S₁) (hgrad i)
      simpa only [hsq, div_mul_eq_mul_div, Finset.sum_div] using hdiv
    · have hsq : ∀ j : Fin (m + 1), Real.sqrt (lam j / S₁) ^ 2 = lam j / S₁ :=
        fun j ↦ Real.sq_sqrt (div_nonneg (hnn j) hS₁_pos.le)
      have hdiv := congrArg (· / S₁) (hcomp j)
      simpa only [hsq, div_mul_eq_mul_div, zero_div] using hdiv
    · have hsq : ∀ j : Fin (m + 1), Real.sqrt (lam j / S₁) ^ 2 = lam j / S₁ :=
        fun j ↦ Real.sq_sqrt (div_nonneg (hnn j) hS₁_pos.le)
      simp only [hsq, ← Finset.sum_div]
      exact div_self hS₁_pos.ne'
  · rintro ⟨lam, hgrad, hcomp, hnorm⟩
    set S : ℝ := ∑ j : Fin (m + 1), (lam j ^ 2) ^ 2
    have hS_pos : 0 < S := sum_sq_pos_of_sum_sq_sq_eq_one hnorm
    set N : ℝ := Real.sqrt S
    have hN_pos : 0 < N := Real.sqrt_pos.2 hS_pos
    refine ⟨fun j ↦ lam j ^ 2 / N, fun j ↦ div_nonneg (sq_nonneg _) hN_pos.le,
      fun i ↦ ?_, fun j ↦ ?_, ?_⟩
    · have hdiv := congrArg (· / N) (hgrad i)
      simpa only [div_mul_eq_mul_div, Finset.sum_div] using hdiv
    · have hdiv := congrArg (· / N) (hcomp j)
      simpa only [div_mul_eq_mul_div, zero_div] using hdiv
    · simp only [N, div_pow, Real.sq_sqrt hS_pos.le, ← Finset.sum_div]
      exact div_self hS_pos.ne'

/-- Equivalence between nonnegative-multiplier and squared-multiplier KKT conditions (Eq. 4). -/
theorem satisfiesKKT_iff_satisfiesKKTSq {n m : ℕ}
    (f : MvPolynomial (Fin n) ℝ) (g : Fin m → MvPolynomial (Fin n) ℝ) (u : Fin n → ℝ) :
    SatisfiesKKT f g u ↔ SatisfiesKKTSq f g u := by
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨lam, hnn, hgrad, hcomp⟩
    refine ⟨fun j ↦ Real.sqrt (lam j), fun i ↦ ?_, fun j ↦ ?_⟩
    · simpa [Real.sq_sqrt (hnn _)] using hgrad i
    · simpa [Real.sq_sqrt (hnn _)] using hcomp j
  · rintro ⟨lam, hgrad, hcomp⟩
    exact ⟨fun j ↦ lam j ^ 2, fun _ ↦ sq_nonneg _, hgrad, hcomp⟩

private lemma linComb_coordProj_eq_zero_iff {n : ℕ} (c : Fin n → ℝ) :
    (∑ i : Fin n, c i • coordProj i) = 0 ↔ ∀ i : Fin n, c i = 0 := by
  refine ⟨fun h i ↦ ?_, fun h ↦ by simp [h]⟩
  have hi := congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i 1)) h
  simpa [coordProj, Pi.single_apply] using hi

/-- Bridge between `SatisfiesKKT` and `Optimization.NonlinearProgram.IsKKTPoint`. -/
theorem satisfiesKKT_iff_exists_isKKTPoint {n m : ℕ}
    (f : MvPolynomial (Fin n) ℝ) (g : Fin m → MvPolynomial (Fin n) ℝ) (u : Fin n → ℝ) :
    SatisfiesKKT f g u ↔
      ∃ lam : Fin m → ℝ, (polyOptProgram f g).IsKKTPoint u Empty.elim lam := by
  rw [satisfiesKKT_def]
  simp only [Optimization.NonlinearProgram.isKKTPoint_iff,
    isFeasible_polyOptProgram_iff, polyOptProgram_ineqCon, Finset.univ_eq_empty,
    Finset.sum_empty, sub_zero, exists_and_left]
  refine and_congr_right fun _ ↦ exists_congr fun lam ↦
    and_congr_right fun _ ↦ ?_
  have hstat :
      (fderiv ℝ (polyOptProgram f g).obj u -
          ∑ j : Fin m, lam j • fderiv ℝ ((polyOptProgram f g).ineqCon j) u = 0) ↔
        ∀ i : Fin n, polyGrad f u i = ∑ j : Fin m, lam j * polyGrad (g j) u i := by
    have hff : fderiv ℝ (polyOptProgram f g).obj u =
        ∑ i : Fin n, polyGrad f u i • coordProj i := (hasFDerivAt_eval f u).fderiv
    have hfg : ∀ j : Fin m, fderiv ℝ ((polyOptProgram f g).ineqCon j) u =
        ∑ i : Fin n, polyGrad (g j) u i • coordProj i :=
      fun j ↦ (hasFDerivAt_eval (g j) u).fderiv
    have hdiff : fderiv ℝ (polyOptProgram f g).obj u -
        ∑ j : Fin m, lam j • fderiv ℝ ((polyOptProgram f g).ineqCon j) u =
        ∑ i : Fin n, (polyGrad f u i - ∑ j : Fin m, lam j * polyGrad (g j) u i) • coordProj i := by
      rw [hff]
      simp_rw [hfg, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_smul, ← sub_smul]
    rw [hdiff, linComb_coordProj_eq_zero_iff]
    simp_rw [sub_eq_zero]
  rw [and_comm, hstat, and_comm]

/-- Bridge between `SatisfiesFritzJohn` and `Optimization.NonlinearProgram.IsFritzJohnPoint`. -/
theorem satisfiesFritzJohn_iff_exists_isFritzJohnPoint {n m : ℕ}
    (f : MvPolynomial (Fin n) ℝ) (g : Fin m → MvPolynomial (Fin n) ℝ) (u : Fin n → ℝ) :
    SatisfiesFritzJohn f g u ↔
      ∃ (yObj : ℝ) (yIneq : Fin m → ℝ),
        (polyOptProgram f g).IsFritzJohnPoint u yObj Empty.elim yIneq := by
  rw [satisfiesFritzJohn_def]
  simp only [Optimization.NonlinearProgram.isFritzJohnPoint_iff,
    isFeasible_polyOptProgram_iff, polyOptProgram_ineqCon, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero, sub_zero]
  have hstat_iff : ∀ (yObj : ℝ) (yIneq : Fin m → ℝ),
      (yObj • fderiv ℝ (polyOptProgram f g).obj u -
          ∑ j : Fin m, yIneq j • fderiv ℝ ((polyOptProgram f g).ineqCon j) u = 0) ↔
        ∀ i : Fin n, yObj * polyGrad f u i = ∑ j : Fin m, yIneq j * polyGrad (g j) u i := by
    intro yObj yIneq
    have hff : fderiv ℝ (polyOptProgram f g).obj u =
        ∑ i : Fin n, polyGrad f u i • coordProj i := (hasFDerivAt_eval f u).fderiv
    have hfg : ∀ j : Fin m, fderiv ℝ ((polyOptProgram f g).ineqCon j) u =
        ∑ i : Fin n, polyGrad (g j) u i • coordProj i :=
      fun j ↦ (hasFDerivAt_eval (g j) u).fderiv
    have hdiff : yObj • fderiv ℝ (polyOptProgram f g).obj u -
        ∑ j : Fin m, yIneq j • fderiv ℝ ((polyOptProgram f g).ineqCon j) u =
        ∑ i : Fin n,
          (yObj * polyGrad f u i - ∑ j : Fin m, yIneq j * polyGrad (g j) u i) • coordProj i := by
      rw [hff]
      simp_rw [hfg, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_smul, ← sub_smul]
    rw [hdiff, linComb_coordProj_eq_zero_iff]
    simp_rw [sub_eq_zero]
  constructor
  · rintro ⟨hu, lam, hnn, hgrad, hcomp, hnorm⟩
    have hex : ∃ j₀ : Fin (m + 1), 0 < lam j₀ := by
      by_contra hall
      push Not at hall
      have h0 : ∀ j, lam j = 0 := fun j ↦ le_antisymm (hall j) (hnn j)
      simp [h0] at hnorm
    obtain ⟨j₀, hj₀⟩ := hex
    set S₁ : ℝ := ∑ j : Fin (m + 1), lam j
    have hS₁_pos : 0 < S₁ :=
      lt_of_lt_of_le hj₀ (Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ j₀))
    refine ⟨lam 0 / S₁, fun j ↦ lam j.succ / S₁, hu,
      div_nonneg (hnn 0) hS₁_pos.le, fun j ↦ div_nonneg (hnn j.succ) hS₁_pos.le, ?_, ?_, ?_⟩
    · rw [← Finset.sum_div, ← add_div, ← Fin.sum_univ_succ]
      exact div_self hS₁_pos.ne'
    · intro j
      have hdiv := congrArg (· / S₁) (hcomp j)
      simpa only [div_mul_eq_mul_div, zero_div] using hdiv
    · rw [hstat_iff]
      intro i
      have hdiv := congrArg (· / S₁) (hgrad i)
      simpa only [div_mul_eq_mul_div, Finset.sum_div] using hdiv
  · rintro ⟨yObj, yIneq, hu, hy0, hyI, hsum1, hcomp, hstat⟩
    rw [hstat_iff] at hstat
    refine ⟨hu, ?_⟩
    let w : Fin (m + 1) → ℝ := Fin.cons yObj yIneq
    have hw_nn : ∀ j, 0 ≤ w j := Fin.cases hy0 hyI
    have hw_sum : ∑ j, w j = 1 := by simpa [w, Fin.sum_univ_succ] using hsum1
    have hex : ∃ j₀ : Fin (m + 1), w j₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      simp [hall] at hw_sum
    obtain ⟨j₀, hj₀⟩ := hex
    set S₂ : ℝ := ∑ j : Fin (m + 1), w j ^ 2
    have hS₂_pos : 0 < S₂ :=
      lt_of_lt_of_le (sq_pos_of_ne_zero hj₀)
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (w j)) (Finset.mem_univ j₀))
    set N : ℝ := Real.sqrt S₂
    have hN_pos : 0 < N := Real.sqrt_pos.2 hS₂_pos
    refine ⟨fun j ↦ w j / N, fun j ↦ div_nonneg (hw_nn j) hN_pos.le,
      fun i ↦ ?_, fun j ↦ ?_, ?_⟩
    · have hdiv := congrArg (· / N) (hstat i)
      simpa only [w, Fin.cons_zero, Fin.cons_succ, div_mul_eq_mul_div, Finset.sum_div] using hdiv
    · have hdiv := congrArg (· / N) (hcomp j)
      simpa only [w, Fin.cons_succ, div_mul_eq_mul_div, zero_div] using hdiv
    · simp only [N, div_pow, Real.sq_sqrt hS₂_pos.le, ← Finset.sum_div]
      exact div_self hS₂_pos.ne'

/-! ### 4. Fritz John and KKT First-Order Necessary Conditions (Section 1) -/

private lemma eventually_lt_of_hasDerivAt_zero {γ : ℝ → ℝ} {v : ℝ}
    (hγ : HasDerivAt γ v 0) (hv : v < 0) :
    ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), γ t < γ 0 := by
  have hsl : Tendsto (fun t : ℝ ↦ t⁻¹ * (γ t - γ 0)) (nhdsWithin 0 (Ioi 0)) (nhds v) := by
    have h0 := hγ.tendsto_slope_zero.mono_left
      (nhdsWithin_mono 0 (s := Ioi (0 : ℝ)) (t := {0}ᶜ) fun _ ht ↦ ne_of_gt ht)
    simpa only [zero_add, smul_eq_mul] using h0
  have hneg : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), t⁻¹ * (γ t - γ 0) < 0 :=
    (tendsto_order.1 hsl).2 0 hv
  filter_upwards [hneg, self_mem_nhdsWithin] with t ht1 ht2
  have hmul : t * (t⁻¹ * (γ t - γ 0)) < t * 0 := mul_lt_mul_of_pos_left ht1 ht2
  rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt ht2), one_mul, mul_zero] at hmul
  linarith

private lemma eventually_gt_of_hasDerivAt_zero {γ : ℝ → ℝ} {v : ℝ}
    (hγ : HasDerivAt γ v 0) (hv : 0 < v) :
    ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), γ 0 < γ t := by
  have hsl : Tendsto (fun t : ℝ ↦ t⁻¹ * (γ t - γ 0)) (nhdsWithin 0 (Ioi 0)) (nhds v) := by
    have h0 := hγ.tendsto_slope_zero.mono_left
      (nhdsWithin_mono 0 (s := Ioi (0 : ℝ)) (t := {0}ᶜ) fun _ ht ↦ ne_of_gt ht)
    simpa only [zero_add, smul_eq_mul] using h0
  have hpos : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), 0 < t⁻¹ * (γ t - γ 0) :=
    (tendsto_order.1 hsl).1 0 hv
  filter_upwards [hpos, self_mem_nhdsWithin] with t ht1 ht2
  have hmul : t * 0 < t * (t⁻¹ * (γ t - γ 0)) := mul_lt_mul_of_pos_left ht1 ht2
  rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt ht2), one_mul, mul_zero] at hmul
  linarith

private lemma dual_apply_fin_fun {n : ℕ} (φ : Module.Dual ℝ (Fin n → ℝ)) (v : Fin n → ℝ) :
    φ v = ∑ i : Fin n, v i * φ (Pi.single i 1) := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp [map_sum, map_smul, smul_eq_mul]

private lemma sum_subtype_eq_sum_dite {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (f : {a // P a} → ℝ) :
    ∑ a : {a // P a}, f a = ∑ a : α, if h : P a then f ⟨a, h⟩ else 0 := by
  rw [← Fintype.sum_subtype_add_sum_subtype P fun a ↦ if h : P a then f ⟨a, h⟩ else 0]
  have h1 : (∑ a : {a // P a}, if h : P a.1 then f ⟨a.1, h⟩ else 0) = ∑ a : {a // P a}, f a :=
    Finset.sum_congr rfl fun a _ ↦ by simp [a.2]
  have h2 : (∑ a : {a // ¬ P a}, if h : P a.1 then f ⟨a.1, h⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ by simp [a.2]
  rw [h1, h2, add_zero]

/-- **Fritz John Necessary Optimality Condition (Section 1)**: if `u` is a local minimizer of `f`
over the basic semi-algebraic set `S(g)`, then `SatisfiesFritzJohn f g u` holds. -/
theorem satisfiesFritzJohn_of_isLocalMinOn {n m : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {u : Fin n → ℝ}
    (hu : u ∈ basicSemialgebraicSet g)
    (hmin : IsLocalMinOn (fun x ↦ eval x f) (basicSemialgebraicSet g) u) :
    SatisfiesFritzJohn f g u := by
  classical
  let Act := {j : Fin m // eval u (g j) = 0}
  let a : Option Act → (Fin n → ℝ)
    | none => -polyGrad f u
    | some j => polyGrad (g j.1) u
  obtain ⟨c, φ, hc, hsum, -, hpos⟩ :=
    TauCeti.exists_nonneg_sum_smul_eq_zero_and_forall_coeff_add_dual_pos (K := ℝ) a
  by_cases hcnz : ∃ k : Option Act, c k ≠ 0
  · obtain ⟨k₀, hk₀⟩ := hcnz
    set S : ℝ := ∑ k : Option Act, c k ^ 2
    have hS_pos : 0 < S :=
      lt_of_lt_of_le (sq_pos_of_ne_zero hk₀)
        (Finset.single_le_sum (fun k _ ↦ sq_nonneg (c k)) (Finset.mem_univ k₀))
    set normC : ℝ := Real.sqrt S
    have hnormC_pos : 0 < normC := Real.sqrt_pos.2 hS_pos
    let lam : Fin (m + 1) → ℝ := Fin.cons (c none / normC)
      (fun j : Fin m ↦ if h : eval u (g j) = 0 then c (some ⟨j, h⟩) / normC else 0)
    refine ⟨hu, lam, ?_, ?_, ?_, ?_⟩
    · intro r
      refine Fin.cases ?_ ?_ r
      · exact div_nonneg (hc none) hnormC_pos.le
      · intro j
        simp only [lam, Fin.cons_succ]
        split_ifs with h
        · exact div_nonneg (hc (some ⟨j, h⟩)) hnormC_pos.le
        · exact le_rfl
    · intro i
      have hsum_i := congrFun hsum i
      rw [Fintype.sum_option] at hsum_i
      simp only [a, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul,
        Finset.sum_apply] at hsum_i
      have hact_sum : (∑ j : Act, c (some j) * polyGrad (g j.1) u i) =
          ∑ j : Fin m, (if h : eval u (g j) = 0 then c (some ⟨j, h⟩) else 0) *
            polyGrad (g j) u i := by
        rw [sum_subtype_eq_sum_dite (fun j : Fin m ↦ eval u (g j) = 0)
          (fun j ↦ c (some j) * polyGrad (g j.1) u i)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with h <;> simp
      rw [hact_sum] at hsum_i
      have hdiv := congrArg (· / normC) hsum_i
      simp only [zero_div, add_div, Finset.sum_div] at hdiv
      have hneg : c none * -polyGrad f u i / normC = -(c none * polyGrad f u i / normC) := by
        ring
      have h0 : lam 0 * polyGrad f u i = c none * polyGrad f u i / normC := by
        simp [lam, div_mul_eq_mul_div]
      rw [h0]
      have hrhs : (∑ j : Fin m, lam j.succ * polyGrad (g j) u i) =
          ∑ j : Fin m, ((if h : eval u (g j) = 0 then c (some ⟨j, h⟩) else 0) *
            polyGrad (g j) u i) / normC := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [lam, Fin.cons_succ]
        split_ifs with h <;> ring
      rw [hrhs]
      linarith
    · intro j
      simp only [lam, Fin.cons_succ]
      split_ifs with h
      · simp [h]
      · simp
    · rw [Fin.sum_univ_succ]
      have h0sq : lam 0 ^ 2 = c none ^ 2 / S := by
        simp [lam, normC, div_pow, Real.sq_sqrt hS_pos.le]
      have hact_sq : (∑ j : Fin m, lam j.succ ^ 2) = (∑ j : Act, c (some j) ^ 2) / S := by
        have hterm : ∀ j : Fin m, lam j.succ ^ 2 =
            (if h : eval u (g j) = 0 then c (some ⟨j, h⟩) ^ 2 else 0) / S := by
          intro j
          simp only [lam, Fin.cons_succ]
          split_ifs with h
          · simp [normC, div_pow, Real.sq_sqrt hS_pos.le]
          · simp
        simp_rw [hterm, ← Finset.sum_div]
        congr 1
        rw [sum_subtype_eq_sum_dite (fun j : Fin m ↦ eval u (g j) = 0) (fun j ↦ c (some j) ^ 2)]
      rw [h0sq, hact_sq, ← add_div, ← Fintype.sum_option (f := fun k : Option Act ↦ c k ^ 2)]
      exact div_self hS_pos.ne'
  · push Not at hcnz
    let d : Fin n → ℝ := fun i ↦ φ (Pi.single i 1)
    have hf_neg : ∑ i : Fin n, polyGrad f u i * d i < 0 := by
      have h0 := hpos none
      rw [hcnz none, zero_add, dual_apply_fin_fun] at h0
      simp only [a, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_pos] at h0
      exact h0
    have hg_pos : ∀ j : Act, 0 < ∑ i : Fin n, polyGrad (g j.1) u i * d i := by
      intro j
      have hj := hpos (some j)
      rw [hcnz (some j), zero_add, dual_apply_fin_fun] at hj
      exact hj
    have hev_f : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), eval (u + t • d) f < eval u f := by
      simpa using eventually_lt_of_hasDerivAt_zero (hasDerivAt_eval_line f u d) hf_neg
    have hev_g : ∀ j : Fin m, ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), 0 ≤ eval (u + t • d) (g j) := by
      intro j
      by_cases hj : eval u (g j) = 0
      · have hgt := eventually_gt_of_hasDerivAt_zero (hasDerivAt_eval_line (g j) u d)
          (hg_pos ⟨j, hj⟩)
        filter_upwards [hgt] with t ht
        simp only [zero_smul, add_zero, hj] at ht
        exact ht.le
      · have hj_pos : 0 < eval u (g j) :=
          lt_of_le_of_ne (mem_basicSemialgebraicSet_iff.1 hu j) (Ne.symm hj)
        have hcont : ContinuousAt (fun t : ℝ ↦ eval (u + t • d) (g j)) 0 :=
          (hasDerivAt_eval_line (g j) u d).continuousAt
        have hgt : ∀ᶠ t : ℝ in nhds 0, 0 < eval (u + t • d) (g j) :=
          hcont.tendsto.eventually (lt_mem_nhds (by simpa using hj_pos))
        exact (hgt.filter_mono nhdsWithin_le_nhds).mono fun _ ht ↦ ht.le
    have hev_mem : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),
        u + t • d ∈ basicSemialgebraicSet g := by
      rw [eventually_congr (Eventually.of_forall fun _ ↦ mem_basicSemialgebraicSet_iff)]
      exact eventually_all.2 hev_g
    have hline_tendsto : Tendsto (fun t : ℝ ↦ u + t • d) (nhdsWithin 0 (Ioi 0)) (nhds u) := by
      have hcont : ContinuousAt (fun t : ℝ ↦ u + t • d) 0 :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hline_within : Tendsto (fun t : ℝ ↦ u + t • d) (nhdsWithin 0 (Ioi 0))
        (nhdsWithin u (basicSemialgebraicSet g)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hline_tendsto hev_mem
    have hev_min : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), eval u f ≤ eval (u + t • d) f :=
      hline_within.eventually hmin
    obtain ⟨t, ht1, ht2⟩ := (hev_f.and hev_min).exists
    exact absurd ht2 (not_le_of_gt ht1)

/-- Every KKT point satisfies the Fritz John conditions (Section 1). -/
theorem SatisfiesKKT.satisfiesFritzJohn {n m : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {u : Fin n → ℝ}
    (hkkt : SatisfiesKKT f g u) :
    SatisfiesFritzJohn f g u := by
  obtain ⟨hu, lam, hnonneg, hgrad, hcomp⟩ := hkkt
  let lam' : Fin (m + 1) → ℝ := Fin.cons 1 lam
  set S : ℝ := ∑ j : Fin (m + 1), lam' j ^ 2
  have hS_pos : 0 < S := by
    have h0 : (0 : ℝ) < lam' 0 ^ 2 := by simp [lam']
    exact lt_of_lt_of_le h0
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (lam' j)) (Finset.mem_univ 0))
  set c : ℝ := Real.sqrt S
  have hc_pos : 0 < c := Real.sqrt_pos.2 hS_pos
  refine ⟨hu, fun j ↦ lam' j / c, ?_, ?_, ?_, ?_⟩
  · intro j
    refine Fin.cases ?_ ?_ j
    · exact div_nonneg zero_le_one hc_pos.le
    · intro k; exact div_nonneg (hnonneg k) hc_pos.le
  · intro i
    have hdiv := congrArg (· / c) (hgrad i)
    simp only [Finset.sum_div] at hdiv
    simpa [lam', div_mul_eq_mul_div, one_div, inv_mul_eq_div] using hdiv
  · intro j
    have hdiv := congrArg (· / c) (hcomp j)
    simpa [lam', div_mul_eq_mul_div] using hdiv
  · simp only [c, div_pow, Real.sq_sqrt hS_pos.le, ← Finset.sum_div]
    exact div_self hS_pos.ne'

/-- **KKT Necessity under MFCQ (Section 1)**: if `u ∈ S(g)` is a local minimizer of `f` over
`S(g)` and MFCQ holds at `u`, then `SatisfiesKKT f g u`. -/
theorem satisfiesKKT_of_isLocalMinOn_hasMFCQ {n m : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {u : Fin n → ℝ}
    (hu : u ∈ basicSemialgebraicSet g)
    (hmin : IsLocalMinOn (fun x ↦ eval x f) (basicSemialgebraicSet g) u)
    (hmfcq : (polyOptProgram f g).HasMFCQ u) :
    SatisfiesKKT f g u := by
  have hfeas_eq : (polyOptProgram f g).feasibleSet = basicSemialgebraicSet g := by
    ext x
    simp
  rw [← hfeas_eq] at hmin
  obtain ⟨μ, lam, hkkt⟩ := (polyOptProgram f g).exists_isKKTPoint_of_isLocalMinOn_hasMFCQ
    ((isFeasible_polyOptProgram_iff f g u).2 hu) hmin (hasFDerivAt_eval f u).differentiableAt
    (fun i : Empty ↦ Empty.elim i) (fun j ↦ (hasFDerivAt_eval (g j) u).differentiableAt) hmfcq
  rw [satisfiesKKT_iff_exists_isKKTPoint]
  exact ⟨lam, by rwa [Subsingleton.elim μ Empty.elim] at hkkt⟩

/-- **KKT Necessity under LICQ (Section 1)**: if `u ∈ S(g)` is a local minimizer of `f` over
`S(g)` and LICQ holds at `u`, then `SatisfiesKKT f g u`. -/
theorem satisfiesKKT_of_isLocalMinOn_hasLICQ {n m : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {u : Fin n → ℝ}
    (hu : u ∈ basicSemialgebraicSet g)
    (hmin : IsLocalMinOn (fun x ↦ eval x f) (basicSemialgebraicSet g) u)
    (hlicq : (polyOptProgram f g).HasLICQ u) :
    SatisfiesKKT f g u :=
  satisfiesKKT_of_isLocalMinOn_hasMFCQ hu hmin hlicq.hasMFCQ

/-- In the unconstrained case (`m = 0`), Fritz John optimality reduces to `polyGrad f u = 0`
(Section 1). -/
theorem satisfiesFritzJohn_fin_zero_iff {n : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin 0 → MvPolynomial (Fin n) ℝ) (u : Fin n → ℝ) :
    SatisfiesFritzJohn f g u ↔ polyGrad f u = 0 := by
  rw [satisfiesFritzJohn_def]
  simp only [mem_basicSemialgebraicSet_iff, IsEmpty.forall_iff, true_and,
    Finset.univ_eq_empty, Finset.sum_empty]
  refine ⟨?_, fun hgrad ↦ ⟨fun _ ↦ 1, fun _ ↦ zero_le_one,
    fun i ↦ by rw [hgrad]; simp, by simp⟩⟩
  rintro ⟨lam, hnn, hgrad, hnorm⟩
  rw [Fin.sum_univ_one] at hnorm
  have h0 : lam 0 = 1 :=
    (sq_eq_sq₀ (hnn 0) zero_le_one).1 (by linarith)
  funext i
  have hi := hgrad i
  rw [h0, one_mul] at hi
  exact hi

/-- In the unconstrained case (`m = 0`), KKT optimality reduces to `polyGrad f u = 0`
(Section 1). -/
theorem satisfiesKKT_fin_zero_iff {n : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin 0 → MvPolynomial (Fin n) ℝ) (u : Fin n → ℝ) :
    SatisfiesKKT f g u ↔ polyGrad f u = 0 := by
  rw [satisfiesKKT_def]
  simp [funext_iff]

/-! ### 5. Optimal Value Preservation on `W_1, W_2, W_3, W_4` (Eq. 11) -/

/-- Any Fritz John point lifts to `W_1 = (S(g) × ℝ^{m+1}) ∩ V(h_FJ)`. -/
theorem exists_mem_fjSet_of_satisfiesFritzJohn {n m : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {u : Fin n → ℝ}
    (hfj : SatisfiesFritzJohn f g u) :
    ∃ z ∈ fjSet f g, z ∘ Sum.inl = u := by
  obtain ⟨hu, lam, _, hgrad, hcomp, hnorm⟩ := hfj
  refine ⟨Sum.elim u lam, ⟨?_, ?_⟩, rfl⟩
  · simpa using hu
  · exact mem_zeroLocus_polyFJ_iff.2 ⟨hgrad, hcomp, hnorm⟩

/-- Any Fritz John point lifts to `W_2 = (S(g) × ℝ^{m+1}) ∩ V(h_FJ^+)`. -/
theorem exists_mem_fjPlusSet_of_satisfiesFritzJohn {n m : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {u : Fin n → ℝ}
    (hfj : SatisfiesFritzJohn f g u) :
    ∃ z ∈ fjPlusSet f g, z ∘ Sum.inl = u := by
  obtain ⟨hu, lam, hgrad, hcomp, hnorm⟩ := (satisfiesFritzJohn_iff_satisfiesFritzJohnSq f g u).1 hfj
  refine ⟨Sum.elim u lam, ⟨?_, ?_⟩, rfl⟩
  · simpa using hu
  · exact mem_zeroLocus_polyFJPlus_iff.2 ⟨hgrad, hcomp, hnorm⟩

/-- Any KKT point lifts to `W_3 = (S(g) × ℝ^m) ∩ V(h_KKT)`. -/
theorem exists_mem_kktSet_of_satisfiesKKT {n m : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {u : Fin n → ℝ}
    (hkkt : SatisfiesKKT f g u) :
    ∃ z ∈ kktSet f g, z ∘ Sum.inl = u := by
  obtain ⟨hu, lam, _, hgrad, hcomp⟩ := hkkt
  refine ⟨Sum.elim u lam, ⟨?_, ?_⟩, rfl⟩
  · simpa using hu
  · exact mem_zeroLocus_polyKKT_iff.2 ⟨hgrad, hcomp⟩

/-- Any KKT point lifts to `W_4 = (S(g) × ℝ^m) ∩ V(h_KKT^+)`. -/
theorem exists_mem_kktPlusSet_of_satisfiesKKT {n m : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {u : Fin n → ℝ}
    (hkkt : SatisfiesKKT f g u) :
    ∃ z ∈ kktPlusSet f g, z ∘ Sum.inl = u := by
  obtain ⟨hu, lam, hgrad, hcomp⟩ := (satisfiesKKT_iff_satisfiesKKTSq f g u).1 hkkt
  refine ⟨Sum.elim u lam, ⟨?_, ?_⟩, rfl⟩
  · simpa using hu
  · exact mem_zeroLocus_polyKKTPlus_iff.2 ⟨hgrad, hcomp⟩

private lemma IsOptimalSolution.isLocalMinOn {n m : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {xStar : Fin n → ℝ}
    (hopt : IsOptimalSolution f g xStar) :
    IsLocalMinOn (fun x ↦ eval x f) (basicSemialgebraicSet g) xStar :=
  eventually_nhdsWithin_of_forall fun x hx ↦ hopt.2 x hx

private lemma popOptimalValue_eq_coe_of_isOptimalSolution {n m : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {xStar : Fin n → ℝ}
    (hopt : IsOptimalSolution f g xStar) :
    popOptimalValue f g = (eval xStar f : EReal) := by
  refine le_antisymm ?_ ?_
  · exact sInf_le ⟨xStar, hopt.1, rfl⟩
  · refine le_sInf ?_
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.2 (hopt.2 x hx)

/-- `eval xStar f` is the least value of `f` on `W_1` whenever `xStar` is a global minimizer. -/
theorem isLeast_image_fjSet_of_isOptimalSolution {n m : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {xStar : Fin n → ℝ}
    (hopt : IsOptimalSolution f g xStar) :
    IsLeast ((fun z ↦ eval (z ∘ Sum.inl) f) '' fjSet f g) (eval xStar f) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := exists_mem_fjSet_of_satisfiesFritzJohn
      (satisfiesFritzJohn_of_isLocalMinOn hopt.1 hopt.isLocalMinOn)
    exact mem_image_of_mem _ hz
  · rintro _ ⟨z, hz, rfl⟩
    exact hopt.2 (z ∘ Sum.inl) hz.1

/-- Optimal value preservation `min f(W_1) = f(x^*)` (Eq. 11). -/
theorem isOptimalSolution_imp_sInf_image_fjSet {n m : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {xStar : Fin n → ℝ}
    (hopt : IsOptimalSolution f g xStar) :
    sInf ((fun z ↦ eval (z ∘ Sum.inl) f) '' fjSet f g) = eval xStar f :=
  (isLeast_image_fjSet_of_isOptimalSolution hopt).csInf_eq

/-- Extended-real optimal value preservation `f^* = min f(W_1)` (Eq. 11). -/
theorem popOptimalValue_eq_sInf_image_fjSet {n m : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {xStar : Fin n → ℝ}
    (hopt : IsOptimalSolution f g xStar) :
    popOptimalValue f g =
      ((sInf ((fun z ↦ eval (z ∘ Sum.inl) f) '' fjSet f g) : ℝ) : EReal) := by
  rw [popOptimalValue_eq_coe_of_isOptimalSolution hopt, isOptimalSolution_imp_sInf_image_fjSet hopt]

/-- `eval xStar f` is the least value of `f` on `W_2` whenever `xStar` is a global minimizer. -/
theorem isLeast_image_fjPlusSet_of_isOptimalSolution {n m : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {xStar : Fin n → ℝ}
    (hopt : IsOptimalSolution f g xStar) :
    IsLeast ((fun z ↦ eval (z ∘ Sum.inl) f) '' fjPlusSet f g) (eval xStar f) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := exists_mem_fjPlusSet_of_satisfiesFritzJohn
      (satisfiesFritzJohn_of_isLocalMinOn hopt.1 hopt.isLocalMinOn)
    exact mem_image_of_mem _ hz
  · rintro _ ⟨z, hz, rfl⟩
    exact hopt.2 (z ∘ Sum.inl) hz.1

/-- Optimal value preservation `min f(W_2) = f(x^*)` (Eq. 11). -/
theorem isOptimalSolution_imp_sInf_image_fjPlusSet {n m : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {xStar : Fin n → ℝ}
    (hopt : IsOptimalSolution f g xStar) :
    sInf ((fun z ↦ eval (z ∘ Sum.inl) f) '' fjPlusSet f g) = eval xStar f :=
  (isLeast_image_fjPlusSet_of_isOptimalSolution hopt).csInf_eq

/-- Extended-real optimal value preservation `f^* = min f(W_2)` (Eq. 11). -/
theorem popOptimalValue_eq_sInf_image_fjPlusSet {n m : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {xStar : Fin n → ℝ}
    (hopt : IsOptimalSolution f g xStar) :
    popOptimalValue f g =
      ((sInf ((fun z ↦ eval (z ∘ Sum.inl) f) '' fjPlusSet f g) : ℝ) : EReal) := by
  rw [popOptimalValue_eq_coe_of_isOptimalSolution hopt,
    isOptimalSolution_imp_sInf_image_fjPlusSet hopt]

/-- `eval xStar f` is the least value of `f` on `W_3` when KKT holds at `xStar`. -/
theorem isLeast_image_kktSet_of_isOptimalSolution {n m : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {xStar : Fin n → ℝ}
    (hopt : IsOptimalSolution f g xStar) (hkkt : SatisfiesKKT f g xStar) :
    IsLeast ((fun z ↦ eval (z ∘ Sum.inl) f) '' kktSet f g) (eval xStar f) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := exists_mem_kktSet_of_satisfiesKKT hkkt
    exact mem_image_of_mem _ hz
  · rintro _ ⟨z, hz, rfl⟩
    exact hopt.2 (z ∘ Sum.inl) hz.1

/-- Optimal value preservation `min f(W_3) = f(x^*)` when KKT holds at `xStar` (Eq. 11). -/
theorem isOptimalSolution_imp_sInf_image_kktSet {n m : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {xStar : Fin n → ℝ}
    (hopt : IsOptimalSolution f g xStar) (hkkt : SatisfiesKKT f g xStar) :
    sInf ((fun z ↦ eval (z ∘ Sum.inl) f) '' kktSet f g) = eval xStar f :=
  (isLeast_image_kktSet_of_isOptimalSolution hopt hkkt).csInf_eq

/-- Extended-real optimal value preservation `f^* = min f(W_3)` when KKT holds at `xStar`
(Eq. 11). -/
theorem popOptimalValue_eq_sInf_image_kktSet {n m : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {xStar : Fin n → ℝ}
    (hopt : IsOptimalSolution f g xStar) (hkkt : SatisfiesKKT f g xStar) :
    popOptimalValue f g =
      ((sInf ((fun z ↦ eval (z ∘ Sum.inl) f) '' kktSet f g) : ℝ) : EReal) := by
  rw [popOptimalValue_eq_coe_of_isOptimalSolution hopt,
    isOptimalSolution_imp_sInf_image_kktSet hopt hkkt]

/-- `eval xStar f` is the least value of `f` on `W_4` when KKT holds at `xStar`. -/
theorem isLeast_image_kktPlusSet_of_isOptimalSolution {n m : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {xStar : Fin n → ℝ}
    (hopt : IsOptimalSolution f g xStar) (hkkt : SatisfiesKKT f g xStar) :
    IsLeast ((fun z ↦ eval (z ∘ Sum.inl) f) '' kktPlusSet f g) (eval xStar f) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := exists_mem_kktPlusSet_of_satisfiesKKT hkkt
    exact mem_image_of_mem _ hz
  · rintro _ ⟨z, hz, rfl⟩
    exact hopt.2 (z ∘ Sum.inl) hz.1

/-- Optimal value preservation `min f(W_4) = f(x^*)` when KKT holds at `xStar` (Eq. 11). -/
theorem isOptimalSolution_imp_sInf_image_kktPlusSet {n m : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {xStar : Fin n → ℝ}
    (hopt : IsOptimalSolution f g xStar) (hkkt : SatisfiesKKT f g xStar) :
    sInf ((fun z ↦ eval (z ∘ Sum.inl) f) '' kktPlusSet f g) = eval xStar f :=
  (isLeast_image_kktPlusSet_of_isOptimalSolution hopt hkkt).csInf_eq

/-- Extended-real optimal value preservation `f^* = min f(W_4)` when KKT holds at `xStar`
(Eq. 11). -/
theorem popOptimalValue_eq_sInf_image_kktPlusSet {n m : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {xStar : Fin n → ℝ}
    (hopt : IsOptimalSolution f g xStar) (hkkt : SatisfiesKKT f g xStar) :
    popOptimalValue f g =
      ((sInf ((fun z ↦ eval (z ∘ Sum.inl) f) '' kktPlusSet f g) : ℝ) : EReal) := by
  rw [popOptimalValue_eq_coe_of_isOptimalSolution hopt,
    isOptimalSolution_imp_sInf_image_kktPlusSet hopt hkkt]

/-! ### 6. Exponential-Multiplier Map and Jacobian Rank Invariance (Remark 4) -/

/-- The exponentially weighted constraint map `Φ^g(x, y) = (g_1(x) e^{y_1}, …, g_m(x) e^{y_m})`
from Remark 4. -/
@[expose] noncomputable def expWeightedConstraints {n m : ℕ}
    (g : Fin m → MvPolynomial (Fin n) ℝ) (z : Fin n ⊕ Fin m → ℝ) : Fin m → ℝ :=
  fun j ↦ eval (z ∘ Sum.inl) (g j) * Real.exp (z (Sum.inr j))

/-- The `(n + m) × m` Jacobian matrix `∇ Φ^g(x, y)` (columns are gradients of the components of
`Φ^g` with respect to `(x, y)`). -/
@[expose] noncomputable def expWeightedJacobianMat {n m : ℕ}
    (g : Fin m → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin m) ℝ :=
  Matrix.of fun r j ↦
    fderiv ℝ (expWeightedConstraints g) (Sum.elim x y) (Pi.single r 1) j

/-- Explicit Fréchet derivative of `expWeightedConstraints g` at `z`. -/
theorem hasFDerivAt_expWeightedConstraints {n m : ℕ} (g : Fin m → MvPolynomial (Fin n) ℝ)
    (z : Fin n ⊕ Fin m → ℝ) :
    HasFDerivAt (expWeightedConstraints g)
      (ContinuousLinearMap.pi fun j : Fin m ↦
        Real.exp (z (Sum.inr j)) •
            ((∑ i : Fin n, polyGrad (g j) (z ∘ Sum.inl) i •
              (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)).comp
              (ContinuousLinearMap.pi fun i : Fin n ↦
                (ContinuousLinearMap.proj (Sum.inl i) : (Fin n ⊕ Fin m → ℝ) →L[ℝ] ℝ))) +
          eval (z ∘ Sum.inl) (g j) •
            (Real.exp (z (Sum.inr j)) •
              (ContinuousLinearMap.proj (Sum.inr j) : (Fin n ⊕ Fin m → ℝ) →L[ℝ] ℝ))) z := by
  refine hasFDerivAt_pi.2 fun j ↦ ?_
  let projInl : (Fin n ⊕ Fin m → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin n ↦ coordProj (Sum.inl i)
  have hg : HasFDerivAt ((fun y : Fin n → ℝ ↦ eval y (g j)) ∘ projInl)
      ((∑ i : Fin n, polyGrad (g j) (projInl z) i •
        (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)).comp projInl) z :=
    HasFDerivAt.comp z (hasFDerivAt_eval (g j) (projInl z)) projInl.hasFDerivAt
  have hcoord : HasFDerivAt (fun w : Fin n ⊕ Fin m → ℝ ↦ w (Sum.inr j))
      (coordProj (Sum.inr j)) z :=
    (coordProj (Sum.inr j)).hasFDerivAt
  have hexp : HasFDerivAt (Real.exp ∘ fun w : Fin n ⊕ Fin m → ℝ ↦ w (Sum.inr j))
      (Real.exp (z (Sum.inr j)) • coordProj (Sum.inr j)) z :=
    HasDerivAt.comp_hasFDerivAt z (Real.hasDerivAt_exp (z (Sum.inr j))) hcoord
  have hmul := hg.mul hexp
  rw [add_comm] at hmul
  exact hmul

/-- Factorization `∇ Φ^g(x, y) = φ^g(x) · diag(e^{y_1}, …, e^{y_m})` (Remark 4). -/
theorem expWeightedJacobianMat_eq_mul_diagonal {n m : ℕ} (g : Fin m → MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) :
    expWeightedJacobianMat g x y =
      constraintJacobianMat g x * Matrix.diagonal (fun j ↦ Real.exp (y j)) := by
  ext r j
  have hf := (hasFDerivAt_expWeightedConstraints g (Sum.elim x y)).fderiv
  simp only [expWeightedJacobianMat, Matrix.of_apply, hf, ContinuousLinearMap.pi_apply,
    add_apply, smul_apply, ContinuousLinearMap.comp_apply, sum_apply,
    ContinuousLinearMap.proj_apply, Sum.elim_comp_inl, Sum.elim_inr, smul_eq_mul,
    Matrix.mul_diagonal]
  cases r with
  | inl i =>
    rw [constraintJacobianMat_inl]
    simp [Pi.single_apply, mul_comm]
  | inr k =>
    rw [constraintJacobianMat_inr]
    simp only [Pi.single_apply, reduceCtorEq, ↓reduceIte, mul_zero, Finset.sum_const_zero,
      zero_add, Sum.inr.injEq, ite_mul, zero_mul]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj, Ne.symm hkj]

/-- Rank invariance `rank(∇ Φ^g(x, y)) = rank(φ^g(x))` (Remark 4). -/
theorem rank_expWeightedJacobianMat_eq {n m : ℕ} (g : Fin m → MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) :
    (expWeightedJacobianMat g x y).rank = (constraintJacobianMat g x).rank := by
  rw [expWeightedJacobianMat_eq_mul_diagonal]
  set A := constraintJacobianMat g x
  set D := Matrix.diagonal (fun j : Fin m ↦ Real.exp (y j))
  set Dinv := Matrix.diagonal (fun j : Fin m ↦ (Real.exp (y j))⁻¹)
  have hDDinv : D * Dinv = (1 : Matrix (Fin m) (Fin m) ℝ) := by
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun j : Fin m ↦ Real.exp (y j) * (Real.exp (y j))⁻¹) = fun _ ↦ 1 := by
      ext j; exact mul_inv_cancel₀ (Real.exp_ne_zero _)
    rw [h1, Matrix.diagonal_one]
  refine le_antisymm (Matrix.rank_mul_le_left A D) ?_
  calc A.rank = (A * (1 : Matrix (Fin m) (Fin m) ℝ)).rank := by rw [Matrix.mul_one]
    _ = ((A * D) * Dinv).rank := by rw [← hDDinv, Matrix.mul_assoc]
    _ ≤ (A * D).rank := Matrix.rank_mul_le_left (A * D) Dinv

/-- Critical point set `C_{Φ^g} = {(x, y) ∈ ℝ^{n+m} : rank(∇ Φ^g(x, y)) < m}` (Remark 4). -/
@[expose] noncomputable def expWeightedCriticalSet {n m : ℕ}
    (g : Fin m → MvPolynomial (Fin n) ℝ) : Set (Fin n ⊕ Fin m → ℝ) :=
  {z : Fin n ⊕ Fin m → ℝ | (expWeightedJacobianMat g (z ∘ Sum.inl) (z ∘ Sum.inr)).rank < m}

/-- Product decomposition `C_{Φ^g} = C(g) × ℝ^m` (Remark 4). -/
theorem expWeightedCriticalSet_eq_prod {n m : ℕ} (g : Fin m → MvPolynomial (Fin n) ℝ) :
    expWeightedCriticalSet g = {z : Fin n ⊕ Fin m → ℝ | z ∘ Sum.inl ∈ criticalSet g} := by
  ext z
  simp [expWeightedCriticalSet, mem_criticalSet_iff, rank_expWeightedJacobianMat_eq]

/-- Projection of `C_{Φ^g}` onto the first `n` coordinates equals `C(g)` (Remark 4). -/
theorem proj_expWeightedCriticalSet_eq {n m : ℕ} (g : Fin m → MvPolynomial (Fin n) ℝ) :
    criticalSet g = (fun z ↦ z ∘ Sum.inl) '' expWeightedCriticalSet g := by
  rw [expWeightedCriticalSet_eq_prod]
  ext x
  refine ⟨fun hx ↦ ⟨Sum.elim x 0, hx, rfl⟩, ?_⟩
  rintro ⟨z, hz, rfl⟩
  exact hz

/-! ### 7. Positive Rank Characterization, Singularities of `S(g)`, and Lemma 11 -/

/-- Gordan characterization of `posRank A < c`: `rank^+(A) < c` if and only if there exists
`λ ∈ ℝ^c` with `∑ j, λ_j^2 = 1` and `∑ j, λ_j^2 A_{ij} = 0` for all `i`. -/
theorem posRank_lt_iff {ι : Type*} [Finite ι] {c : ℕ} (A : Matrix ι (Fin c) ℝ) :
    posRank A < c ↔ ∃ lam : Fin c → ℝ, (∑ j, lam j ^ 2 = 1) ∧ ∀ i, ∑ j, lam j ^ 2 * A i j = 0 := by
  have _ : Fintype ι := Fintype.ofFinite ι
  let col : Fin c → (ι → ℝ) := fun j i ↦ A i j
  let E : Set ℕ := {k : ℕ | ∃ S : Finset (Fin c), S.card = k ∧
    (0 : ι → ℝ) ∉ convexHull ℝ (col '' (S : Set (Fin c)))}
  have hE_ne : E.Nonempty := ⟨0, ∅, Finset.card_empty, by simp⟩
  have hE_bdd : BddAbove E := by
    refine ⟨c, ?_⟩
    rintro k ⟨S, rfl, -⟩
    simpa using S.card_le_univ
  have hpos_iff : posRank A < c ↔ 0 < c ∧ (0 : ι → ℝ) ∈ convexHull ℝ (range col) := by
    constructor
    · intro hlt
      refine ⟨Nat.zero_lt_of_lt hlt, ?_⟩
      by_contra hnot
      have hc_mem : c ∈ E := by
        refine ⟨Finset.univ, Finset.card_fin c, ?_⟩
        simpa using hnot
      exact not_le_of_gt hlt (le_csSup hE_bdd hc_mem)
    · rintro ⟨_, h0_mem⟩
      obtain ⟨S, hS, hnot⟩ := Nat.sSup_mem hE_ne hE_bdd
      have hS_ne : S ≠ Finset.univ := by
        intro huniq
        subst huniq
        simp only [Finset.coe_univ, image_univ] at hnot
        exact hnot h0_mem
      change sSup E < c
      rw [← hS]
      simpa using (Finset.card_lt_iff_ne_univ S).2 hS_ne
  rw [hpos_iff]
  constructor
  · rintro ⟨_, h0_mem⟩
    have hno_dual : ¬ ∃ y : Module.Dual ℝ (ι → ℝ), ∀ j : Fin c, 0 < y (col j) := by
      rintro ⟨y, hy⟩
      have hconv : Convex ℝ {v : ι → ℝ | 0 < y v} := by
        intro u hu v hv a b ha hb hab
        simp only [mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hu hv ⊢
        rcases eq_or_lt_of_le ha with rfl | ha'
        · simp only [zero_add] at hab
          subst hab
          simpa using hv
        · exact add_pos_of_pos_of_nonneg (mul_pos ha' hu) (mul_nonneg hb hv.le)
      have hsub : range col ⊆ {v : ι → ℝ | 0 < y v} := by
        rintro _ ⟨j, rfl⟩
        exact hy j
      have h0_pos : 0 < y 0 := convexHull_min hsub hconv h0_mem
      simp at h0_pos
    have hnot_inj := mt (TauCeti.exists_forall_dual_pos_iff (K := ℝ) col).2 hno_dual
    push Not at hnot_inj
    obtain ⟨w, hw0, hwsum, hwnz⟩ := hnot_inj
    have hex_pos : ∃ j : Fin c, 0 < w j := by
      by_contra hall
      push Not at hall
      apply hwnz
      ext j
      exact le_antisymm (hall j) (hw0 j)
    obtain ⟨j₀, hj₀⟩ := hex_pos
    set W : ℝ := ∑ j : Fin c, w j
    have hW_pos : 0 < W :=
      lt_of_lt_of_le hj₀ (Finset.single_le_sum (fun j _ ↦ hw0 j) (Finset.mem_univ j₀))
    refine ⟨fun j ↦ Real.sqrt (w j / W), ?_, ?_⟩
    · have hsq : ∀ j : Fin c, Real.sqrt (w j / W) ^ 2 = w j / W :=
        fun j ↦ Real.sq_sqrt (div_nonneg (hw0 j) hW_pos.le)
      simp only [hsq, ← Finset.sum_div]
      exact div_self hW_pos.ne'
    · intro i
      have hsq : ∀ j : Fin c, Real.sqrt (w j / W) ^ 2 = w j / W :=
        fun j ↦ Real.sq_sqrt (div_nonneg (hw0 j) hW_pos.le)
      simp only [hsq, div_mul_eq_mul_div, ← Finset.sum_div]
      have hsum_i := congrFun hwsum i
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, col] at hsum_i
      rw [hsum_i, zero_div]
  · rintro ⟨lam, hnorm, hsum⟩
    have hc_pos : 0 < c := by
      by_contra hle
      have hc0 : c = 0 := Nat.eq_zero_of_not_pos hle
      subst hc0
      simp at hnorm
    refine ⟨hc_pos, ?_⟩
    have hcm := Finset.centerMass_mem_convexHull (Finset.univ : Finset (Fin c))
      (w := fun j ↦ lam j ^ 2) (z := col)
      (fun j _ ↦ sq_nonneg _) (by simp [hnorm])
      (fun j _ ↦ mem_range_self j)
    have hzero : Finset.univ.centerMass (fun j ↦ lam j ^ 2) col = 0 := by
      simp only [Finset.centerMass, hnorm, inv_one, one_smul]
      ext i
      simpa [col, smul_eq_mul] using hsum i
    rwa [hzero] at hcm

private lemma rank_lt_iff_exists_unit_mulVec_eq_zero {ι : Type*} {c : ℕ}
    (A : Matrix ι (Fin c) ℝ) :
    A.rank < c ↔ ∃ lam : Fin c → ℝ, (∑ j, lam j ^ 2 = 1) ∧ A.mulVec lam = 0 := by
  constructor
  · intro hlt
    have hker : 0 < Module.finrank ℝ (LinearMap.ker A.mulVecLin) := by
      have hrk := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
      rw [← Matrix.rank, Module.finrank_pi, Fintype.card_fin] at hrk
      omega
    have : Nontrivial (LinearMap.ker A.mulVecLin) := Module.finrank_pos_iff.1 hker
    obtain ⟨⟨v, hv_ker⟩, hv_ne⟩ := exists_ne (0 : LinearMap.ker A.mulVecLin)
    have hv0 : v ≠ 0 := fun h ↦ hv_ne (Subtype.ext h)
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hv0
    set S : ℝ := ∑ j : Fin c, v j ^ 2
    have hS_pos : 0 < S :=
      lt_of_lt_of_le (sq_pos_of_ne_zero hj₀)
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ j₀))
    set normV : ℝ := Real.sqrt S
    have hnormV_pos : 0 < normV := Real.sqrt_pos.2 hS_pos
    refine ⟨fun j ↦ v j / normV, ?_, ?_⟩
    · simp only [normV, div_pow, Real.sq_sqrt hS_pos.le, ← Finset.sum_div]
      exact div_self hS_pos.ne'
    · ext i
      have hmul_i := congrFun (LinearMap.mem_ker.1 hv_ker) i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at hmul_i ⊢
      have hdiv : (∑ j : Fin c, A i j * v j) / normV = 0 := by rw [hmul_i, zero_div]
      simpa [Finset.sum_div, mul_div_assoc] using hdiv
  · rintro ⟨lam, hnorm, hmul⟩
    have hlam_ne : lam ≠ 0 := by
      intro h0
      simp [h0] at hnorm
    have hker_ne : (⟨lam, LinearMap.mem_ker.2 hmul⟩ : LinearMap.ker A.mulVecLin) ≠ 0 :=
      fun h ↦ hlam_ne (congrArg Subtype.val h)
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker A.mulVecLin) :=
      Module.finrank_pos_iff.2 (nontrivial_of_ne _ 0 hker_ne)
    have hrk := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [← Matrix.rank, Module.finrank_pi, Fintype.card_fin] at hrk
    omega

/-- **Singularities of `S(g)` (Section 2.4)**: `u ∈ S(g)` is a singularity of `S(g)` if and only
if the Fritz John conditions hold at `u` with objective multiplier `λ_0 = 0`. -/
theorem isSingularity_iff_exists_fritzJohn_zero {n m : ℕ}
    (f : MvPolynomial (Fin n) ℝ) (g : Fin m → MvPolynomial (Fin n) ℝ) (u : Fin n → ℝ) :
    IsSingularity g u ↔
      u ∈ basicSemialgebraicSet g ∧
      ∃ lam : Fin (m + 1) → ℝ, lam 0 = 0 ∧ (∀ j : Fin (m + 1), 0 ≤ lam j) ∧
        (∀ i : Fin n, lam 0 * polyGrad f u i = ∑ j : Fin m, lam j.succ * polyGrad (g j) u i) ∧
        (∀ j : Fin m, lam j.succ * eval u (g j) = 0) ∧
        ∑ j : Fin (m + 1), lam j ^ 2 = 1 := by
  simp only [isSingularity_iff, mem_posCriticalSet_iff, posRank_lt_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨μ, hnorm, hsum⟩
    set S : ℝ := ∑ j : Fin m, (μ j ^ 2) ^ 2
    have hS_pos : 0 < S := sum_sq_pos_of_sum_sq_sq_eq_one hnorm
    set N : ℝ := Real.sqrt S
    have hN_pos : 0 < N := Real.sqrt_pos.2 hS_pos
    refine ⟨Fin.cons 0 (fun j ↦ μ j ^ 2 / N), rfl, ?_, ?_, ?_, ?_⟩
    · refine Fin.cases le_rfl fun j ↦ div_nonneg (sq_nonneg _) hN_pos.le
    · intro i
      have hi := hsum (Sum.inl i)
      simp only [constraintJacobianMat_inl] at hi
      have hdiv := congrArg (· / N) hi
      simpa only [Fin.cons_zero, zero_mul, Fin.cons_succ, div_mul_eq_mul_div,
        Finset.sum_div, zero_div] using hdiv.symm
    · intro j
      have hj := hsum (Sum.inr j)
      simp only [constraintJacobianMat_inr, mul_ite, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte] at hj
      have hdiv := congrArg (· / N) hj
      simpa only [Fin.cons_succ, div_mul_eq_mul_div, zero_div] using hdiv
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Fin.cons_succ, zero_add, N, div_pow, Real.sq_sqrt hS_pos.le, ← Finset.sum_div]
      exact div_self hS_pos.ne'
  · rintro ⟨lam, h0, hnn, hgrad, hcomp, hnorm⟩
    rw [Fin.sum_univ_succ, h0] at hnorm
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hnorm
    have hex : ∃ j₀ : Fin m, 0 < lam j₀.succ := by
      by_contra hall
      push Not at hall
      have hz : ∀ j : Fin m, lam j.succ = 0 := fun j ↦ le_antisymm (hall j) (hnn j.succ)
      simp [hz] at hnorm
    obtain ⟨j₀, hj₀⟩ := hex
    set S₁ : ℝ := ∑ j : Fin m, lam j.succ
    have hS₁_pos : 0 < S₁ :=
      lt_of_lt_of_le hj₀ (Finset.single_le_sum (fun j _ ↦ hnn j.succ) (Finset.mem_univ j₀))
    refine ⟨fun j ↦ Real.sqrt (lam j.succ / S₁), ?_, ?_⟩
    · have hsq : ∀ j : Fin m, Real.sqrt (lam j.succ / S₁) ^ 2 = lam j.succ / S₁ :=
        fun j ↦ Real.sq_sqrt (div_nonneg (hnn j.succ) hS₁_pos.le)
      simp only [hsq, ← Finset.sum_div]
      exact div_self hS₁_pos.ne'
    · intro r
      have hsq : ∀ j : Fin m, Real.sqrt (lam j.succ / S₁) ^ 2 = lam j.succ / S₁ :=
        fun j ↦ Real.sq_sqrt (div_nonneg (hnn j.succ) hS₁_pos.le)
      simp only [hsq, div_mul_eq_mul_div, ← Finset.sum_div]
      rcases r with i | k
      · have hi := hgrad i
        rw [h0, zero_mul] at hi
        simp only [constraintJacobianMat_inl]
        rw [← hi, zero_div]
      · simp [constraintJacobianMat_inr, mul_ite, mul_zero, Finset.sum_ite_eq, hcomp k]

/-- Every singularity `u` of `S(g)` lies in both `C^+(g)` and `C(g)` (Section 2.4). -/
theorem isSingularity_mem_posCriticalSet_and_criticalSet {n m : ℕ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {u : Fin n → ℝ}
    (hsing : IsSingularity g u) :
    u ∈ posCriticalSet g ∧ u ∈ criticalSet g := by
  refine ⟨hsing.2, ?_⟩
  obtain ⟨lam, hnorm, hsum⟩ := (posRank_lt_iff (constraintJacobianMat g u)).1
    (mem_posCriticalSet_iff.1 hsing.2)
  set S : ℝ := ∑ j : Fin m, (lam j ^ 2) ^ 2
  have hS_pos : 0 < S := sum_sq_pos_of_sum_sq_sq_eq_one hnorm
  set N : ℝ := Real.sqrt S
  have hN_pos : 0 < N := Real.sqrt_pos.2 hS_pos
  rw [mem_criticalSet_iff, rank_lt_iff_exists_unit_mulVec_eq_zero]
  refine ⟨fun j ↦ lam j ^ 2 / N, ?_, ?_⟩
  · simp only [N, div_pow, Real.sq_sqrt hS_pos.le, ← Finset.sum_div]
    exact div_self hS_pos.ne'
  · ext r
    have hdiv := congrArg (· / N) (hsum r)
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    simp_rw [mul_comm (constraintJacobianMat g u r _)]
    simpa only [div_mul_eq_mul_div, Finset.sum_div, zero_div] using hdiv

/-- If the Fritz John conditions hold at `u` while the KKT conditions fail at `u`, then `u` is a
singularity of `S(g)` (Section 2.4). -/
theorem isSingularity_of_fritzJohn_not_kkt {n m : ℕ}
    {f : MvPolynomial (Fin n) ℝ} {g : Fin m → MvPolynomial (Fin n) ℝ} {u : Fin n → ℝ}
    (hfj : SatisfiesFritzJohn f g u) (hnkkt : ¬ SatisfiesKKT f g u) :
    IsSingularity g u := by
  obtain ⟨hu, lam, hnn, hgrad, hcomp, hnorm⟩ := hfj
  have h0 : lam 0 = 0 := by
    by_contra hnz
    have hpos : 0 < lam 0 := lt_of_le_of_ne (hnn 0) (Ne.symm hnz)
    apply hnkkt
    refine ⟨hu, fun j ↦ lam j.succ / lam 0, fun j ↦ div_nonneg (hnn j.succ) hpos.le,
      fun i ↦ ?_, fun j ↦ ?_⟩
    · have hdiv := congrArg (· / lam 0) (hgrad i)
      rw [mul_div_cancel_left₀ _ hnz, Finset.sum_div] at hdiv
      simpa only [div_mul_eq_mul_div] using hdiv
    · have hdiv := congrArg (· / lam 0) (hcomp j)
      simpa only [div_mul_eq_mul_div, zero_div] using hdiv
  exact (isSingularity_iff_exists_fritzJohn_zero f g u).2
    ⟨hu, lam, h0, hnn, hgrad, hcomp, hnorm⟩

/-- **Lemma 11(1), first part**: `C(g) = π(V(h_sing))`. -/
theorem criticalSet_eq_image_zeroLocus_polySing {n m : ℕ}
    (g : Fin m → MvPolynomial (Fin n) ℝ) :
    criticalSet g = (fun z ↦ z ∘ Sum.inl) '' (zeroLocus ℝ (Ideal.span (polySing g)) : Set _) := by
  ext x
  rw [mem_criticalSet_iff, rank_lt_iff_exists_unit_mulVec_eq_zero, mem_image]
  simp only [mem_zeroLocus_polySing_iff]
  constructor
  · rintro ⟨lam, hnorm, hmul⟩
    refine ⟨Sum.elim x lam, ⟨fun i ↦ ?_, fun j ↦ ?_, hnorm⟩, rfl⟩
    · have hi := congrFun hmul (Sum.inl i)
      simpa [Matrix.mulVec, dotProduct, constraintJacobianMat_inl, mul_comm] using hi
    · have hj := congrFun hmul (Sum.inr j)
      simp only [Matrix.mulVec, dotProduct, constraintJacobianMat_inr,
        Pi.zero_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hj
      simpa [mul_comm] using hj
  · rintro ⟨z, ⟨hgrad, hcomp, hnorm⟩, rfl⟩
    refine ⟨z ∘ Sum.inr, hnorm, ?_⟩
    funext r
    rcases r with i | k
    · simpa [Matrix.mulVec, dotProduct, constraintJacobianMat_inl, mul_comm] using hgrad i
    · simp only [Matrix.mulVec, dotProduct, constraintJacobianMat_inr,
        Pi.zero_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Function.comp_apply]
      simpa [mul_comm] using hcomp k

/-- **Lemma 11(1), second part**: `C^+(g) = π(V(h_sing^+))`. -/
theorem posCriticalSet_eq_image_zeroLocus_polySingPlus {n m : ℕ}
    (g : Fin m → MvPolynomial (Fin n) ℝ) :
    posCriticalSet g =
      (fun z ↦ z ∘ Sum.inl) '' (zeroLocus ℝ (Ideal.span (polySingPlus g)) : Set _) := by
  ext x
  rw [mem_posCriticalSet_iff, posRank_lt_iff, mem_image]
  simp only [mem_zeroLocus_polySingPlus_iff]
  constructor
  · rintro ⟨lam, hnorm, hsum⟩
    refine ⟨Sum.elim x lam, ⟨fun i ↦ ?_, fun j ↦ ?_, hnorm⟩, rfl⟩
    · simpa [constraintJacobianMat_inl] using hsum (Sum.inl i)
    · have hj := hsum (Sum.inr j)
      simpa [constraintJacobianMat_inr, mul_ite, mul_zero, Finset.sum_ite_eq] using hj
  · rintro ⟨z, ⟨hgrad, hcomp, hnorm⟩, rfl⟩
    refine ⟨z ∘ Sum.inr, hnorm, fun r ↦ ?_⟩
    rcases r with i | k
    · simpa [constraintJacobianMat_inl] using hgrad i
    · simpa [constraintJacobianMat_inr, mul_ite, mul_zero, Finset.sum_ite_eq] using hcomp k

private lemma image_inter_proj {n m : ℕ} (S : Set (Fin n → ℝ))
    (V : Set (Fin n ⊕ Fin m → ℝ)) :
    S ∩ ((fun z ↦ z ∘ Sum.inl) '' V) =
      (fun z ↦ z ∘ Sum.inl) '' ({z | z ∘ Sum.inl ∈ S} ∩ V) := by
  ext x
  simp only [mem_inter_iff, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨hxS, z, hzV, rfl⟩
    exact ⟨z, ⟨hxS, hzV⟩, rfl⟩
  · rintro ⟨z, ⟨hxS, hzV⟩, rfl⟩
    exact ⟨hxS, z, hzV, rfl⟩

/-- **Lemma 11(2), first part**: `f(C(g)) = f(V(h_sing))`. -/
theorem image_criticalSet_eq {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) :
    (fun x ↦ eval x f) '' criticalSet g =
      (fun z ↦ eval (z ∘ Sum.inl) f) '' (zeroLocus ℝ (Ideal.span (polySing g)) : Set _) := by
  rw [criticalSet_eq_image_zeroLocus_polySing, ← Set.image_comp]
  rfl

/-- **Lemma 11(2), second part**: `f(C^+(g)) = f(V(h_sing^+))`. -/
theorem image_posCriticalSet_eq {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) :
    (fun x ↦ eval x f) '' posCriticalSet g =
      (fun z ↦ eval (z ∘ Sum.inl) f) '' (zeroLocus ℝ (Ideal.span (polySingPlus g)) : Set _) := by
  rw [posCriticalSet_eq_image_zeroLocus_polySingPlus, ← Set.image_comp]
  rfl

/-- **Lemma 11(3), first part**: `S(g) ∩ C(g) = π((S(g) × ℝ^m) ∩ V(h_sing))`. -/
theorem feasible_inter_criticalSet_eq {n m : ℕ} (g : Fin m → MvPolynomial (Fin n) ℝ) :
    basicSemialgebraicSet g ∩ criticalSet g =
      (fun z ↦ z ∘ Sum.inl) ''
        ({z | z ∘ Sum.inl ∈ basicSemialgebraicSet g} ∩
          zeroLocus ℝ (Ideal.span (polySing g))) := by
  rw [criticalSet_eq_image_zeroLocus_polySing, image_inter_proj]

/-- **Lemma 11(3), second part**: `S(g) ∩ C^+(g) = π((S(g) × ℝ^m) ∩ V(h_sing^+))`. -/
theorem feasible_inter_posCriticalSet_eq {n m : ℕ} (g : Fin m → MvPolynomial (Fin n) ℝ) :
    basicSemialgebraicSet g ∩ posCriticalSet g =
      (fun z ↦ z ∘ Sum.inl) ''
        ({z | z ∘ Sum.inl ∈ basicSemialgebraicSet g} ∩
          zeroLocus ℝ (Ideal.span (polySingPlus g))) := by
  rw [posCriticalSet_eq_image_zeroLocus_polySingPlus, image_inter_proj]

/-- **Lemma 11(4), first part**: `f(S(g) ∩ C(g)) = f((S(g) × ℝ^m) ∩ V(h_sing))`. -/
theorem image_feasible_inter_criticalSet_eq {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) :
    (fun x ↦ eval x f) '' (basicSemialgebraicSet g ∩ criticalSet g) =
      (fun z ↦ eval (z ∘ Sum.inl) f) ''
        ({z | z ∘ Sum.inl ∈ basicSemialgebraicSet g} ∩
          zeroLocus ℝ (Ideal.span (polySing g))) := by
  rw [feasible_inter_criticalSet_eq, ← Set.image_comp]
  rfl

/-- **Lemma 11(4), second part**: `f(S(g) ∩ C^+(g)) = f((S(g) × ℝ^m) ∩ V(h_sing^+))`. -/
theorem image_feasible_inter_posCriticalSet_eq {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) :
    (fun x ↦ eval x f) '' (basicSemialgebraicSet g ∩ posCriticalSet g) =
      (fun z ↦ eval (z ∘ Sum.inl) f) ''
        ({z | z ∘ Sum.inl ∈ basicSemialgebraicSet g} ∩
          zeroLocus ℝ (Ideal.span (polySingPlus g))) := by
  rw [feasible_inter_posCriticalSet_eq, ← Set.image_comp]
  rfl

end Papers.arxiv_2206_02643
