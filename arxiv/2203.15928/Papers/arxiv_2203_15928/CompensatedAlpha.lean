module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Hallman, Ilse C. F. Ipsen,
   "Precision-aware deterministic and probabilistic error bounds for floating point summation",
   arXiv:2203.15928v3, https://arxiv.org/abs/2203.15928, DOI:
   https://doi.org/10.1007/s00211-023-01370-y. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_15928.CompensatedDeterministic
public import Papers.arxiv_2203_15928.MartingaleBounds

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compensated Summation: Child-Error Envelopes, Amplification Constants, and Unrolled Bounds

This module formalizes under standard Lean axioms the deterministic child-error envelopes, the
amplification constants $\beta(u)$, $\alpha(u)$, and $\gamma(u)$ with asymptotic expansions, the
Frobenius/$\ell_2$ child-error bound under $u(1 + u)^2 < 1$ plus a counterexample at $u = 1/2$,
and the unrolled binomial and $O(u^3)$ $\ell_1$ upper-bound reductions for compensated summation.

## Main declarations

- `compYBound`, `compSBound`, `compZBound`, `compCBound`, `compRBound`
- `compBeta`, `compAlpha`, `isBigO_compAlpha_sub_sqrt_six`,
  `exists_counterexample_alphaBound_at_half`, `compOmega`, `comp_l2_cBound_le`,
  `comp_l2_zBound_le`, `comp_alphaBound`
- `compGamma`, `isBigO_compGamma_sub_one`, `comp_sqrt_sum_RBound_le_binomial`,
  `comp_binomial_sum_le`, `comp_probErr_rhs_le_gamma_bound`,
  `exists_isBigO_comp_gamma_bound_le_sum_abs`

## Source correspondence & errata

- `Compensated.tex`:  (,
  –), , and
   (, , lines 277–333).
- `appendix2.tex`: .
- Erratum (`arXiv:2203.15928v3`):  and  divide by
  $1 - u(1 + u)^2$, requiring $u(1 + u)^2 < 1$; at $u = 1/2 \in (0, 1)$, $\alpha(1/2) < 0$ and
  `exists_counterexample_alphaBound_at_half` refutes Lemma 4.6 on $n = 3$, $x = (1, 0, 0)$,
  $k = 3$.
-/

public section
noncomputable section
open Filter Topology

namespace Papers.arxiv_2203_15928

private theorem sqrt_sum_const_mul_sq {ι : Type*} (s : Finset ι) {c : ℝ} (hc : 0 ≤ c)
    (g : ι → ℝ) : Real.sqrt (∑ i ∈ s, (c * g i) ^ 2) = c * Real.sqrt (∑ i ∈ s, g i ^ 2) := by
  simp_rw [mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
private theorem sum_sq_le_of_sqrt_le {ι : Type*} {s : Finset ι} {f : ι → ℝ} {b : ℝ}
    (h : Real.sqrt (∑ i ∈ s, f i ^ 2) ≤ b) : ∑ i ∈ s, f i ^ 2 ≤ b ^ 2 := by
  simpa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] using
    pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
private theorem sqrt_sum_add_sq_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    Real.sqrt (∑ i ∈ s, (f i + g i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, f i ^ 2) + Real.sqrt (∑ i ∈ s, g i ^ 2) := by
  set A := Real.sqrt (∑ i ∈ s, f i ^ 2); set B := Real.sqrt (∑ i ∈ s, g i ^ 2)
  have hA : A ^ 2 = ∑ i ∈ s, f i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hB : B ^ 2 = ∑ i ∈ s, g i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hab : ∑ i ∈ s, f i * g i ≤ A * B := (Finset.sum_le_sum fun i _ ↦ by
    rw [← abs_mul]; exact le_abs_self _).trans (le_of_sq_le_sq ((Finset.sum_mul_sq_le_sq_mul_sq s
      (fun i ↦ |f i|) (fun i ↦ |g i|)).trans_eq (by simp only [sq_abs]; rw [← hA, ← hB]; ring))
      (by positivity))
  rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
  simp_rw [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, ← hA, ← hB]; nlinarith
private theorem sqrt_sum_sum_sq_le {ι κ : Type*} (s : Finset ι) (t : Finset κ) (F : κ → ι → ℝ) :
    Real.sqrt (∑ i ∈ s, (∑ d ∈ t, F d i) ^ 2) ≤ ∑ d ∈ t, Real.sqrt (∑ i ∈ s, F d i ^ 2) := by
  classical induction t using Finset.induction_on with
  | empty => simp
  | @insert a t' ha ih => simp only [Finset.sum_insert ha]; exact
      (sqrt_sum_add_sq_le s (F a) fun i ↦ ∑ d ∈ t', F d i).trans (add_le_add le_rfl ih)
private theorem add_sq_three_le (ux vx yy cc zz : ℝ) : (ux + yy) ^ 2 + cc ^ 2 + (vx + zz) ^ 2 ≤
    (Real.sqrt (ux ^ 2 + vx ^ 2) + Real.sqrt (yy ^ 2 + cc ^ 2 + zz ^ 2)) ^ 2 := by
  have hcs := le_of_sq_le_sq (show (ux * yy + vx * zz) ^ 2 ≤
      (Real.sqrt (ux ^ 2 + vx ^ 2) * Real.sqrt (yy ^ 2 + cc ^ 2 + zz ^ 2)) ^ 2 by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (ux * zz - vx * yy), sq_nonneg (ux * cc), sq_nonneg (vx * cc)])
    (by positivity)
  nlinarith [Real.sq_sqrt (show 0 ≤ ux ^ 2 + vx ^ 2 by positivity),
    Real.sq_sqrt (show 0 ≤ yy ^ 2 + cc ^ 2 + zz ^ 2 by positivity)]
private theorem sum_shift_sub_le {n : ℕ} (S T : Finset (Fin n)) (g : Fin n → ℝ)
    (hg : ∀ q ∈ T, 0 ≤ g q) (d : ℕ)
    (hd : ∀ m ∈ S, d ≤ m.val ∧ (⟨m.val - d, by omega⟩ : Fin n) ∈ T) :
    (∑ m ∈ S, g ⟨m.val - d, by omega⟩) ≤ ∑ q ∈ T, g q := by
  refine (Finset.sum_image fun m₁ hm₁ m₂ hm₂ h ↦ ?_).symm.trans_le
    (Finset.sum_le_sum_of_subset_of_nonneg (fun _ hq ↦ by
      rcases Finset.mem_image.mp hq with ⟨m, hm, rfl⟩; exact (hd m hm).2) fun q hq _ ↦ hg q hq)
  have := (hd m₁ hm₁).1; have := (hd m₂ hm₂).1; simp only [Fin.ext_iff] at h ⊢; omega
private theorem isBigO_pow_of_le_on_quarter {f : ℝ → ℝ} {C : ℝ} (d : ℕ)
    (hf : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 4 → |f u| ≤ C * u ^ d) :
    f =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ d := by
  have hmem : ∀ᶠ u in 𝓝[≥] (0 : ℝ), 0 ≤ u ∧ u ≤ 1 / 4 := mem_nhdsWithin.mpr
    ⟨Set.Iio (1 / 4), isOpen_Iio, by norm_num, fun _ hx ↦ ⟨hx.2, hx.1.le⟩⟩
  rw [Asymptotics.isBigO_iff]; refine ⟨C, ?_⟩; filter_upwards [hmem] with u hu
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hu.1 d)]; exact hf u hu.1 hu.2

/-! ### 1. Deterministic child-error bound recurrences -/

private def compBoundState {n : ℕ} (x : Fin n → ℝ) (u η : ℝ) :
    (m : ℕ) → m < n → ℝ × ℝ × ℝ × ℝ × ℝ
  | 0, _ => (0, 0, 0, 0, 0)
  | 1, h1 => let s1 := |compPrefixSum x ⟨1, h1⟩|; let z1 := u * s1
      (0, 0, z1, u * (|x ⟨1, h1⟩| + z1) + u * s1, 0)
  | m + 2, hm =>
      let prev := compBoundState x u η (m + 1) (Nat.lt_of_succ_lt hm)
      let idx : Fin n := ⟨m + 2, hm⟩; let pidx : Fin n := ⟨m + 1, Nat.lt_of_succ_lt hm⟩
      let y := prev.2.2.2.1 * (1 + u)
      let q := prev.2.2.2.2 + ((|x idx| + y) ^ 2 + prev.2.2.2.1 ^ 2 + (|x pidx| + prev.2.2.1) ^ 2)
      let s := lambdaParam n η * u * Real.sqrt q
      let z := u * (|compPrefixSum x idx| + s) + u * (|x idx| + y) + y
      (y, s, z, u * (|x idx| + z) + u * (|compPrefixSum x idx| + s), q)
/-- Deterministic child-error envelope $Y_k$ for $|\ddot{y}_k|$ at 0-based index `i : Fin n`. -/
def compYBound {n : ℕ} (x : Fin n → ℝ) (u η : ℝ) (i : Fin n) : ℝ :=
  (compBoundState x u η i.val i.isLt).1
/-- Deterministic child-error envelope $S_k$ for $|\ddot{s}_k|$ at 0-based index `i : Fin n`. -/
def compSBound {n : ℕ} (x : Fin n → ℝ) (u η : ℝ) (i : Fin n) : ℝ :=
  (compBoundState x u η i.val i.isLt).2.1
/-- Deterministic child-error envelope $Z_k$ for $|\ddot{z}_k|$ at 0-based index `i : Fin n`. -/
def compZBound {n : ℕ} (x : Fin n → ℝ) (u η : ℝ) (i : Fin n) : ℝ :=
  (compBoundState x u η i.val i.isLt).2.2.1
/-- Deterministic child-error envelope $C_k$ for $|\ddot{c}_k|$ at 0-based index `i : Fin n`. -/
def compCBound {n : ℕ} (x : Fin n → ℝ) (u η : ℝ) (i : Fin n) : ℝ :=
  (compBoundState x u η i.val i.isLt).2.2.2.1
/-- Stepwise Euclidean norm $R_j = \sqrt{(|x_j| + Y_j)^2 + C_{j-1}^2 + (|x_{j-1}| + Z_{j-1})^2}$
for `2 ≤ j.val` (`0` for `j.val < 2`). -/
def compRBound {n : ℕ} (x : Fin n → ℝ) (u η : ℝ) (j : Fin n) : ℝ :=
  if 2 ≤ j.val then Real.sqrt ((|x j| + compYBound x u η j) ^ 2 +
    compCBound x u η ⟨j.val - 1, by omega⟩ ^ 2 +
    (|x ⟨j.val - 1, by omega⟩| + compZBound x u η ⟨j.val - 1, by omega⟩) ^ 2) else 0
section
variable {n : ℕ} (x : Fin n → ℝ) (u η : ℝ)

theorem compRBound_def (j : Fin n) :
    compRBound x u η j = if 2 ≤ j.val then Real.sqrt ((|x j| + compYBound x u η j) ^ 2 +
      compCBound x u η ⟨j.val - 1, by omega⟩ ^ 2 +
      (|x ⟨j.val - 1, by omega⟩| + compZBound x u η ⟨j.val - 1, by omega⟩) ^ 2) else 0 := by rfl
@[simp, grind =] theorem compYBound_zero (h0 : 0 < n) : compYBound x u η ⟨0, h0⟩ = 0 := by rfl
@[simp, grind =] theorem compSBound_zero (h0 : 0 < n) : compSBound x u η ⟨0, h0⟩ = 0 := by rfl
@[simp, grind =] theorem compZBound_zero (h0 : 0 < n) : compZBound x u η ⟨0, h0⟩ = 0 := by rfl
@[simp, grind =] theorem compCBound_zero (h0 : 0 < n) : compCBound x u η ⟨0, h0⟩ = 0 := by rfl
@[simp, grind =]
theorem compRBound_zero (h0 : 0 < n) : compRBound x u η ⟨0, h0⟩ = 0 := by simp [compRBound]
@[simp, grind =] theorem compYBound_one (h : 1 < n) : compYBound x u η ⟨1, h⟩ = 0 := by rfl
@[simp, grind =] theorem compSBound_one (h : 1 < n) : compSBound x u η ⟨1, h⟩ = 0 := by rfl
theorem compZBound_one (h : 1 < n) :
    compZBound x u η ⟨1, h⟩ = u * |compPrefixSum x ⟨1, h⟩| := by rfl
theorem compCBound_one (h : 1 < n) : compCBound x u η ⟨1, h⟩ =
    u * (|x ⟨1, h⟩| + compZBound x u η ⟨1, h⟩) + u * |compPrefixSum x ⟨1, h⟩| := by rfl
@[simp, grind =]
theorem compRBound_one (h : 1 < n) : compRBound x u η ⟨1, h⟩ = 0 := by simp [compRBound]
theorem compRBound_of_two_le (j : Fin n) (hj : 2 ≤ j.val) : compRBound x u η j =
    Real.sqrt ((|x j| + compYBound x u η j) ^ 2 + compCBound x u η ⟨j.val - 1, by omega⟩ ^ 2 +
      (|x ⟨j.val - 1, by omega⟩| + compZBound x u η ⟨j.val - 1, by omega⟩) ^ 2) := by
  simp [compRBound, hj]
theorem compRBound_sq_of_two_le (j : Fin n) (hj : 2 ≤ j.val) : compRBound x u η j ^ 2 =
    (|x j| + compYBound x u η j) ^ 2 + compCBound x u η ⟨j.val - 1, by omega⟩ ^ 2 +
      (|x ⟨j.val - 1, by omega⟩| + compZBound x u η ⟨j.val - 1, by omega⟩) ^ 2 :=
  (compRBound_of_two_le x u η j hj).symm ▸ Real.sq_sqrt (by positivity)
theorem compYBound_rec (i : Fin n) (hi : 2 ≤ i.val) : compYBound x u η i =
    compCBound x u η ⟨i.val - 1, by omega⟩ * (1 + u) := by
  rcases i with ⟨_ | _ | m, hm⟩ <;> [simp at hi; simp at hi; rfl]
private theorem sum_two_le_eq_zero {n m : ℕ} (hm : m < 2) (f : Fin n → ℝ) :
    (∑ j : Fin n with 2 ≤ j.val ∧ j.val ≤ m, f j) = 0 :=
  Finset.sum_eq_zero fun j hj ↦ by have := (Finset.mem_filter.mp hj).2; omega
private theorem compBoundState_q_eq_sum :
    ∀ (m : ℕ) (hm : m < n), (compBoundState x u η m hm).2.2.2.2 =
      ∑ j : Fin n with 2 ≤ j.val ∧ j.val ≤ m, compRBound x u η j ^ 2
  | 0, _ | 1, _ => (sum_two_le_eq_zero (by omega) _).symm
  | m + 2, hm => by
      have hpm := Nat.lt_of_succ_lt hm
      have hsplit : ({j : Fin n | 2 ≤ j.val ∧ j.val ≤ m + 2} : Finset (Fin n)) = insert
          ⟨m + 2, hm⟩ ({j : Fin n | 2 ≤ j.val ∧ j.val ≤ m + 1} : Finset (Fin n)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [show (compBoundState x u η (m + 2) hm).2.2.2.2 = (compBoundState x u η (m + 1) hpm
          ).2.2.2.2 + compRBound x u η ⟨m + 2, hm⟩ ^ 2 from
        (compRBound_sq_of_two_le x u η ⟨m + 2, hm⟩ (by simp)).symm ▸ rfl,
        compBoundState_q_eq_sum (m + 1) hpm, hsplit, Finset.sum_insert (by simp), add_comm]
theorem compSBound_eq_sqrt_sum_compRBound_sq (i : Fin n) : compSBound x u η i =
    lambdaParam n η * u *
      Real.sqrt (∑ j : Fin n with 2 ≤ j.val ∧ j.val ≤ i.val, compRBound x u η j ^ 2) := by
  rcases i with ⟨_ | _ | m, hm⟩
  · change (0 : ℝ) = _; rw [sum_two_le_eq_zero (by simp), Real.sqrt_zero, mul_zero]
  · change (0 : ℝ) = _; rw [sum_two_le_eq_zero (by simp), Real.sqrt_zero, mul_zero]
  · exact congrArg (lambdaParam n η * u * Real.sqrt ·) (compBoundState_q_eq_sum x u η (m + 2) hm)
theorem compSBound_rec (i : Fin n) (hi : 2 ≤ i.val) :
    compSBound x u η i = lambdaParam n η * u *
      Real.sqrt (∑ j : Fin n with 2 ≤ j.val ∧ j.val ≤ i.val,
        ((|x j| + compYBound x u η j) ^ 2 + compCBound x u η ⟨j.val - 1, by omega⟩ ^ 2 +
          (|x ⟨j.val - 1, by omega⟩| + compZBound x u η ⟨j.val - 1, by omega⟩) ^ 2)) := by
  let _ := hi; rw [compSBound_eq_sqrt_sum_compRBound_sq]; congr 2
  exact Finset.sum_congr rfl fun j hj ↦ compRBound_sq_of_two_le x u η j
    (Finset.mem_filter.mp hj).2.1
theorem compZBound_rec (i : Fin n) (hi : 2 ≤ i.val) :
    compZBound x u η i = u * (|compPrefixSum x i| + compSBound x u η i) +
      u * (|x i| + compYBound x u η i) + compYBound x u η i := by
  rcases i with ⟨_ | _ | m, hm⟩ <;> [simp at hi; simp at hi; rfl]
theorem compCBound_rec (i : Fin n) (hi : 2 ≤ i.val) : compCBound x u η i =
    u * (|x i| + compZBound x u η i) + u * (|compPrefixSum x i| + compSBound x u η i) := by
  rcases i with ⟨_ | _ | m, hm⟩ <;> [simp at hi; simp at hi; rfl]
theorem compCBound_eq_of_one_le (i : Fin n) (hi : 1 ≤ i.val) : compCBound x u η i =
    u * (|x i| + compZBound x u η i) + u * (|compPrefixSum x i| + compSBound x u η i) := by
  rcases i with ⟨_ | _ | m, hm⟩ <;>
    [simp at hi; rw [compCBound_one x u η hm, compSBound_one, add_zero]; rfl]
theorem compYBound_def (i : Fin n) : compYBound x u η i =
    if 2 ≤ i.val then compCBound x u η ⟨i.val - 1, by omega⟩ * (1 + u) else 0 := by
  rcases i with ⟨_ | _ | m, hm⟩ <;> simp [compYBound_rec]
theorem compSBound_def (i : Fin n) :
    compSBound x u η i = if 2 ≤ i.val then lambdaParam n η * u *
      Real.sqrt (∑ j : Fin n with 2 ≤ j.val ∧ j.val ≤ i.val,
        ((|x j| + compYBound x u η j) ^ 2 + compCBound x u η ⟨j.val - 1, by omega⟩ ^ 2 +
          (|x ⟨j.val - 1, by omega⟩| + compZBound x u η ⟨j.val - 1, by omega⟩) ^ 2)) else 0 := by
  rcases i with ⟨_ | _ | m, hm⟩ <;> simp [compSBound_rec]
theorem compZBound_def (i : Fin n) :
    compZBound x u η i = if i.val = 0 then 0 else if i.val = 1 then u * |compPrefixSum x i|
      else u * (|compPrefixSum x i| + compSBound x u η i) +
        u * (|x i| + compYBound x u η i) + compYBound x u η i := by
  rcases i with ⟨_ | _ | m, hm⟩ <;> [rfl; rfl; simp [compZBound_rec x u η ⟨m + 2, hm⟩ (by simp)]]
theorem compCBound_def (i : Fin n) : compCBound x u η i = if 1 ≤ i.val then
    u * (|x i| + compZBound x u η i) + u * (|compPrefixSum x i| + compSBound x u η i) else 0 := by
  rcases i with ⟨_ | m, hm⟩ <;> simp [compCBound_eq_of_one_le]
theorem compRBound_nonneg (j : Fin n) : 0 ≤ compRBound x u η j := by
  rw [compRBound_def]; split_ifs <;> [exact Real.sqrt_nonneg _; exact le_rfl]
end
private theorem compBounds_nonneg_aux {n : ℕ} (x : Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u) (η : ℝ) :
    ∀ (m : ℕ) (hm : m < n), 0 ≤ compYBound x u η ⟨m, hm⟩ ∧ 0 ≤ compSBound x u η ⟨m, hm⟩ ∧
      0 ≤ compZBound x u η ⟨m, hm⟩ ∧ 0 ≤ compCBound x u η ⟨m, hm⟩
  | 0, _ => by simp
  | 1, _ => ⟨by simp, by simp, by rw [compZBound_one]; positivity,
      by rw [compCBound_one, compZBound_one]; positivity⟩
  | m + 2, hm => by
      have hc := (compBounds_nonneg_aux x hu η (m + 1) (Nat.lt_of_succ_lt hm)).2.2.2
      have hy : 0 ≤ compYBound x u η ⟨m + 2, hm⟩ := by
        rw [compYBound_rec x u η ⟨m + 2, hm⟩ (by simp)]; exact mul_nonneg hc (by linarith)
      have hs : 0 ≤ compSBound x u η ⟨m + 2, hm⟩ := by
        rw [compSBound_eq_sqrt_sum_compRBound_sq]; have := lambdaParam_nonneg n η; positivity
      have hz : 0 ≤ compZBound x u η ⟨m + 2, hm⟩ := by
        rw [compZBound_rec x u η ⟨m + 2, hm⟩ (by simp)]; positivity
      exact ⟨hy, hs, hz, by rw [compCBound_rec x u η ⟨m + 2, hm⟩ (by simp)]; positivity⟩
theorem compYBound_nonneg {n : ℕ} (x : Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u) (η : ℝ) (i : Fin n) :
    0 ≤ compYBound x u η i := (compBounds_nonneg_aux x hu η i.val i.isLt).1
theorem compSBound_nonneg {n : ℕ} (x : Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u) (η : ℝ) (i : Fin n) :
    0 ≤ compSBound x u η i := (compBounds_nonneg_aux x hu η i.val i.isLt).2.1
theorem compZBound_nonneg {n : ℕ} (x : Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u) (η : ℝ) (i : Fin n) :
    0 ≤ compZBound x u η i := (compBounds_nonneg_aux x hu η i.val i.isLt).2.2.1
theorem compCBound_nonneg {n : ℕ} (x : Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u) (η : ℝ) (i : Fin n) :
    0 ≤ compCBound x u η i := (compBounds_nonneg_aux x hu η i.val i.isLt).2.2.2

/-! ### 2. Amplification constants, $u = 1/2$ counterexample, and child-error $\ell_2$ bound -/

/-- Auxiliary geometric ratio $\beta(u) = u(1 + u)^2$ governing the compensation recurrence. -/
def compBeta (u : ℝ) : ℝ := u * (1 + u) ^ 2
theorem compBeta_def (u : ℝ) : compBeta u = u * (1 + u) ^ 2 := by rfl
@[simp, grind =] theorem compBeta_zero : compBeta 0 = 0 := by simp [compBeta]
theorem compBeta_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ compBeta u := by rw [compBeta_def]; positivity
/-- Amplification factor $\alpha(u) = \sqrt{1 + 3(1 + u)^2 + 2(1 + u)^4} / (1 - u(1 + u)^2)$. -/
def compAlpha (u : ℝ) : ℝ :=
  Real.sqrt (1 + 3 * (1 + u) ^ 2 + 2 * (1 + u) ^ 4) / (1 - u * (1 + u) ^ 2)
theorem compAlpha_def (u : ℝ) : compAlpha u =
    Real.sqrt (1 + 3 * (1 + u) ^ 2 + 2 * (1 + u) ^ 4) / (1 - u * (1 + u) ^ 2) := by rfl
@[simp, grind =]
theorem compAlpha_zero : compAlpha 0 = Real.sqrt 6 := by rw [compAlpha_def]; norm_num
theorem compAlpha_pos {u : ℝ} (hu_beta : u * (1 + u) ^ 2 < 1) : 0 < compAlpha u :=
  div_pos (Real.sqrt_pos.mpr (by positivity)) (sub_pos.mpr hu_beta)
theorem compAlpha_nonneg {u : ℝ} (hu_beta : u * (1 + u) ^ 2 < 1) : 0 ≤ compAlpha u :=
  (compAlpha_pos hu_beta).le
theorem sqrt_six_le_compAlpha {u : ℝ} (hu : 0 ≤ u) (hu_beta : u * (1 + u) ^ 2 < 1) :
    Real.sqrt 6 ≤ compAlpha u := by
  rw [compAlpha_def, le_div_iff₀ (sub_pos.mpr hu_beta)]
  have := one_le_pow₀ (show 1 ≤ 1 + u by linarith) (n := 2)
  have := one_le_pow₀ (show 1 ≤ 1 + u by linarith) (n := 4)
  nlinarith [Real.sqrt_le_sqrt (show 6 ≤ 1 + 3 * (1 + u) ^ 2 + 2 * (1 + u) ^ 4 by linarith),
    Real.sqrt_nonneg 6, show 0 ≤ u * (1 + u) ^ 2 by positivity]
private theorem compAlpha_le_on_quarter {u : ℝ} (hu0 : 0 ≤ u) (hu4 : u ≤ 1 / 4) :
    0 ≤ compAlpha u - Real.sqrt 6 ∧ compAlpha u - Real.sqrt 6 ≤ 90 * u ∧ compAlpha u ≤ 26 := by
  have hbeta : u * (1 + u) ^ 2 ≤ 2 * u := by nlinarith [show (1 + u) ^ 2 ≤ 2 by nlinarith]
  have hden : 0 < 1 - u * (1 + u) ^ 2 := by linarith
  set P : ℝ := 1 + 3 * (1 + u) ^ 2 + 2 * (1 + u) ^ 4
  have hP_diff : P - 6 ≤ 39 * u := by
    rw [show P - 6 = u * (14 + 15 * u + 8 * u ^ 2 + 2 * u ^ 3) by dsimp [P]; ring]
    nlinarith [show 14 + 15 * u + 8 * u ^ 2 + 2 * u ^ 3 ≤ 39 by nlinarith]
  have := Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 6))
  have : Real.sqrt 6 ≤ 3 := by rw [Real.sqrt_le_iff]; norm_num
  have hN_diff : Real.sqrt P - Real.sqrt 6 ≤ P - 6 := sub_le_iff_le_add'.mpr (Real.sqrt_le_iff.mpr
    ⟨by dsimp [P]; nlinarith [sq_nonneg u, sq_nonneg (1 + u)],
      by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), sq_nonneg (P - 6)]⟩)
  have hdiff : compAlpha u - Real.sqrt 6 ≤ 90 * u := by
    rw [compAlpha_def, show Real.sqrt P / (1 - u * (1 + u) ^ 2) - Real.sqrt 6 =
      ((Real.sqrt P - Real.sqrt 6) + Real.sqrt 6 * (u * (1 + u) ^ 2)) /
        (1 - u * (1 + u) ^ 2) by field_simp [hden.ne']; ring, div_le_iff₀ hden]; nlinarith
  exact ⟨sub_nonneg.mpr (sqrt_six_le_compAlpha hu0 (by linarith)), hdiff, by linarith⟩
/-- First-order asymptotic expansion $\alpha(u) = \sqrt{6} + O(u)$ as $u \to 0^+$. -/
theorem isBigO_compAlpha_sub_sqrt_six :
    (fun u ↦ compAlpha u - Real.sqrt 6) =O[𝓝[≥] (0 : ℝ)] fun u ↦ u := by
  simpa only [pow_one] using isBigO_pow_of_le_on_quarter 1 fun u hu0 hu4 ↦ by
    rcases compAlpha_le_on_quarter hu0 hu4 with ⟨h0, hle, _⟩; rwa [abs_of_nonneg h0, pow_one]
theorem compAlpha_half_lt_zero : compAlpha (1 / 2) < 0 := by
  rw [compAlpha_def, show 1 - (1 / 2 : ℝ) * (1 + 1 / 2) ^ 2 = -1 / 8 by norm_num]
  exact div_neg_of_pos_of_neg (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
/-- Concrete counterexample at $u = 1/2 \in (0, 1)$ refuting the Euclidean child-error inequality
on $n = 3$, $x = (1, 0, 0)$, $\eta = 1/2$, $k = 3$ when $u(1 + u)^2 < 1$ is omitted. -/
theorem exists_counterexample_alphaBound_at_half :
    ∃ (n : ℕ) (x : Fin n → ℝ) (η : ℝ) (k : Fin n), let u : ℝ := 1 / 2
      (0 < u ∧ u < 1) ∧ 0 < η ∧ η < 1 ∧ 2 ≤ k.val ∧ compAlpha u < 0 ∧
        0 < Real.sqrt (∑ j : Fin n with 2 ≤ j.val ∧ j.val ≤ k.val,
          (compYBound x u η j ^ 2 + compCBound x u η ⟨j.val - 1, by omega⟩ ^ 2 +
            compZBound x u η ⟨j.val - 1, by omega⟩ ^ 2)) ∧
        compAlpha u * u * Real.sqrt (∑ j : Fin n with 1 ≤ j.val ∧ j.val < k.val,
          (|compPrefixSum x j| + |x j| + compSBound x u η j) ^ 2) < 0 := by
  let x : Fin 3 → ℝ := ![1, 0, 0]; let k : Fin 3 := ⟨2, by decide⟩
  let i1 : Fin 3 := ⟨1, by decide⟩
  have hs1 : compPrefixSum x i1 = 1 := by
    rw [compPrefixSum_succ x i1 (by decide), show (⟨i1.val - 1, by omega⟩ : Fin 3) =
      ⟨0, by decide⟩ from rfl, compPrefixSum_zero]; simp [x, i1]
  refine ⟨3, x, 1 / 2, k, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by decide,
    compAlpha_half_lt_zero, Real.sqrt_pos.mpr ?_,
    mul_neg_of_neg_of_pos (by linarith [compAlpha_half_lt_zero]) (Real.sqrt_pos.mpr ?_)⟩
  · rw [show ({j : Fin 3 | 2 ≤ j.val ∧ j.val ≤ k.val} : Finset (Fin 3)) = {k} by
        ext j; simp [Fin.ext_iff, k]; omega, Finset.sum_singleton,
      show (⟨k.val - 1, by omega⟩ : Fin 3) = i1 from rfl, compZBound_one, hs1]; positivity
  · rw [show ({j : Fin 3 | 1 ≤ j.val ∧ j.val < k.val} : Finset (Fin 3)) = {i1} by
        ext j; simp [Fin.ext_iff, k, i1]; omega, Finset.sum_singleton, hs1, compSBound_one]
    simp [x, i1]
/-- Combined partial-sum/input/martingale envelope $\omega_j = |s_j| + |x_j| + S_j$. -/
def compOmega {n : ℕ} (x : Fin n → ℝ) (u η : ℝ) (j : Fin n) : ℝ :=
  |compPrefixSum x j| + |x j| + compSBound x u η j
theorem compOmega_def {n : ℕ} (x : Fin n → ℝ) (u η : ℝ) (j : Fin n) :
    compOmega x u η j = |compPrefixSum x j| + |x j| + compSBound x u η j := by rfl
theorem compOmega_nonneg {n : ℕ} (x : Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u) (η : ℝ) (j : Fin n) :
    0 ≤ compOmega x u η j := by
  rw [compOmega_def]; have := compSBound_nonneg x hu η j; positivity
theorem compZBound_eq_omega_add {n : ℕ} (x : Fin n → ℝ) (u η : ℝ) (j : Fin n) (hj : 2 ≤ j.val) :
    compZBound x u η j =
      u * compOmega x u η j + (1 + u) ^ 2 * compCBound x u η ⟨j.val - 1, by omega⟩ := by
  rw [compZBound_rec x u η j hj, compYBound_rec x u η j hj, compOmega_def]; ring
theorem compCBound_eq_omega_add {n : ℕ} (x : Fin n → ℝ) (u η : ℝ) (j : Fin n) (hj : 2 ≤ j.val) :
    compCBound x u η j =
      u * (1 + u) * compOmega x u η j + compBeta u * compCBound x u η ⟨j.val - 1, by omega⟩ := by
  rw [compCBound_rec x u η j hj, compZBound_eq_omega_add x u η j hj, compOmega_def, compBeta_def]
  ring
private theorem compCBound_le_geom_sum {n : ℕ} (x : Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u) (η : ℝ) :
    ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmn : m < n), compCBound x u η ⟨m, hmn⟩ ≤
      u * (1 + u) * ∑ d ∈ Finset.range m, compBeta u ^ d * compOmega x u η ⟨m - d, by omega⟩
  | 0, hm1, _ => by omega
  | 1, _, h1n => by
      rw [Finset.sum_range_one, pow_zero, one_mul, compCBound_one, compZBound_one, compOmega_def,
        compSBound_one]; nlinarith [abs_nonneg (x ⟨1, h1n⟩), sq_nonneg u]
  | p + 2, _, hpn => by
      have hplt := Nat.lt_of_succ_lt hpn
      have hmul := mul_le_mul_of_nonneg_left
        (compCBound_le_geom_sum x hu η (p + 1) (by omega) hplt) (compBeta_nonneg hu)
      rw [compCBound_eq_omega_add x u η ⟨p + 2, hpn⟩ (by simp),
        show (⟨(⟨p + 2, hpn⟩ : Fin n).val - 1, by omega⟩ : Fin n) = ⟨p + 1, hplt⟩ from rfl,
        Finset.sum_range_succ', pow_zero, one_mul, mul_add]
      refine (add_le_add_right hmul _).trans_eq ?_
      rw [← mul_assoc, mul_comm (compBeta u), mul_assoc, Finset.mul_sum, add_comm]
      have hsub : ∑ d ∈ Finset.range (p + 1),
            compBeta u * (compBeta u ^ d * compOmega x u η ⟨p + 1 - d, by omega⟩) =
          ∑ d ∈ Finset.range (p + 1),
            compBeta u ^ (d + 1) * compOmega x u η ⟨p + 2 - (d + 1), by omega⟩ :=
        Finset.sum_congr rfl fun d _ ↦ by
          rw [show (⟨p + 2 - (d + 1), by omega⟩ : Fin n) = ⟨p + 1 - d, by omega⟩ from
            Fin.ext (by dsimp; omega), pow_succ']; ring
      rw [hsub]; simp only [Nat.sub_zero]; ring
private theorem sum_range_pow_le_inv_one_sub {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (M : ℕ) :
    ∑ d ∈ Finset.range M, b ^ d ≤ 1 / (1 - b) := by
  rw [le_div_iff₀ (sub_pos.mpr hb1), show (∑ d ∈ Finset.range M, b ^ d) * (1 - b) = 1 - b ^ M by
    induction M with | zero => simp | succ m ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring]
  linarith [pow_nonneg hb0 M]
/-- Upper-triangular Neumann-series $\ell_2$ bound
$\|\mathbf{c}_k\|_2 \le \frac{u(1 + u)}{1 - u(1 + u)^2} \|\mathbf{w}_k\|_2$ for `2 ≤ k.val`. -/
theorem comp_l2_cBound_le {n : ℕ} (x : Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hu_beta : u * (1 + u) ^ 2 < 1) (η : ℝ) (k : Fin n) (hk : 2 ≤ k.val) :
    Real.sqrt (∑ m : Fin n with 1 ≤ m.val ∧ m.val < k.val, compCBound x u η m ^ 2) ≤
      u * (1 + u) / (1 - u * (1 + u) ^ 2) *
        Real.sqrt (∑ m : Fin n with 1 ≤ m.val ∧ m.val < k.val, compOmega x u η m ^ 2) := by
  set S : Finset (Fin n) := {m : Fin n | 1 ≤ m.val ∧ m.val < k.val}
  let F : ℕ → Fin n → ℝ := fun d m ↦
    if d < m.val then compBeta u ^ d * compOmega x u η ⟨m.val - d, by omega⟩ else 0
  have hsq_le : ∑ m ∈ S, compCBound x u η m ^ 2 ≤
      ∑ m ∈ S, (u * (1 + u) * ∑ d ∈ Finset.range (k.val - 1), F d m) ^ 2 :=
    Finset.sum_le_sum fun m hm ↦ pow_le_pow_left₀ (compCBound_nonneg x hu η m) (by
      rcases (Finset.mem_filter.mp hm).2 with ⟨hm1, hmk⟩
      rw [show ∑ d ∈ Finset.range (k.val - 1), F d m =
          ∑ d ∈ Finset.range m.val, compBeta u ^ d * compOmega x u η ⟨m.val - d, by omega⟩ from
        (Finset.sum_subset (Finset.range_mono (by omega : m.val ≤ k.val - 1)) fun d _ hdm ↦ by
            simp [F, Finset.mem_range.not.mp hdm]).symm.trans
          (Finset.sum_congr rfl fun d hd ↦ by simp [F, Finset.mem_range.mp hd])]
      exact compCBound_le_geom_sum x hu η m.val hm1 m.isLt) 2
  have hlag : ∀ d ∈ Finset.range (k.val - 1), Real.sqrt (∑ m ∈ S, F d m ^ 2) ≤
      compBeta u ^ d * Real.sqrt (∑ m ∈ S, compOmega x u η m ^ 2) := fun d _ ↦ by
    rw [← Real.sqrt_sq (pow_nonneg (compBeta_nonneg hu) d), ← Real.sqrt_mul (sq_nonneg _)]
    have hrew : ∑ m ∈ S, F d m ^ 2 = (compBeta u ^ d) ^ 2 *
        ∑ m ∈ S.filter (fun m ↦ d < m.val), compOmega x u η ⟨m.val - d, by omega⟩ ^ 2 := by
      rw [Finset.mul_sum, show ∑ m ∈ S.filter (fun m ↦ d < m.val),
          (compBeta u ^ d) ^ 2 * compOmega x u η ⟨m.val - d, by omega⟩ ^ 2 =
          ∑ m ∈ S, if d < m.val then (compBeta u ^ d) ^ 2 *
            compOmega x u η ⟨m.val - d, by omega⟩ ^ 2 else 0 from Finset.sum_filter ..]
      exact Finset.sum_congr rfl fun m _ ↦ by by_cases hm : d < m.val <;> simp [F, hm, mul_pow]
    refine Real.sqrt_le_sqrt (hrew.trans_le (mul_le_mul_of_nonneg_left
      (sum_shift_sub_le _ S (fun q ↦ compOmega x u η q ^ 2) (fun _ _ ↦ sq_nonneg _) d fun m hm ↦
        have h := Finset.mem_filter.mp hm
        ⟨by omega, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega,
          by have := (Finset.mem_filter.mp h.1).2.2; simp; omega⟩⟩) (sq_nonneg _)))
  have hmink := ((sqrt_sum_sum_sq_le S (Finset.range (k.val - 1)) F).trans
    (Finset.sum_le_sum hlag)).trans_eq (Finset.sum_mul ..).symm
  have hgeom := compBeta_def u ▸ sum_range_pow_le_inv_one_sub (compBeta_nonneg hu)
    (compBeta_def u ▸ hu_beta) (k.val - 1)
  exact (((Real.sqrt_le_sqrt hsq_le).trans_eq (sqrt_sum_const_mul_sq S (by positivity) _)).trans
    (mul_le_mul_of_nonneg_left (hmink.trans (mul_le_mul_of_nonneg_right hgeom
      (Real.sqrt_nonneg _))) (by positivity))).trans_eq (by ring)
/-- Euclidean norm bound $\|\mathbf{z}_k\|_2 \le \frac{u(2 + 2u + u^2)}{1 - u(1 + u)^2}
\|\mathbf{w}_k\|_2$ for `2 ≤ k.val`. -/
theorem comp_l2_zBound_le {n : ℕ} (x : Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hu_beta : u * (1 + u) ^ 2 < 1) (η : ℝ) (k : Fin n) (hk : 2 ≤ k.val) :
    Real.sqrt (∑ m : Fin n with 1 ≤ m.val ∧ m.val < k.val, compZBound x u η m ^ 2) ≤
      u * (2 + 2 * u + u ^ 2) / (1 - u * (1 + u) ^ 2) *
        Real.sqrt (∑ m : Fin n with 1 ≤ m.val ∧ m.val < k.val, compOmega x u η m ^ 2) := by
  set S : Finset (Fin n) := {m : Fin n | 1 ≤ m.val ∧ m.val < k.val}
  set W := Real.sqrt (∑ m ∈ S, compOmega x u η m ^ 2)
  let cShift : Fin n → ℝ :=
    fun m ↦ if 1 < m.val then compCBound x u η ⟨m.val - 1, by omega⟩ else 0
  have hsq : ∑ m ∈ S, compZBound x u η m ^ 2 ≤
      ∑ m ∈ S, (u * compOmega x u η m + (1 + u) ^ 2 * cShift m) ^ 2 :=
    Finset.sum_le_sum fun m hm ↦ pow_le_pow_left₀ (compZBound_nonneg x hu η m) (by
      by_cases hm2 : 1 < m.val
      · simp only [cShift, hm2, ↓reduceIte]; exact (compZBound_eq_omega_add x u η m hm2).le
      · have hm1 := (Finset.mem_filter.mp hm).2.1; have h1n : 1 < n := by omega
        have hm_eq : m = ⟨1, h1n⟩ := Fin.ext (by dsimp; omega); subst hm_eq
        simp only [cShift, show ¬ (1 < (1 : ℕ)) by omega, ↓reduceIte, mul_zero, add_zero]
        rw [compZBound_one, compOmega_def, compSBound_one, add_zero]
        exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (x ⟨1, h1n⟩)]) hu) 2
  have h1 := (Real.sqrt_le_sqrt hsq).trans
    (sqrt_sum_add_sq_le S (fun m ↦ u * compOmega x u η m) (fun m ↦ (1 + u) ^ 2 * cShift m))
  rw [sqrt_sum_const_mul_sq S hu, sqrt_sum_const_mul_sq S (by positivity)] at h1
  have hC_sq : ∑ m ∈ S, cShift m ^ 2 ≤ ∑ m ∈ S, compCBound x u η m ^ 2 := by
    have hrew : ∑ m ∈ S, cShift m ^ 2 =
        ∑ m ∈ S.filter (fun m ↦ 1 < m.val), compCBound x u η ⟨m.val - 1, by omega⟩ ^ 2 := by
      rw [show ∑ m ∈ S.filter (fun m ↦ 1 < m.val), compCBound x u η ⟨m.val - 1, by omega⟩ ^ 2 =
          ∑ m ∈ S, if 1 < m.val then compCBound x u η ⟨m.val - 1, by omega⟩ ^ 2 else 0 from
        Finset.sum_filter ..]
      exact Finset.sum_congr rfl fun m _ ↦ by by_cases hm : 1 < m.val <;> simp [cShift, hm]
    exact hrew.trans_le (sum_shift_sub_le _ S (fun q ↦ compCBound x u η q ^ 2)
      (fun _ _ ↦ sq_nonneg _) 1 fun m hm ↦ have h := Finset.mem_filter.mp hm
        ⟨by omega, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega,
          by have := (Finset.mem_filter.mp h.1).2.2; simp; omega⟩⟩)
  have hC_le := (Real.sqrt_le_sqrt hC_sq).trans (comp_l2_cBound_le x hu hu_beta η k hk)
  have hden : 0 < 1 - u * (1 + u) ^ 2 := sub_pos.mpr hu_beta
  calc Real.sqrt (∑ m ∈ S, compZBound x u η m ^ 2)
      ≤ u * W + (1 + u) ^ 2 * (u * (1 + u) / (1 - u * (1 + u) ^ 2) * W) := by
        linarith [mul_le_mul_of_nonneg_left hC_le (show 0 ≤ (1 + u) ^ 2 by positivity)]
    _ = u * (2 + 2 * u + u ^ 2) / (1 - u * (1 + u) ^ 2) * W := by field_simp [hden.ne']; ring
/-- Frobenius/$\ell_2$ child-error envelope bound under `0 ≤ u` and `u * (1 + u) ^ 2 < 1`. -/
theorem comp_alphaBound {n : ℕ} (x : Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hu_beta : u * (1 + u) ^ 2 < 1) (η : ℝ) (k : Fin n) (hk : 2 ≤ k.val) :
    Real.sqrt (∑ j : Fin n with 2 ≤ j.val ∧ j.val ≤ k.val,
      (compYBound x u η j ^ 2 + compCBound x u η ⟨j.val - 1, by omega⟩ ^ 2 +
        compZBound x u η ⟨j.val - 1, by omega⟩ ^ 2)) ≤
      compAlpha u * u * Real.sqrt (∑ j : Fin n with 1 ≤ j.val ∧ j.val < k.val,
        (|compPrefixSum x j| + |x j| + compSBound x u η j) ^ 2) := by
  set S : Finset (Fin n) := {j : Fin n | 1 ≤ j.val ∧ j.val < k.val}
  set T : Finset (Fin n) := {j : Fin n | 2 ≤ j.val ∧ j.val ≤ k.val}
  set W := Real.sqrt (∑ j ∈ S, compOmega x u η j ^ 2)
  change Real.sqrt (∑ j ∈ T, _) ≤ compAlpha u * u * W; rw [Real.sqrt_le_iff]
  refine ⟨mul_nonneg (mul_nonneg (compAlpha_nonneg hu_beta) hu) (Real.sqrt_nonneg _), ?_⟩
  have hle : (∑ j ∈ T, (compYBound x u η j ^ 2 + compCBound x u η ⟨j.val - 1, by omega⟩ ^ 2 +
        compZBound x u η ⟨j.val - 1, by omega⟩ ^ 2)) ≤
      ((1 + u) ^ 2 + 1) * (∑ m ∈ S, compCBound x u η m ^ 2) +
        ∑ m ∈ S, compZBound x u η m ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, show (∑ j ∈ T, _) = ∑ j ∈ T,
        (((1 + u) ^ 2 + 1) * compCBound x u η ⟨j.val - 1, by omega⟩ ^ 2 +
          compZBound x u η ⟨j.val - 1, by omega⟩ ^ 2) from Finset.sum_congr rfl fun j hj ↦ by
      rw [compYBound_rec x u η j (Finset.mem_filter.mp hj).2.1]; ring]
    exact sum_shift_sub_le T S (fun q ↦ ((1 + u) ^ 2 + 1) * compCBound x u η q ^ 2 +
      compZBound x u η q ^ 2) (fun _ _ ↦ by positivity) 1 fun j hj ↦
        ⟨by have := (Finset.mem_filter.mp hj).2; omega, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hj).2; simp; omega,
            by have := (Finset.mem_filter.mp hj).2; simp; omega⟩⟩
  have hden : 0 < 1 - u * (1 + u) ^ 2 := sub_pos.mpr hu_beta
  rw [show (compAlpha u * u * W) ^ 2 = ((1 + u) ^ 2 + 1) *
      (u * (1 + u) / (1 - u * (1 + u) ^ 2) * W) ^ 2 +
      (u * (2 + 2 * u + u ^ 2) / (1 - u * (1 + u) ^ 2) * W) ^ 2 by
    rw [compAlpha_def, mul_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity)]
    field_simp [hden.ne']; ring]
  exact hle.trans (add_le_add
    (mul_le_mul_of_nonneg_left (sum_sq_le_of_sqrt_le (comp_l2_cBound_le x hu hu_beta η k hk))
      (by positivity))
    (sum_sq_le_of_sqrt_le (comp_l2_zBound_le x hu hu_beta η k hk)))

/-! ### 3. Unrolling of $R_j$, higher-order factor $\gamma(u)$, and asymptotic $\ell_1$ bound -/

/-- Higher-order amplification factor $\gamma_{n,\eta}(u) = \sqrt{1 + \lambda_{n,\eta}^2 u^2}
(1 + \lambda_{n,\eta} \alpha(u) \sqrt{2n}\, u^2 \exp(\lambda_{n,\eta}^2 \alpha(u)^2 n u^4))$. -/
def compGamma (n : ℕ) (u η : ℝ) : ℝ :=
  Real.sqrt (1 + lambdaParam n η ^ 2 * u ^ 2) *
    (1 + lambdaParam n η * compAlpha u * Real.sqrt (2 * (n : ℝ)) * u ^ 2 *
      Real.exp (lambdaParam n η ^ 2 * compAlpha u ^ 2 * (n : ℝ) * u ^ 4))
theorem compGamma_def (n : ℕ) (u η : ℝ) : compGamma n u η =
    Real.sqrt (1 + lambdaParam n η ^ 2 * u ^ 2) *
      (1 + lambdaParam n η * compAlpha u * Real.sqrt (2 * (n : ℝ)) * u ^ 2 *
        Real.exp (lambdaParam n η ^ 2 * compAlpha u ^ 2 * (n : ℝ) * u ^ 4)) := by rfl
@[simp, grind =]
theorem compGamma_zero_roundoff (n : ℕ) (η : ℝ) : compGamma n 0 η = 1 := by simp [compGamma]
theorem one_le_compGamma (n : ℕ) {u : ℝ} (hu_beta : u * (1 + u) ^ 2 < 1) (η : ℝ) :
    1 ≤ compGamma n u η := by
  rw [compGamma_def]; have := compAlpha_nonneg hu_beta; have := lambdaParam_nonneg n η
  exact one_le_mul_of_one_le_of_one_le
    (Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))))
    (le_add_of_nonneg_right (by positivity))
theorem compGamma_pos (n : ℕ) {u : ℝ} (hu_beta : u * (1 + u) ^ 2 < 1) (η : ℝ) :
    0 < compGamma n u η := lt_of_lt_of_le zero_lt_one (one_le_compGamma n hu_beta η)
theorem compGamma_nonneg (n : ℕ) {u : ℝ} (hu_beta : u * (1 + u) ^ 2 < 1) (η : ℝ) :
    0 ≤ compGamma n u η := (compGamma_pos n hu_beta η).le
/-- Second-order asymptotic expansion $\gamma_{n,\eta}(u) = 1 + O(u^2)$ as $u \to 0^+$. -/
theorem isBigO_compGamma_sub_one (n : ℕ) (η : ℝ) :
    (fun u ↦ compGamma n u η - 1) =O[𝓝[≥] (0 : ℝ)] fun u ↦ u ^ 2 := by
  set L := lambdaParam n η; have hL := lambdaParam_nonneg n η
  set K := L * 26 * Real.sqrt (2 * (n : ℝ)) * Real.exp (L ^ 2 * 676 * (n : ℝ))
  have hK : 0 ≤ K := by positivity
  refine isBigO_pow_of_le_on_quarter 2 (C := L ^ 2 + K * (1 + L ^ 2)) fun u hu0 hu4 ↦ ?_
  have hbeta : u * (1 + u) ^ 2 < 1 := by nlinarith [show (1 + u) ^ 2 ≤ 2 by nlinarith]
  rw [abs_of_nonneg (sub_nonneg.mpr (one_le_compGamma n hbeta η))]
  have hα_nn := compAlpha_nonneg hbeta; have hα_le := (compAlpha_le_on_quarter hu0 hu4).2.2
  have hsqrt : Real.sqrt (1 + L ^ 2 * u ^ 2) ≤ 1 + L ^ 2 * u ^ 2 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg (L ^ 2 * u ^ 2)]⟩
  have hexp : Real.exp (L ^ 2 * compAlpha u ^ 2 * (n : ℝ) * u ^ 4) ≤
      Real.exp (L ^ 2 * 676 * (n : ℝ)) := Real.exp_le_exp.mpr ((mul_le_of_le_one_right
    (by positivity) (by nlinarith)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg L)) (Nat.cast_nonneg n)))
  have hcoef := mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα_le hL)
    (Real.sqrt_nonneg (2 * (n : ℝ)))) hexp (Real.exp_nonneg _) (by positivity)
  have hprod : compGamma n u η ≤ (1 + L ^ 2 * u ^ 2) * (1 + K * u ^ 2) :=
    (compGamma_def n u η).symm ▸ mul_le_mul hsqrt (by nlinarith [sq_nonneg u]) (by positivity)
      (by positivity)
  nlinarith [mul_nonneg (show 0 ≤ L ^ 2 * K * u ^ 2 by positivity)
    (show 0 ≤ 1 - u ^ 2 by nlinarith)]
private theorem sum_range_choose (c j : ℕ) :
    ∑ q ∈ Finset.range c, (Nat.choose q j : ℝ) = (Nat.choose c (j + 1) : ℝ) := by
  induction c with | zero => simp | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add]; ring
private def compStepConst {n : ℕ} (x : Fin n → ℝ) (u : ℝ) : ℝ :=
  (Real.sqrt 2 + compAlpha u * u) * Real.sqrt (∑ k : Fin n with 1 ≤ k.val, x k ^ 2) +
    compAlpha u * u * Real.sqrt (∑ k : Fin n with 1 ≤ k.val, compPrefixSum x k ^ 2)
private def compRSumSq {n : ℕ} (x : Fin n → ℝ) (u η : ℝ) (c : ℕ) : ℝ :=
  ∑ j : Fin n with 2 ≤ j.val ∧ j.val < c, compRBound x u η j ^ 2
private theorem sqrt_sum_RBound_lt_cap_step {n : ℕ} (x : Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hu_beta : u * (1 + u) ^ 2 < 1) (η : ℝ) (c : ℕ) (hc : c ≤ n) :
    Real.sqrt (compRSumSq x u η c) ≤ compStepConst x u + lambdaParam n η * compAlpha u * u ^ 2 *
      Real.sqrt (∑ q ∈ Finset.range c, compRSumSq x u η q) := by
  have hα_nn := compAlpha_nonneg hu_beta
  by_cases hc3 : 3 ≤ c
  · set m : Fin n := ⟨c - 1, by omega⟩; have hm2 : 2 ≤ m.val := by simp [m]; omega
    set J : Finset (Fin n) := {j : Fin n | 2 ≤ j.val ∧ j.val ≤ m.val}
    have hJ : compRSumSq x u η c = ∑ j ∈ J, compRBound x u η j ^ 2 :=
      Finset.sum_congr (by ext j; simp [J, m]; omega) fun _ _ ↦ rfl
    let gX : Fin n → ℝ := fun j ↦ Real.sqrt (x j ^ 2 + x ⟨j.val - 1, by omega⟩ ^ 2)
    let gE : Fin n → ℝ := fun j ↦ Real.sqrt (compYBound x u η j ^ 2 +
      compCBound x u η ⟨j.val - 1, by omega⟩ ^ 2 + compZBound x u η ⟨j.val - 1, by omega⟩ ^ 2)
    have hpw : ∀ j ∈ J, compRBound x u η j ^ 2 ≤ (gX j + gE j) ^ 2 := fun j hj ↦ by
      rw [compRBound_sq_of_two_le x u η j (Finset.mem_filter.mp hj).2.1]
      simpa only [gX, gE, sq_abs] using add_sq_three_le |x j| |x ⟨j.val - 1, by omega⟩|
        (compYBound x u η j) (compCBound x u η ⟨j.val - 1, by omega⟩)
        (compZBound x u η ⟨j.val - 1, by omega⟩)
    have hstep1 := (Real.sqrt_le_sqrt (Finset.sum_le_sum hpw)).trans
      ((sqrt_sum_add_sq_le J gX gE).trans_eq (by
        rw [Finset.sum_congr rfl fun _ _ ↦ Real.sq_sqrt (by positivity),
          Finset.sum_congr rfl fun _ _ ↦ Real.sq_sqrt (by positivity)]))
    have hx_two : Real.sqrt (∑ j ∈ J, (x j ^ 2 + x ⟨j.val - 1, by omega⟩ ^ 2)) ≤
        Real.sqrt 2 * Real.sqrt (∑ k : Fin n with 1 ≤ k.val, x k ^ 2) := by
      rw [← Real.sqrt_mul (by norm_num), Finset.sum_add_distrib, two_mul]
      exact Real.sqrt_le_sqrt (add_le_add (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, by
            have := (Finset.mem_filter.mp hj).2.1; omega⟩) fun _ _ _ ↦ sq_nonneg _)
        (sum_shift_sub_le J {k : Fin n | 1 ≤ k.val} (fun k ↦ x k ^ 2) (fun _ _ ↦ sq_nonneg _) 1
          fun j hj ↦ ⟨by have := (Finset.mem_filter.mp hj).2.1; omega, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hj).2.1; simp; omega⟩⟩))
    set S_m : Finset (Fin n) := {j : Fin n | 1 ≤ j.val ∧ j.val < m.val}
    have hsub : S_m ⊆ ({k : Fin n | 1 ≤ k.val} : Finset (Fin n)) := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.1⟩
    have hm1 := sqrt_sum_add_sq_le S_m (fun j ↦ |compPrefixSum x j| + |x j|) (compSBound x u η)
    have hm1' := sqrt_sum_add_sq_le S_m (fun j ↦ |compPrefixSum x j|) (fun j ↦ |x j|)
    simp only [sq_abs] at hm1'
    have hS_le : Real.sqrt (∑ p ∈ S_m, compSBound x u η p ^ 2) ≤
        lambdaParam n η * u * Real.sqrt (∑ q ∈ Finset.range c, compRSumSq x u η q) := by
      rw [← Real.sqrt_sq (mul_nonneg (lambdaParam_nonneg n η) hu), ← Real.sqrt_mul (sq_nonneg _),
        Finset.mul_sum]
      refine Real.sqrt_le_sqrt ?_
      have hS_eq : ∑ p ∈ S_m, compSBound x u η p ^ 2 =
          ∑ p ∈ S_m, (lambdaParam n η * u) ^ 2 * compRSumSq x u η (p.val + 1) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [compSBound_eq_sqrt_sum_compRBound_sq, mul_pow,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        exact congrArg ((lambdaParam n η * u) ^ 2 * ·) (Finset.sum_congr
          (by ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
          fun _ _ ↦ rfl)
      rw [hS_eq, ← Finset.sum_image (f := fun q ↦ (lambdaParam n η * u) ^ 2 * compRSumSq x u η q)
        (fun _ _ _ _ h ↦ Fin.ext (by omega))]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ hq ↦ by
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        have := (Finset.mem_filter.mp hp).2.2; simp only [m] at this
        exact Finset.mem_range.mpr (by omega)) fun _ _ _ ↦
          mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hmul_w := mul_le_mul_of_nonneg_left (hm1.trans (add_le_add (hm1'.trans (add_le_add
      (Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _))
      (Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _))))
      hS_le)) (mul_nonneg hα_nn hu)
    rw [hJ]; dsimp only [compStepConst]
    linarith [hstep1, hx_two, comp_alphaBound x hu hu_beta η m hm2, hmul_w]
  · rw [compRSumSq, show ({j : Fin n | 2 ≤ j.val ∧ j.val < c} : Finset (Fin n)) = ∅ by
        ext j; simp; omega, Finset.sum_empty, Real.sqrt_zero]
    have := lambdaParam_nonneg n η; dsimp [compStepConst]; positivity
/-- Unrolled binomial-sum bound on $(\sum_{2 \le j} R_j^2)^{1/2}$. -/
theorem comp_sqrt_sum_RBound_le_binomial {n : ℕ} (x : Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hu_beta : u * (1 + u) ^ 2 < 1) (η : ℝ) :
    Real.sqrt (∑ j : Fin n with 2 ≤ j.val, compRBound x u η j ^ 2) ≤
      (∑ j ∈ Finset.range (n + 1),
        (lambdaParam n η * compAlpha u * u ^ 2) ^ j * Real.sqrt (Nat.choose n j : ℝ)) *
      ((Real.sqrt 2 + compAlpha u * u) * Real.sqrt (∑ k : Fin n with 1 ≤ k.val, x k ^ 2) +
        compAlpha u * u * Real.sqrt (∑ k : Fin n with 1 ≤ k.val, compPrefixSum x k ^ 2)) := by
  have hα_nn := compAlpha_nonneg hu_beta
  have hM_nn : 0 ≤ compStepConst x u := by dsimp [compStepConst]; positivity
  set a := lambdaParam n η * compAlpha u * u ^ 2
  have ha_nn : 0 ≤ a := mul_nonneg (mul_nonneg (lambdaParam_nonneg n η) hα_nn) (sq_nonneg u)
  let F : ℕ → ℕ → ℝ := fun j q ↦ a ^ j * Real.sqrt (Nat.choose q j : ℝ)
  have hind : ∀ c : ℕ, c ≤ n → Real.sqrt (compRSumSq x u η c) ≤
      (∑ j ∈ Finset.range (c + 1), F j c) * compStepConst x u := fun c ↦ by
    induction c using Nat.strong_induction_on with
    | ind c ih =>
        intro hc; set rc := Finset.range c
        have hq_sq : ∑ q ∈ rc, compRSumSq x u η q ≤
            ∑ q ∈ rc, (compStepConst x u * ∑ j ∈ rc, F j q) ^ 2 :=
          Finset.sum_le_sum fun q hq ↦ sum_sq_le_of_sqrt_le (by
            have hqc := Finset.mem_range.mp hq
            exact (ih q hqc (hqc.le.trans hc)).trans ((mul_le_mul_of_nonneg_right
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hqc)
                fun _ _ _ ↦ by dsimp [F]; positivity) hM_nn).trans_eq (mul_comm _ _)))
        have hmink := ((Real.sqrt_le_sqrt hq_sq).trans_eq
          (sqrt_sum_const_mul_sq rc hM_nn fun q ↦ ∑ j ∈ rc, F j q)).trans
          (mul_le_mul_of_nonneg_left (sqrt_sum_sum_sq_le rc rc F) hM_nn)
        have hcol : ∀ j ∈ rc, Real.sqrt (∑ q ∈ rc, F j q ^ 2) =
            a ^ j * Real.sqrt (Nat.choose c (j + 1) : ℝ) := fun j _ ↦ by
          rw [show ∑ q ∈ rc, F j q ^ 2 = (a ^ j) ^ 2 * ∑ q ∈ rc, (Nat.choose q j : ℝ) by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by
                dsimp [F]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)],
            sum_range_choose c j, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg ha_nn j)]
        refine (sqrt_sum_RBound_lt_cap_step x hu hu_beta η c hc).trans
          ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hmink ha_nn)).trans_eq ?_)
        rw [Finset.sum_congr rfl hcol, Finset.sum_range_succ']; dsimp only [F]
        simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, Real.sqrt_one, one_mul,
          add_mul, Finset.sum_mul, Finset.mul_sum, add_comm]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']; ring
  exact (Real.sqrt_le_sqrt (Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl).le).trans
    (hind n le_rfl)
/-- Closed-form exponential upper bound on the higher-order binomial sum for compensated
summation. -/
theorem comp_binomial_sum_le (n : ℕ) {u : ℝ} (hu_beta : u * (1 + u) ^ 2 < 1) (η : ℝ) :
    ∑ j ∈ Finset.Icc 1 n,
        (lambdaParam n η * compAlpha u * u ^ 2) ^ j * Real.sqrt (Nat.choose n j : ℝ) ≤
      lambdaParam n η * compAlpha u * Real.sqrt (2 * (n : ℝ)) * u ^ 2 *
        Real.exp (lambdaParam n η ^ 2 * compAlpha u ^ 2 * (n : ℝ) * u ^ 4) :=
  (sum_pow_mul_sqrt_choose_le (mul_nonneg (mul_nonneg (lambdaParam_nonneg n η)
    (compAlpha_nonneg hu_beta)) (sq_nonneg u)) n).trans_eq (by ring_nf)
/-- Master deterministic reduction bounding $\sqrt{(|s_n| + S_n)^2 + \sum_{2 \le j} R_j^2}$ in
terms of $|s_n|$, $\gamma_{n,\eta}(u)$, $\alpha(u)$, and the $\ell_2$ norms of inputs and partial
sums for `2 ≤ n`, `0 ≤ u`, and `u * (1 + u) ^ 2 < 1`. -/
theorem comp_probErr_rhs_le_gamma_bound {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) {u : ℝ}
    (hu : 0 ≤ u) (hu_beta : u * (1 + u) ^ 2 < 1) (η : ℝ) :
    Real.sqrt ((|compPrefixSum x ⟨n - 1, by omega⟩| + compSBound x u η ⟨n - 1, by omega⟩) ^ 2 +
        ∑ j : Fin n with 2 ≤ j.val, compRBound x u η j ^ 2) ≤
      |compPrefixSum x ⟨n - 1, by omega⟩| +
        compGamma n u η * (Real.sqrt 2 + compAlpha u * u) *
          Real.sqrt (∑ k : Fin n with 1 ≤ k.val, x k ^ 2) +
        compGamma n u η * compAlpha u * u *
          Real.sqrt (∑ k : Fin n with 1 ≤ k.val, compPrefixSum x k ^ 2) := by
  set last : Fin n := ⟨n - 1, by omega⟩
  set Rsum := ∑ j : Fin n with 2 ≤ j.val, compRBound x u η j ^ 2
  have hRsum_nn : 0 ≤ Rsum := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hstep1 : Real.sqrt ((|compPrefixSum x last| + compSBound x u η last) ^ 2 + Rsum) ≤
      |compPrefixSum x last| + Real.sqrt (compSBound x u η last ^ 2 + Rsum) := by
    have hb' := (Real.sqrt_sq (compSBound_nonneg x hu η last)).symm.trans_le
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right hRsum_nn))
    rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt (show 0 ≤ compSBound x u η last ^ 2 + Rsum by positivity),
      abs_nonneg (compPrefixSum x last)]
  have hS_last : compSBound x u η last = lambdaParam n η * u * Real.sqrt Rsum :=
    (compSBound_eq_sqrt_sum_compRBound_sq x u η last).trans (congrArg (lambdaParam n η * u *
      Real.sqrt ·) (Finset.sum_congr (by ext j; simp [last]; omega) fun _ _ ↦ rfl))
  rw [show compSBound x u η last ^ 2 + Rsum = (1 + lambdaParam n η ^ 2 * u ^ 2) * Rsum by
    rw [hS_last, mul_pow, mul_pow, Real.sq_sqrt hRsum_nn]; ring,
    Real.sqrt_mul (by positivity)] at hstep1
  have hα_nn := compAlpha_nonneg hu_beta
  have ha : 0 ≤ lambdaParam n η * compAlpha u * u ^ 2 :=
    mul_nonneg (mul_nonneg (lambdaParam_nonneg n η) hα_nn) (sq_nonneg u)
  have hbin_range : ∑ j ∈ Finset.range (n + 1),
      (lambdaParam n η * compAlpha u * u ^ 2) ^ j * Real.sqrt (Nat.choose n j : ℝ) ≤
      1 + lambdaParam n η * compAlpha u * Real.sqrt (2 * (n : ℝ)) * u ^ 2 *
        Real.exp (lambdaParam n η ^ 2 * compAlpha u ^ 2 * (n : ℝ) * u ^ 4) :=
    (sum_range_pow_mul_sqrt_choose_le ha n).trans_eq (by ring_nf)
  have hM_nn : 0 ≤ compStepConst x u := by dsimp [compStepConst]; positivity
  have hR_exp := (comp_sqrt_sum_RBound_le_binomial x hu hu_beta η).trans
    (mul_le_mul_of_nonneg_right hbin_range hM_nn)
  have hR_gamma : Real.sqrt (1 + lambdaParam n η ^ 2 * u ^ 2) * Real.sqrt Rsum ≤
      compGamma n u η * (Real.sqrt 2 + compAlpha u * u) *
        Real.sqrt (∑ k : Fin n with 1 ≤ k.val, x k ^ 2) +
      compGamma n u η * compAlpha u * u *
        Real.sqrt (∑ k : Fin n with 1 ≤ k.val, compPrefixSum x k ^ 2) :=
    (mul_le_mul_of_nonneg_left hR_exp (Real.sqrt_nonneg _)).trans_eq (by rw [compGamma_def]; ring)
  linarith
/-- Asymptotic $O(u^3)$ $\ell_1$ upper-bound reduction for the probabilistic compensated summation
bound. -/
theorem exists_isBigO_comp_gamma_bound_le_sum_abs {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ)
    (η δ : ℝ) :
    ∃ rem : ℝ → ℝ, (rem =O[𝓝[≥] (0 : ℝ)] fun u ↦ u ^ 3) ∧
      ∀ u : ℝ, 0 ≤ u → u * (1 + u) ^ 2 < 1 →
        u * azumaFactor δ * (|compPrefixSum x ⟨n - 1, by omega⟩| +
            compGamma n u η * (Real.sqrt 2 + compAlpha u * u) *
              Real.sqrt (∑ k : Fin n with 1 ≤ k.val, x k ^ 2) +
            compGamma n u η * compAlpha u * u *
              Real.sqrt (∑ k : Fin n with 1 ≤ k.val, compPrefixSum x k ^ 2)) ≤
          u * azumaFactor δ * (1 + Real.sqrt 2 + Real.sqrt 6 * (Real.sqrt (n : ℝ) + 1) * u) *
            (∑ k : Fin n, |x k|) + rem u := by
  set L := ∑ k : Fin n, |x k|
  let rem : ℝ → ℝ := fun u ↦ azumaFactor δ * Real.sqrt 2 * L * (u * (compGamma n u η - 1)) +
    azumaFactor δ * (Real.sqrt (n : ℝ) + 1) * L *
      (u ^ 2 * ((compGamma n u η - 1) * compAlpha u + (compAlpha u - Real.sqrt 6)))
  refine ⟨rem, ?_, fun u hu0 hu_beta ↦ ?_⟩
  · have h1 : (fun u : ℝ ↦ u * (compGamma n u η - 1)) =O[𝓝[≥] (0 : ℝ)] fun u ↦ u ^ 3 :=
      ((Asymptotics.isBigO_refl (fun u : ℝ ↦ u) _).mul (isBigO_compGamma_sub_one n η)).congr'
        EventuallyEq.rfl (Eventually.of_forall fun u ↦ by ring)
    have hα_bdd : compAlpha =O[𝓝[≥] (0 : ℝ)] fun _ : ℝ ↦ (1 : ℝ) := by
      simpa only [pow_zero] using isBigO_pow_of_le_on_quarter (f := compAlpha) (C := 26) 0
        fun u hu0 hu4 ↦ by
          rw [abs_of_nonneg (compAlpha_nonneg (by nlinarith)), pow_zero, mul_one]
          exact (compAlpha_le_on_quarter hu0 hu4).2.2
    have hu2_u : (fun u : ℝ ↦ u ^ 2) =O[𝓝[≥] (0 : ℝ)] fun u ↦ u := by
      simpa only [pow_one] using isBigO_pow_of_le_on_quarter (f := fun u : ℝ ↦ u ^ 2) (C := 1) 1
        fun u hu0 hu4 ↦ by rw [abs_of_nonneg (sq_nonneg u), pow_one, one_mul]; nlinarith
    have h2 : (fun u : ℝ ↦ u ^ 2 * ((compGamma n u η - 1) * compAlpha u +
        (compAlpha u - Real.sqrt 6))) =O[𝓝[≥] (0 : ℝ)] fun u ↦ u ^ 3 :=
      ((Asymptotics.isBigO_refl (fun u : ℝ ↦ u ^ 2) _).mul
        ((((isBigO_compGamma_sub_one n η).mul hα_bdd).congr' EventuallyEq.rfl
          (Eventually.of_forall fun _ ↦ mul_one _)).trans hu2_u |>.add
          isBigO_compAlpha_sub_sqrt_six)).congr' EventuallyEq.rfl
        (Eventually.of_forall fun u ↦ by ring)
    exact (h1.const_mul_left (azumaFactor δ * Real.sqrt 2 * L)).add
      (h2.const_mul_left (azumaFactor δ * (Real.sqrt (n : ℝ) + 1) * L))
  · have haz := azumaFactor_nonneg δ; have hα_nn := compAlpha_nonneg hu_beta
    have hγ_nn := compGamma_nonneg n hu_beta η
    have hx_l1 : Real.sqrt (∑ k : Fin n with 1 ≤ k.val, x k ^ 2) ≤ L := Real.sqrt_le_iff.mpr
      ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _,
        (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans
          (by simpa only [sq_abs] using
            Finset.sum_sq_le_sq_sum_of_nonneg fun k _ ↦ abs_nonneg (x k))⟩
    have hs_l1 : Real.sqrt (∑ k : Fin n with 1 ≤ k.val, compPrefixSum x k ^ 2) ≤
        Real.sqrt (n : ℝ) * L := by
      rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      refine ⟨mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
        (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans
          ((Finset.sum_le_sum (g := fun _ ↦ L ^ 2) fun k _ ↦ by
            simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
              (abs_compPrefixSum_le_sum_abs x k) 2).trans_eq
            (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))⟩
    have hsum := mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (abs_compPrefixSum_le_sum_abs x ⟨n - 1, by omega⟩) (mul_le_mul_of_nonneg_left hx_l1
        (show 0 ≤ compGamma n u η * (Real.sqrt 2 + compAlpha u * u) by positivity)))
      (mul_le_mul_of_nonneg_left hs_l1
        (show 0 ≤ compGamma n u η * compAlpha u * u by positivity))) (mul_nonneg hu0 haz)
    convert hsum using 1; dsimp only [rem, L]; ring

end Papers.arxiv_2203_15928
