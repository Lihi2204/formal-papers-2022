module

/- Source paper attribution (adapted work):
   Adapted from: Mustafa Aydin and Nazim I. Mahmudov, "The $\mu$-neutral fractional multi-delayed
   differential equations", arXiv:2206.10002v1 (2022-06-20), https://arxiv.org/abs/2206.10002.
   Copyright (c) 2022 Mustafa Aydin and Nazim I. Mahmudov, licensed under Creative Commons
   Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Data.Nat.Choose.Sum

/-!
# $\mu$-Neutral Multi-Delayed Perturbation of the Mittag-Leffler Matrix Function

Defines and analyzes the coefficient recurrence $Q_k(\iota)$ and the $\mu$-neutral multi-delayed
perturbation of the two-parameter Mittag-Leffler matrix function
$\mathcal{X}_\mu^{\alpha,\beta}(t,s)$ over an arbitrary normed ring `R` / real normed algebra `R`
(in particular `E →L[ℝ] E` for a real Banach space `E` and finite real matrices via `matrixOp`).

## Main declarations

- `neutralResolve`, `delayedMatrixCoeff`, `paperLiteralCoeff`: multi-delay neutral recurrence and
  literal boundary variant.
- `norm_delayedMatrixCoeff_le`, `norm_delayedMatrixCoeff_le_two_pow`: binomial and exponential
  norm growth bounds for `delayedMatrixCoeff`.
- `delaySum`, `delayBox`: delay lattice sums and explicit finite multi-index boxes.
- `delayedMittagLefflerTerm`, `delayedMittagLeffler`: the $\mu$-neutral delayed kernel
  $\mathcal{X}_\mu^{\alpha,\beta}(t,s)$.
- `summable_delayedMittagLefflerTerm`, `norm_delayedMittagLeffler_le`,
  `norm_delayedMittagLeffler_le_of_one_le`: convergence and uniform norm bounds on $[0, T]$.
- `delayedMittagLeffler_zero_delays`, `delayedMittagLeffler_zero_delays_real`,
  `delayedMittagLeffler_non_neutral`, `matrixOp`, `norm_matrixOp`: Remark 3 specializations and
  $L^\infty$ operator-norm matrix bridge.

## Source correspondence

* `main.tex` (`arXiv:2206.10002v1`): Eq. `(\ref{qkme})`
  (lines 214–221): `neutralResolve`, `delayedMatrixCoeff`, `paperLiteralCoeff`,
  `delayedMatrixCoeff_succ_eq_recurrence`, `delayedMatrixCoeff_neutral_sub`; Definition 2 /
  Eq. `(\ref{mainm})` (lines 228–239): `delaySum`, `delayBox`, `delayedMittagLefflerTerm`,
  `delayedMittagLeffler`; Remark 3 (lines 243–254): `delayedMittagLeffler_zero_delays`,
  `delayedMittagLeffler_zero_delays_real`, `delayedMittagLeffler_non_neutral`.

## Formalization notes

* In `main.tex` (line 220), $Q_1(s_1,\dots,s_d) = \Theta$ for
  $s_i \neq 0$ conflicts with Eq. `(\ref{qkme})` at $j = 0$ unless $A_i = \Theta$;
  `delayedMatrixCoeff` resolves $k = 1$ via `neutralResolve` while `paperLiteralCoeff` preserves
  line 220 literally.
* For $0 < \beta < 1$, $(\mu(t) - \mu(s + \sum_m \iota_m r_m))^{\beta - 1}$ blows up as
  $s + \sum_m \iota_m r_m \to t^-$; `norm_delayedMittagLeffler_le` gives the sum-of-singularities
  bound for all $\beta > 0$, while `norm_delayedMittagLeffler_le_of_one_le` covers $\beta \ge 1$.
-/

public section

open Filter Set
open scoped Matrix

namespace Papers.arxiv_2206_10002

/-! ### 1. Multi-Delay Neutral Matrix Recurrence -/

section MultiIndexHelpers

private lemma sum_update_sub_one_add_one {d : ℕ} {ι : Fin d → ℕ} {m : Fin d} (hm : 0 < ι m) :
    (∑ j : Fin d, Function.update ι m (ι m - 1) j) + 1 = ∑ j : Fin d, ι j := by
  classical
  have h1 := Finset.add_sum_erase Finset.univ (Function.update ι m (ι m - 1)) (Finset.mem_univ m)
  have h2 := Finset.add_sum_erase Finset.univ ι (Finset.mem_univ m)
  have h_eq : ∑ j ∈ Finset.univ.erase m, Function.update ι m (ι m - 1) j =
      ∑ j ∈ Finset.univ.erase m, ι j :=
    Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
  rw [← h1, ← h2, h_eq, Function.update_self]; omega
private lemma sum_update_sub_one_lt {d : ℕ} {ι : Fin d → ℕ} {m : Fin d} (hm : 0 < ι m) :
    ∑ j : Fin d, Function.update ι m (ι m - 1) j < ∑ j : Fin d, ι j := by
  have h := sum_update_sub_one_add_one hm; omega
private lemma sum_eq_zero_iff_eq_zero {d : ℕ} (ι : Fin d → ℕ) : ∑ m : Fin d, ι m = 0 ↔ ι = 0 :=
  Finset.sum_eq_zero_iff.trans
    ⟨fun h ↦ funext fun m ↦ h m (Finset.mem_univ m), fun h m _ ↦ by simp [h]⟩
private lemma multiIndex_ind {d : ℕ} {P : (Fin d → ℕ) → Prop}
    (hstep : ∀ ι : Fin d → ℕ, (∀ m, 0 < ι m → P (Function.update ι m (ι m - 1))) → P ι) :
    ∀ ι : Fin d → ℕ, P ι := by
  suffices h : ∀ n ι, ∑ m : Fin d, ι m = n → P ι from fun ι ↦ h _ ι rfl
  intro n; refine Nat.strong_induction_on n fun n ih ι _ ↦ hstep ι fun m hm ↦ ?_
  have hlt := sum_update_sub_one_add_one hm; exact ih _ (by omega) _ rfl
end MultiIndexHelpers

section AlgebraicRecurrence

variable {d : ℕ} {R : Type*} [Ring R]

/-- Neutral multi-delay linear solver `G ι + ∑ m, A m * X (update ι m (ι m - 1))` by
well-founded recursion on `∑ m, ι m`. -/
@[expose]
noncomputable def neutralResolve (A : Fin d → R) (G : (Fin d → ℕ) → R) (ι : Fin d → ℕ) : R :=
  G ι + ∑ m : Fin d,
    if _h : 0 < ι m then A m * neutralResolve A G (Function.update ι m (ι m - 1)) else 0
termination_by ∑ m : Fin d, ι m
decreasing_by exact sum_update_sub_one_lt ‹0 < ι _›
/-- Unfolding identity for `neutralResolve`. -/
theorem neutralResolve_eq (A : Fin d → R) (G : (Fin d → ℕ) → R) (ι : Fin d → ℕ) :
    neutralResolve A G ι = G ι + ∑ m : Fin d,
      if 0 < ι m then A m * neutralResolve A G (Function.update ι m (ι m - 1)) else 0 := by
  rw [neutralResolve.eq_1]; simp only [dite_eq_ite]
@[simp, grind =] theorem neutralResolve_zero (A : Fin d → R) (G : (Fin d → ℕ) → R) :
    neutralResolve A G 0 = G 0 := by rw [neutralResolve_eq]; simp
@[simp] theorem neutralResolve_zero_fun (A : Fin d → R) (ι : Fin d → ℕ) :
    neutralResolve A 0 ι = 0 := by
  revert ι; refine multiIndex_ind fun ι' ih ↦ ?_; rw [neutralResolve_eq, Pi.zero_apply, zero_add]
  exact Finset.sum_eq_zero fun m _ ↦ by split_ifs with hm <;> [rw [ih m hm, mul_zero]; rfl]
@[simp] theorem neutralResolve_zero_left (G : (Fin d → ℕ) → R) (ι : Fin d → ℕ) :
    neutralResolve 0 G ι = G ι := by rw [neutralResolve_eq]; simp
/-- Right-multiplication compatibility of `neutralResolve`. -/
theorem neutralResolve_mul_right (A : Fin d → R) (G : (Fin d → ℕ) → R) (M : R) (ι : Fin d → ℕ) :
    neutralResolve A (fun ι' ↦ G ι' * M) ι = neutralResolve A G ι * M := by
  revert ι; refine multiIndex_ind fun ι' ih ↦ ?_
  rw [neutralResolve_eq, neutralResolve_eq, add_mul, Finset.sum_mul]; congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_; split_ifs with hm <;> [rw [ih m hm, mul_assoc];
    rw [zero_mul]]
/-- Ring-homomorphism preservation of `neutralResolve`. -/
theorem map_neutralResolve {S : Type*} [Ring S] (φ : R →+* S) (A : Fin d → R)
    (G : (Fin d → ℕ) → R) (ι : Fin d → ℕ) :
    φ (neutralResolve A G ι) = neutralResolve (fun m ↦ φ (A m)) (fun ι' ↦ φ (G ι')) ι := by
  revert ι; refine multiIndex_ind fun ι' ih ↦ ?_
  rw [neutralResolve_eq, neutralResolve_eq, map_add, map_sum]; congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_; split_ifs with hm <;> [rw [map_mul, ih m hm];
    rw [map_zero]]
/-- Multi-delay neutral matrix recurrence coefficients $Q_k(\iota)$ satisfying Eq. `(\ref{qkme})`
for all $j \ge 0$ (including $j = 0$ at $\iota \neq 0$, resolved via `neutralResolve`). -/
@[expose] noncomputable def delayedMatrixCoeff (A : Fin d → R) (B : R) (F : Fin d → R) :
    ℕ → (Fin d → ℕ) → R
  | 0, _ => 0
  | 1, ι => neutralResolve A (fun ι' ↦ if ι' = 0 then 1 else 0) ι
  | j + 2, ι => neutralResolve A (fun ι' ↦ B * delayedMatrixCoeff A B F (j + 1) ι' + ∑ m : Fin d,
      if 0 < ι' m then
        F m * delayedMatrixCoeff A B F (j + 1) (Function.update ι' m (ι' m - 1)) else 0) ι
@[simp, grind =] theorem delayedMatrixCoeff_zero (A : Fin d → R) (B : R) (F : Fin d → R)
    (ι : Fin d → ℕ) : delayedMatrixCoeff A B F 0 ι = 0 := rfl
@[simp, grind =] theorem delayedMatrixCoeff_one_zero (A : Fin d → R) (B : R) (F : Fin d → R) :
    delayedMatrixCoeff A B F 1 0 = 1 := by
  rw [delayedMatrixCoeff.eq_2, neutralResolve_zero, ite_eq_left rfl]
/-- Unfolded sum recurrence for $Q_1(\iota)$. -/
theorem delayedMatrixCoeff_one_eq_sum (A : Fin d → R) (B : R) (F : Fin d → R) (ι : Fin d → ℕ) :
    delayedMatrixCoeff A B F 1 ι = (if ι = 0 then 1 else 0) + ∑ m : Fin d,
      if 0 < ι m then
        A m * delayedMatrixCoeff A B F 1 (Function.update ι m (ι m - 1)) else 0 := by
  rw [delayedMatrixCoeff.eq_2, neutralResolve_eq]; rfl
theorem delayedMatrixCoeff_succ_succ (A : Fin d → R) (B : R) (F : Fin d → R)
    (j : ℕ) (ι : Fin d → ℕ) :
    delayedMatrixCoeff A B F (j + 2) ι =
      neutralResolve A (fun ι' ↦ B * delayedMatrixCoeff A B F (j + 1) ι' + ∑ m : Fin d,
        if 0 < ι' m then
          F m * delayedMatrixCoeff A B F (j + 1) (Function.update ι' m (ι' m - 1)) else 0) ι := rfl
/-- Defining multi-delay recurrence Eq. `(\ref{qkme})` for $Q_{j+1}(\iota)$, valid for all
$j \ge 0$, including $j = 0$ whenever $\iota \neq 0$. -/
theorem delayedMatrixCoeff_succ_eq_recurrence (A : Fin d → R) (B : R) (F : Fin d → R)
    {j : ℕ} {ι : Fin d → ℕ} (h : j ≠ 0 ∨ ι ≠ 0) :
    delayedMatrixCoeff A B F (j + 1) ι =
      B * delayedMatrixCoeff A B F j ι +
        (∑ m : Fin d, if 0 < ι m then
          F m * delayedMatrixCoeff A B F j (Function.update ι m (ι m - 1)) else 0) +
        ∑ m : Fin d, if 0 < ι m then
          A m * delayedMatrixCoeff A B F (j + 1) (Function.update ι m (ι m - 1)) else 0 := by
  cases j with
  | zero =>
    rw [zero_add, delayedMatrixCoeff_one_eq_sum, ite_eq_right (h.resolve_left (not_not.mpr rfl)),
      delayedMatrixCoeff_zero, mul_zero, zero_add]; simp [Finset.sum_const_zero]
  | succ _ => rw [delayedMatrixCoeff_succ_succ, neutralResolve_eq]; rfl
/-- Neutral difference identity at level $k = 0$. -/
theorem delayedMatrixCoeff_one_neutral_sub (A : Fin d → R) (B : R) (F : Fin d → R) (ι : Fin d → ℕ) :
    delayedMatrixCoeff A B F 1 ι - (∑ m : Fin d, if 0 < ι m then
      A m * delayedMatrixCoeff A B F 1 (Function.update ι m (ι m - 1)) else 0) =
      if ι = 0 then 1 else 0 := by rw [delayedMatrixCoeff_one_eq_sum, add_sub_cancel_right]
/-- Neutral difference identity for $Q_{k+1}(\iota)$ when $0 < k$. -/
theorem delayedMatrixCoeff_neutral_sub (A : Fin d → R) (B : R) (F : Fin d → R)
    {k : ℕ} (hk : 0 < k) (ι : Fin d → ℕ) :
    delayedMatrixCoeff A B F (k + 1) ι - (∑ m : Fin d, if 0 < ι m then
      A m * delayedMatrixCoeff A B F (k + 1) (Function.update ι m (ι m - 1)) else 0) =
      B * delayedMatrixCoeff A B F k ι + ∑ m : Fin d, if 0 < ι m then
        F m * delayedMatrixCoeff A B F k (Function.update ι m (ι m - 1)) else 0 := by
  rw [delayedMatrixCoeff_succ_eq_recurrence A B F (Or.inl hk.ne'), add_sub_cancel_right]
/-- Right-multiplying `delayedMatrixCoeff` by any element `M` preserves the recurrence. -/
theorem delayedMatrixCoeff_comm_mul_right (A : Fin d → R) (B : R) (F : Fin d → R) (M : R)
    {j : ℕ} {ι : Fin d → ℕ} (h : j ≠ 0 ∨ ι ≠ 0) :
    delayedMatrixCoeff A B F (j + 1) ι * M = B * (delayedMatrixCoeff A B F j ι * M) +
      (∑ m : Fin d, if 0 < ι m then
        F m * (delayedMatrixCoeff A B F j (Function.update ι m (ι m - 1)) * M) else 0) +
      ∑ m : Fin d, if 0 < ι m then
        A m * (delayedMatrixCoeff A B F (j + 1) (Function.update ι m (ι m - 1)) * M) else 0 := by
  rw [delayedMatrixCoeff_succ_eq_recurrence A B F h, add_mul, add_mul, Finset.sum_mul,
    Finset.sum_mul, mul_assoc B]; congr 1
  · congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_; split_ifs <;> simp [mul_assoc]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_; split_ifs <;> simp [mul_assoc]
/-- Ring-homomorphism preservation of `delayedMatrixCoeff`. -/
theorem map_delayedMatrixCoeff {S : Type*} [Ring S] (φ : R →+* S) (A : Fin d → R) (B : R)
    (F : Fin d → R) (k : ℕ) (ι : Fin d → ℕ) :
    φ (delayedMatrixCoeff A B F k ι) =
      delayedMatrixCoeff (fun m ↦ φ (A m)) (φ B) (fun m ↦ φ (F m)) k ι := by
  induction k generalizing ι with
  | zero => simp
  | succ k ih => cases k with
    | zero => rw [delayedMatrixCoeff.eq_2, delayedMatrixCoeff.eq_2, map_neutralResolve]
              congr 1; ext ι'; split_ifs <;> simp
    | succ j =>
      rw [delayedMatrixCoeff_succ_succ, delayedMatrixCoeff_succ_succ, map_neutralResolve]
      congr 1; ext ι'; rw [map_add, map_mul, ih ι', map_sum]; congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_; split_ifs <;> simp [ih]
@[simp] theorem delayedMatrixCoeff_zero_left_one (B : R) (F : Fin d → R) (ι : Fin d → ℕ) :
    delayedMatrixCoeff 0 B F 1 ι = if ι = 0 then 1 else 0 := by
  rw [delayedMatrixCoeff.eq_2, neutralResolve_zero_left]
theorem delayedMatrixCoeff_zero_left_succ (B : R) (F : Fin d → R) (j : ℕ) (ι : Fin d → ℕ) :
    delayedMatrixCoeff 0 B F (j + 2) ι =
      B * delayedMatrixCoeff 0 B F (j + 1) ι + ∑ m : Fin d, if 0 < ι m then
        F m * delayedMatrixCoeff 0 B F (j + 1) (Function.update ι m (ι m - 1)) else 0 := by
  rw [delayedMatrixCoeff_succ_succ, neutralResolve_zero_left]

/-- Literal multi-delay coefficients from the boundary formula in `main.tex` line 220. -/
@[expose] noncomputable def paperLiteralCoeff (A : Fin d → R) (B : R) (F : Fin d → R) :
    ℕ → (Fin d → ℕ) → R
  | 0, _ => 0
  | 1, ι => if ι = 0 then 1 else 0
  | j + 2, ι => neutralResolve A (fun ι' ↦ B * paperLiteralCoeff A B F (j + 1) ι' + ∑ m : Fin d,
      if 0 < ι' m then
        F m * paperLiteralCoeff A B F (j + 1) (Function.update ι' m (ι' m - 1)) else 0) ι
@[simp, grind =] theorem paperLiteralCoeff_zero (A : Fin d → R) (B : R) (F : Fin d → R)
    (ι : Fin d → ℕ) : paperLiteralCoeff A B F 0 ι = 0 := rfl
@[simp, grind =] theorem paperLiteralCoeff_one (A : Fin d → R) (B : R) (F : Fin d → R)
    (ι : Fin d → ℕ) : paperLiteralCoeff A B F 1 ι = if ι = 0 then 1 else 0 := rfl
theorem paperLiteralCoeff_succ (A : Fin d → R) (B : R) (F : Fin d → R) (j : ℕ) (ι : Fin d → ℕ) :
    paperLiteralCoeff A B F (j + 2) ι =
      neutralResolve A (fun ι' ↦ B * paperLiteralCoeff A B F (j + 1) ι' + ∑ m : Fin d,
        if 0 < ι' m then
          F m * paperLiteralCoeff A B F (j + 1) (Function.update ι' m (ι' m - 1)) else 0) ι := rfl
theorem paperLiteralCoeff_zero_left_eq (B : R) (F : Fin d → R) (k : ℕ) (ι : Fin d → ℕ) :
    paperLiteralCoeff 0 B F k ι = delayedMatrixCoeff 0 B F k ι := by
  induction k generalizing ι with
  | zero => rfl
  | succ k ih => cases k with
    | zero => simp
    | succ j => rw [paperLiteralCoeff_succ, delayedMatrixCoeff_succ_succ,
        neutralResolve_zero_left, neutralResolve_zero_left]; simp [ih]
end AlgebraicRecurrence

section NormBounds

variable {d : ℕ} {R : Type*} [NormedRing R]

private lemma norm_sum_ite_mul_le (C : Fin d → R) (X : (Fin d → ℕ) → R) (ι : Fin d → ℕ) (B : ℝ)
    (hB : 0 ≤ B) (hX : ∀ m : Fin d, 0 < ι m → ‖X (Function.update ι m (ι m - 1))‖ ≤ B) :
    ‖∑ m : Fin d, if 0 < ι m then C m * X (Function.update ι m (ι m - 1)) else 0‖ ≤
      (∑ m : Fin d, ‖C m‖) * B := by
  refine (norm_sum_le _ _).trans ?_; rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun m _ ↦ ?_; split_ifs with hm
  · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hX m hm) (norm_nonneg _))
  · rw [norm_zero]; exact mul_nonneg (norm_nonneg _) hB

/-- Uniform norm bound on `neutralResolve A G ι` when source terms up to `∑ m, ι m` satisfy
`‖G ι'‖ ≤ M`. -/
theorem neutralResolve_norm_le (A : Fin d → R) (G : (Fin d → ℕ) → R) {M : ℝ} (ι : Fin d → ℕ)
    (hG : ∀ ι' : Fin d → ℕ, ∑ m : Fin d, ι' m ≤ ∑ m : Fin d, ι m → ‖G ι'‖ ≤ M) :
    ‖neutralResolve A G ι‖ ≤ M * (1 + ∑ m : Fin d, ‖A m‖) ^ (∑ m : Fin d, ι m) := by
  have hM : 0 ≤ M := (norm_nonneg (G ι)).trans (hG ι le_rfl)
  let a := ∑ m : Fin d, ‖A m‖; have ha : 0 ≤ a := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  suffices h : ∀ ι' : Fin d → ℕ, (∑ m : Fin d, ι' m ≤ ∑ m : Fin d, ι m) →
      ‖neutralResolve A G ι'‖ ≤ M * (1 + a) ^ (∑ m : Fin d, ι' m) from h ι le_rfl
  refine multiIndex_ind fun ι' ih hle ↦ ?_
  by_cases h0 : ∑ m : Fin d, ι' m = 0
  · rw [h0, pow_zero, mul_one, (sum_eq_zero_iff_eq_zero ι').mp h0, neutralResolve_zero]
    exact hG 0 (by simp)
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0; rw [hn, neutralResolve_eq]
    have hG_b : ‖G ι'‖ ≤ M * (1 + a) ^ n := (hG ι' hle).trans <| by
      simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) hM
    have hsum_b := norm_sum_ite_mul_le A (neutralResolve A G) ι' (M * (1 + a) ^ n)
      (mul_nonneg hM (pow_nonneg (by linarith) _)) fun m hm ↦ by
        have hlt := sum_update_sub_one_add_one hm
        exact (ih m hm (by omega)).trans_eq (by rw [show ∑ j, Function.update ι' m (ι' m - 1) j = n
          by omega])
    exact (norm_add_le _ _).trans <| (add_le_add hG_b hsum_b).trans_eq <| by rw [pow_succ']; ring

/-- Binomial norm bound on `delayedMatrixCoeff A B F (k + 1) ι` with explicit `‖(1 : R)‖`
factor, valid in every `NormedRing R`. -/
theorem norm_delayedMatrixCoeff_le_mul_norm_one (A : Fin d → R) (B : R) (F : Fin d → R)
    (k : ℕ) (ι : Fin d → ℕ) :
    ‖delayedMatrixCoeff A B F (k + 1) ι‖ ≤
      ‖(1 : R)‖ * (‖B‖ + ∑ m : Fin d, ‖F m‖) ^ k *
        (max 1 (∑ m : Fin d, ‖A m‖)) ^ (∑ m : Fin d, ι m) *
        (Nat.choose (∑ m : Fin d, ι m + k) k : ℝ) := by
  let a := ∑ m : Fin d, ‖A m‖; let b := ‖B‖ + ∑ m : Fin d, ‖F m‖; let M := max 1 a
  have ha_le : a ≤ M := le_max_right 1 a; have hM1 : 1 ≤ M := le_max_left 1 a
  have hM0 : 0 ≤ M := by positivity
  have hb0 : 0 ≤ b := add_nonneg (norm_nonneg B) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  induction k generalizing ι with
  | zero =>
    revert ι; refine multiIndex_ind fun ι' ih ↦ ?_
    by_cases h0 : ∑ m : Fin d, ι' m = 0
    · rw [h0, (sum_eq_zero_iff_eq_zero ι').mp h0, delayedMatrixCoeff_one_zero]; simp
    · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
      rw [hn, delayedMatrixCoeff_one_eq_sum, ite_eq_right (fun h ↦ by simp [h] at h0), zero_add]
      have h_le := norm_sum_ite_mul_le A (delayedMatrixCoeff A B F 1) ι' (‖(1 : R)‖ * M ^ n)
        (by positivity) fun m hm ↦ by
          have hlt := sum_update_sub_one_add_one hm
          simpa [show ∑ j, Function.update ι' m (ι' m - 1) j = n by omega] using ih m hm
      exact (h_le.trans (mul_le_mul_of_nonneg_right ha_le (by positivity))).trans_eq <| by
        rw [pow_zero, mul_one, add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
          pow_succ']; ring
  | succ k ihk =>
    have hsrc : ∀ ι' : Fin d → ℕ, ‖B * delayedMatrixCoeff A B F (k + 1) ι' + ∑ m : Fin d,
        if 0 < ι' m then F m * delayedMatrixCoeff A B F (k + 1) (Function.update ι' m (ι' m - 1))
        else 0‖ ≤ ‖(1 : R)‖ * b ^ (k + 1) * M ^ (∑ m : Fin d, ι' m) *
          (Nat.choose (∑ m : Fin d, ι' m + k) k : ℝ) := fun ι' ↦ by
      have hB := (norm_mul_le B _).trans (mul_le_mul_of_nonneg_left (ihk ι') (norm_nonneg B))
      have hF := norm_sum_ite_mul_le F (delayedMatrixCoeff A B F (k + 1)) ι' (‖(1 : R)‖ * b ^ k *
        M ^ (∑ m : Fin d, ι' m) * (Nat.choose (∑ m : Fin d, ι' m + k) k : ℝ)) (by positivity)
        fun m hm ↦ by
          have hlt := sum_update_sub_one_add_one hm
          have hM_le : M ^ (∑ j, Function.update ι' m (ι' m - 1) j) ≤ M ^ (∑ j, ι' j) :=
            pow_le_pow_right₀ hM1 (by omega)
          have hc_le : (Nat.choose (∑ j, Function.update ι' m (ι' m - 1) j + k) k : ℝ) ≤
              (Nat.choose (∑ j, ι' j + k) k : ℝ) := by
            exact_mod_cast Nat.choose_le_choose k (by omega)
          exact (ihk (Function.update ι' m (ι' m - 1))).trans (by gcongr)
      exact (norm_add_le _ _).trans <| (add_le_add hB hF).trans_eq <| by
        rw [← add_mul, pow_succ']; change b * _ = _; ring
    revert ι; refine multiIndex_ind fun ι' ih ↦ ?_
    by_cases h0 : ∑ m : Fin d, ι' m = 0
    · rw [h0, (sum_eq_zero_iff_eq_zero ι').mp h0, delayedMatrixCoeff_succ_succ, neutralResolve_zero]
      simpa [Nat.choose_self] using hsrc 0
    · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
      rw [hn, delayedMatrixCoeff_succ_succ, neutralResolve_eq]
      have h2 := (norm_sum_ite_mul_le A (delayedMatrixCoeff A B F (k + 2)) ι' (‖(1 : R)‖ *
        b ^ (k + 1) * M ^ n * (Nat.choose (n + (k + 1)) (k + 1) : ℝ)) (by positivity)
        fun m hm ↦ by
          have hlt := sum_update_sub_one_add_one hm
          exact (ih m hm).trans_eq (by rw [show ∑ j, Function.update ι' m (ι' m - 1) j = n
            by omega])).trans (mul_le_mul_of_nonneg_right ha_le (by positivity))
      have hpas : (Nat.choose (n + 1 + k) k : ℝ) + (Nat.choose (n + 1 + k) (k + 1) : ℝ) =
          (Nat.choose (n + 1 + (k + 1)) (k + 1) : ℝ) := by
        exact_mod_cast (Nat.choose_succ_succ (n + 1 + k) k).symm
      refine (norm_add_le _ _).trans <| (add_le_add ((hsrc ι').trans_eq (by rw [hn])) h2).trans_eq
        <| by
          dsimp only [a, b, M]
          rw [Nat.succ_eq_add_one, show n + (k + 1) = n + 1 + k by omega, ← hpas, pow_succ']; ring
/-- Binomial norm bound on `delayedMatrixCoeff A B F (k + 1) ι` when `‖(1 : R)‖ ≤ 1`. -/
theorem norm_delayedMatrixCoeff_le (A : Fin d → R) (B : R) (F : Fin d → R)
    (h1 : ‖(1 : R)‖ ≤ 1) (k : ℕ) (ι : Fin d → ℕ) :
    ‖delayedMatrixCoeff A B F (k + 1) ι‖ ≤
      (‖B‖ + ∑ m : Fin d, ‖F m‖) ^ k * (max 1 (∑ m : Fin d, ‖A m‖)) ^ (∑ m : Fin d, ι m) *
        (Nat.choose (∑ m : Fin d, ι m + k) k : ℝ) := by
  have hb0 : 0 ≤ ‖B‖ + ∑ m : Fin d, ‖F m‖ :=
    add_nonneg (norm_nonneg B) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  exact (norm_delayedMatrixCoeff_le_mul_norm_one A B F k ι).trans <| by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1 (pow_nonneg hb0 k)) (pow_nonneg (by positivity) _))
      (Nat.cast_nonneg _)
private lemma norm_delayedMatrixCoeff_le_two_pow_mul_norm_one (A : Fin d → R) (B : R)
    (F : Fin d → R) (k : ℕ) (ι : Fin d → ℕ) :
    ‖delayedMatrixCoeff A B F (k + 1) ι‖ ≤ ‖(1 : R)‖ *
      (2 * max 1 (∑ m : Fin d, ‖A m‖)) ^ (∑ m : Fin d, ι m) *
      (2 * (‖B‖ + ∑ m : Fin d, ‖F m‖)) ^ k := by
  let s := ∑ m : Fin d, ι m
  have hchoose : (Nat.choose (s + k) k : ℝ) ≤ (2 : ℝ) ^ (s + k) := by
    exact_mod_cast (Finset.single_le_sum (s := Finset.range (s + k + 1))
      (f := fun i ↦ Nat.choose (s + k) i) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))).trans_eq (Nat.sum_range_choose (s + k))
  have hb0 : 0 ≤ ‖B‖ + ∑ m : Fin d, ‖F m‖ :=
    add_nonneg (norm_nonneg B) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  exact (norm_delayedMatrixCoeff_le_mul_norm_one A B F k ι).trans <|
    (mul_le_mul_of_nonneg_left hchoose (by positivity)).trans_eq <| by
      rw [pow_add, mul_pow, mul_pow]; ring
/-- Exponential norm growth bound on `delayedMatrixCoeff A B F (k + 1) ι` when `‖(1 : R)‖ ≤ 1`. -/
theorem norm_delayedMatrixCoeff_le_two_pow (A : Fin d → R) (B : R) (F : Fin d → R)
    (h1 : ‖(1 : R)‖ ≤ 1) (k : ℕ) (ι : Fin d → ℕ) :
    ‖delayedMatrixCoeff A B F (k + 1) ι‖ ≤ (2 * max 1 (∑ m : Fin d, ‖A m‖)) ^ (∑ m : Fin d, ι m) *
      (2 * (‖B‖ + ∑ m : Fin d, ‖F m‖)) ^ k := by
  have hb0 : 0 ≤ ‖B‖ + ∑ m : Fin d, ‖F m‖ :=
    add_nonneg (norm_nonneg B) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  exact (norm_delayedMatrixCoeff_le_two_pow_mul_norm_one A B F k ι).trans <| by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1 (pow_nonneg (by positivity) _)) (pow_nonneg (by positivity) _)
end NormBounds

/-! ### 2. Delay Lattice and Finite Index Box -/

section DelayLattice

variable {d : ℕ}

/-- Linear combination of integer multi-index steps with delay vector `r`: `∑ m, ι m * r m`. -/
@[expose] def delaySum (r : Fin d → ℝ) (ι : Fin d → ℕ) : ℝ := ∑ m : Fin d, (ι m : ℝ) * r m
lemma delaySum_def (r : Fin d → ℝ) (ι : Fin d → ℕ) :
    delaySum r ι = ∑ m : Fin d, (ι m : ℝ) * r m := rfl
@[simp, grind =] theorem delaySum_zero (r : Fin d → ℝ) : delaySum r 0 = 0 := by simp [delaySum_def]
theorem delaySum_nonneg {r : Fin d → ℝ} (hr : ∀ m : Fin d, 0 ≤ r m) (ι : Fin d → ℕ) :
    0 ≤ delaySum r ι := Finset.sum_nonneg fun m _ ↦ mul_nonneg (Nat.cast_nonneg _) (hr m)
/-- Decrementing coordinate `m` subtracts `r m` from `delaySum` when `0 < ι m`. -/
theorem delaySum_update_sub_one (r : Fin d → ℝ) {ι : Fin d → ℕ} {m : Fin d} (hm : 0 < ι m) :
    delaySum r (Function.update ι m (ι m - 1)) = delaySum r ι - r m := by
  classical
  have h1 := Finset.add_sum_erase Finset.univ
    (fun j : Fin d ↦ (Function.update ι m (ι m - 1) j : ℝ) * r j) (Finset.mem_univ m)
  have h2 := Finset.add_sum_erase Finset.univ (fun j : Fin d ↦ (ι j : ℝ) * r j) (Finset.mem_univ m)
  have h_eq : ∑ j ∈ Finset.univ.erase m, (Function.update ι m (ι m - 1) j : ℝ) * r j =
      ∑ j ∈ Finset.univ.erase m, (ι j : ℝ) * r j :=
    Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [delaySum_def, delaySum_def, ← h1, ← h2, h_eq, Function.update_self, Nat.cast_sub hm,
    Nat.cast_one]; ring
theorem delaySum_update_add_one (r : Fin d → ℝ) (ι : Fin d → ℕ) (m : Fin d) :
    delaySum r (Function.update ι m (ι m + 1)) = delaySum r ι + r m := by
  have h := delaySum_update_sub_one r (ι := Function.update ι m (ι m + 1)) (m := m) (by simp)
  rw [Function.update_self, Nat.add_sub_cancel, Function.update_idem, Function.update_eq_self] at h
  linarith
/-- Explicit finite box of multi-indices `ι : Fin d → ℕ` with `delaySum r ι ≤ bound`. -/
@[expose] noncomputable def delayBox (r : Fin d → ℝ) (bound : ℝ) : Finset (Fin d → ℕ) :=
  if 0 ≤ bound then (Fintype.piFinset fun m : Fin d ↦
    Finset.range (Nat.floor (bound / r m) + 1)).filter fun ι ↦ delaySum r ι ≤ bound else ∅
lemma delayBox_def (r : Fin d → ℝ) (bound : ℝ) : delayBox r bound = if 0 ≤ bound then
    (Fintype.piFinset fun m : Fin d ↦ Finset.range (Nat.floor (bound / r m) + 1)).filter
      fun ι ↦ delaySum r ι ≤ bound else ∅ := rfl
/-- When all delays are positive, `ι ∈ delayBox r bound ↔ delaySum r ι ≤ bound`. -/
theorem mem_delayBox_iff {r : Fin d → ℝ} (hr : ∀ m : Fin d, 0 < r m) {bound : ℝ}
    {ι : Fin d → ℕ} : ι ∈ delayBox r bound ↔ delaySum r ι ≤ bound := by
  rw [delayBox_def]; constructor
  · intro h; split_ifs at h with hb
    · exact (Finset.mem_filter.mp h).2
    · exact absurd h (Finset.notMem_empty _)
  · intro hle; rw [ite_eq_left ((delaySum_nonneg (fun m ↦ (hr m).le) ι).trans hle),
      Finset.mem_filter]
    refine ⟨Fintype.mem_piFinset.mpr fun m ↦ Finset.mem_range.mpr ?_, hle⟩
    have hm_le := (Finset.single_le_sum (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hr j).le)
      (Finset.mem_univ m)).trans hle
    exact_mod_cast ((le_div_iff₀ (hr m)).mpr hm_le).trans_lt (Nat.lt_floor_add_one _)
/-- Monotonicity of `delayBox` in the upper bound when delays are nonnegative. -/
theorem delayBox_subset_of_le {r : Fin d → ℝ} (hr : ∀ m : Fin d, 0 ≤ r m) {b₁ b₂ : ℝ}
    (hb : b₁ ≤ b₂) : delayBox r b₁ ⊆ delayBox r b₂ := by
  intro ι hι; rw [delayBox_def] at hι ⊢; split_ifs at hι with hb1
  · rw [ite_eq_left (hb1.trans hb), Finset.mem_filter]; rw [Finset.mem_filter,
      Fintype.mem_piFinset] at hι
    refine ⟨Fintype.mem_piFinset.mpr fun m ↦ Finset.mem_range.mpr ?_, hι.2.trans hb⟩
    exact lt_of_lt_of_le (Finset.mem_range.mp (hι.1 m))
      (Nat.add_le_add_right (Nat.floor_mono (div_le_div_of_nonneg_right hb (hr m))) 1)
  · exact absurd hι (Finset.notMem_empty _)
@[simp, grind =] theorem delayBox_zero (r : Fin d → ℝ) : delayBox r 0 = {0} := by
  rw [delayBox_def, ite_eq_left le_rfl]; ext ι
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, zero_div, Nat.floor_zero,
    zero_add, Nat.lt_one_iff, Finset.mem_singleton]
  exact ⟨fun h ↦ funext fun m ↦ h.1 m, fun h ↦ h ▸ ⟨fun _ ↦ rfl, by simp⟩⟩
theorem delayBox_empty_of_neg (r : Fin d → ℝ) {bound : ℝ} (hb : bound < 0) :
    delayBox r bound = ∅ := by rw [delayBox_def, ite_eq_right (not_le.mpr hb)]
theorem sum_le_of_mem_delayBox {r : Fin d → ℝ} {bound : ℝ} {ι : Fin d → ℕ}
    (hι : ι ∈ delayBox r bound) : ∑ m : Fin d, ι m ≤ ∑ m : Fin d, Nat.floor (bound / r m) := by
  rw [delayBox_def] at hι; split_ifs at hι with hb
  · exact Finset.sum_le_sum fun m _ ↦ Nat.lt_succ_iff.mp
      (Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hι).1 m))
  · exact absurd hι (Finset.notMem_empty _)
theorem card_delayBox_le (r : Fin d → ℝ) (bound : ℝ) :
    (delayBox r bound).card ≤ ∏ m : Fin d, (Nat.floor (bound / r m) + 1) := by
  rw [delayBox_def]; split_ifs with hb
  · exact (Finset.card_filter_le _ _).trans_eq (by rw [Fintype.card_piFinset]; simp)
  · simp
/-- Cardinality bound for `delayBox r bound` as a power of the sum of coordinate floor bounds. -/
theorem card_delayBox_sum_le (r : Fin d → ℝ) (bound : ℝ) :
    (delayBox r bound).card ≤ (∑ m : Fin d, Nat.floor (bound / r m) + 1) ^ d := by
  refine (card_delayBox_le r bound).trans ?_
  simpa using (Finset.prod_le_prod (fun m _ ↦ Nat.add_le_add_right (Finset.single_le_sum
    (f := fun j : Fin d ↦ Nat.floor (bound / r j)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ m))
    1) : ∏ m : Fin d, _ ≤ ∏ _m : Fin d, _)
end DelayLattice

/-! ### 3. $\mu$-Neutral Multi-Delayed Mittag-Leffler Kernel Function -/

section KernelDef
variable {d : ℕ} {R : Type*}
/-- Single $(k, \iota)$ summand of $\mathcal{X}_\mu^{\alpha,\beta}(t,s)$. -/
@[expose] noncomputable def delayedMittagLefflerTerm [Ring R] [Module ℝ R] (A : Fin d → R) (B : R)
    (F : Fin d → R) (r : Fin d → ℝ) (μ : ℝ → ℝ) (α β t s : ℝ) (k : ℕ) (ι : Fin d → ℕ) : R :=
  if s + delaySum r ι ≤ t then
    ((μ t - μ (s + delaySum r ι)) ^ (k * α + β - 1) / Real.Gamma (k * α + β)) •
      delayedMatrixCoeff A B F (k + 1) ι else 0
lemma delayedMittagLefflerTerm_def [Ring R] [Module ℝ R] (A : Fin d → R) (B : R) (F : Fin d → R)
    (r : Fin d → ℝ) (μ : ℝ → ℝ) (α β t s : ℝ) (k : ℕ) (ι : Fin d → ℕ) :
    delayedMittagLefflerTerm A B F r μ α β t s k ι = if s + delaySum r ι ≤ t then
      ((μ t - μ (s + delaySum r ι)) ^ (k * α + β - 1) / Real.Gamma (k * α + β)) •
        delayedMatrixCoeff A B F (k + 1) ι else 0 := rfl
theorem delayedMittagLefflerTerm_eq_zero_of_lt [Ring R] [Module ℝ R] (A : Fin d → R) (B : R)
    (F : Fin d → R) (r : Fin d → ℝ) (μ : ℝ → ℝ) (α β : ℝ) {t s : ℝ} {k : ℕ} {ι : Fin d → ℕ}
    (h : t < s + delaySum r ι) : delayedMittagLefflerTerm A B F r μ α β t s k ι = 0 := by
  rw [delayedMittagLefflerTerm_def, ite_eq_right (not_le.mpr h)]
/-- The $\mu$-neutral multi-delayed perturbation of the two-parameter Mittag-Leffler matrix
function $\mathcal{X}_\mu^{\alpha,\beta}(t,s)$ (Eq. `(\ref{mainm})`), extended by `0` for
`t < 0` or `s < 0`. -/
@[expose] noncomputable def delayedMittagLeffler [NormedRing R] [NormedAlgebra ℝ R]
    (A : Fin d → R) (B : R) (F : Fin d → R) (r : Fin d → ℝ) (μ : ℝ → ℝ) (α β t s : ℝ) : R :=
  if 0 ≤ t ∧ 0 ≤ s then
    ∑' k : ℕ, ∑ ι ∈ delayBox r (t - s), delayedMittagLefflerTerm A B F r μ α β t s k ι else 0
lemma delayedMittagLeffler_def [NormedRing R] [NormedAlgebra ℝ R] (A : Fin d → R) (B : R)
    (F : Fin d → R) (r : Fin d → ℝ) (μ : ℝ → ℝ) (α β t s : ℝ) :
    delayedMittagLeffler A B F r μ α β t s = if 0 ≤ t ∧ 0 ≤ s then
      ∑' k : ℕ, ∑ ι ∈ delayBox r (t - s), delayedMittagLefflerTerm A B F r μ α β t s k ι else 0 :=
  rfl
end KernelDef
section KernelHelpers
variable {d : ℕ} {R : Type*} [NormedRing R]

private lemma gamma_nat_mul_add_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (k : ℕ) :
    0 < Real.Gamma ((k : ℝ) * α + β) := Real.Gamma_pos_of_pos (by positivity)
private lemma summable_pow_div_Gamma {α β R0 : ℝ} (hα : 0 < α) (hβ : 0 < β) (hR0 : 0 ≤ R0) :
    Summable fun k : ℕ ↦ R0 ^ k / Real.Gamma ((k : ℝ) * α + β) := by
  refine (Complex.summable_pow_div_norm_Gamma (α := (α : ℂ)) (by simpa using hα) (β : ℂ)
    hR0).congr fun k ↦ ?_
  rw [show (α : ℂ) * (k : ℕ) + (β : ℂ) = (((k : ℝ) * α + β : ℝ) : ℂ) by push_cast; ring,
    Complex.Gamma_ofReal, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (gamma_nat_mul_add_pos hα hβ k)]
private lemma rpow_add_mul_le_mul_pow {α β x y Δ : ℝ} (hα : 0 < α) (hx : 0 ≤ x)
    (hxy : x ≤ y) (hy_pos : 0 < y) (hy_Δ : y ≤ Δ) {k : ℕ} (hk : 0 ≤ (k : ℝ) * α + β - 1) :
    x ^ ((k : ℝ) * α + β - 1) ≤ y ^ (β - 1) * (Δ ^ α) ^ k :=
  ((Real.rpow_le_rpow hx hxy hk).trans_eq (by
    rw [show (k : ℝ) * α + β - 1 = (β - 1) + α * (k : ℝ) by ring, Real.rpow_add hy_pos,
      Real.rpow_mul hy_pos.le, Real.rpow_natCast])).trans <| mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.rpow_nonneg hy_pos.le _)
      (Real.rpow_le_rpow hy_pos.le hy_Δ hα.le) k) (Real.rpow_nonneg hy_pos.le _)
private noncomputable def mlK (B : R) (F : Fin d → R) (μ : ℝ → ℝ) (α β T : ℝ) : ℝ :=
  ∑' k : ℕ, (2 * (‖B‖ + ∑ m : Fin d, ‖F m‖) * (μ T - μ 0) ^ α) ^ k /
    Real.Gamma ((k : ℝ) * α + β)
private noncomputable def mlM0 (A : Fin d → R) (r : Fin d → ℝ) (T : ℝ) : ℝ :=
  ‖(1 : R)‖ * (2 * max 1 (∑ m : Fin d, ‖A m‖)) ^ (∑ m : Fin d, Nat.floor (T / r m))
private lemma mlK_nonneg (B : R) (F : Fin d → R) (μ : ℝ → ℝ) {α β T : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hΔ : 0 ≤ μ T - μ 0) : 0 ≤ mlK B F μ α β T :=
  have hb0 : 0 ≤ ‖B‖ + ∑ m : Fin d, ‖F m‖ :=
    add_nonneg (norm_nonneg B) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  tsum_nonneg fun k ↦ div_nonneg (pow_nonneg (by positivity) _) (gamma_nat_mul_add_pos hα hβ k).le
private lemma mlM0_nonneg (A : Fin d → R) (r : Fin d → ℝ) (T : ℝ) : 0 ≤ mlM0 A r T := by
  unfold mlM0; positivity
private lemma delayBox_delta_facts {r : Fin d → ℝ} (hr : ∀ m : Fin d, 0 < r m) {μ : ℝ → ℝ}
    {T s t : ℝ} (hT : 0 ≤ T) (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (hμ : MonotoneOn μ (Icc 0 T)) {ι : Fin d → ℕ} (hι : ι ∈ delayBox r (t - s)) :
    s + delaySum r ι ≤ t ∧ 0 ≤ μ t - μ (s + delaySum r ι) ∧
      μ t - μ (s + delaySum r ι) ≤ μ T - μ 0 ∧ μ t - μ (s + delaySum r ι) ≤ μ t - μ s ∧
      ∑ m : Fin d, ι m ≤ ∑ m : Fin d, Nat.floor (T / r m) := by
  have hle : s + delaySum r ι ≤ t := le_sub_iff_add_le'.mp ((mem_delayBox_iff hr).mp hι)
  have hm1 : s + delaySum r ι ∈ Icc 0 T :=
    ⟨add_nonneg hs (delaySum_nonneg (fun m ↦ (hr m).le) ι), hle.trans htT⟩
  exact ⟨hle, sub_nonneg.mpr (hμ hm1 ⟨hs.trans hst, htT⟩ hle),
    sub_le_sub (hμ ⟨hs.trans hst, htT⟩ (right_mem_Icc.mpr hT) htT)
      (hμ (left_mem_Icc.mpr hT) hm1 hm1.1),
    sub_le_sub_left (hμ ⟨hs, hst.trans htT⟩ hm1
      (le_add_of_nonneg_right (delaySum_nonneg (fun m ↦ (hr m).le) ι))) _,
    sum_le_of_mem_delayBox (delayBox_subset_of_le (fun m ↦ (hr m).le)
      (sub_le_self t hs |>.trans htT) hι)⟩
end KernelHelpers

section ConvergenceAndBounds

variable {d : ℕ} {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

private lemma norm_delayedMittagLefflerTerm_le_of_rpow {A : Fin d → R} {B : R}
    {F : Fin d → R} {r : Fin d → ℝ} {μ : ℝ → ℝ} {α β t s Δ P : ℝ} {k : ℕ} {ι : Fin d → ℕ}
    (hle : s + delaySum r ι ≤ t) (hδ_nn : 0 ≤ μ t - μ (s + delaySum r ι))
    (hG : 0 < Real.Gamma ((k : ℝ) * α + β)) (hP : 0 ≤ P) (hΔ : 0 ≤ Δ)
    (hpow : (μ t - μ (s + delaySum r ι)) ^ ((k : ℝ) * α + β - 1) ≤ P * (Δ ^ α) ^ k)
    {S : ℕ} (hS : ∑ m : Fin d, ι m ≤ S) :
    ‖delayedMittagLefflerTerm A B F r μ α β t s k ι‖ ≤
      (‖(1 : R)‖ * (2 * max 1 (∑ m : Fin d, ‖A m‖)) ^ S * P) *
        ((2 * (‖B‖ + ∑ m : Fin d, ‖F m‖) * Δ ^ α) ^ k / Real.Gamma ((k : ℝ) * α + β)) := by
  have hb0 : 0 ≤ ‖B‖ + ∑ m : Fin d, ‖F m‖ :=
    add_nonneg (norm_nonneg B) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hpow_A : (2 * max 1 (∑ m : Fin d, ‖A m‖)) ^ (∑ m : Fin d, ι m) ≤
      (2 * max 1 (∑ m : Fin d, ‖A m‖)) ^ S :=
    pow_le_pow_right₀ (by have := le_max_left 1 (∑ m : Fin d, ‖A m‖); linarith) hS
  have hcoeff : ‖delayedMatrixCoeff A B F (k + 1) ι‖ ≤ ‖(1 : R)‖ *
      (2 * max 1 (∑ m : Fin d, ‖A m‖)) ^ S * (2 * (‖B‖ + ∑ m : Fin d, ‖F m‖)) ^ k :=
    (norm_delayedMatrixCoeff_le_two_pow_mul_norm_one A B F k ι).trans (by gcongr)
  rw [delayedMittagLefflerTerm_def, ite_eq_left hle, norm_smul, Real.norm_eq_abs, abs_div,
    abs_of_nonneg (Real.rpow_nonneg hδ_nn _), abs_of_pos hG]
  exact ((mul_le_mul (div_le_div_of_nonneg_right hpow hG.le) hcoeff (norm_nonneg _)
    (div_nonneg (mul_nonneg hP (pow_nonneg (Real.rpow_nonneg hΔ _) _)) hG.le))).trans_eq <| by
      rw [show (2 * (‖B‖ + ∑ m : Fin d, ‖F m‖) * Δ ^ α) ^ k =
        (2 * (‖B‖ + ∑ m : Fin d, ‖F m‖)) ^ k * (Δ ^ α) ^ k from mul_pow _ _ _]; ring
/-- For fixed multi-index `ι`, `k ↦ ‖delayedMittagLefflerTerm ... k ι‖` is summable. -/
theorem summable_norm_delayedMittagLefflerTerm_coord (A : Fin d → R) (B : R) (F : Fin d → R)
    {r : Fin d → ℝ} (hr : ∀ m : Fin d, 0 ≤ r m) {μ : ℝ → ℝ} {α β t s : ℝ} (hα : 0 < α)
    (ht : 0 ≤ t) (hs : 0 ≤ s) (hμ : MonotoneOn μ (Icc 0 (max t s))) (ι : Fin d → ℕ) :
    Summable fun k : ℕ ↦ ‖delayedMittagLefflerTerm A B F r μ α β t s k ι‖ := by
  by_cases hle : s + delaySum r ι ≤ t
  · have hδ_nn : 0 ≤ μ t - μ (s + delaySum r ι) := sub_nonneg.mpr <| hμ
      ⟨add_nonneg hs (delaySum_nonneg hr ι), le_trans hle (le_max_left t s)⟩
      ⟨ht, le_max_left t s⟩ hle
    let Δ := max 1 (μ t - μ (s + delaySum r ι))
    have hΔ_pos : 0 < Δ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    obtain ⟨K, hK⟩ := exists_nat_gt ((1 - β) / α)
    have hk_exp : ∀ k : ℕ, 0 < ((k + K : ℕ) : ℝ) * α + β - 1 := fun k ↦ by
      have h2 := (div_lt_iff₀ hα).mp hK
      have h3 : (K : ℝ) ≤ (k + K : ℕ) := by exact_mod_cast Nat.le_add_left K k
      nlinarith
    rw [← summable_nat_add_iff K]
    let C0 := ‖(1 : R)‖ * (2 * max 1 (∑ m : Fin d, ‖A m‖)) ^ (∑ m : Fin d, ι m) * Δ ^ (β - 1)
    let R0 := 2 * (‖B‖ + ∑ m : Fin d, ‖F m‖) * Δ ^ α
    have hb0 : 0 ≤ ‖B‖ + ∑ m : Fin d, ‖F m‖ :=
      add_nonneg (norm_nonneg B) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    have hbase := ((Complex.summable_pow_div_norm_Gamma (α := (α : ℂ)) (by simpa using hα)
      (β : ℂ) (R := R0) (by positivity)).comp_injective (add_left_injective K)).mul_left C0
    have htail : Summable fun k : ℕ ↦
        C0 * (R0 ^ (k + K) / Real.Gamma (((k + K : ℕ) : ℝ) * α + β)) := hbase.congr fun k ↦ by
      dsimp only [Function.comp_apply]
      rw [show (α : ℂ) * ((k + K : ℕ) : ℂ) + (β : ℂ) =
          ((((k + K : ℕ) : ℝ) * α + β : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal,
        Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.Gamma_pos_of_pos (by linarith [hk_exp k]))]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) htail
    exact norm_delayedMittagLefflerTerm_le_of_rpow hle hδ_nn
      (Real.Gamma_pos_of_pos (by linarith [hk_exp k])) (Real.rpow_nonneg hΔ_pos.le _) hΔ_pos.le
      (rpow_add_mul_le_mul_pow hα hδ_nn (le_max_right 1 _) hΔ_pos le_rfl (hk_exp k).le) le_rfl
  · simp only [delayedMittagLefflerTerm_def, ite_eq_right hle, norm_zero]; exact summable_zero
/-- Absolute summability of `delayedMittagLefflerTerm` over `(k, ι) : ℕ × (Fin d → ℕ)`. -/
theorem summable_delayedMittagLefflerTerm (A : Fin d → R) (B : R) (F : Fin d → R)
    {r : Fin d → ℝ} (hr : ∀ m : Fin d, 0 < r m) {μ : ℝ → ℝ} {α β t s : ℝ} (hα : 0 < α)
    (ht : 0 ≤ t) (hs : 0 ≤ s) (hμ : MonotoneOn μ (Icc 0 (max t s))) :
    Summable fun p : ℕ × (Fin d → ℕ) ↦
      ‖delayedMittagLefflerTerm A B F r μ α β t s p.1 p.2‖ := by
  rw [← (Equiv.prodComm (Fin d → ℕ) ℕ).summable_iff]
  dsimp only [Function.comp_def, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  rw [summable_prod_of_nonneg fun _ ↦ norm_nonneg _]
  refine ⟨summable_norm_delayedMittagLefflerTerm_coord A B F (fun m ↦ (hr m).le) hα ht hs hμ, ?_⟩
  refine summable_of_ne_finset_zero (s := delayBox r (t - s)) fun ι hι ↦ ?_
  have hnot : ¬ s + delaySum r ι ≤ t :=
    fun hle ↦ hι ((mem_delayBox_iff hr).mpr (le_sub_iff_add_le'.mpr hle))
  simp [delayedMittagLefflerTerm_eq_zero_of_lt A B F r μ α β (not_le.mp hnot)]
/-- Summability of the defining $k$-series of `delayedMittagLeffler` in a complete normed algebra
`R`. -/
theorem summable_delayedMittagLeffler_sum [CompleteSpace R] (A : Fin d → R) (B : R) (F : Fin d → R)
    {r : Fin d → ℝ} (hr : ∀ m : Fin d, 0 ≤ r m) {μ : ℝ → ℝ} {α β t s : ℝ} (hα : 0 < α)
    (ht : 0 ≤ t) (hs : 0 ≤ s) (hμ : MonotoneOn μ (Icc 0 (max t s))) :
    Summable fun k : ℕ ↦ ∑ ι ∈ delayBox r (t - s),
      delayedMittagLefflerTerm A B F r μ α β t s k ι :=
  Summable.of_norm_bounded (summable_sum (s := delayBox r (t - s))
    (f := fun ι k ↦ ‖delayedMittagLefflerTerm A B F r μ α β t s k ι‖) fun ι _ ↦
      summable_norm_delayedMittagLefflerTerm_coord A B F hr hα ht hs hμ ι) fun _ ↦ norm_sum_le _ _
/-- Swapping the outer `k`-sum and inner finite `delayBox` sum in `delayedMittagLeffler`. -/
theorem delayedMittagLeffler_eq_tsum_sum [CompleteSpace R] (A : Fin d → R) (B : R) (F : Fin d → R)
    {r : Fin d → ℝ} (hr : ∀ m : Fin d, 0 ≤ r m) {μ : ℝ → ℝ} {α β t s : ℝ} (hα : 0 < α)
    (ht : 0 ≤ t) (hs : 0 ≤ s) (hμ : MonotoneOn μ (Icc 0 (max t s))) :
    delayedMittagLeffler A B F r μ α β t s =
      ∑ ι ∈ delayBox r (t - s), ∑' k : ℕ, delayedMittagLefflerTerm A B F r μ α β t s k ι := by
  rw [delayedMittagLeffler_def, ite_eq_left ⟨ht, hs⟩]
  exact Summable.tsum_finsetSum fun ι _ ↦
    (summable_norm_delayedMittagLefflerTerm_coord A B F hr hα ht hs hμ ι).of_norm
@[simp] theorem delayedMittagLeffler_of_neg_left (A : Fin d → R) (B : R) (F : Fin d → R)
    (r : Fin d → ℝ) (μ : ℝ → ℝ) (α β : ℝ) {t : ℝ} (ht : t < 0) (s : ℝ) :
    delayedMittagLeffler A B F r μ α β t s = 0 := by
  rw [delayedMittagLeffler_def, ite_eq_right (fun h ↦ not_le.mpr ht h.1)]
@[simp] theorem delayedMittagLeffler_of_neg_right (A : Fin d → R) (B : R) (F : Fin d → R)
    (r : Fin d → ℝ) (μ : ℝ → ℝ) (α β t : ℝ) {s : ℝ} (hs : s < 0) :
    delayedMittagLeffler A B F r μ α β t s = 0 := by
  rw [delayedMittagLeffler_def, ite_eq_right (fun h ↦ not_le.mpr hs h.2)]
theorem delayedMittagLeffler_of_lt (A : Fin d → R) (B : R) (F : Fin d → R)
    (r : Fin d → ℝ) (μ : ℝ → ℝ) (α β : ℝ) {t s : ℝ} (hts : t < s) :
    delayedMittagLeffler A B F r μ α β t s = 0 := by
  rw [delayedMittagLeffler_def]; split_ifs
  · rw [delayBox_empty_of_neg r (sub_neg.mpr hts)]; simp
  · rfl
/-- Initial identity $\mathcal{X}_\mu^{\alpha, 1}(0, 0) = 1$ for $\alpha > 0$. -/
theorem delayedMittagLeffler_zero_zero (A : Fin d → R) (B : R) (F : Fin d → R)
    (r : Fin d → ℝ) (μ : ℝ → ℝ) {α : ℝ} (hα : 0 < α) :
    delayedMittagLeffler A B F r μ α 1 0 0 = 1 := by
  rw [delayedMittagLeffler_def, ite_eq_left ⟨le_rfl, le_rfl⟩, sub_self, delayBox_zero]
  simp only [Finset.sum_singleton, delayedMittagLefflerTerm_def, delaySum_zero, add_zero, le_rfl,
    ↓reduceIte, sub_self]
  refine (tsum_eq_single 0 fun k hk ↦ ?_).trans (by simp)
  have hpos : 0 < (k : ℝ) * α := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)) hα
  rw [show (k : ℝ) * α + 1 - 1 = (k : ℝ) * α by ring, Real.zero_rpow hpos.ne', zero_div, zero_smul]
/-- Causal vanishing $\mathcal{X}_\mu^{\alpha, 1}(0, s) = 0$ for $s > 0$. -/
theorem delayedMittagLeffler_zero_pos (A : Fin d → R) (B : R) (F : Fin d → R)
    (r : Fin d → ℝ) (μ : ℝ → ℝ) (α : ℝ) {s : ℝ} (hs : 0 < s) :
    delayedMittagLeffler A B F r μ α 1 0 s = 0 := delayedMittagLeffler_of_lt A B F r μ α 1 hs
/-- Enlarging `delayBox r (t - s)` to any `delayBox r M` with `t - s ≤ M`. -/
theorem delayedMittagLeffler_eq_tsum_delayBox_of_le (A : Fin d → R) (B : R) (F : Fin d → R)
    {r : Fin d → ℝ} (hr : ∀ m : Fin d, 0 < r m) (μ : ℝ → ℝ) (α β : ℝ) {t s M : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) (hM : t - s ≤ M) :
    delayedMittagLeffler A B F r μ α β t s =
      ∑' k : ℕ, ∑ ι ∈ delayBox r M, delayedMittagLefflerTerm A B F r μ α β t s k ι := by
  rw [delayedMittagLeffler_def, ite_eq_left ⟨ht, hs⟩]; congr 1; ext k
  exact Finset.sum_subset (delayBox_subset_of_le (fun m ↦ (hr m).le) hM) fun ι _ hnot ↦
    delayedMittagLefflerTerm_eq_zero_of_lt A B F r μ α β
      (by have h1 := (mem_delayBox_iff hr).not.mp hnot; linarith)
/-- Translation symmetry of `delayedMittagLeffler` for affine scales $\mu(x) = c x + c_0$. -/
theorem delayedMittagLeffler_affine_shift (A : Fin d → R) (B : R) (F : Fin d → R)
    (r : Fin d → ℝ) (c c₀ α β : ℝ) {t s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) :
    delayedMittagLeffler A B F r (fun x ↦ c * x + c₀) α β t (s + h) =
      delayedMittagLeffler A B F r (fun x ↦ c * x + c₀) α β (t - h) s := by
  rcases lt_or_ge t h with hth | hht
  · rw [delayedMittagLeffler_of_lt A B F r _ α β (lt_of_lt_of_le hth (le_add_of_nonneg_left hs)),
      delayedMittagLeffler_of_neg_left A B F r _ α β (sub_neg.mpr hth)]
  · rw [delayedMittagLeffler_def, ite_eq_left ⟨hh.trans hht, add_nonneg hs hh⟩,
      delayedMittagLeffler_def, ite_eq_left ⟨sub_nonneg.mpr hht, hs⟩,
      show t - (s + h) = (t - h) - s by ring]
    congr 1; ext k; refine Finset.sum_congr rfl fun ι _ ↦ ?_
    simp only [delayedMittagLefflerTerm_def, show s + h + delaySum r ι ≤ t ↔
      s + delaySum r ι ≤ t - h by constructor <;> intro <;> linarith]
    split_ifs
    · congr 3; ring
    · rfl
/-- Translation symmetry for the identity scale `μ = id`. -/
theorem delayedMittagLeffler_id_shift (A : Fin d → R) (B : R) (F : Fin d → R)
    (r : Fin d → ℝ) (α β : ℝ) {t s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) :
    delayedMittagLeffler A B F r id α β t (s + h) =
      delayedMittagLeffler A B F r id α β (t - h) s := by
  rw [show (id : ℝ → ℝ) = fun x ↦ 1 * x + 0 from funext fun x ↦ by simp]
  exact delayedMittagLeffler_affine_shift A B F r 1 0 α β hs hh
private lemma norm_delayedMittagLeffler_le_sum_tsum (A : Fin d → R) (B : R) (F : Fin d → R)
    {r : Fin d → ℝ} (hr : ∀ m : Fin d, 0 ≤ r m) {μ : ℝ → ℝ} {α β t s : ℝ}
    (hα : 0 < α) (ht : 0 ≤ t) (hs : 0 ≤ s) (hμ : MonotoneOn μ (Icc 0 (max t s))) :
    ‖delayedMittagLeffler A B F r μ α β t s‖ ≤
      ∑ ι ∈ delayBox r (t - s), ∑' k : ℕ, ‖delayedMittagLefflerTerm A B F r μ α β t s k ι‖ := by
  have hcoord := summable_norm_delayedMittagLefflerTerm_coord A B F hr hα ht hs hμ (β := β)
  have hsum_k := summable_sum (s := delayBox r (t - s))
    (f := fun ι k ↦ ‖delayedMittagLefflerTerm A B F r μ α β t s k ι‖) fun ι _ ↦ hcoord ι
  rw [delayedMittagLeffler_def, ite_eq_left ⟨ht, hs⟩]
  exact (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun _ ↦ norm_sum_le _ _) hsum_k)).trans <| (Summable.tsum_le_tsum (fun _ ↦ norm_sum_le _ _)
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_sum_le _ _) hsum_k)
    hsum_k).trans_eq (Summable.tsum_finsetSum fun ι _ ↦ hcoord ι)
private lemma tsum_delayedMittagLefflerTerm_zero_delta (A : Fin d → R) (B : R) (F : Fin d → R)
    {r : Fin d → ℝ} {μ : ℝ → ℝ} {α β t s T : ℝ} (hα : 0 < α) (hβ : 0 < β) {ι : Fin d → ℕ}
    (hle : s + delaySum r ι ≤ t) (hδ : μ t - μ (s + delaySum r ι) = 0)
    (hS : ∑ m : Fin d, ι m ≤ ∑ m : Fin d, Nat.floor (T / r m)) :
    ∑' k : ℕ, ‖delayedMittagLefflerTerm A B F r μ α β t s k ι‖ ≤
      mlM0 A r T * (max 1 (2 * (‖B‖ + ∑ m : Fin d, ‖F m‖))) ^ Nat.floor (1 / α) := by
  let b := ‖B‖ + ∑ m : Fin d, ‖F m‖
  have hb0 : 0 ≤ b := add_nonneg (norm_nonneg B) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hzero : ∀ k : ℕ, (k : ℝ) * α + β ≠ 1 →
      ‖delayedMittagLefflerTerm A B F r μ α β t s k ι‖ = 0 := fun k hexp ↦ by
    rw [delayedMittagLefflerTerm_def, ite_eq_left hle, hδ,
      Real.zero_rpow (sub_ne_zero.mpr hexp), zero_div, zero_smul, norm_zero]
  by_cases hex : ∃ k₀ : ℕ, (k₀ : ℝ) * α + β = 1
  · obtain ⟨k₀, hk₀⟩ := hex
    rw [tsum_eq_single k₀ fun k hk ↦ hzero k fun h ↦
      hk (Nat.cast_injective (mul_right_cancel₀ hα.ne' (by linarith)))]
    rw [delayedMittagLefflerTerm_def, ite_eq_left hle, hδ, norm_smul, Real.norm_eq_abs,
      show (k₀ : ℝ) * α + β - 1 = 0 by linarith, Real.rpow_zero, hk₀, Real.Gamma_one, div_one,
      abs_one, one_mul]
    have hpow_A : (2 * max 1 (∑ m : Fin d, ‖A m‖)) ^ (∑ m : Fin d, ι m) ≤
        (2 * max 1 (∑ m : Fin d, ‖A m‖)) ^ (∑ m : Fin d, Nat.floor (T / r m)) :=
      pow_le_pow_right₀ (by have := le_max_left 1 (∑ m : Fin d, ‖A m‖); linarith) hS
    have hb_le : (2 * b) ^ k₀ ≤ (max 1 (2 * b)) ^ Nat.floor (1 / α) :=
      (pow_le_pow_left₀ (by positivity) (le_max_right 1 _) k₀).trans (pow_le_pow_right₀
        (le_max_left 1 _) (Nat.le_floor <| (le_div_iff₀ hα).mpr (by linarith)))
    exact (norm_delayedMatrixCoeff_le_two_pow_mul_norm_one A B F k₀ ι).trans
      (by unfold mlM0; gcongr)
  · simp_rw [show ∀ k : ℕ, ‖delayedMittagLefflerTerm A B F r μ α β t s k ι‖ = 0 from
      fun k ↦ hzero k fun h ↦ hex ⟨k, h⟩, tsum_zero]
    exact mul_nonneg (mlM0_nonneg A r T) (by positivity)
private lemma tsum_norm_delayedMittagLefflerTerm_le_of_rpow (A : Fin d → R) (B : R) (F : Fin d → R)
    {r : Fin d → ℝ} {μ : ℝ → ℝ} {α β T t s P : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hΔ : 0 ≤ μ T - μ 0) (hP : 0 ≤ P) {ι : Fin d → ℕ} (hle : s + delaySum r ι ≤ t)
    (hδ_nn : 0 ≤ μ t - μ (s + delaySum r ι))
    (hcoord : Summable fun k : ℕ ↦ ‖delayedMittagLefflerTerm A B F r μ α β t s k ι‖)
    (hpow : ∀ k : ℕ, (μ t - μ (s + delaySum r ι)) ^ ((k : ℝ) * α + β - 1) ≤
      P * ((μ T - μ 0) ^ α) ^ k)
    (hS : ∑ m : Fin d, ι m ≤ ∑ m : Fin d, Nat.floor (T / r m)) :
    ∑' k : ℕ, ‖delayedMittagLefflerTerm A B F r μ α β t s k ι‖ ≤
      (mlM0 A r T * mlK B F μ α β T) * P := by
  have hb0 : 0 ≤ ‖B‖ + ∑ m : Fin d, ‖F m‖ :=
    add_nonneg (norm_nonneg B) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hsum := (summable_pow_div_Gamma (R0 := 2 * (‖B‖ + ∑ m : Fin d, ‖F m‖) *
    (μ T - μ 0) ^ α) hα hβ (by positivity)).mul_left (mlM0 A r T * P)
  refine (hcoord.tsum_le_tsum (fun k ↦ norm_delayedMittagLefflerTerm_le_of_rpow hle hδ_nn
    (gamma_nat_mul_add_pos hα hβ k) hP hΔ (hpow k) hS) hsum).trans_eq ?_
  rw [tsum_mul_left]; unfold mlM0 mlK; ring
/-- Uniform norm estimate on $0 \le s \le t \le T$ valid for all $\alpha, \beta > 0$. -/
theorem norm_delayedMittagLeffler_le (A : Fin d → R) (B : R) (F : Fin d → R)
    {r : Fin d → ℝ} (hr : ∀ m : Fin d, 0 < r m) {μ : ℝ → ℝ} {α β T : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hT : 0 ≤ T) (hμ : MonotoneOn μ (Icc 0 T)) :
    ∃ C ≥ 0, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      ‖delayedMittagLeffler A B F r μ α β t s‖ ≤ C * ∑ ι ∈ delayBox r (t - s),
        if 0 < μ t - μ (s + delaySum r ι) then (μ t - μ (s + delaySum r ι)) ^ (β - 1) else 1 := by
  have hΔ : 0 ≤ μ T - μ 0 := sub_nonneg.mpr (hμ (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT)
  let C₁ := mlM0 A r T * mlK B F μ α β T
  let C₂ := mlM0 A r T * (max 1 (2 * (‖B‖ + ∑ m : Fin d, ‖F m‖))) ^ Nat.floor (1 / α)
  have hC₁ : 0 ≤ C₁ := mul_nonneg (mlM0_nonneg A r T) (mlK_nonneg B F μ hα hβ hΔ)
  have hC₂ : 0 ≤ C₂ := mul_nonneg (mlM0_nonneg A r T) (by positivity)
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun s t hs hst htT ↦ ?_⟩
  have hμ_ts := hμ.mono (Icc_subset_Icc_right (max_le htT (hst.trans htT)))
  refine (norm_delayedMittagLeffler_le_sum_tsum A B F (fun m ↦ (hr m).le) hα (hs.trans hst) hs
    hμ_ts).trans ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ι hι ↦ ?_
  obtain ⟨h_le, hδ_nn, hδ_le_Δ, _, hS_ι⟩ := delayBox_delta_facts hr hT hs hst htT hμ hι
  have hcoord := summable_norm_delayedMittagLefflerTerm_coord A B F (fun m ↦ (hr m).le) hα
    (hs.trans hst) hs hμ_ts (β := β) ι
  split_ifs with hδ_pos
  · have hpow : ∀ k : ℕ, (μ t - μ (s + delaySum r ι)) ^ ((k : ℝ) * α + β - 1) ≤
        (μ t - μ (s + delaySum r ι)) ^ (β - 1) * ((μ T - μ 0) ^ α) ^ k := fun k ↦ by
      rw [show (k : ℝ) * α + β - 1 = (β - 1) + α * (k : ℝ) by ring, Real.rpow_add hδ_pos,
        Real.rpow_mul hδ_pos.le, Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg hδ_pos.le _)
        (Real.rpow_le_rpow hδ_pos.le hδ_le_Δ hα.le) k) (Real.rpow_nonneg hδ_pos.le _)
    exact (tsum_norm_delayedMittagLefflerTerm_le_of_rpow A B F hα hβ hΔ
      (Real.rpow_nonneg hδ_pos.le _) h_le hδ_nn hcoord hpow hS_ι).trans <| by
      rw [add_mul]; exact le_add_of_nonneg_right (mul_nonneg hC₂ (Real.rpow_nonneg hδ_nn _))
  · rw [mul_one]; exact (tsum_delayedMittagLefflerTerm_zero_delta A B F hα hβ h_le
      (le_antisymm (not_lt.mp hδ_pos) hδ_nn) hS_ι).trans (le_add_of_nonneg_left hC₁)
/-- When `1 ≤ β`, `‖delayedMittagLeffler A B F r μ α β t s‖ ≤ C * (μ t - μ s) ^ (β - 1)`
uniformly for `0 ≤ s ≤ t ≤ T`. -/
theorem norm_delayedMittagLeffler_le_of_one_le (A : Fin d → R) (B : R) (F : Fin d → R)
    {r : Fin d → ℝ} (hr : ∀ m : Fin d, 0 < r m) {μ : ℝ → ℝ} {α β T : ℝ}
    (hα : 0 < α) (hβ : 1 ≤ β) (hT : 0 ≤ T) (hμ : MonotoneOn μ (Icc 0 T)) :
    ∃ C ≥ 0, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      ‖delayedMittagLeffler A B F r μ α β t s‖ ≤ C * (μ t - μ s) ^ (β - 1) := by
  have hΔ : 0 ≤ μ T - μ 0 := sub_nonneg.mpr (hμ (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT)
  have hK := mlK_nonneg B F μ hα (by linarith : 0 < β) hΔ
  refine ⟨mlM0 A r T * mlK B F μ α β T * ((delayBox r T).card : ℝ),
    mul_nonneg (mul_nonneg (mlM0_nonneg A r T) hK) (Nat.cast_nonneg _), fun s t hs hst htT ↦ ?_⟩
  have hμ_ts := hμ.mono (Icc_subset_Icc_right (max_le htT (hst.trans htT)))
  have hts_nn : 0 ≤ μ t - μ s := sub_nonneg.mpr (hμ ⟨hs, hst.trans htT⟩ ⟨hs.trans hst, htT⟩ hst)
  have hts_le_Δ : μ t - μ s ≤ μ T - μ 0 := sub_le_sub (hμ ⟨hs.trans hst, htT⟩
    (right_mem_Icc.mpr hT) htT) (hμ (left_mem_Icc.mpr hT) ⟨hs, hst.trans htT⟩ hs)
  have hcard : ((delayBox r (t - s)).card : ℝ) ≤ ((delayBox r T).card : ℝ) := by
    exact_mod_cast Finset.card_le_card
      (delayBox_subset_of_le (fun m ↦ (hr m).le) (sub_le_self t hs |>.trans htT))
  refine (norm_delayedMittagLeffler_le_sum_tsum A B F (fun m ↦ (hr m).le) hα (hs.trans hst) hs
    hμ_ts).trans ?_
  have hterm_all : ∀ ι ∈ delayBox r (t - s),
      ∑' k : ℕ, ‖delayedMittagLefflerTerm A B F r μ α β t s k ι‖ ≤
        (mlM0 A r T * mlK B F μ α β T) * (μ t - μ s) ^ (β - 1) := fun ι hι ↦ by
    obtain ⟨h_le, hδ_nn, _, hδ_le_ts, hS_ι⟩ := delayBox_delta_facts hr hT hs hst htT hμ hι
    have hpow : ∀ k : ℕ, (μ t - μ (s + delaySum r ι)) ^ ((k : ℝ) * α + β - 1) ≤
        (μ t - μ s) ^ (β - 1) * ((μ T - μ 0) ^ α) ^ k := fun k ↦ by
      have hk_nn : 0 ≤ (k : ℝ) * α := by positivity
      rcases hts_nn.eq_or_lt with h0 | hpos
      · refine (Real.rpow_le_rpow hδ_nn hδ_le_ts (by linarith)).trans ?_; rw [← h0]; cases k with
        | zero => simp
        | succ k =>
          have hpos_k : 0 < ((k + 1 : ℕ) : ℝ) * α := by positivity
          rw [Real.zero_rpow (by linarith : ((k + 1 : ℕ) : ℝ) * α + β - 1 ≠ 0)]
          exact mul_nonneg (Real.rpow_nonneg le_rfl _) (pow_nonneg (by positivity) _)
      · exact rpow_add_mul_le_mul_pow hα hδ_nn hδ_le_ts hpos hts_le_Δ (by linarith)
    exact tsum_norm_delayedMittagLefflerTerm_le_of_rpow A B F hα (by linarith) hΔ
      (Real.rpow_nonneg hts_nn _) h_le hδ_nn (summable_norm_delayedMittagLefflerTerm_coord A B F
        (fun m ↦ (hr m).le) hα (hs.trans hst) hs hμ_ts (β := β) ι) hpow hS_ι
  have hnn : 0 ≤ (mlM0 A r T * mlK B F μ α β T) * (μ t - μ s) ^ (β - 1) :=
    mul_nonneg (mul_nonneg (mlM0_nonneg A r T) hK) (Real.rpow_nonneg hts_nn _)
  exact (Finset.sum_le_sum hterm_all).trans <| by
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hcard hnn).trans_eq (by ring)
/-- Uniform norm bound on `‖delayedMittagLeffler A B F r μ α 1 t s‖` for `0 ≤ s ≤ t ≤ T`. -/
theorem norm_delayedMittagLeffler_one_le (A : Fin d → R) (B : R) (F : Fin d → R)
    {r : Fin d → ℝ} (hr : ∀ m : Fin d, 0 < r m) {μ : ℝ → ℝ} {α T : ℝ}
    (hα : 0 < α) (hT : 0 ≤ T) (hμ : MonotoneOn μ (Icc 0 T)) :
    ∃ C ≥ 0, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      ‖delayedMittagLeffler A B F r μ α 1 t s‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := norm_delayedMittagLeffler_le_of_one_le A B F hr hα le_rfl hT hμ
  exact ⟨C, hC, fun s t hs hst htT ↦ by simpa using hbound s t hs hst htT⟩
end ConvergenceAndBounds

/-! ### 4. Remark 3 Specializations and Matrix Operator Bridge -/

section Specializations
variable {d : ℕ} {R : Type*}
/-- Reduction of `delayedMatrixCoeff` when `A = 0` and `F = 0`. -/
theorem delayedMatrixCoeff_zero_delays [Ring R] (B : R) (k : ℕ) (ι : Fin d → ℕ) :
    delayedMatrixCoeff (0 : Fin d → R) B (0 : Fin d → R) (k + 1) ι =
      if ι = 0 then B ^ k else 0 := by
  induction k generalizing ι with
  | zero => rw [delayedMatrixCoeff_zero_left_one, pow_zero]
  | succ k ih =>
    rw [delayedMatrixCoeff_zero_left_succ]
    simp only [Pi.zero_apply, zero_mul, ite_self, Finset.sum_const_zero, add_zero, ih]
    split_ifs <;> simp [pow_succ']
/-- Remark 3 (zero-delay case) in an arbitrary normed algebra. -/
theorem delayedMittagLeffler_zero_delays [NormedRing R] [NormedAlgebra ℝ R]
    (B : R) (r : Fin d → ℝ) (α β : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    delayedMittagLeffler (0 : Fin d → R) B (0 : Fin d → R) r id α β t 0 =
      ∑' k : ℕ, (t ^ (k * α + β - 1) / Real.Gamma (k * α + β)) • B ^ k := by
  rw [delayedMittagLeffler_def, ite_eq_left ⟨ht, le_rfl⟩, sub_zero]; congr 1; ext k
  have h0_mem : (0 : Fin d → ℕ) ∈ delayBox r t := by
    rw [delayBox_def, ite_eq_left ht, Finset.mem_filter]
    exact ⟨Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_range.mpr (Nat.succ_pos _), by simpa⟩
  rw [Finset.sum_eq_single 0]
  · simp [delayedMittagLefflerTerm_def, ht, delayedMatrixCoeff_zero_delays]
  · intro ι _ hι; simp [delayedMittagLefflerTerm_def, delayedMatrixCoeff_zero_delays, hι]
  · intro h0; exact absurd h0_mem h0
/-- Remark 3 (real scalar zero-delay case): for `R = ℝ` and `t > 0`, `delayedMittagLeffler`
equals `t ^ (β - 1) * Real.mittagLeffler α β (B * t ^ α)`. -/
theorem delayedMittagLeffler_zero_delays_real (B : ℝ) (r : Fin d → ℝ) {α β t : ℝ}
    (hα : 0 < α) (ht : 0 < t) :
    delayedMittagLeffler (0 : Fin d → ℝ) B (0 : Fin d → ℝ) r id α β t 0 =
      t ^ (β - 1) * Real.mittagLeffler α β (B * t ^ α) := by
  rw [delayedMittagLeffler_zero_delays B r α β ht.le,
    ← ((Real.hasSum_mittagLeffler hα β (B * t ^ α)).mul_left (t ^ (β - 1))).tsum_eq]
  congr 1; ext k
  rw [smul_eq_mul, mul_pow, ← Real.rpow_natCast (t ^ α), ← Real.rpow_mul ht.le,
    show t ^ ((k : ℝ) * α + β - 1) = t ^ (β - 1) * t ^ (α * (k : ℝ)) by
      rw [← Real.rpow_add ht]; congr 1; ring,
    show α * (k : ℝ) + β = (k : ℝ) * α + β by ring]; ring
/-- Remark 3 (non-neutral case): when `A = 0`, `delayedMittagLeffler` coincides with the
non-neutral multi-delayed Mittag-Leffler series using `paperLiteralCoeff 0 B F`. -/
theorem delayedMittagLeffler_non_neutral [NormedRing R] [NormedAlgebra ℝ R]
    (B : R) (F : Fin d → R) (r : Fin d → ℝ) (μ : ℝ → ℝ) (α β t s : ℝ) :
    delayedMittagLeffler (0 : Fin d → R) B F r μ α β t s =
      if 0 ≤ t ∧ 0 ≤ s then
        ∑' k : ℕ, ∑ ι ∈ delayBox r (t - s),
          if s + delaySum r ι ≤ t then
            ((μ t - μ (s + delaySum r ι)) ^ (k * α + β - 1) / Real.Gamma (k * α + β)) •
              paperLiteralCoeff 0 B F (k + 1) ι
          else 0
      else 0 := by
  rw [delayedMittagLeffler_def]; simp only [delayedMittagLefflerTerm_def,
    paperLiteralCoeff_zero_left_eq]
end Specializations
section MatrixBridge
/-- Algebra embedding of square real matrices into continuous linear endomorphisms of
`Fin n → ℝ`. -/
@[expose] noncomputable def matrixOp {n : ℕ} :
    Matrix (Fin n) (Fin n) ℝ →ₐ[ℝ] ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) where
  toFun M := ContinuousLinearMap.mk (Matrix.mulVecLin M)
    (Matrix.mulVecLin M).continuous_of_finiteDimensional
  map_one' := by ext v; simp [Matrix.mulVecLin_one]
  map_mul' A B := by ext v; simp [Matrix.mulVecLin_mul]
  map_zero' := by ext v; simp [Matrix.mulVecLin_zero]
  map_add' A B := by ext v; simp [Matrix.mulVecLin_add]
  commutes' c := by ext v; simp [Algebra.algebraMap_eq_smul_one, Matrix.mulVecLin_one]
@[simp, grind =] theorem matrixOp_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    matrixOp M v = M *ᵥ v := rfl
/-- `matrixOp` commutes with `delayedMatrixCoeff`. -/
theorem matrixOp_delayedMatrixCoeff {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (F : Fin d → Matrix (Fin n) (Fin n) ℝ) (k : ℕ)
    (ι : Fin d → ℕ) : matrixOp (delayedMatrixCoeff A B F k ι) =
      delayedMatrixCoeff (fun m ↦ matrixOp (A m)) (matrixOp B) (fun m ↦ matrixOp (F m)) k ι :=
  map_delayedMatrixCoeff matrixOp.toRingHom A B F k ι
section OperatorNorm
open scoped Matrix.Norms.Operator
/-- Under the $L^\infty$ operator norm on matrices (`Matrix.Norms.Operator`), `matrixOp` is an
isometry: `‖matrixOp M‖ = ‖M‖`. -/
theorem norm_matrixOp {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ‖matrixOp M‖ = ‖M‖ :=
  (Matrix.linfty_opNorm_eq_opNorm M).symm
end OperatorNorm
end MatrixBridge
end Papers.arxiv_2206_10002
