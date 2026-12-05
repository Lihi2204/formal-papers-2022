module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinghui Liu, Zhiyi Tang, "The Hausdorff
   dimension of spectrum of a class of gerneralized Thue-Morse Hamiltonians", arXiv:2202.08592,
   https://arxiv.org/abs/2202.08592. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.JacobiOperator.Basic
public import PaperLib.LinearAlgebra.Trace.UnimodularTrace.ChebyshevPower
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

import PaperLib.LinearAlgebra.Trace.UnimodularTrace.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Generalized Thue–Morse Hamiltonians, Kolář–Ali Trace Map, and Chebyshev Estimates

This module formalizes the combinatorial, operator-theoretic, and algebraic foundations of
Qinghui Liu and Zhiyi Tang, *"The Hausdorff dimension of spectrum of a class of gerneralized
Thue-Morse Hamiltonians"* (`arXiv:2202.08592`), under standard Lean axioms:

1. **Generalized Thue–Morse substitution and two-sided sequence**: the substitution
   $\tau(a) = a^m b^m$, $\tau(b) = b^m a^m$ on $\Sigma = \{a, b\}$, iterated words $\tau^n(a)$ and
   $\tau^n(b)$, prefix and even-iterate suffix stabilization for $m \ge 1$, the two-sided sequence
   $\xi = \lim_{n \to \infty} \tau^{2n}(a) \mid \tau^{2n}(a)$ on $\mathbb{Z}$, two-block repetition
   on both sides of the origin for $m \ge 2$, and two-sided periodic window agreement.
2. **Discrete Schrödinger operator and dimension parameters**: the $\pm 1$-valued potential $V_\xi$,
   bounded self-adjoint discrete Schrödinger operator $H_{m,\lambda}$ on $\ell^2(\mathbb{Z};
   \mathbb{C})$, compact nonempty real spectrum, and parameters $\Lambda_m$ and $\gamma_m$.
3. **Transfer matrices, Kolář–Ali trace polynomials, and Chebyshev bounds**: site transfer matrices
   $T_n$, dynamical matrices $(M_n, N_n)$, trace polynomials $(x_n, y_n)$, agreement between
   $\mathrm{tr}(T_{(2m)^n} \cdots T_1)$ and $x_n(t)$ for $m \ge 2$ and $n \ge 1$, the Kolář–Ali
   recurrence via $d_k(t) = S_{k-1}(t)$, the $m = 2$ fourth-order recurrence, the level-$1$
   commutator identity for $y_1 - 2$, and interior/exterior Chebyshev norm and derivative bounds.

## Main declarations

- `Symbol`, `gtmSubst`, `gtmIterWord`, `gtmIterWordB`, `gtmSeq`, `gtmLeftBlockWord`:
  two-symbol alphabet, substitution $\tau$, iterated words, and two-sided fixed-point sequence.
- `gtmSeq_right_first_block`, `gtmSeq_right_second_block`, `gtmSeq_left_first_block`,
  `gtmSeq_left_second_block`, `gtmSeq_periodic_window`: two-block repetition around the origin and
  periodic window agreement.
- `gtmPotentialSeq`, `gtmPotential`, `gtmHamiltonian`, `gtmLambda`, `gtmGamma`: generalized
  Thue–Morse potential, discrete Schrödinger operator $H_{m,\lambda}$, and parameters $\Lambda_m$,
  $\gamma_m$.
- `siteTransferMatrix`, `siteTransferProd`, `polyM`, `polyN`, `matM`, `matN`, `tracePolyX`,
  `tracePolyY`, `traceX`, `traceY`, `sigmaSet`: transfer matrices, matrix recurrence, trace
  polynomials, and spectral band sets $\sigma_n$.
- `chebD`, `tracePolyX_succ`, `tracePolyY_succ`, `traceY_one_sub_two`, `tracePolyX_two_add_two`,
  `abs_chebD_eval_le_sqrt_two`, `abs_chebD_derivative_eval_le`, `abs_chebD_two_mul_eval_le`,
  `natCast_le_abs_chebD_eval`, `two_mul_abs_chebD_le_abs_chebD_two_mul`: Chebyshev polynomials
  $d_k$, Kolář–Ali recurrence, and trigonometric/exterior bounds.

## Source correspondence

- `gtm2022.tex`, Section 1 (lines 60, 120–146):
  `Symbol`, `gtmSubst`, `gtmIterWord`, `gtmSeq`, `gtmPotentialSeq`, `gtmPotential`,
  `gtmHamiltonian`, `gtmLambda`, `gtmGamma`.
- `gtm2022.tex`, Section 2 (lines 170–182, 216–277,
  `\eqref{sptrace}`, `\eqref{ka19}`, `\eqref{cheb<=2}`, `\eqref{dkupb}`, `\eqref{ddkupb}`,
  `\eqref{chebyprop}`): `siteTransferMatrix`, `siteTransferProd`, `polyM`, `polyN`, `tracePolyX`,
  `tracePolyY`, `sigmaSet`, `chebD`, `tracePolyX_succ`, `tracePolyY_succ`, `traceY_one_sub_two`,
  `abs_chebD_eval_le_sqrt_two`, `abs_chebD_derivative_eval_le`, `abs_chebD_two_mul_eval_le`.
- `gtm2022.tex`, Section 4 (lines 394–409, `\eqref{m=2}`,
  `\eqref{reccurence}`): `tracePolyX_two_succ`, `tracePolyY_two_succ`, `tracePolyX_two_add_two`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Polynomial

namespace Papers.arxiv_2202_08592

/-! ### 1. Generalized Thue–Morse Substitution and Two-Sided Sequence -/

/-- Two-symbol alphabet $\Sigma = \{a, b\}$ for the generalized Thue–Morse substitution. -/
inductive Symbol : Type
  | a
  | b
  deriving DecidableEq, Repr

instance : Inhabited Symbol := ⟨.a⟩

instance : Fintype Symbol where
  elems := {.a, .b}
  complete s := by cases s <;> simp

/-- Generalized Thue–Morse substitution $\tau_m$ mapping $a \mapsto a^m b^m$ and
$b \mapsto b^m a^m$ on finite words over `Symbol`. -/
def gtmSubst (m : ℕ) (w : List Symbol) : List Symbol :=
  w.flatMap fun s ↦ match s with
    | .a => List.replicate m .a ++ List.replicate m .b
    | .b => List.replicate m .b ++ List.replicate m .a

/-- Definitional expansion of `gtmSubst`. -/
theorem gtmSubst_def (m : ℕ) (w : List Symbol) :
    gtmSubst m w = w.flatMap fun s ↦ match s with
      | .a => List.replicate m .a ++ List.replicate m .b
      | .b => List.replicate m .b ++ List.replicate m .a := rfl

/-- Applying `gtmSubst m` to `[]` yields `[]`. -/
@[simp, grind =]
theorem gtmSubst_nil (m : ℕ) : gtmSubst m [] = [] := rfl

/-- Applying `gtmSubst m` to `s :: w` prepends the image of `[s]` to `gtmSubst m w`. -/
@[simp, grind =]
theorem gtmSubst_cons (m : ℕ) (s : Symbol) (w : List Symbol) :
    gtmSubst m (s :: w) =
      (match s with
        | .a => List.replicate m .a ++ List.replicate m .b
        | .b => List.replicate m .b ++ List.replicate m .a) ++ gtmSubst m w := rfl

/-- Word-homomorphism property of `gtmSubst m` with respect to list concatenation. -/
@[simp, grind =]
theorem gtmSubst_append (m : ℕ) (u v : List Symbol) :
    gtmSubst m (u ++ v) = gtmSubst m u ++ gtmSubst m v := by
  simp [gtmSubst_def, List.flatMap_append]

/-- Image of a constant word `List.replicate k s` under `gtmSubst m`. -/
theorem gtmSubst_replicate (m k : ℕ) (s : Symbol) :
    gtmSubst m (List.replicate k s) = List.flatten (List.replicate k (gtmSubst m [s])) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.replicate_succ, List.flatten_cons, gtmSubst_cons, ← ih]
    cases s <;> simp [gtmSubst_cons]

/-- Every symbol expands to $2m$ symbols under `gtmSubst m`. -/
@[simp, grind =]
theorem length_gtmSubst (m : ℕ) (w : List Symbol) :
    (gtmSubst m w).length = 2 * m * w.length := by
  induction w with
  | nil => simp
  | cons s w ih => cases s <;> simp [gtmSubst_cons, ih] <;> ring

private lemma iterate_gtmSubst_nil (m n : ℕ) : (gtmSubst m)^[n] [] = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, gtmSubst_nil]

private lemma iterate_gtmSubst_append (m n : ℕ) (u v : List Symbol) :
    (gtmSubst m)^[n] (u ++ v) = (gtmSubst m)^[n] u ++ (gtmSubst m)^[n] v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, gtmSubst_append]

private lemma iterate_gtmSubst_replicate (m n k : ℕ) (s : Symbol) :
    (gtmSubst m)^[n] (List.replicate k s) =
      List.flatten (List.replicate k ((gtmSubst m)^[n] [s])) := by
  induction k with
  | zero => simpa using iterate_gtmSubst_nil m n
  | succ k ih =>
    rw [List.replicate_succ, show s :: List.replicate k s = [s] ++ List.replicate k s from rfl,
      iterate_gtmSubst_append, ih, List.replicate_succ, List.flatten_cons]

/-- Iterated substitution word $\tau_m^n(a)$. -/
def gtmIterWord (m n : ℕ) : List Symbol := (gtmSubst m)^[n] [.a]

/-- Iterated substitution word $\tau_m^n(b)$. -/
def gtmIterWordB (m n : ℕ) : List Symbol := (gtmSubst m)^[n] [.b]

/-- Definitional expansion of `gtmIterWord`. -/
theorem gtmIterWord_def (m n : ℕ) : gtmIterWord m n = (gtmSubst m)^[n] [.a] := rfl

/-- Definitional expansion of `gtmIterWordB`. -/
theorem gtmIterWordB_def (m n : ℕ) : gtmIterWordB m n = (gtmSubst m)^[n] [.b] := rfl

/-- Base word $\tau_m^0(a) = [a]$. -/
@[simp, grind =]
theorem gtmIterWord_zero (m : ℕ) : gtmIterWord m 0 = [.a] := rfl

/-- Base word $\tau_m^0(b) = [b]$. -/
@[simp, grind =]
theorem gtmIterWordB_zero (m : ℕ) : gtmIterWordB m 0 = [.b] := rfl

/-- Length of $\tau_m^n(a)$ is $(2m)^n$. -/
@[simp, grind =]
theorem length_gtmIterWord (m n : ℕ) : (gtmIterWord m n).length = (2 * m) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [gtmIterWord_def, Function.iterate_succ_apply', ← gtmIterWord_def, length_gtmSubst, ih,
      pow_succ']

/-- Length of $\tau_m^n(b)$ is $(2m)^n$. -/
@[simp, grind =]
theorem length_gtmIterWordB (m n : ℕ) : (gtmIterWordB m n).length = (2 * m) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [gtmIterWordB_def, Function.iterate_succ_apply', ← gtmIterWordB_def, length_gtmSubst, ih,
      pow_succ']

/-- Concatenation decomposition $\tau_m^{n+1}(a) = (\tau_m^n(a))^m (\tau_m^n(b))^m$. -/
theorem gtmIterWord_succ (m n : ℕ) :
    gtmIterWord m (n + 1) =
      List.flatten (List.replicate m (gtmIterWord m n)) ++
        List.flatten (List.replicate m (gtmIterWordB m n)) := by
  rw [gtmIterWord_def, Function.iterate_succ_apply, gtmSubst_cons, gtmSubst_nil, List.append_nil,
    iterate_gtmSubst_append, iterate_gtmSubst_replicate, iterate_gtmSubst_replicate,
    ← gtmIterWord_def, ← gtmIterWordB_def]

/-- Concatenation decomposition $\tau_m^{n+1}(b) = (\tau_m^n(b))^m (\tau_m^n(a))^m$. -/
theorem gtmIterWordB_succ (m n : ℕ) :
    gtmIterWordB m (n + 1) =
      List.flatten (List.replicate m (gtmIterWordB m n)) ++
        List.flatten (List.replicate m (gtmIterWord m n)) := by
  rw [gtmIterWordB_def, Function.iterate_succ_apply, gtmSubst_cons, gtmSubst_nil, List.append_nil,
    iterate_gtmSubst_append, iterate_gtmSubst_replicate, iterate_gtmSubst_replicate,
    ← gtmIterWordB_def, ← gtmIterWord_def]

/-- For $m \ge 1$, $\tau_m^n(a)$ is a prefix of $\tau_m^{n+1}(a)$. -/
theorem gtmIterWord_isPrefix_succ {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    gtmIterWord m n <+: gtmIterWord m (n + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [gtmIterWord_succ, List.replicate_succ, List.flatten_cons, List.append_assoc]
  exact List.prefix_append _ _

/-- Prefix monotonicity $\tau_m^{n_1}(a) <+: \tau_m^{n_2}(a)$ for $m \ge 1$ and $n_1 \le n_2$. -/
theorem gtmIterWord_isPrefix_of_le {m : ℕ} (hm : 1 ≤ m) {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) :
    gtmIterWord m n₁ <+: gtmIterWord m n₂ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction k with
  | zero => simp
  | succ k ih => exact (ih (Nat.le_add_right _ _)).trans (gtmIterWord_isPrefix_succ hm _)

/-- Even-iterate prefix stabilization $\tau_m^{2n_1}(a) <+: \tau_m^{2n_2}(a)$ for $m \ge 1$. -/
theorem gtmIterWord_two_mul_isPrefix {m : ℕ} (hm : 1 ≤ m) {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) :
    gtmIterWord m (2 * n₁) <+: gtmIterWord m (2 * n₂) :=
  gtmIterWord_isPrefix_of_le hm (by omega)

private lemma isSuffix_flatten_replicate {α : Type*} {m : ℕ} (hm : 1 ≤ m) (w : List α) :
    w <:+ List.flatten (List.replicate m w) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show 1 + d = d + 1 by omega, List.replicate_succ', List.flatten_concat]
  exact List.suffix_append _ _

private lemma gtmIterWordB_isSuffix_gtmIterWord_succ {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    gtmIterWordB m n <:+ gtmIterWord m (n + 1) :=
  gtmIterWord_succ m n ▸ (isSuffix_flatten_replicate hm _).trans (List.suffix_append _ _)

private lemma gtmIterWord_isSuffix_gtmIterWordB_succ {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    gtmIterWord m n <:+ gtmIterWordB m (n + 1) :=
  gtmIterWordB_succ m n ▸ (isSuffix_flatten_replicate hm _).trans (List.suffix_append _ _)

/-- Even-iterate suffix stabilization $\tau_m^{2n_1}(a) <:+ \tau_m^{2n_2}(a)$ for $m \ge 1$. -/
theorem gtmIterWord_two_mul_isSuffix {m : ℕ} (hm : 1 ≤ m) {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) :
    gtmIterWord m (2 * n₁) <:+ gtmIterWord m (2 * n₂) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : gtmIterWord m (2 * (n₁ + k)) <:+ gtmIterWord m (2 * (n₁ + k + 1)) := by
      rw [show 2 * (n₁ + k + 1) = 2 * (n₁ + k) + 1 + 1 by omega]
      exact (gtmIterWord_isSuffix_gtmIterWordB_succ hm (2 * (n₁ + k))).trans
        (gtmIterWordB_isSuffix_gtmIterWord_succ hm (2 * (n₁ + k) + 1))
    exact (ih (Nat.le_add_right _ _)).trans hstep

private lemma lt_two_mul_pow_two_mul_succ {m j : ℕ} (hm : 1 ≤ m) :
    j < (2 * m) ^ (2 * (j + 1)) :=
  calc j < 2 ^ j := j.lt_two_pow_self
    _ ≤ 2 ^ (2 * (j + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ (2 * m) ^ (2 * (j + 1)) := Nat.pow_le_pow_left (by omega) _

/-- Two-sided generalized Thue–Morse sequence $\xi = \lim_{n \to \infty} \tau_m^{2n}(a) \mid
\tau_m^{2n}(a)$ on $\mathbb{Z}$ (defaulting to `.a` in the degenerate case $m = 0$). -/
def gtmSeq (m : ℕ) (k : ℤ) : Symbol :=
  if hm : 1 ≤ m then
    if hk : 0 ≤ k then
      (gtmIterWord m (2 * (k.toNat + 1)))[k.toNat]'(by
        rw [length_gtmIterWord]; exact lt_two_mul_pow_two_mul_succ hm)
    else
      (gtmIterWord m (2 * (-k).toNat))[(2 * m) ^ (2 * (-k).toNat) - (-k).toNat]'(by
        rw [length_gtmIterWord]; have := Nat.one_le_pow (2 * (-k).toNat) (2 * m) (by omega); omega)
  else .a

/-- Definitional expansion of `gtmSeq`. -/
theorem gtmSeq_def (m : ℕ) (k : ℤ) :
    gtmSeq m k =
      if hm : 1 ≤ m then
        if hk : 0 ≤ k then
          (gtmIterWord m (2 * (k.toNat + 1)))[k.toNat]'(by
            rw [length_gtmIterWord]; exact lt_two_mul_pow_two_mul_succ hm)
        else
          (gtmIterWord m (2 * (-k).toNat))[(2 * m) ^ (2 * (-k).toNat) - (-k).toNat]'(by
            rw [length_gtmIterWord]
            have := Nat.one_le_pow (2 * (-k).toNat) (2 * m) (by omega); omega)
      else .a := rfl

/-- Stabilization on nonnegative sites: for $m \ge 1$ and $j < (2m)^n$, $\xi(j) = \tau_m^n(a)[j]$.
-/
theorem gtmSeq_nonneg_eq_getElem {m n j : ℕ} (hm : 1 ≤ m) (hj : j < (2 * m) ^ n) :
    gtmSeq m (j : ℤ) = (gtmIterWord m n)[j]'(by rw [length_gtmIterWord]; exact hj) := by
  have hnonneg : (0 : ℤ) ≤ (j : ℤ) := Int.natCast_nonneg j
  simp only [gtmSeq_def, hm, ↓reduceDIte, hnonneg, Int.toNat_natCast]
  rcases le_total n (2 * (j + 1)) with hle | hle
  · exact ((gtmIterWord_isPrefix_of_le hm hle).getElem _).symm
  · exact (gtmIterWord_isPrefix_of_le hm hle).getElem _

private lemma isSuffix_getElem_sub {α : Type*} {u v : List α} (h : u <:+ v) {j : ℕ}
    (hj1 : 1 ≤ j) (hju : j ≤ u.length) :
    v[v.length - j]'(by have := h.length_le; omega) = u[u.length - j]'(by omega) := by
  obtain ⟨p, rfl⟩ := h
  have hidx : (p ++ u).length - j = p.length + (u.length - j) := by
    rw [List.length_append]; omega
  simp only [hidx]
  rw [List.getElem_append_right (by omega)]
  congr 1; omega

/-- Stabilization on negative sites: for $m \ge 1$ and $1 \le j \le (2m)^{2r}$, $\xi(-j)$ agrees
with the $((2m)^{2r} - j)$-th letter of $\tau_m^{2r}(a)$. -/
theorem gtmSeq_neg_eq_getElem_two_mul {m r j : ℕ} (hm : 1 ≤ m) (hj1 : 1 ≤ j)
    (hj : j ≤ (2 * m) ^ (2 * r)) :
    gtmSeq m (-(j : ℤ)) =
      (gtmIterWord m (2 * r))[(2 * m) ^ (2 * r) - j]'(by rw [length_gtmIterWord]; omega) := by
  have hneg : ¬ (0 : ℤ) ≤ -(j : ℤ) := by omega
  simp only [gtmSeq_def, hm, ↓reduceDIte, hneg, neg_neg, Int.toNat_natCast]
  rcases le_total r j with hle | hle
  · have hsuf := gtmIterWord_two_mul_isSuffix hm hle
    simpa only [length_gtmIterWord] using
      isSuffix_getElem_sub hsuf hj1 (by rwa [length_gtmIterWord])
  · have hsuf := gtmIterWord_two_mul_isSuffix hm hle
    have hj_pow : j ≤ (2 * m) ^ (2 * j) :=
      j.lt_two_pow_self.le.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans
        (Nat.pow_le_pow_left (by omega) _))
    simpa only [length_gtmIterWord] using
      (isSuffix_getElem_sub hsuf hj1 (by rwa [length_gtmIterWord])).symm

/-- At the origin $k = 0$, $\xi(0) = a$ for all $m$. -/
@[simp, grind =]
theorem gtmSeq_zero (m : ℕ) : gtmSeq m 0 = .a := by
  by_cases hm : 1 ≤ m
  · simpa using gtmSeq_nonneg_eq_getElem (n := 0) (j := 0) hm (by simp)
  · simp [gtmSeq_def, hm]

/-- For $m \ge 2$ and $k \ge 1$, the doubled block $\tau_m^k(a)\tau_m^k(a)$ is a prefix of
$\tau_m^{2k}(a)$. -/
theorem gtmIterWord_two_blocks_isPrefix {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    gtmIterWord m k ++ gtmIterWord m k <+: gtmIterWord m (2 * k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hp1 : gtmIterWord (d + 2) k ++ gtmIterWord (d + 2) k <+: gtmIterWord (d + 2) (k + 1) := by
    rw [gtmIterWord_succ, List.replicate_succ, List.replicate_succ, List.flatten_cons,
      List.flatten_cons]
    simp only [List.append_assoc]
    rw [← List.append_assoc (gtmIterWord (d + 2) k)]
    exact List.prefix_append _ _
  exact hp1.trans (gtmIterWord_isPrefix_of_le (by omega) (by omega))

/-- First right-hand block around the origin: for $m \ge 2$, $k \ge 1$, and $j < (2m)^k$,
$\xi(j) = \tau_m^k(a)[j]$. -/
theorem gtmSeq_right_first_block {m k j : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k)
    (hj : j < (2 * m) ^ k) :
    gtmSeq m (j : ℤ) = (gtmIterWord m k)[j]'(by rw [length_gtmIterWord]; exact hj) := by
  have hp := gtmIterWord_two_blocks_isPrefix hm hk
  have hj2k : j < (2 * m) ^ (2 * k) := by
    have hlen := hp.length_le; simp only [List.length_append, length_gtmIterWord] at hlen; omega
  rw [gtmSeq_nonneg_eq_getElem (by omega) hj2k,
    ← hp.getElem (by simp [length_gtmIterWord]; omega),
    List.getElem_append_left (by rwa [length_gtmIterWord])]

/-- Second right-hand block around the origin: for $m \ge 2$, $k \ge 1$, and $j < (2m)^k$,
$\xi((2m)^k + j) = \tau_m^k(a)[j]$. -/
theorem gtmSeq_right_second_block {m k j : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k)
    (hj : j < (2 * m) ^ k) :
    gtmSeq m (((2 * m) ^ k + j : ℕ) : ℤ) =
      (gtmIterWord m k)[j]'(by rw [length_gtmIterWord]; exact hj) := by
  have hp := gtmIterWord_two_blocks_isPrefix hm hk
  have hj2k : (2 * m) ^ k + j < (2 * m) ^ (2 * k) := by
    have hlen := hp.length_le; simp only [List.length_append, length_gtmIterWord] at hlen; omega
  rw [gtmSeq_nonneg_eq_getElem (by omega) hj2k,
    ← hp.getElem (by simp [length_gtmIterWord]; omega),
    List.getElem_append_right (by rw [length_gtmIterWord]; omega)]
  congr 1; rw [length_gtmIterWord]; omega

/-- For $m \ge 2$ and $k \ge 1$, $\xi((2m)^k) = a$. -/
theorem gtmSeq_pow {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    gtmSeq m ((2 * m) ^ k : ℤ) = .a := by
  have hcast : ((2 * m) ^ k : ℤ) = (((2 * m) ^ k + 0 : ℕ) : ℤ) := by push_cast; ring
  have hpos : 0 < (2 * m) ^ k := Nat.pos_of_ne_zero (by positivity)
  rw [hcast, gtmSeq_right_second_block hm hk hpos, ← gtmSeq_right_first_block hm hk hpos]
  exact gtmSeq_zero m

/-- Block word appearing twice immediately to the left of the origin at scale $k$:
$\tau_m^k(a)$ for even $k$ and $\tau_m^k(b)$ for odd $k$. -/
def gtmLeftBlockWord (m k : ℕ) : List Symbol :=
  if Even k then gtmIterWord m k else gtmIterWordB m k

/-- Definitional expansion of `gtmLeftBlockWord`. -/
theorem gtmLeftBlockWord_def (m k : ℕ) :
    gtmLeftBlockWord m k = if Even k then gtmIterWord m k else gtmIterWordB m k := rfl

/-- Length of `gtmLeftBlockWord m k` is $(2m)^k$. -/
@[simp, grind =]
theorem length_gtmLeftBlockWord (m k : ℕ) :
    (gtmLeftBlockWord m k).length = (2 * m) ^ k := by
  rw [gtmLeftBlockWord_def]; split_ifs <;> simp

private lemma two_blocks_isSuffix_flatten_replicate {α : Type*} {m : ℕ} (hm : 2 ≤ m)
    (w : List α) : w ++ w <:+ List.flatten (List.replicate m w) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show 2 + d = d + 1 + 1 by omega, List.replicate_succ', List.replicate_succ',
    List.flatten_concat, List.flatten_concat, List.append_assoc]
  exact List.suffix_append _ _

/-- For $m \ge 2$ and $k \ge 1$, the doubled block `gtmLeftBlockWord m k ++ gtmLeftBlockWord m k`
is a suffix of $\tau_m^{2k}(a)$. -/
theorem gtmLeftBlockWord_two_blocks_isSuffix {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    gtmLeftBlockWord m k ++ gtmLeftBlockWord m k <:+ gtmIterWord m (2 * k) := by
  rcases Nat.even_or_odd' k with ⟨r, rfl | rfl⟩
  · have heven : Even (2 * r) := even_two_mul r
    rw [gtmLeftBlockWord_def, ite_eq_left_iff.mpr fun h ↦ absurd heven h]
    have hs1 : gtmIterWord m (2 * r) ++ gtmIterWord m (2 * r) <:+ gtmIterWordB m (2 * r + 1) := by
      rw [gtmIterWordB_succ]
      exact (two_blocks_isSuffix_flatten_replicate hm _).trans (List.suffix_append _ _)
    exact (hs1.trans (gtmIterWordB_isSuffix_gtmIterWord_succ (by omega) (2 * r + 1))).trans
      (gtmIterWord_two_mul_isSuffix (by omega) (by omega : r + 1 ≤ 2 * r))
  · have hne : ¬ Even (2 * r + 1) := Nat.not_even_iff_odd.mpr ⟨r, rfl⟩
    rw [gtmLeftBlockWord_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    have hs1 : gtmIterWordB m (2 * r + 1) ++ gtmIterWordB m (2 * r + 1) <:+
        gtmIterWord m (2 * (r + 1)) := by
      rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, gtmIterWord_succ]
      exact (two_blocks_isSuffix_flatten_replicate hm _).trans (List.suffix_append _ _)
    exact hs1.trans (gtmIterWord_two_mul_isSuffix (by omega) (by omega : r + 1 ≤ 2 * r + 1))

/-- First left-hand block around the origin: for $m \ge 2$, $k \ge 1$, and $j < (2m)^k$,
$\xi(-(2m)^k + j) = \mathrm{gtmLeftBlockWord}(m, k)[j]$. -/
theorem gtmSeq_left_first_block {m k j : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k)
    (hj : j < (2 * m) ^ k) :
    gtmSeq m (-(((2 * m) ^ k : ℤ)) + (j : ℤ)) =
      (gtmLeftBlockWord m k)[j]'(by rw [length_gtmLeftBlockWord]; exact hj) := by
  have hsuf := gtmLeftBlockWord_two_blocks_isSuffix hm hk
  set L := (2 * m) ^ k
  have h2L : 2 * L ≤ (2 * m) ^ (2 * k) := by
    have hlen := hsuf.length_le
    simp only [List.length_append, length_gtmLeftBlockWord, length_gtmIterWord] at hlen
    omega
  have hidx : -(((2 * m) ^ k : ℤ)) + (j : ℤ) = -((L - j : ℕ) : ℤ) := by
    change -(L : ℤ) + (j : ℤ) = -((L - j : ℕ) : ℤ)
    rw [Nat.cast_sub hj.le]; ring
  rw [hidx, gtmSeq_neg_eq_getElem_two_mul (r := k) (by omega) (by omega) (by omega)]
  have hget := isSuffix_getElem_sub hsuf (j := L - j) (by omega)
    (by simp [length_gtmLeftBlockWord, L]; omega)
  simp only [length_gtmIterWord, List.length_append, length_gtmLeftBlockWord] at hget
  rw [hget, List.getElem_append_right (by rw [length_gtmLeftBlockWord]; omega)]
  congr 1; rw [length_gtmLeftBlockWord]; omega

/-- Second left-hand block around the origin: for $m \ge 2$, $k \ge 1$, and $j < (2m)^k$,
$\xi(-2(2m)^k + j) = \mathrm{gtmLeftBlockWord}(m, k)[j]$. -/
theorem gtmSeq_left_second_block {m k j : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k)
    (hj : j < (2 * m) ^ k) :
    gtmSeq m (-((2 * (2 * m) ^ k : ℕ) : ℤ) + (j : ℤ)) =
      (gtmLeftBlockWord m k)[j]'(by rw [length_gtmLeftBlockWord]; exact hj) := by
  have hsuf := gtmLeftBlockWord_two_blocks_isSuffix hm hk
  set L := (2 * m) ^ k
  have h2L : 2 * L ≤ (2 * m) ^ (2 * k) := by
    have hlen := hsuf.length_le
    simp only [List.length_append, length_gtmLeftBlockWord, length_gtmIterWord] at hlen
    omega
  have hidx : -((2 * (2 * m) ^ k : ℕ) : ℤ) + (j : ℤ) = -((2 * L - j : ℕ) : ℤ) := by
    change -((2 * L : ℕ) : ℤ) + (j : ℤ) = -((2 * L - j : ℕ) : ℤ)
    rw [Nat.cast_sub (by omega)]; ring
  rw [hidx, gtmSeq_neg_eq_getElem_two_mul (r := k) (by omega) (by omega) (by omega)]
  have hget := isSuffix_getElem_sub hsuf (j := 2 * L - j) (by omega)
    (by simp [length_gtmLeftBlockWord, L]; omega)
  simp only [length_gtmIterWord, List.length_append, length_gtmLeftBlockWord] at hget
  rw [hget, List.getElem_append_left (by rw [length_gtmLeftBlockWord]; omega)]
  congr 1; omega

/-- Two-sided periodic window agreement: for $m \ge 1$ and $-(2m)^{2r} \le n < (2m)^{2r}$,
$\xi(n)$ agrees with the $(n \bmod (2m)^{2r})$-th letter of $\tau_m^{2r}(a)$. -/
theorem gtmSeq_periodic_window {m r : ℕ} (hm : 1 ≤ m) {n : ℤ}
    (hn_lo : -(((2 * m) ^ (2 * r) : ℕ) : ℤ) ≤ n)
    (hn_hi : n < (((2 * m) ^ (2 * r) : ℕ) : ℤ)) :
    gtmSeq m n =
      (gtmIterWord m (2 * r))[(n.emod (((2 * m) ^ (2 * r) : ℕ) : ℤ)).toNat]'(by
        rw [length_gtmIterWord]
        have hP : (0 : ℤ) < (((2 * m) ^ (2 * r) : ℕ) : ℤ) := by
          exact_mod_cast Nat.pos_of_ne_zero (by positivity)
        have hlt : n % (((2 * m) ^ (2 * r) : ℕ) : ℤ) < (((2 * m) ^ (2 * r) : ℕ) : ℤ) :=
          Int.emod_lt_of_pos n hP
        have hnn : 0 ≤ n % (((2 * m) ^ (2 * r) : ℕ) : ℤ) := Int.emod_nonneg n hP.ne'
        change (n % (((2 * m) ^ (2 * r) : ℕ) : ℤ)).toNat < (2 * m) ^ (2 * r)
        omega) := by
  let P : ℕ := (2 * m) ^ (2 * r)
  by_cases hn0 : 0 ≤ n
  · lift n to ℕ using hn0
    have hnP : n < P := by exact_mod_cast hn_hi
    have hemod : ((n : ℤ).emod (P : ℤ)).toNat = n := by
      change ((n : ℤ) % (P : ℤ)).toNat = n
      rw [← Int.natCast_emod, Nat.mod_eq_of_lt hnP, Int.toNat_natCast]
    rw [gtmSeq_nonneg_eq_getElem hm hnP]
    congr 1; exact hemod.symm
  · obtain ⟨j, hj_eq⟩ : ∃ j : ℕ, n = -(j : ℤ) := ⟨(-n).toNat, by omega⟩
    have hj1 : 1 ≤ j := by omega
    have hjP : j ≤ P := by
      have : -((P : ℕ) : ℤ) ≤ -(j : ℤ) := hj_eq ▸ hn_lo
      omega
    have hemod : ((-(j : ℤ)).emod (P : ℤ)).toNat = P - j := by
      change ((-(j : ℤ)) % (P : ℤ)).toNat = P - j
      have hadd : (-(j : ℤ)) % (P : ℤ) = ((P - j : ℕ) : ℤ) % (P : ℤ) := by
        have hq : -(j : ℤ) = ((P - j : ℕ) : ℤ) + (P : ℤ) * (-1) := by omega
        rw [hq, Int.add_mul_emod_self_left]
      rw [hadd, ← Int.natCast_emod, Nat.mod_eq_of_lt (by omega), Int.toNat_natCast]
    rw [hj_eq, gtmSeq_neg_eq_getElem_two_mul hm hj1 hjP]
    congr 1; exact hemod.symm

/-! ### 2. Generalized Thue–Morse Potential, Hamiltonian $H_{m,\lambda}$, and Parameters -/

/-- Unit-amplitude potential sequence $V_\xi(n) \in \{1, -1\}$ associated with `gtmSeq m`. -/
def gtmPotentialSeq (m : ℕ) (n : ℤ) : ℝ :=
  match gtmSeq m n with
  | .a => 1
  | .b => -1

/-- Definitional expansion of `gtmPotentialSeq`. -/
theorem gtmPotentialSeq_def (m : ℕ) (n : ℤ) :
    gtmPotentialSeq m n = match gtmSeq m n with | .a => 1 | .b => -1 := rfl

/-- Pointwise unit modulus $|V_\xi(n)| = 1$. -/
@[simp, grind =]
theorem abs_gtmPotentialSeq (m : ℕ) (n : ℤ) : |gtmPotentialSeq m n| = 1 := by
  rw [gtmPotentialSeq_def]; cases gtmSeq m n <;> simp

/-- Pointwise square $V_\xi(n)^2 = 1$. -/
@[simp, grind =]
theorem gtmPotentialSeq_sq (m : ℕ) (n : ℤ) : gtmPotentialSeq m n ^ 2 = 1 := by
  rw [gtmPotentialSeq_def]; cases gtmSeq m n <;> norm_num

/-- Bounded potential $\lambda V_\xi \in \ell^\infty(\mathbb{Z}; \mathbb{R})$ with coupling
$\lambda \in \mathbb{R}$. -/
noncomputable def gtmPotential (m : ℕ) (lam : ℝ) : lp (fun _ : ℤ ↦ ℝ) ⊤ :=
  ⟨fun n : ℤ ↦ lam * gtmPotentialSeq m n, memℓp_infty ⟨|lam|, by
    rintro _ ⟨n, rfl⟩; simp [Real.norm_eq_abs]⟩⟩

/-- Coordinate evaluation of `gtmPotential`. -/
@[simp, grind =]
theorem gtmPotential_apply (m : ℕ) (lam : ℝ) (n : ℤ) :
    gtmPotential m lam n = lam * gtmPotentialSeq m n := rfl

/-- Exact $\ell^\infty$ norm $\|\lambda V_\xi\|_\infty = |\lambda|$. -/
@[simp, grind =]
theorem norm_gtmPotential (m : ℕ) (lam : ℝ) : ‖gtmPotential m lam‖ = |lam| :=
  le_antisymm
    (lp.norm_le_of_forall_le (abs_nonneg lam) fun _ ↦ by simp [Real.norm_eq_abs])
    (by simpa [Real.norm_eq_abs] using
      lp.norm_apply_le_norm ENNReal.top_ne_zero (gtmPotential m lam) 0)

/-- Generalized Thue–Morse discrete Schrödinger operator $H_{m,\lambda}$ acting on
$\ell^2(\mathbb{Z}; \mathbb{C})$. -/
noncomputable def gtmHamiltonian (m : ℕ) (lam : ℝ) :
    lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  JacobiOperator.discreteSchrodinger (gtmPotential m lam)

/-- Definitional equality for `gtmHamiltonian`. -/
theorem gtmHamiltonian_def (m : ℕ) (lam : ℝ) :
    gtmHamiltonian m lam = JacobiOperator.discreteSchrodinger (gtmPotential m lam) := rfl

/-- Coordinate action $(H_{m,\lambda}\psi)_n = \psi_{n+1} + \psi_{n-1} + \lambda V_\xi(n)\psi_n$. -/
@[simp, grind =]
theorem gtmHamiltonian_apply (m : ℕ) (lam : ℝ) (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    gtmHamiltonian m lam ψ n =
      ψ (n + 1) + ψ (n - 1) + (lam : ℂ) * (gtmPotentialSeq m n : ℂ) * ψ n := by
  rw [gtmHamiltonian_def, JacobiOperator.discreteSchrodinger_apply, gtmPotential_apply,
    Complex.ofReal_mul]
  ring

/-- Self-adjointness of $H_{m,\lambda}$ on $\ell^2(\mathbb{Z}; \mathbb{C})$. -/
theorem isSelfAdjoint_gtmHamiltonian (m : ℕ) (lam : ℝ) :
    IsSelfAdjoint (gtmHamiltonian m lam) := by
  rw [gtmHamiltonian_def, JacobiOperator.discreteSchrodinger_def]
  exact JacobiOperator.isSelfAdjoint_jacobiOperator 1 (gtmPotential m lam)

/-- Compactness of the real spectrum $\sigma(H_{m,\lambda}) \subseteq \mathbb{R}$. -/
theorem isCompact_spectrum_gtmHamiltonian (m : ℕ) (lam : ℝ) :
    IsCompact (spectrum ℝ (gtmHamiltonian m lam)) := by
  rw [gtmHamiltonian_def, JacobiOperator.discreteSchrodinger_def]
  exact JacobiOperator.isCompact_spectrum_real_jacobiOperator 1 (gtmPotential m lam)

/-- Nonemptiness of the real spectrum $\sigma(H_{m,\lambda}) \subseteq \mathbb{R}$. -/
theorem spectrum_gtmHamiltonian_nonempty (m : ℕ) (lam : ℝ) :
    (spectrum ℝ (gtmHamiltonian m lam)).Nonempty := by
  rw [gtmHamiltonian_def, JacobiOperator.discreteSchrodinger_def]
  exact JacobiOperator.spectrum_real_jacobiOperator_nonempty 1 (gtmPotential m lam)

/-- The complex spectrum of $H_{m,\lambda}$ is the image of its real spectrum. -/
theorem spectrum_complex_gtmHamiltonian_eq_image_real (m : ℕ) (lam : ℝ) :
    spectrum ℂ (gtmHamiltonian m lam) = ((↑) : ℝ → ℂ) '' spectrum ℝ (gtmHamiltonian m lam) := by
  rw [gtmHamiltonian_def, JacobiOperator.discreteSchrodinger_def]
  exact JacobiOperator.spectrum_complex_jacobiOperator_eq_image_real 1 (gtmPotential m lam)

/-- Branching multiplicity parameter $\Lambda_m$ in the Hausdorff dimension lower bound. -/
def gtmLambda (m : ℕ) : ℕ :=
  if m = 2 then 2
  else if m % 4 = 0 then m
  else if m % 4 = 1 then m - 3
  else if m % 4 = 2 then m - 2
  else m - 1

/-- Definitional expansion of `gtmLambda`. -/
theorem gtmLambda_def (m : ℕ) :
    gtmLambda m =
      if m = 2 then 2
      else if m % 4 = 0 then m
      else if m % 4 = 1 then m - 3
      else if m % 4 = 2 then m - 2
      else m - 1 := rfl

/-- Evaluation $\Lambda_2 = 2$. -/
@[simp, grind =]
theorem gtmLambda_two : gtmLambda 2 = 2 := rfl

/-- Piecewise mod-$4$ evaluation of $\Lambda_m$ for $m > 2$. -/
theorem gtmLambda_of_gt_two {m : ℕ} (hm : 2 < m) :
    gtmLambda m =
      if m % 4 = 0 then m
      else if m % 4 = 1 then m - 3
      else if m % 4 = 2 then m - 2
      else m - 1 := by
  rw [gtmLambda_def, ite_eq_right_iff]; omega

/-- Evaluation $\Lambda_m = m$ when $m \equiv 0 \pmod{4}$. -/
theorem gtmLambda_of_mod_four_eq_zero {m : ℕ} (hmod : m % 4 = 0) :
    gtmLambda m = m := by
  rw [gtmLambda_def]; split_ifs <;> omega

/-- Evaluation $\Lambda_m = m - 3$ when $m \equiv 1 \pmod{4}$. -/
theorem gtmLambda_of_mod_four_eq_one {m : ℕ} (hmod : m % 4 = 1) :
    gtmLambda m = m - 3 := by
  rw [gtmLambda_def]; split_ifs <;> omega

/-- Evaluation $\Lambda_m = m - 2$ when $m > 2$ and $m \equiv 2 \pmod{4}$. -/
theorem gtmLambda_of_mod_four_eq_two {m : ℕ} (hm : 2 < m) (hmod : m % 4 = 2) :
    gtmLambda m = m - 2 := by
  rw [gtmLambda_def]; split_ifs <;> omega

/-- Evaluation $\Lambda_m = m - 1$ when $m \equiv 3 \pmod{4}$. -/
theorem gtmLambda_of_mod_four_eq_three {m : ℕ} (hmod : m % 4 = 3) :
    gtmLambda m = m - 1 := by
  rw [gtmLambda_def]; split_ifs <;> omega

/-- For every $m \ge 2$, $\Lambda_m \ge 2$. -/
theorem two_le_gtmLambda {m : ℕ} (hm : 2 ≤ m) : 2 ≤ gtmLambda m := by
  rw [gtmLambda_def]; split_ifs <;> omega

/-- Lower bound $m - 3 \le \Lambda_m$ for $m \ge 2$. -/
theorem sub_three_le_gtmLambda {m : ℕ} (hm : 2 ≤ m) : m - 3 ≤ gtmLambda m := by
  rw [gtmLambda_def]; split_ifs <;> omega

/-- Upper bound $\Lambda_m \le m$ for all $m$. -/
theorem gtmLambda_le_self {m : ℕ} : gtmLambda m ≤ m := by
  rw [gtmLambda_def]; split_ifs <;> omega

/-- Spectral derivative growth rate $\gamma_m$: $\gamma_2 = 8(5 + \sqrt{29})$ and
$\gamma_m = 1 + 32m + \sqrt{1 + 192m + 1024m^2}$ for $m \ne 2$. -/
noncomputable def gtmGamma (m : ℕ) : ℝ :=
  if m = 2 then 8 * (5 + Real.sqrt 29)
  else 1 + 32 * (m : ℝ) + Real.sqrt (1 + 192 * (m : ℝ) + 1024 * (m : ℝ) ^ 2)

/-- Definitional expansion of `gtmGamma`. -/
theorem gtmGamma_def (m : ℕ) :
    gtmGamma m =
      if m = 2 then 8 * (5 + Real.sqrt 29)
      else 1 + 32 * (m : ℝ) + Real.sqrt (1 + 192 * (m : ℝ) + 1024 * (m : ℝ) ^ 2) := rfl

/-- Evaluation $\gamma_2 = 8(5 + \sqrt{29})$. -/
@[simp, grind =]
theorem gtmGamma_two : gtmGamma 2 = 8 * (5 + Real.sqrt 29) := by simp [gtmGamma_def]

/-- Evaluation of $\gamma_m$ for $m > 2$. -/
theorem gtmGamma_of_gt_two {m : ℕ} (hm : 2 < m) :
    gtmGamma m = 1 + 32 * (m : ℝ) + Real.sqrt (1 + 192 * (m : ℝ) + 1024 * (m : ℝ) ^ 2) := by
  rw [gtmGamma_def, ite_eq_right_iff]; omega

/-- Strict inequality $1 < \gamma_m$ for all $m \ge 2$. -/
theorem one_lt_gtmGamma {m : ℕ} (hm : 2 ≤ m) : 1 < gtmGamma m := by
  rcases eq_or_lt_of_le hm with rfl | hgt
  · rw [gtmGamma_two]; linarith [Real.sqrt_nonneg 29]
  · rw [gtmGamma_of_gt_two hgt]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    linarith [Real.sqrt_nonneg (1 + 192 * (m : ℝ) + 1024 * (m : ℝ) ^ 2)]

/-- Numerical upper bound $\gamma_2 < 88$. -/
theorem gtmGamma_two_lt_88 : gtmGamma 2 < 88 := by
  rw [gtmGamma_two]
  linarith [(Real.sqrt_lt' (x := 29) (y := 6) (by norm_num)).mpr (by norm_num)]

/-- Strict upper bound $\gamma_m < 64m + 4$ for all $m \ge 2$. -/
theorem gtmGamma_lt {m : ℕ} (hm : 2 ≤ m) : gtmGamma m < 64 * (m : ℝ) + 4 := by
  rcases eq_or_lt_of_le hm with rfl | hgt
  · have h88 := gtmGamma_two_lt_88
    have hc : 64 * ((2 : ℕ) : ℝ) + 4 = 132 := by norm_num
    linarith
  · rw [gtmGamma_of_gt_two hgt]
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := m.cast_nonneg
    have hs : Real.sqrt (1 + 192 * (m : ℝ) + 1024 * (m : ℝ) ^ 2) < 32 * (m : ℝ) + 3 :=
      (Real.sqrt_lt' (by linarith)).mpr (by nlinarith)
    linarith

/-- Characteristic quadratic equation $\gamma_2^2 - 80\gamma_2 - 256 = 0$. -/
theorem gtmGamma_two_quad : gtmGamma 2 ^ 2 - 80 * gtmGamma 2 - 256 = 0 := by
  rw [gtmGamma_two]
  have hsq : Real.sqrt 29 ^ 2 = 29 := Real.sq_sqrt (by norm_num)
  linear_combination 64 * hsq

/-- Characteristic quadratic equation $\gamma_m^2 - (64m + 2)\gamma_m - 128m = 0$ for $m > 2$. -/
theorem gtmGamma_gt_two_quad {m : ℕ} (hm : 2 < m) :
    gtmGamma m ^ 2 - (64 * (m : ℝ) + 2) * gtmGamma m - 128 * (m : ℝ) = 0 := by
  rw [gtmGamma_of_gt_two hm]
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := m.cast_nonneg
  have hr : Real.sqrt (1 + 192 * (m : ℝ) + 1024 * (m : ℝ) ^ 2) ^ 2 =
      1 + 192 * (m : ℝ) + 1024 * (m : ℝ) ^ 2 := Real.sq_sqrt (by positivity)
  linear_combination hr

/-! ### 3. Transfer Matrices, Dynamical System $(M_n, N_n)$, and Trace Polynomials -/

/-- Single-letter $2 \times 2$ transfer matrix at energy $t$ and coupling $\lambda$. -/
def letterTransferMatrix (lam t : ℝ) (s : Symbol) : Matrix (Fin 2) (Fin 2) ℝ :=
  match s with
  | .a => Matrix.of ![![t - lam, -1], ![1, 0]]
  | .b => Matrix.of ![![t + lam, -1], ![1, 0]]

/-- Definitional expansion of `letterTransferMatrix`. -/
theorem letterTransferMatrix_def (lam t : ℝ) (s : Symbol) :
    letterTransferMatrix lam t s = match s with
      | .a => Matrix.of ![![t - lam, -1], ![1, 0]]
      | .b => Matrix.of ![![t + lam, -1], ![1, 0]] := rfl

/-- Every letter transfer matrix has determinant $1$. -/
@[simp, grind =]
theorem det_letterTransferMatrix (lam t : ℝ) (s : Symbol) :
    (letterTransferMatrix lam t s).det = 1 := by
  cases s <;> simp [letterTransferMatrix_def, Matrix.det_fin_two]

/-- Site transfer matrix $T_n(t) = \begin{pmatrix} t - \lambda V_\xi(n) & -1 \\ 1 & 0 \end{pmatrix}$
for $n \in \mathbb{Z}$. -/
def siteTransferMatrix (m : ℕ) (lam t : ℝ) (n : ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![t - lam * gtmPotentialSeq m n, -1], ![1, 0]]

/-- Definitional expansion of `siteTransferMatrix`. -/
theorem siteTransferMatrix_def (m : ℕ) (lam t : ℝ) (n : ℤ) :
    siteTransferMatrix m lam t n =
      Matrix.of ![![t - lam * gtmPotentialSeq m n, -1], ![1, 0]] := rfl

/-- Agreement between `siteTransferMatrix` and `letterTransferMatrix` along `gtmSeq`. -/
theorem siteTransferMatrix_eq_letterTransferMatrix (m : ℕ) (lam t : ℝ) (n : ℤ) :
    siteTransferMatrix m lam t n = letterTransferMatrix lam t (gtmSeq m n) := by
  rw [siteTransferMatrix_def, gtmPotentialSeq_def, letterTransferMatrix_def]
  cases gtmSeq m n <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp

/-- Every site transfer matrix has determinant $1$. -/
@[simp, grind =]
theorem det_siteTransferMatrix (m : ℕ) (lam t : ℝ) (n : ℤ) :
    (siteTransferMatrix m lam t n).det = 1 := by
  rw [siteTransferMatrix_eq_letterTransferMatrix, det_letterTransferMatrix]

/-- Ordered transfer-matrix product $T_N \cdots T_2 T_1$ over sites $1, \dots, N$. -/
def siteTransferProd (m : ℕ) (lam t : ℝ) : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | N + 1 => siteTransferMatrix m lam t ((N + 1 : ℕ) : ℤ) * siteTransferProd m lam t N

/-- Base transfer-matrix product for $N = 0$. -/
@[simp, grind =]
theorem siteTransferProd_zero (m : ℕ) (lam t : ℝ) : siteTransferProd m lam t 0 = 1 := rfl

/-- Step recurrence for `siteTransferProd`. -/
@[simp, grind =]
theorem siteTransferProd_succ (m : ℕ) (lam t : ℝ) (N : ℕ) :
    siteTransferProd m lam t (N + 1) =
      siteTransferMatrix m lam t ((N + 1 : ℕ) : ℤ) * siteTransferProd m lam t N := rfl

/-- Every ordered transfer-matrix product has determinant $1$. -/
@[simp, grind =]
theorem det_siteTransferProd (m : ℕ) (lam t : ℝ) (N : ℕ) :
    (siteTransferProd m lam t N).det = 1 := by
  induction N with
  | zero => simp
  | succ N ih => rw [siteTransferProd_succ, Matrix.det_mul, det_siteTransferMatrix, ih, one_mul]

/-- Reverse-ordered transfer-matrix evaluation of a finite word $w = s_0 s_1 \cdots s_{L-1}$:
$T(s_{L-1}) \cdots T(s_1) T(s_0)$. -/
def evalSymbolTransfer (lam t : ℝ) : List Symbol → Matrix (Fin 2) (Fin 2) ℝ
  | [] => 1
  | s :: w => evalSymbolTransfer lam t w * letterTransferMatrix lam t s

/-- Transfer-matrix evaluation of the empty word is the identity matrix. -/
@[simp, grind =]
theorem evalSymbolTransfer_nil (lam t : ℝ) : evalSymbolTransfer lam t [] = 1 := rfl

/-- Transfer-matrix evaluation on `s :: w`. -/
@[simp, grind =]
theorem evalSymbolTransfer_cons (lam t : ℝ) (s : Symbol) (w : List Symbol) :
    evalSymbolTransfer lam t (s :: w) =
      evalSymbolTransfer lam t w * letterTransferMatrix lam t s := rfl

/-- Contravariant multiplicativity of `evalSymbolTransfer` on concatenated words. -/
@[simp, grind =]
theorem evalSymbolTransfer_append (lam t : ℝ) (u v : List Symbol) :
    evalSymbolTransfer lam t (u ++ v) =
      evalSymbolTransfer lam t v * evalSymbolTransfer lam t u := by
  induction u with
  | nil => simp
  | cons s u ih =>
    rw [List.cons_append, evalSymbolTransfer_cons, ih, evalSymbolTransfer_cons, mul_assoc]

private lemma evalSymbolTransfer_flatten_replicate (lam t : ℝ) (k : ℕ) (w : List Symbol) :
    evalSymbolTransfer lam t (List.flatten (List.replicate k w)) =
      evalSymbolTransfer lam t w ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, evalSymbolTransfer_append, ih, pow_succ]

mutual
  /-- Polynomial transfer matrix $M_n \in \mathrm{Mat}_{2 \times 2}(\mathbb{R}[X])$ generated by
  $M_{n+1} = N_n^m M_n^m$. -/
  noncomputable def polyM (m : ℕ) (lam : ℝ) : ℕ → Matrix (Fin 2) (Fin 2) ℝ[X]
    | 0 => Matrix.of ![![Polynomial.X - Polynomial.C lam, -1], ![1, 0]]
    | n + 1 => polyN m lam n ^ m * polyM m lam n ^ m

  /-- Polynomial transfer matrix $N_n \in \mathrm{Mat}_{2 \times 2}(\mathbb{R}[X])$ generated by
  $N_{n+1} = M_n^m N_n^m$. -/
  noncomputable def polyN (m : ℕ) (lam : ℝ) : ℕ → Matrix (Fin 2) (Fin 2) ℝ[X]
    | 0 => Matrix.of ![![Polynomial.X + Polynomial.C lam, -1], ![1, 0]]
    | n + 1 => polyM m lam n ^ m * polyN m lam n ^ m
end

/-- Initial polynomial matrix $M_0$. -/
@[simp, grind =]
theorem polyM_zero (m : ℕ) (lam : ℝ) :
    polyM m lam 0 = Matrix.of ![![Polynomial.X - Polynomial.C lam, -1], ![1, 0]] := by rfl

/-- Initial polynomial matrix $N_0$. -/
@[simp, grind =]
theorem polyN_zero (m : ℕ) (lam : ℝ) :
    polyN m lam 0 = Matrix.of ![![Polynomial.X + Polynomial.C lam, -1], ![1, 0]] := by rfl

/-- Recurrence $M_{n+1} = N_n^m M_n^m$ in $\mathrm{Mat}_{2 \times 2}(\mathbb{R}[X])$. -/
@[simp, grind =]
theorem polyM_succ (m : ℕ) (lam : ℝ) (n : ℕ) :
    polyM m lam (n + 1) = polyN m lam n ^ m * polyM m lam n ^ m := by rfl

/-- Recurrence $N_{n+1} = M_n^m N_n^m$ in $\mathrm{Mat}_{2 \times 2}(\mathbb{R}[X])$. -/
@[simp, grind =]
theorem polyN_succ (m : ℕ) (lam : ℝ) (n : ℕ) :
    polyN m lam (n + 1) = polyM m lam n ^ m * polyN m lam n ^ m := by rfl

private lemma det_polyMN (m : ℕ) (lam : ℝ) (n : ℕ) :
    (polyM m lam n).det = 1 ∧ (polyN m lam n).det = 1 := by
  induction n with
  | zero => constructor <;> simp [polyM_zero, polyN_zero, Matrix.det_fin_two]
  | succ n ih =>
    refine ⟨?_, ?_⟩ <;>
      simp [polyM_succ, polyN_succ, Matrix.det_mul, Matrix.det_pow, ih.1, ih.2]

/-- Every polynomial matrix $M_n$ has determinant $1$. -/
@[simp, grind =]
theorem det_polyM (m : ℕ) (lam : ℝ) (n : ℕ) : (polyM m lam n).det = 1 := (det_polyMN m lam n).1

/-- Every polynomial matrix $N_n$ has determinant $1$. -/
@[simp, grind =]
theorem det_polyN (m : ℕ) (lam : ℝ) (n : ℕ) : (polyN m lam n).det = 1 := (det_polyMN m lam n).2

/-- For $n \ge 1$, $\mathrm{tr}(M_n) = \mathrm{tr}(N_n)$ as polynomials in $\mathbb{R}[X]$. -/
theorem trace_polyM_eq_trace_polyN (m : ℕ) (lam : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (polyM m lam n).trace = (polyN m lam n).trace := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [polyM_succ, polyN_succ, Matrix.trace_mul_comm]

/-- Real matrix $M_n(t)$ obtained by evaluating `polyM m lam n` at $t \in \mathbb{R}$. -/
noncomputable def matM (m : ℕ) (lam t : ℝ) (n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (Polynomial.evalRingHom t).mapMatrix (polyM m lam n)

/-- Real matrix $N_n(t)$ obtained by evaluating `polyN m lam n` at $t \in \mathbb{R}$. -/
noncomputable def matN (m : ℕ) (lam t : ℝ) (n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (Polynomial.evalRingHom t).mapMatrix (polyN m lam n)

/-- Definitional expansion of `matM`. -/
theorem matM_def (m : ℕ) (lam t : ℝ) (n : ℕ) :
    matM m lam t n = (Polynomial.evalRingHom t).mapMatrix (polyM m lam n) := rfl

/-- Definitional expansion of `matN`. -/
theorem matN_def (m : ℕ) (lam t : ℝ) (n : ℕ) :
    matN m lam t n = (Polynomial.evalRingHom t).mapMatrix (polyN m lam n) := rfl

/-- Initial real matrix $M_0(t) = \begin{pmatrix} t - \lambda & -1 \\ 1 & 0 \end{pmatrix}$. -/
@[simp, grind =]
theorem matM_zero (m : ℕ) (lam t : ℝ) :
    matM m lam t 0 = Matrix.of ![![t - lam, -1], ![1, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matM_def, polyM_zero]

/-- Initial real matrix $N_0(t) = \begin{pmatrix} t + \lambda & -1 \\ 1 & 0 \end{pmatrix}$. -/
@[simp, grind =]
theorem matN_zero (m : ℕ) (lam t : ℝ) :
    matN m lam t 0 = Matrix.of ![![t + lam, -1], ![1, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matN_def, polyN_zero]

/-- Recurrence $M_{n+1}(t) = N_n(t)^m M_n(t)^m$. -/
@[simp, grind =]
theorem matM_succ (m : ℕ) (lam t : ℝ) (n : ℕ) :
    matM m lam t (n + 1) = matN m lam t n ^ m * matM m lam t n ^ m := by
  rw [matM_def, matN_def, matM_def, polyM_succ, map_mul, map_pow, map_pow]

/-- Recurrence $N_{n+1}(t) = M_n(t)^m N_n(t)^m$. -/
@[simp, grind =]
theorem matN_succ (m : ℕ) (lam t : ℝ) (n : ℕ) :
    matN m lam t (n + 1) = matM m lam t n ^ m * matN m lam t n ^ m := by
  rw [matN_def, matM_def, matN_def, polyN_succ, map_mul, map_pow, map_pow]

/-- Determinant $\det M_n(t) = 1$. -/
@[simp, grind =]
theorem det_matM (m : ℕ) (lam t : ℝ) (n : ℕ) : (matM m lam t n).det = 1 := by
  rw [matM_def, ← RingHom.map_det, det_polyM, map_one]

/-- Determinant $\det N_n(t) = 1$. -/
@[simp, grind =]
theorem det_matN (m : ℕ) (lam t : ℝ) (n : ℕ) : (matN m lam t n).det = 1 := by
  rw [matN_def, ← RingHom.map_det, det_polyN, map_one]

/-- For $n \ge 1$, $\mathrm{tr}(M_n(t)) = \mathrm{tr}(N_n(t))$. -/
theorem trace_matM_eq_trace_matN (m : ℕ) (lam t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (matM m lam t n).trace = (matN m lam t n).trace := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [matM_succ, matN_succ, Matrix.trace_mul_comm]

private lemma evalSymbolTransfer_gtmIterWord_pair (m : ℕ) (lam t : ℝ) (n : ℕ) :
    evalSymbolTransfer lam t (gtmIterWord m n) = matM m lam t n ∧
      evalSymbolTransfer lam t (gtmIterWordB m n) = matN m lam t n := by
  induction n with
  | zero =>
    simp [gtmIterWord_zero, gtmIterWordB_zero, letterTransferMatrix_def, matM_zero, matN_zero]
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · rw [gtmIterWord_succ, evalSymbolTransfer_append, evalSymbolTransfer_flatten_replicate,
        evalSymbolTransfer_flatten_replicate, ih.1, ih.2, matM_succ]
    · rw [gtmIterWordB_succ, evalSymbolTransfer_append, evalSymbolTransfer_flatten_replicate,
        evalSymbolTransfer_flatten_replicate, ih.1, ih.2, matN_succ]

/-- Evaluating `evalSymbolTransfer` on $\tau_m^n(a)$ yields $M_n(t)$. -/
theorem evalSymbolTransfer_gtmIterWord (m : ℕ) (lam t : ℝ) (n : ℕ) :
    evalSymbolTransfer lam t (gtmIterWord m n) = matM m lam t n :=
  (evalSymbolTransfer_gtmIterWord_pair m lam t n).1

/-- Evaluating `evalSymbolTransfer` on $\tau_m^n(b)$ yields $N_n(t)$. -/
theorem evalSymbolTransfer_gtmIterWordB (m : ℕ) (lam t : ℝ) (n : ℕ) :
    evalSymbolTransfer lam t (gtmIterWordB m n) = matN m lam t n :=
  (evalSymbolTransfer_gtmIterWord_pair m lam t n).2

/-- Primary trace polynomial $x_n = \mathrm{tr}(M_n) \in \mathbb{R}[X]$. -/
noncomputable def tracePolyX (m : ℕ) (lam : ℝ) (n : ℕ) : ℝ[X] := (polyM m lam n).trace

/-- Auxiliary product trace polynomial $y_n = \mathrm{tr}(M_n N_n) \in \mathbb{R}[X]$. -/
noncomputable def tracePolyY (m : ℕ) (lam : ℝ) (n : ℕ) : ℝ[X] :=
  (polyM m lam n * polyN m lam n).trace

/-- Definitional expansion of `tracePolyX`. -/
theorem tracePolyX_def (m : ℕ) (lam : ℝ) (n : ℕ) :
    tracePolyX m lam n = (polyM m lam n).trace := rfl

/-- Definitional expansion of `tracePolyY`. -/
theorem tracePolyY_def (m : ℕ) (lam : ℝ) (n : ℕ) :
    tracePolyY m lam n = (polyM m lam n * polyN m lam n).trace := rfl

/-- Pointwise evaluation $x_n(t) = (\mathrm{tracePolyX}\;m\;\lambda\;n).\mathrm{eval}\;t$. -/
noncomputable def traceX (m : ℕ) (lam t : ℝ) (n : ℕ) : ℝ := (tracePolyX m lam n).eval t

/-- Pointwise evaluation $y_n(t) = (\mathrm{tracePolyY}\;m\;\lambda\;n).\mathrm{eval}\;t$. -/
noncomputable def traceY (m : ℕ) (lam t : ℝ) (n : ℕ) : ℝ := (tracePolyY m lam n).eval t

/-- Definitional expansion of `traceX`. -/
theorem traceX_def (m : ℕ) (lam t : ℝ) (n : ℕ) :
    traceX m lam t n = (tracePolyX m lam n).eval t := rfl

/-- Definitional expansion of `traceY`. -/
theorem traceY_def (m : ℕ) (lam t : ℝ) (n : ℕ) :
    traceY m lam t n = (tracePolyY m lam n).eval t := rfl

/-- Pointwise identity $x_n(t) = \mathrm{tr}(M_n(t))$. -/
theorem traceX_eq_trace_matM (m : ℕ) (lam t : ℝ) (n : ℕ) :
    traceX m lam t n = (matM m lam t n).trace := by
  simp [traceX_def, tracePolyX_def, matM_def, Matrix.trace_fin_two]

/-- Pointwise identity $y_n(t) = \mathrm{tr}(M_n(t) N_n(t))$. -/
theorem traceY_eq_trace_matM_mul_matN (m : ℕ) (lam t : ℝ) (n : ℕ) :
    traceY m lam t n = (matM m lam t n * matN m lam t n).trace := by
  rw [traceY_def, tracePolyY_def, matM_def, matN_def, ← map_mul]
  simp [Matrix.trace_fin_two]

private def siteTransferZeroProd (m : ℕ) (lam t : ℝ) : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | k + 1 => siteTransferMatrix m lam t (k : ℤ) * siteTransferZeroProd m lam t k

private lemma siteTransferZeroProd_succ_eq_mul_zero (m : ℕ) (lam t : ℝ) (k : ℕ) :
    siteTransferZeroProd m lam t (k + 1) =
      siteTransferProd m lam t k * siteTransferMatrix m lam t 0 := by
  induction k with
  | zero => simp [siteTransferZeroProd]
  | succ k ih => rw [siteTransferZeroProd, ih, ← mul_assoc, ← siteTransferProd_succ]

private lemma evalSymbolTransfer_take_gtmIterWord {m n : ℕ} (hm : 1 ≤ m) (lam t : ℝ) :
    ∀ k ≤ (2 * m) ^ n,
      evalSymbolTransfer lam t ((gtmIterWord m n).take k) = siteTransferZeroProd m lam t k := by
  intro k hk
  induction k with
  | zero => simp [siteTransferZeroProd]
  | succ k ih =>
    have hk_lt : k < (gtmIterWord m n).length := by rw [length_gtmIterWord]; omega
    rw [List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some,
      evalSymbolTransfer_append, evalSymbolTransfer_cons, evalSymbolTransfer_nil, one_mul,
      ih (by omega), siteTransferZeroProd, siteTransferMatrix_eq_letterTransferMatrix,
      gtmSeq_nonneg_eq_getElem (n := n) hm (by omega)]

/-- Exact agreement between the 1-indexed periodic transfer trace
$\mathrm{tr}(T_{(2m)^n} \cdots T_2 T_1)$ and $x_n(t) = \mathrm{tr}(M_n(t))$ for $m \ge 2$ and
$n \ge 1$. -/
theorem trace_siteTransferProd_eq_traceX {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (lam t : ℝ) :
    (siteTransferProd m lam t ((2 * m) ^ n)).trace = traceX m lam t n := by
  obtain ⟨K, hK⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_pow n (2 * m) (by omega))
  have htake : evalSymbolTransfer lam t (gtmIterWord m n) =
      siteTransferZeroProd m lam t ((2 * m) ^ n) := by
    have h := evalSymbolTransfer_take_gtmIterWord (m := m) (n := n) (by omega) lam t
      ((2 * m) ^ n) le_rfl
    rwa [List.take_of_length_le (by rw [length_gtmIterWord])] at h
  have hmatM : matM m lam t n = siteTransferProd m lam t K * siteTransferMatrix m lam t 0 := by
    rw [← evalSymbolTransfer_gtmIterWord, htake, hK, siteTransferZeroProd_succ_eq_mul_zero]
  have hTL : siteTransferMatrix m lam t ((K + 1 : ℕ) : ℤ) = siteTransferMatrix m lam t 0 := by
    rw [← hK, siteTransferMatrix_eq_letterTransferMatrix,
      siteTransferMatrix_eq_letterTransferMatrix, gtmSeq_zero]
    have hcast : (((2 * m) ^ n : ℕ) : ℤ) = ((2 * m) ^ n : ℤ) := by push_cast; rfl
    rw [hcast, gtmSeq_pow hm hn]
  rw [traceX_eq_trace_matM, hmatM, hK, siteTransferProd_succ, hTL, Matrix.trace_mul_comm]

/-- Level-$n$ trace-band preimage $\sigma_n = \{t \in \mathbb{R} \mid |x_n(t)| \le 2\}$. -/
def sigmaSet (m : ℕ) (lam : ℝ) (n : ℕ) : Set ℝ := {t : ℝ | |traceX m lam t n| ≤ 2}

/-- Definitional expansion of `sigmaSet`. -/
theorem sigmaSet_def (m : ℕ) (lam : ℝ) (n : ℕ) :
    sigmaSet m lam n = {t : ℝ | |traceX m lam t n| ≤ 2} := rfl

/-- Membership characterization for `sigmaSet`. -/
@[simp, grind =]
theorem mem_sigmaSet_iff {m : ℕ} {lam t : ℝ} {n : ℕ} :
    t ∈ sigmaSet m lam n ↔ |traceX m lam t n| ≤ 2 := Iff.rfl

/-! ### 4. Chebyshev Polynomials `chebD`, Kolář–Ali Recurrence, and Analytic Bounds -/

/-- Rescaled Chebyshev polynomial of the second kind $d_k(X) = S_{k-1}(X) \in \mathbb{R}[X]$,
satisfying $d_0 = 0$, $d_1 = 1$, and $d_{k+2}(X) = X d_{k+1}(X) - d_k(X)$. -/
noncomputable def chebD (k : ℕ) : ℝ[X] := Polynomial.Chebyshev.S ℝ ((k : ℤ) - 1)

/-- Definitional expansion of `chebD`. -/
theorem chebD_def (k : ℕ) : chebD k = Polynomial.Chebyshev.S ℝ ((k : ℤ) - 1) := rfl

/-- Base value $d_0 = 0$. -/
@[simp, grind =]
theorem chebD_zero : chebD 0 = 0 := by simp [chebD_def]

/-- Base value $d_1 = 1$. -/
@[simp, grind =]
theorem chebD_one : chebD 1 = 1 := by simp [chebD_def]

/-- Evaluation $d_2(X) = X$. -/
theorem chebD_two : chebD 2 = Polynomial.X := by
  rw [chebD_def, show ((2 : ℕ) : ℤ) - 1 = 1 by ring, Polynomial.Chebyshev.S_one]

/-- Evaluation $d_3(X) = X^2 - 1$. -/
theorem chebD_three : chebD 3 = Polynomial.X ^ 2 - 1 := by
  rw [chebD_def, show ((3 : ℕ) : ℤ) - 1 = 2 by ring, Polynomial.Chebyshev.S_two]

/-- Three-term Chebyshev recurrence $d_{k+2}(X) = X d_{k+1}(X) - d_k(X)$. -/
theorem chebD_add_two (k : ℕ) :
    chebD (k + 2) = Polynomial.X * chebD (k + 1) - chebD k := by
  rw [chebD_def, chebD_def, chebD_def,
    show ((k + 2 : ℕ) : ℤ) - 1 = (k : ℤ) + 1 by push_cast; ring,
    show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by push_cast; ring, Polynomial.Chebyshev.S_add_one]

/-- Evaluation $d_4(X) = X^3 - 2X$. -/
theorem chebD_four : chebD 4 = Polynomial.X ^ 3 - 2 * Polynomial.X := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, chebD_add_two, chebD_three, chebD_two]; ring

private lemma chebyshevS_mul_C_eq_add (m k : ℤ) :
    Polynomial.Chebyshev.S ℝ m * Polynomial.Chebyshev.C ℝ k =
      Polynomial.Chebyshev.S ℝ (m + k) + Polynomial.Chebyshev.S ℝ (m - k) := by
  induction k using Polynomial.Chebyshev.induct with
  | zero => simp [mul_two]
  | one => rw [Polynomial.Chebyshev.C_one, Polynomial.Chebyshev.S_add_one]; ring
  | add_two k ih1 ih2 =>
    have h1 := Polynomial.Chebyshev.S_add_two ℝ (m + k)
    have h2 := Polynomial.Chebyshev.S_sub_two ℝ (m - k)
    have h3 := Polynomial.Chebyshev.C_add_two ℝ k
    linear_combination (norm := ring_nf)
      Polynomial.Chebyshev.S ℝ m * h3 - h1 - h2 + (Polynomial.X : ℝ[X]) * ih1 - ih2
  | neg_add_one k ih1 ih2 =>
    have h1 := Polynomial.Chebyshev.S_add_two ℝ (m + (-k - 1))
    have h2 := Polynomial.Chebyshev.S_sub_two ℝ (m - (-k - 1))
    have h3 := Polynomial.Chebyshev.C_add_two ℝ (-k - 1)
    linear_combination (norm := ring_nf)
      Polynomial.Chebyshev.S ℝ m * h3 - h1 - h2 + (Polynomial.X : ℝ[X]) * ih1 - ih2

/-- Duplication factorization $d_{2k}(X) = d_k(X) C_k(X)$ in $\mathbb{R}[X]$. -/
theorem chebD_two_mul (k : ℕ) :
    chebD (2 * k) = chebD k * Polynomial.Chebyshev.C ℝ (k : ℤ) := by
  rw [chebD_def, chebD_def, chebyshevS_mul_C_eq_add,
    show (k : ℤ) - 1 + (k : ℤ) = ((2 * k : ℕ) : ℤ) - 1 by push_cast; ring,
    show (k : ℤ) - 1 - (k : ℤ) = -1 by ring, Polynomial.Chebyshev.S_neg_one, add_zero]

private lemma trace_pow_mul_pow_eq_of_trace_eq {R : Type*} [CommRing R]
    {A B : Matrix (Fin 2) (Fin 2) R} (hA : A.det = 1) (hB : B.det = 1)
    (htr : A.trace = B.trace) (k : ℕ) :
    (A ^ k * B ^ k).trace =
      (Polynomial.Chebyshev.S R ((k : ℤ) - 1)).eval A.trace ^ 2 * ((A * B).trace - 2) + 2 := by
  rw [PaperLib.Matrix.trace_pow_mul_pow_eq hA hB k k, ← htr]
  have hrec := congrArg (Polynomial.eval A.trace) (Polynomial.Chebyshev.S_eq R (k : ℤ))
  have hsq := congrArg (Polynomial.eval A.trace)
    (Polynomial.Chebyshev.S_sq_add_S_sq R ((k : ℤ) - 2))
  rw [show (k : ℤ) - 2 + 1 = (k : ℤ) - 1 by ring] at hsq
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one] at hrec hsq
  linear_combination -(Polynomial.Chebyshev.S R ((k : ℤ) - 2)).eval A.trace * hrec + 2 * hsq

private lemma eval_S_poly_eq_comp (z : ℤ) (p : ℝ[X]) :
    (Polynomial.Chebyshev.S ℝ[X] z).eval p = (Polynomial.Chebyshev.S ℝ z).comp p := by
  induction z using Polynomial.Chebyshev.induct with
  | zero => simp
  | one => simp
  | add_two k ih1 ih2 =>
    rw [Polynomial.Chebyshev.S_add_two, Polynomial.Chebyshev.S_add_two, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.sub_comp, Polynomial.mul_comp,
      Polynomial.X_comp, ih1, ih2]
  | neg_add_one k ih1 ih2 =>
    rw [Polynomial.Chebyshev.S_sub_one, Polynomial.Chebyshev.S_sub_one, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.sub_comp, Polynomial.mul_comp,
      Polynomial.X_comp, ih1, ih2]

/-- Kolář–Ali polynomial trace recurrence for $x_{n+1}$ ($n \ge 1$):
$x_{n+1} = d_m(x_n)^2 (y_n - 2) + 2$. -/
theorem tracePolyX_succ (m : ℕ) (lam : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    tracePolyX m lam (n + 1) =
      (chebD m).comp (tracePolyX m lam n) ^ 2 * (tracePolyY m lam n - 2) + 2 := by
  have htr : (polyN m lam n).trace = (polyM m lam n).trace :=
    (trace_polyM_eq_trace_polyN m lam hn).symm
  have h := trace_pow_mul_pow_eq_of_trace_eq (det_polyN m lam n) (det_polyM m lam n) htr m
  rw [tracePolyX_def, polyM_succ, h, htr, eval_S_poly_eq_comp, ← chebD_def, ← tracePolyX_def,
    Matrix.trace_mul_comm (polyN m lam n), ← tracePolyY_def]

/-- Kolář–Ali polynomial trace recurrence for $y_{n+1}$ ($n \ge 1$):
$y_{n+1} = d_{2m}(x_n)^2 (y_n - 2) + 2$. -/
theorem tracePolyY_succ (m : ℕ) (lam : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    tracePolyY m lam (n + 1) =
      (chebD (2 * m)).comp (tracePolyX m lam n) ^ 2 * (tracePolyY m lam n - 2) + 2 := by
  have hcyc : (polyM m lam (n + 1) * polyN m lam (n + 1)).trace =
      (polyM m lam n ^ (2 * m) * polyN m lam n ^ (2 * m)).trace := by
    rw [polyM_succ, polyN_succ,
      show polyN m lam n ^ m * polyM m lam n ^ m * (polyM m lam n ^ m * polyN m lam n ^ m) =
        polyN m lam n ^ m * ((polyM m lam n ^ m * polyM m lam n ^ m) * polyN m lam n ^ m) by
          simp only [mul_assoc],
      Matrix.trace_mul_comm, mul_assoc, ← pow_add, ← pow_add, ← two_mul]
  rw [tracePolyY_def, hcyc,
    trace_pow_mul_pow_eq_of_trace_eq (det_polyM m lam n) (det_polyN m lam n)
      (trace_polyM_eq_trace_polyN m lam hn) (2 * m),
    eval_S_poly_eq_comp, ← chebD_def, ← tracePolyX_def, ← tracePolyY_def]

/-- Pointwise Kolář–Ali recurrence $x_{n+1}(t) = d_m(x_n(t))^2 (y_n(t) - 2) + 2$ for $n \ge 1$. -/
theorem traceX_succ (m : ℕ) (lam t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    traceX m lam t (n + 1) =
      (chebD m).eval (traceX m lam t n) ^ 2 * (traceY m lam t n - 2) + 2 := by
  simpa only [traceX_def, traceY_def, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_comp, Polynomial.eval_ofNat] using
    congrArg (Polynomial.eval t) (tracePolyX_succ m lam hn)

/-- Pointwise Kolář–Ali recurrence $y_{n+1}(t) = d_{2m}(x_n(t))^2 (y_n(t) - 2) + 2$ for
$n \ge 1$. -/
theorem traceY_succ (m : ℕ) (lam t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    traceY m lam t (n + 1) =
      (chebD (2 * m)).eval (traceX m lam t n) ^ 2 * (traceY m lam t n - 2) + 2 := by
  simpa only [traceX_def, traceY_def, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_comp, Polynomial.eval_ofNat] using
    congrArg (Polynomial.eval t) (tracePolyY_succ m lam hn)

/-- Specialization of `tracePolyX_succ` to $m = 2$ ($n \ge 1$): $x_{n+1} = x_n^2 (y_n - 2) + 2$. -/
theorem tracePolyX_two_succ (lam : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    tracePolyX 2 lam (n + 1) = tracePolyX 2 lam n ^ 2 * (tracePolyY 2 lam n - 2) + 2 := by
  rw [tracePolyX_succ 2 lam hn, chebD_two, Polynomial.X_comp]

/-- Specialization of `tracePolyY_succ` to $m = 2$ ($n \ge 1$):
$y_{n+1} = (x_n^3 - 2x_n)^2 (y_n - 2) + 2$. -/
theorem tracePolyY_two_succ (lam : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    tracePolyY 2 lam (n + 1) =
      (tracePolyX 2 lam n ^ 3 - 2 * tracePolyX 2 lam n) ^ 2 * (tracePolyY 2 lam n - 2) + 2 := by
  rw [tracePolyY_succ 2 lam hn, show 2 * 2 = 4 from rfl, chebD_four]
  simp [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.mul_comp]

/-- Pointwise specialization $x_{n+1}(t) = x_n(t)^2 (y_n(t) - 2) + 2$ for $m = 2$, $n \ge 1$. -/
theorem traceX_two_succ (lam t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    traceX 2 lam t (n + 1) = traceX 2 lam t n ^ 2 * (traceY 2 lam t n - 2) + 2 := by
  rw [traceX_succ 2 lam t hn, chebD_two, Polynomial.eval_X]

/-- Pointwise specialization $y_{n+1}(t) = (x_n(t)^3 - 2x_n(t))^2 (y_n(t) - 2) + 2$ for $m = 2$,
$n \ge 1$. -/
theorem traceY_two_succ (lam t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    traceY 2 lam t (n + 1) =
      (traceX 2 lam t n ^ 3 - 2 * traceX 2 lam t n) ^ 2 * (traceY 2 lam t n - 2) + 2 := by
  rw [traceY_succ 2 lam t hn, show 2 * 2 = 4 from rfl, chebD_four]; simp

/-- Elimination identity $y_{n+1} - 2 = (x_{n+1} - 2)(x_n^2 - 2)^2$ for $m = 2$ and $n \ge 1$. -/
theorem tracePolyY_two_succ_sub_two (lam : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    tracePolyY 2 lam (n + 1) - 2 =
      (tracePolyX 2 lam (n + 1) - 2) * (tracePolyX 2 lam n ^ 2 - 2) ^ 2 := by
  rw [tracePolyY_two_succ lam hn, tracePolyX_two_succ lam hn]; ring

/-- Pointwise elimination identity $y_{n+1}(t) - 2 = (x_{n+1}(t) - 2)(x_n(t)^2 - 2)^2$ for $m = 2$
and $n \ge 1$. -/
theorem traceY_two_succ_sub_two (lam t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    traceY 2 lam t (n + 1) - 2 =
      (traceX 2 lam t (n + 1) - 2) * (traceX 2 lam t n ^ 2 - 2) ^ 2 := by
  rw [traceY_two_succ lam t hn, traceX_two_succ lam t hn]; ring

/-- Two-step polynomial recurrence $x_{n+2} = x_{n+1}^2 (x_{n+1} - 2)(x_n^2 - 2)^2 + 2$ for
$m = 2$ and $n \ge 1$. -/
theorem tracePolyX_two_add_two (lam : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    tracePolyX 2 lam (n + 2) =
      tracePolyX 2 lam (n + 1) ^ 2 * (tracePolyX 2 lam (n + 1) - 2) *
        (tracePolyX 2 lam n ^ 2 - 2) ^ 2 + 2 := by
  rw [show n + 2 = (n + 1) + 1 from rfl, tracePolyX_two_succ lam (by omega),
    tracePolyY_two_succ_sub_two lam hn]; ring

/-- Pointwise two-step recurrence $x_{n+2}(t) = x_{n+1}(t)^2 (x_{n+1}(t) - 2)(x_n(t)^2 - 2)^2 + 2$
for $m = 2$ and $n \ge 1$. -/
theorem traceX_two_add_two (lam t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    traceX 2 lam t (n + 2) =
      traceX 2 lam t (n + 1) ^ 2 * (traceX 2 lam t (n + 1) - 2) *
        (traceX 2 lam t n ^ 2 - 2) ^ 2 + 2 := by
  rw [show n + 2 = (n + 1) + 1 from rfl, traceX_two_succ lam t (by omega),
    traceY_two_succ_sub_two lam t hn]; ring

private lemma trace_mul_swap_sub_two_eq_add_det_comm {R : Type*} [CommRing R]
    {A B : Matrix (Fin 2) (Fin 2) R} (hA : A.det = 1) (hB : B.det = 1) :
    (B * A * (A * B)).trace - 2 = ((B * A).trace ^ 2 - 4) + (A * B - B * A).det := by
  let SA : Matrix.SpecialLinearGroup (Fin 2) R := ⟨A, hA⟩
  let SB : Matrix.SpecialLinearGroup (Fin 2) R := ⟨B, hB⟩
  have h1 := Matrix.SpecialLinearGroup.trace_commutatorElement_fin_two SA SB
  have h2 := Matrix.SpecialLinearGroup.trace_commutatorElement_sub_two_fin_two SA SB
  rw [Matrix.SpecialLinearGroup.coe_mul] at h1
  have hcyc : (B * A * (A * B)).trace = (A ^ 2 * B ^ 2).trace := by
    rw [show B * A * (A * B) = B * ((A * A) * B) by simp only [mul_assoc], Matrix.trace_mul_comm,
      mul_assoc, sq, sq]
  have hpow : (A ^ 2 * B ^ 2).trace =
      A.trace * B.trace * (A * B).trace - A.trace ^ 2 - B.trace ^ 2 + 2 := by
    rw [Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two A,
      Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two B, hA, hB]
    simp only [one_smul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    ring
  have hcomm : (B * A).trace = (A * B).trace := Matrix.trace_mul_comm B A
  dsimp only [SA, SB] at h1 h2
  linear_combination hcyc + hpow + h1 - h2 - ((B * A).trace + (A * B).trace) * hcomm

/-- Initial level-$1$ commutator identity
$y_1(t) - 2 = (x_1(t)^2 - 4) - 4\lambda^2 d_m(t - \lambda)^2 d_m(t + \lambda)^2$. -/
theorem traceY_one_sub_two (m : ℕ) (lam t : ℝ) :
    traceY m lam t 1 - 2 =
      (traceX m lam t 1 ^ 2 - 4) -
        4 * lam ^ 2 * (chebD m).eval (t - lam) ^ 2 * (chebD m).eval (t + lam) ^ 2 := by
  set M0 := matM m lam t 0
  set N0 := matN m lam t 0
  have hM0_det : M0.det = 1 := det_matM m lam t 0
  have hN0_det : N0.det = 1 := det_matN m lam t 0
  have hM0_tr : M0.trace = t - lam := by simp [M0, matM_zero, Matrix.trace_fin_two]
  have hN0_tr : N0.trace = t + lam := by simp [N0, matN_zero, Matrix.trace_fin_two]
  have hcomm_pow : M0 ^ m * N0 ^ m - N0 ^ m * M0 ^ m =
      ((chebD m).eval (t - lam) * (chebD m).eval (t + lam)) • (M0 * N0 - N0 * M0) := by
    rw [PaperLib.Matrix.pow_eq_chebyshevS_smul_sub hM0_det m,
      PaperLib.Matrix.pow_eq_chebyshevS_smul_sub hN0_det m, hM0_tr, hN0_tr, ← chebD_def]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  have hdet0 : (M0 * N0 - N0 * M0).det = -4 * lam ^ 2 := by
    simp only [M0, N0, matM_zero, matN_zero, Matrix.det_fin_two, Matrix.sub_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [traceY_eq_trace_matM_mul_matN, traceX_eq_trace_matM, matM_succ, matN_succ,
    trace_mul_swap_sub_two_eq_add_det_comm (by rw [Matrix.det_pow, hM0_det, one_pow])
      (by rw [Matrix.det_pow, hN0_det, one_pow]),
    hcomm_pow, Matrix.det_smul, Fintype.card_fin, hdet0]
  ring

/-- Trigonometric product formula $d_k(2\cos\theta)\sin\theta = \sin(k\theta)$. -/
theorem chebD_eval_two_mul_cos_mul_sin (k : ℕ) (θ : ℝ) :
    (chebD k).eval (2 * Real.cos θ) * Real.sin θ = Real.sin ((k : ℝ) * θ) := by
  rw [chebD_def, Polynomial.Chebyshev.S_two_mul_real_cos]; congr 1; push_cast; ring

/-- Trigonometric quotient formula $d_k(2\cos\theta) = \sin(k\theta) / \sin\theta$ whenever
$\sin\theta \ne 0$. -/
theorem chebD_eval_two_mul_cos {k : ℕ} {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    (chebD k).eval (2 * Real.cos θ) = Real.sin ((k : ℝ) * θ) / Real.sin θ :=
  eq_div_of_mul_eq hsin (chebD_eval_two_mul_cos_mul_sin k θ)

/-- Interior roots $d_k(2\cos(j\pi / k)) = 0$ for $1 \le j < k$. -/
theorem chebD_eval_two_mul_cos_pi_div {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j < k) :
    (chebD k).eval (2 * Real.cos ((j : ℝ) * Real.pi / (k : ℝ))) = 0 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hjk' : (j : ℝ) < (k : ℝ) := by exact_mod_cast hjk
  set θ := (j : ℝ) * Real.pi / (k : ℝ)
  have hθ_pos : 0 < θ := div_pos (mul_pos hj_pos Real.pi_pos) hk_pos
  have hθ_lt : θ < Real.pi := (div_lt_iff₀ hk_pos).mpr (by nlinarith [Real.pi_pos])
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt).ne'
  rw [chebD_eval_two_mul_cos hsin, show (k : ℝ) * θ = (j : ℝ) * Real.pi from
    mul_div_cancel₀ _ hk_pos.ne', Real.sin_nat_mul_pi, zero_div]

private lemma arccos_half_eq_and_sin_ge {t : ℝ}
    (ht : t ∈ Set.Icc (-Real.sqrt 2) (Real.sqrt 2)) :
    2 * Real.cos (Real.arccos (t / 2)) = t ∧
      Real.sqrt 2 / 2 ≤ Real.sin (Real.arccos (t / 2)) := by
  have hs2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ht_sq : t ^ 2 ≤ 2 := by
    have habs : |t| ≤ |Real.sqrt 2| := by
      rw [abs_of_nonneg (Real.sqrt_nonneg 2)]; exact abs_le.mpr ⟨ht.1, ht.2⟩
    simpa only [hsq2] using sq_le_sq.mpr habs
  have hcos : Real.cos (Real.arccos (t / 2)) = t / 2 :=
    Real.cos_arccos (by linarith [ht.1]) (by linarith [ht.2])
  refine ⟨by linarith, ?_⟩
  rw [Real.sin_arccos]
  exact (Real.le_sqrt (by positivity) (by nlinarith)).mpr (by nlinarith)

/-- Uniform upper bound $|d_k(t)| \le \sqrt{2}$ on $[-\sqrt{2}, \sqrt{2}]$. -/
theorem abs_chebD_eval_le_sqrt_two (k : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (-Real.sqrt 2) (Real.sqrt 2)) :
    |(chebD k).eval t| ≤ Real.sqrt 2 := by
  obtain ⟨ht_eq, hsin_ge⟩ := arccos_half_eq_and_sin_ge ht
  set θ := Real.arccos (t / 2)
  have hsin_nn : 0 ≤ Real.sin θ := le_trans (by positivity) hsin_ge
  have hprod : |(chebD k).eval t| * (Real.sqrt 2 / 2) ≤ 1 :=
    calc |(chebD k).eval t| * (Real.sqrt 2 / 2)
        ≤ |(chebD k).eval t| * Real.sin θ := mul_le_mul_of_nonneg_left hsin_ge (abs_nonneg _)
      _ = |(chebD k).eval (2 * Real.cos θ) * Real.sin θ| := by
          rw [ht_eq, abs_mul, abs_of_nonneg hsin_nn]
      _ = |Real.sin ((k : ℝ) * θ)| := by rw [chebD_eval_two_mul_cos_mul_sin]
      _ ≤ 1 := Real.abs_sin_le_one _
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hmul := mul_le_mul_of_nonneg_right hprod (Real.sqrt_nonneg 2)
  nlinarith

/-- Trigonometric derivative identity
$2\sin^3\theta\, d_k'(2\cos\theta) = \sin((k-1)\theta) - (k-1)\cos(k\theta)\sin\theta$. -/
theorem two_mul_sin_cube_mul_chebD_derivative_eval (k : ℕ) (θ : ℝ) :
    2 * Real.sin θ ^ 3 * (Polynomial.derivative (chebD k)).eval (2 * Real.cos θ) =
      Real.sin (((k : ℝ) - 1) * θ) - ((k : ℝ) - 1) * Real.cos ((k : ℝ) * θ) * Real.sin θ := by
  have hp : HasDerivAt (fun x ↦ (chebD k).eval x)
      ((Polynomial.derivative (chebD k)).eval (2 * Real.cos θ)) (2 * Real.cos θ) :=
    Polynomial.hasDerivAt (chebD k) (2 * Real.cos θ)
  have hf := (hp.comp θ ((Real.hasDerivAt_cos θ).const_mul 2)).mul (Real.hasDerivAt_sin θ)
  have hg := (Real.hasDerivAt_sin ((k : ℝ) * θ)).comp θ ((hasDerivAt_id θ).const_mul (k : ℝ))
  have hfg : ((fun x ↦ (chebD k).eval x) ∘ fun φ ↦ 2 * Real.cos φ) * Real.sin =
      (Real.sin ∘ fun φ ↦ (k : ℝ) * φ) :=
    funext fun φ ↦ chebD_eval_two_mul_cos_mul_sin k φ
  have hmul := congrArg (· * Real.sin θ) (hf.unique (hfg ▸ hg))
  dsimp only [Function.comp_apply] at hmul
  have hsin_sub : Real.sin (((k : ℝ) - 1) * θ) =
      Real.sin ((k : ℝ) * θ) * Real.cos θ - Real.cos ((k : ℝ) * θ) * Real.sin θ := by
    rw [show ((k : ℝ) - 1) * θ = (k : ℝ) * θ - θ by ring, Real.sin_sub]
  linear_combination -hmul - hsin_sub + Real.cos θ * chebD_eval_two_mul_cos_mul_sin k θ

/-- Uniform derivative bound $|d_k'(t)| \le \sqrt{2}\,k$ on $[-\sqrt{2}, \sqrt{2}]$. -/
theorem abs_chebD_derivative_eval_le (k : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (-Real.sqrt 2) (Real.sqrt 2)) :
    |(Polynomial.derivative (chebD k)).eval t| ≤ Real.sqrt 2 * (k : ℝ) := by
  rcases k with _ | m
  · simp
  · obtain ⟨ht_eq, hsin_ge⟩ := arccos_half_eq_and_sin_ge ht
    set θ := Real.arccos (t / 2)
    have hsin_nn : 0 ≤ Real.sin θ := le_trans (by positivity) hsin_ge
    have h2sin_nn : 0 ≤ 2 * Real.sin θ ^ 3 := mul_nonneg (by norm_num) (pow_nonneg hsin_nn 3)
    have hcube_ge : (Real.sqrt 2 / 2) ^ 3 ≤ Real.sin θ ^ 3 :=
      pow_le_pow_left₀ (by positivity) hsin_ge 3
    have hm0 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) - 1 := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; push_cast; linarith
    have hcs : |Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.sin θ| ≤ 1 := by
      rw [abs_mul]
      nlinarith [Real.abs_cos_le_one (((m + 1 : ℕ) : ℝ) * θ), Real.abs_sin_le_one θ,
        abs_nonneg (Real.cos (((m + 1 : ℕ) : ℝ) * θ))]
    have hnum : |Real.sin ((((m + 1 : ℕ) : ℝ) - 1) * θ) -
        (((m + 1 : ℕ) : ℝ) - 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.sin θ| ≤
        ((m + 1 : ℕ) : ℝ) :=
      calc |Real.sin ((((m + 1 : ℕ) : ℝ) - 1) * θ) -
              (((m + 1 : ℕ) : ℝ) - 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.sin θ|
          ≤ |Real.sin ((((m + 1 : ℕ) : ℝ) - 1) * θ)| +
              |(((m + 1 : ℕ) : ℝ) - 1) * (Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.sin θ)| := by
            simpa only [mul_assoc] using abs_sub _ _
        _ = |Real.sin ((((m + 1 : ℕ) : ℝ) - 1) * θ)| +
              (((m + 1 : ℕ) : ℝ) - 1) * |Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.sin θ| := by
            rw [abs_mul, abs_of_nonneg hm0]
        _ ≤ 1 + (((m + 1 : ℕ) : ℝ) - 1) * 1 := by gcongr; exact Real.abs_sin_le_one _
        _ = ((m + 1 : ℕ) : ℝ) := by ring
    have hprod : 2 * (Real.sqrt 2 / 2) ^ 3 *
        |(Polynomial.derivative (chebD (m + 1))).eval t| ≤ ((m + 1 : ℕ) : ℝ) :=
      calc 2 * (Real.sqrt 2 / 2) ^ 3 * |(Polynomial.derivative (chebD (m + 1))).eval t|
          ≤ 2 * Real.sin θ ^ 3 * |(Polynomial.derivative (chebD (m + 1))).eval t| := by gcongr
        _ = |2 * Real.sin θ ^ 3 *
              (Polynomial.derivative (chebD (m + 1))).eval (2 * Real.cos θ)| := by
            rw [← ht_eq, abs_mul, abs_of_nonneg h2sin_nn]
        _ ≤ ((m + 1 : ℕ) : ℝ) := by rw [two_mul_sin_cube_mul_chebD_derivative_eval]; exact hnum
    have hhalf : Real.sqrt 2 * (2 * (Real.sqrt 2 / 2) ^ 3) = 1 := by
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc Real.sqrt 2 * (2 * (Real.sqrt 2 / 2) ^ 3) = (Real.sqrt 2 ^ 2) ^ 2 / 4 := by ring
        _ = 1 := by rw [hsq2]; norm_num
    calc |(Polynomial.derivative (chebD (m + 1))).eval t|
        = Real.sqrt 2 * (2 * (Real.sqrt 2 / 2) ^ 3 *
            |(Polynomial.derivative (chebD (m + 1))).eval t|) := by
          rw [← mul_assoc, hhalf, one_mul]
      _ ≤ Real.sqrt 2 * ((m + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hprod (Real.sqrt_nonneg 2)

/-- Interior duplication bound $|d_{2k}(t)| \le 2|d_k(t)|$ for $t \in [-2, 2]$. -/
theorem abs_chebD_two_mul_eval_le (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-2 : ℝ) 2) :
    |(chebD (2 * k)).eval t| ≤ 2 * |(chebD k).eval t| := by
  set θ := Real.arccos (t / 2)
  have ht_eq : 2 * Real.cos θ = t := by
    linarith [Real.cos_arccos (x := t / 2) (by linarith [ht.1]) (by linarith [ht.2])]
  have hC : |(Polynomial.Chebyshev.C ℝ (k : ℤ)).eval t| ≤ 2 := by
    rw [← ht_eq, Polynomial.Chebyshev.C_two_mul_real_cos, abs_mul, abs_of_nonneg (by norm_num)]
    linarith [Real.abs_cos_le_one (((k : ℤ) : ℝ) * θ)]
  rw [chebD_two_mul, Polynomial.eval_mul, abs_mul, mul_comm 2]
  exact mul_le_mul_of_nonneg_left hC (abs_nonneg _)

/-- Exterior linear lower bound $k \le |d_k(t)|$ whenever $2 \le |t|$. -/
theorem natCast_le_abs_chebD_eval (k : ℕ) {t : ℝ} (ht : 2 ≤ |t|) :
    (k : ℝ) ≤ |(chebD k).eval t| := by
  rcases k with _ | m
  · simp
  · rw [chebD_def, show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring, Nat.cast_add,
      Nat.cast_one]
    exact PaperLib.Polynomial.Chebyshev.natCast_add_one_le_abs_S_eval ht m

/-- Exterior duplication lower bound $2|d_k(t)| \le |d_{2k}(t)|$ for $k \ge 1$ and $2 \le |t|$. -/
theorem two_mul_abs_chebD_le_abs_chebD_two_mul {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 2 ≤ |t|) :
    2 * |(chebD k).eval t| ≤ |(chebD (2 * k)).eval t| := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hC_pos : 2 ≤ (Polynomial.Chebyshev.C ℝ ((m + 1 : ℕ) : ℤ)).eval |t| := by
    rcases m with _ | j
    · simpa using ht
    · have h1 := Polynomial.Chebyshev.C_eq_S_sub_X_mul_S ℝ ((j + 2 : ℕ) : ℤ)
      have h2 := Polynomial.Chebyshev.S_add_two ℝ (j : ℤ)
      rw [show ((j + 2 : ℕ) : ℤ) - 1 = ((j + 1 : ℕ) : ℤ) by push_cast; ring] at h1
      rw [show (j : ℤ) + 2 = ((j + 2 : ℕ) : ℤ) by push_cast; ring,
        show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by push_cast; ring] at h2
      have hCS : Polynomial.Chebyshev.C ℝ ((j + 2 : ℕ) : ℤ) =
          Polynomial.Chebyshev.S ℝ ((j + 2 : ℕ) : ℤ) - Polynomial.Chebyshev.S ℝ (j : ℤ) := by
        linear_combination h1 + h2
      have heval := congrArg (Polynomial.eval |t|) hCS
      simp only [Polynomial.eval_sub] at heval
      linarith [heval, PaperLib.Polynomial.Chebyshev.one_le_S_eval_succ_sub ht j,
        PaperLib.Polynomial.Chebyshev.one_le_S_eval_succ_sub ht (j + 1)]
  have hC_abs : 2 ≤ |(Polynomial.Chebyshev.C ℝ ((m + 1 : ℕ) : ℤ)).eval t| := by
    rcases le_total 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0] at hC_pos; exact hC_pos.trans (le_abs_self _)
    · have hneg : (Polynomial.Chebyshev.C ℝ ((m + 1 : ℕ) : ℤ)).eval t =
          (((m + 1 : ℕ) : ℤ).negOnePow : ℝ) *
            (Polynomial.Chebyshev.C ℝ ((m + 1 : ℕ) : ℤ)).eval |t| := by
        rw [abs_of_nonpos ht0]
        simpa only [neg_neg] using
          PaperLib.Polynomial.Chebyshev.C_eval_neg ℝ ((m + 1 : ℕ) : ℤ) (-t)
      rw [hneg, abs_mul, Int.coe_negOnePow, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact hC_pos.trans (le_abs_self _)
  rw [chebD_two_mul, Polynomial.eval_mul, abs_mul, mul_comm 2]
  exact mul_le_mul_of_nonneg_left hC_abs (abs_nonneg _)

end Papers.arxiv_2202_08592
