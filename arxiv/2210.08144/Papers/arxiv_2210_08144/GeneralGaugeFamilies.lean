module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. C. Vestal, Z. E. Musielak, "Null
   Lagrangians and Gauge Functions in Dynamical Systems: Forces and Nonlinearities",
   arXiv:2210.08144 (v1), https://arxiv.org/abs/2210.08144. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_08144.Foundations

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# General Separated Gauge Functions and Null Lagrangian Families

Formalization of the three nested families of separated gauge functions, induced null
Lagrangians, partial null-Lagrangian identities, resulting forces, and hierarchy reductions from
Section 2.3 (Eqs. –) of `JPA_vm.tex`
(`arXiv:2210.08144v1`), under standard Lean axioms.

## Main declarations

* `monomialGaugeTerm`, `monomialNullLagTerm`, `monomialForceTerm`, `finiteGaugeG1`,
  `finiteNullLagG1`, `finiteForceG1`, `seriesGaugeG1`, `seriesNullLagG1`, `seriesForceG1`:
  bivariate power-series family `\Phi_{g1}(x, t) = \sum_{m, n \ge 1} C_{m,n} x^m t^n`, termwise
  and finite/infinite series identities, `m = n = 1` specialization, and local dominated
  convergence on open balls.
* `polyTimeGaugeTerm`, `polyTimeNullLagTerm`, `polyTimeForceTerm`, `finiteGaugeG2`,
  `finiteNullLagG2`, `finiteForceG2`, `seriesGaugeG2`, `seriesNullLagG2`, `seriesForceG2`,
  `forall_polyTimeForceTerm_one_eq_iff`, `erratum_f1_shift_counterexample`: polynomial-in-`x` /
  differentiable-in-`t` family `\Phi_{g2}(x, t) = \sum_{m \ge 1} c_m x^m f_m(t)`, termwise and
  series identities, and exact affine-shift characterization of constant force at `m = 1`.
* `sepGaugeTerm`, `sepNullLagTerm`, `sepForceTerm`, `finiteGaugeG3`, `finiteNullLagG3`,
  `finiteForceG3`, `seriesGaugeG3`, `seriesNullLagG3`, `seriesForceG3`, and hierarchy reduction
  theorems embedding `constForceGauge`, `\Phi_{g1}`, and `\Phi_{g2}` into `\Phi_{g3}`.

## Source correspondence

Read against `JPA_vm.tex`:
* –: `monomialGaugeTerm`, `monomialNullLagTerm`, `monomialForceTerm`,
  `totalTimeDeriv_monomialGaugeTerm`, `eulerLagrange1D_monomialNullLagTerm_eq_zero`,
  `partialFst_partialSnd_monomialGaugeTerm`, `monomialForceTerm_one_one`,
  `monomialGaugeTerm_one_one`, `finiteGaugeG1`, `finiteNullLagG1`, `finiteForceG1`,
  `seriesGaugeG1`, `seriesNullLagG1`, `seriesForceG1`.
* –: `polyTimeGaugeTerm`, `polyTimeNullLagTerm`,
  `polyTimeForceTerm`, `totalTimeDeriv_polyTimeGaugeTerm`,
  `eulerLagrange1D_polyTimeNullLagTerm_eq_zero`, `partialFst_partialSnd_polyTimeGaugeTerm`,
  `finiteGaugeG2`, `finiteNullLagG2`, `finiteForceG2`, `seriesGaugeG2`, `seriesNullLagG2`,
  `seriesForceG2`, `forall_polyTimeForceTerm_one_eq_iff`, `erratum_f1_shift_counterexample`.
* –: `sepGaugeTerm`, `sepNullLagTerm`, `sepForceTerm`,
  `totalTimeDeriv_sepGaugeTerm`, `eulerLagrange1D_sepNullLagTerm_eq_zero`,
  `partialFst_partialSnd_sepGaugeTerm`, `finiteGaugeG3`, `finiteNullLagG3`, `finiteForceG3`,
  `seriesGaugeG3`, `seriesNullLagG3`, `seriesForceG3`, and hierarchy reductions.

## Formalization Notes

* In Section 2.3 (lines 408–410 of `arXiv:2210.08144v1`), the paper states that `F_{g2}(x, t)`
  reduces to the constant force `F_1 = c_1` (`c_1 \ne 0`) if and only if `m = 1` and `f_1(t) = t`.
  While `m = 1` and `f_1(t) = t` is sufficient, the exact necessary and sufficient condition for
  differentiable `f_1` at `m = 1` (`c_1 \ne 0`) is `f_1(t) = t + b` for an arbitrary integration
  constant `b : \mathbb{R}` (`forall_polyTimeForceTerm_one_eq_iff`). Taking `f_1(t) = t + 1` yields
  the exact same constant force `c_1` while producing a strictly distinct null Lagrangian
  `L_{ng2} = c_1 ((t + 1) \dot{x} + x)` (`erratum_f1_shift_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2210_08144

open Set TauCeti
open scoped ContDiff Topology

private lemma pow_eq_mul_pow_sub_one (x : ℝ) (m : ℕ+) :
    x ^ (m : ℕ) = x * x ^ ((m : ℕ) - 1) := by
  conv_lhs => rw [← Nat.sub_add_cancel m.pos, pow_succ']

private lemma deriv_finset_sum {ι : Type*} (S : Finset ι) (g : ι → ℝ → ℝ) (x : ℝ)
    (hg : ∀ k ∈ S, DifferentiableAt ℝ (g k) x) :
    deriv (fun q ↦ ∑ k ∈ S, g k q) x = ∑ k ∈ S, deriv (g k) x := by
  have h : (fun q ↦ ∑ k ∈ S, g k q) = ∑ k ∈ S, g k := by ext q; simp
  rw [h]; exact deriv_sum hg

/-! ### 1. Bivariate Power-Series Gauge Family (`\Phi_{g1}`, `L_{ng1}`, `F_{g1}`) -/

section MonomialFamily

/-- Single monomial gauge term `C * x ^ m * t ^ n` (`m, n : ℕ+`) in `\Phi_{g1}`. -/
def monomialGaugeTerm (C : ℝ) (m n : ℕ+) (p : ℝ × ℝ) : ℝ :=
  C * p.1 ^ (m : ℕ) * p.2 ^ (n : ℕ)

theorem monomialGaugeTerm_def (C : ℝ) (m n : ℕ+) (p : ℝ × ℝ) :
    monomialGaugeTerm C m n p = C * p.1 ^ (m : ℕ) * p.2 ^ (n : ℕ) := rfl
@[simp, grind =] theorem monomialGaugeTerm_apply (C : ℝ) (m n : ℕ+) (x t : ℝ) :
    monomialGaugeTerm C m n (x, t) = C * x ^ (m : ℕ) * t ^ (n : ℕ) := rfl

/-- Single monomial null-Lagrangian term in `L_{ng1}`. -/
def monomialNullLagTerm (C : ℝ) (m n : ℕ+) (v x t : ℝ) : ℝ :=
  C * ((m : ℕ) * v * t + (n : ℕ) * x) * x ^ ((m : ℕ) - 1) * t ^ ((n : ℕ) - 1)

theorem monomialNullLagTerm_def (C : ℝ) (m n : ℕ+) (v x t : ℝ) :
    monomialNullLagTerm C m n v x t =
      C * ((m : ℕ) * v * t + (n : ℕ) * x) * x ^ ((m : ℕ) - 1) * t ^ ((n : ℕ) - 1) := rfl
@[simp, grind =] theorem monomialNullLagTerm_apply (C : ℝ) (m n : ℕ+) (v x t : ℝ) :
    monomialNullLagTerm C m n v x t =
      C * ((m : ℕ) * v * t + (n : ℕ) * x) * x ^ ((m : ℕ) - 1) * t ^ ((n : ℕ) - 1) := rfl

/-- Single monomial force term `m * n * C * x ^ (m - 1) * t ^ (n - 1)` in `F_{g1}`. -/
def monomialForceTerm (C : ℝ) (m n : ℕ+) (x t : ℝ) : ℝ :=
  (m : ℕ) * (n : ℕ) * C * x ^ ((m : ℕ) - 1) * t ^ ((n : ℕ) - 1)

theorem monomialForceTerm_def (C : ℝ) (m n : ℕ+) (x t : ℝ) :
    monomialForceTerm C m n x t =
      (m : ℕ) * (n : ℕ) * C * x ^ ((m : ℕ) - 1) * t ^ ((n : ℕ) - 1) := rfl
@[simp, grind =] theorem monomialForceTerm_apply (C : ℝ) (m n : ℕ+) (x t : ℝ) :
    monomialForceTerm C m n x t =
      (m : ℕ) * (n : ℕ) * C * x ^ ((m : ℕ) - 1) * t ^ ((n : ℕ) - 1) := rfl

/-- Smoothness of `monomialGaugeTerm C m n` on `ℝ × ℝ`. -/
theorem contDiff_monomialGaugeTerm (C : ℝ) (m n : ℕ+) :
    ContDiff ℝ ∞ (monomialGaugeTerm C m n) :=
  (contDiff_const.mul (contDiff_fst.pow (m : ℕ))).mul (contDiff_snd.pow (n : ℕ))

/-- First partial derivative of `monomialGaugeTerm C m n`. -/
theorem partialFst_monomialGaugeTerm (C : ℝ) (m n : ℕ+) (x t : ℝ) :
    partialFst (monomialGaugeTerm C m n) (x, t) =
      C * ((m : ℕ) * x ^ ((m : ℕ) - 1)) * t ^ (n : ℕ) :=
  (((hasDerivAt_pow (m : ℕ) x).const_mul C).mul_const (t ^ (n : ℕ))).deriv

/-- Second partial derivative of `monomialGaugeTerm C m n`. -/
theorem partialSnd_monomialGaugeTerm (C : ℝ) (m n : ℕ+) (x t : ℝ) :
    partialSnd (monomialGaugeTerm C m n) (x, t) =
      C * x ^ (m : ℕ) * ((n : ℕ) * t ^ ((n : ℕ) - 1)) :=
  ((hasDerivAt_pow (n : ℕ) t).const_mul (C * x ^ (m : ℕ))).deriv

/-- Total time derivative of `monomialGaugeTerm C m n` equals `monomialNullLagTerm C m n`. -/
theorem totalTimeDeriv_monomialGaugeTerm (C : ℝ) (m n : ℕ+) (v x t : ℝ) :
    totalTimeDeriv (monomialGaugeTerm C m n) v x t = monomialNullLagTerm C m n v x t := by
  rw [totalTimeDeriv_def, partialFst_monomialGaugeTerm, partialSnd_monomialGaugeTerm,
    monomialNullLagTerm_apply, pow_eq_mul_pow_sub_one x m, pow_eq_mul_pow_sub_one t n]; ring

/-- Each monomial term `monomialNullLagTerm C m n` is a null Lagrangian along every `C²` curve. -/
theorem eulerLagrange1D_monomialNullLagTerm_eq_zero (C : ℝ) (m n : ℕ+)
    {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 2 x t) :
    eulerLagrange1D (fun (v, q, s) ↦ monomialNullLagTerm C m n v q s) x t = 0 := by
  have heq : (fun (v, q, s) ↦ monomialNullLagTerm C m n v q s) =
      nullLagrangianOfGauge (monomialGaugeTerm C m n) := by
    ext ⟨v, q, s⟩; exact (totalTimeDeriv_monomialGaugeTerm C m n v q s).symm
  rw [heq]
  exact eulerLagrange1D_nullLagrangianOfGauge_eq_zero isOpen_univ
    ((contDiff_monomialGaugeTerm C m n).contDiffOn.of_le (by simp)) hx (mem_univ _)

/-- Mixed partial derivative `∂_x ∂_t` of `monomialGaugeTerm C m n` equals `monomialForceTerm`. -/
theorem partialFst_partialSnd_monomialGaugeTerm (C : ℝ) (m n : ℕ+) (x t : ℝ) :
    partialFst (partialSnd (monomialGaugeTerm C m n)) (x, t) =
      monomialForceTerm C m n x t := by
  have hslice : (fun q ↦ partialSnd (monomialGaugeTerm C m n) (q, t)) =
      fun q ↦ C * q ^ (m : ℕ) * ((n : ℕ) * t ^ ((n : ℕ) - 1)) :=
    funext fun q ↦ partialSnd_monomialGaugeTerm C m n q t
  rw [partialFst_def, hslice, monomialForceTerm_apply,
    (((hasDerivAt_pow (m : ℕ) x).const_mul C).mul_const ((n : ℕ) * t ^ ((n : ℕ) - 1))).deriv]
  ring

theorem monomialForceTerm_one_one (C x t : ℝ) : monomialForceTerm C 1 1 x t = C := by
  simp [monomialForceTerm_apply]
@[simp] theorem monomialGaugeTerm_one_one (C : ℝ) :
    monomialGaugeTerm C 1 1 = constForceGauge C := by
  ext ⟨x, t⟩; simp [monomialGaugeTerm_apply, constForceGauge_apply]
theorem monomialNullLagTerm_one_one (C v x t : ℝ) :
    monomialNullLagTerm C 1 1 v x t = C * (v * t + x) := by
  simp [monomialNullLagTerm_apply]

/-- Finite double sum gauge function `\sum_{(m,n) \in S} C_{m,n} x^m t^n`. -/
def finiteGaugeG1 (S : Finset (ℕ+ × ℕ+)) (C : ℕ+ × ℕ+ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ k ∈ S, monomialGaugeTerm (C k) k.1 k.2 p

theorem finiteGaugeG1_def (S : Finset (ℕ+ × ℕ+)) (C : ℕ+ × ℕ+ → ℝ) (p : ℝ × ℝ) :
    finiteGaugeG1 S C p = ∑ k ∈ S, monomialGaugeTerm (C k) k.1 k.2 p := rfl
@[simp, grind =] theorem finiteGaugeG1_apply (S : Finset (ℕ+ × ℕ+)) (C : ℕ+ × ℕ+ → ℝ) (x t : ℝ) :
    finiteGaugeG1 S C (x, t) = ∑ k ∈ S, monomialGaugeTerm (C k) k.1 k.2 (x, t) := rfl

/-- Finite double sum null Lagrangian `L_{ng1}` associated with `finiteGaugeG1`. -/
def finiteNullLagG1 (S : Finset (ℕ+ × ℕ+)) (C : ℕ+ × ℕ+ → ℝ) (v x t : ℝ) : ℝ :=
  ∑ k ∈ S, monomialNullLagTerm (C k) k.1 k.2 v x t

theorem finiteNullLagG1_def (S : Finset (ℕ+ × ℕ+)) (C : ℕ+ × ℕ+ → ℝ) (v x t : ℝ) :
    finiteNullLagG1 S C v x t = ∑ k ∈ S, monomialNullLagTerm (C k) k.1 k.2 v x t := rfl
@[simp, grind =] theorem finiteNullLagG1_apply (S : Finset (ℕ+ × ℕ+)) (C : ℕ+ × ℕ+ → ℝ)
    (v x t : ℝ) :
    finiteNullLagG1 S C v x t = ∑ k ∈ S, monomialNullLagTerm (C k) k.1 k.2 v x t := rfl

/-- Finite double sum force `F_{g1}` associated with `finiteGaugeG1`. -/
def finiteForceG1 (S : Finset (ℕ+ × ℕ+)) (C : ℕ+ × ℕ+ → ℝ) (x t : ℝ) : ℝ :=
  ∑ k ∈ S, monomialForceTerm (C k) k.1 k.2 x t

theorem finiteForceG1_def (S : Finset (ℕ+ × ℕ+)) (C : ℕ+ × ℕ+ → ℝ) (x t : ℝ) :
    finiteForceG1 S C x t = ∑ k ∈ S, monomialForceTerm (C k) k.1 k.2 x t := rfl
@[simp, grind =] theorem finiteForceG1_apply (S : Finset (ℕ+ × ℕ+)) (C : ℕ+ × ℕ+ → ℝ) (x t : ℝ) :
    finiteForceG1 S C x t = ∑ k ∈ S, monomialForceTerm (C k) k.1 k.2 x t := rfl

/-- Smoothness of `finiteGaugeG1 S C` on `ℝ × ℝ`. -/
theorem contDiff_finiteGaugeG1 (S : Finset (ℕ+ × ℕ+)) (C : ℕ+ × ℕ+ → ℝ) :
    ContDiff ℝ ∞ (finiteGaugeG1 S C) :=
  ContDiff.sum fun k _ ↦ contDiff_monomialGaugeTerm (C k) k.1 k.2

/-- Total time derivative of `finiteGaugeG1 S C` equals `finiteNullLagG1 S C`. -/
theorem totalTimeDeriv_finiteGaugeG1 (S : Finset (ℕ+ × ℕ+)) (C : ℕ+ × ℕ+ → ℝ) (v x t : ℝ) :
    totalTimeDeriv (finiteGaugeG1 S C) v x t = finiteNullLagG1 S C v x t := by
  have hfst : partialFst (finiteGaugeG1 S C) (x, t) =
      ∑ k ∈ S, partialFst (monomialGaugeTerm (C k) k.1 k.2) (x, t) := by
    rw [partialFst_def]; dsimp only
    exact deriv_finset_sum S (fun k q ↦ monomialGaugeTerm (C k) k.1 k.2 (q, t)) x fun k _ ↦
      (((hasDerivAt_pow (k.1 : ℕ) x).const_mul (C k)).mul_const (t ^ (k.2 : ℕ))).differentiableAt
  have hsnd : partialSnd (finiteGaugeG1 S C) (x, t) =
      ∑ k ∈ S, partialSnd (monomialGaugeTerm (C k) k.1 k.2) (x, t) := by
    rw [partialSnd_def]; dsimp only
    exact deriv_finset_sum S (fun k s ↦ monomialGaugeTerm (C k) k.1 k.2 (x, s)) t fun k _ ↦
      ((hasDerivAt_pow (k.2 : ℕ) t).const_mul (C k * x ^ (k.1 : ℕ))).differentiableAt
  rw [totalTimeDeriv_def, hfst, hsnd, Finset.sum_mul, ← Finset.sum_add_distrib,
    finiteNullLagG1_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← totalTimeDeriv_def, totalTimeDeriv_monomialGaugeTerm]

/-- `finiteNullLagG1 S C` identically annihilates `eulerLagrange1D` along every `C²` curve. -/
theorem eulerLagrange1D_finiteNullLagG1_eq_zero (S : Finset (ℕ+ × ℕ+)) (C : ℕ+ × ℕ+ → ℝ)
    {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 2 x t) :
    eulerLagrange1D (fun (v, q, s) ↦ finiteNullLagG1 S C v q s) x t = 0 := by
  have heq : (fun (v, q, s) ↦ finiteNullLagG1 S C v q s) =
      nullLagrangianOfGauge (finiteGaugeG1 S C) := by
    ext ⟨v, q, s⟩; exact (totalTimeDeriv_finiteGaugeG1 S C v q s).symm
  rw [heq]
  exact eulerLagrange1D_nullLagrangianOfGauge_eq_zero isOpen_univ
    ((contDiff_finiteGaugeG1 S C).contDiffOn.of_le (by simp)) hx (mem_univ _)

/-- Mixed partial derivative `∂_x ∂_t` of `finiteGaugeG1 S C` equals `finiteForceG1 S C`. -/
theorem partialFst_partialSnd_finiteGaugeG1 (S : Finset (ℕ+ × ℕ+)) (C : ℕ+ × ℕ+ → ℝ) (x t : ℝ) :
    partialFst (partialSnd (finiteGaugeG1 S C)) (x, t) = finiteForceG1 S C x t := by
  have hslice : (fun q ↦ partialSnd (finiteGaugeG1 S C) (q, t)) =
      fun q ↦ ∑ k ∈ S, partialSnd (monomialGaugeTerm (C k) k.1 k.2) (q, t) := by
    ext q; rw [partialSnd_def]; dsimp only
    exact deriv_finset_sum S (fun k s ↦ monomialGaugeTerm (C k) k.1 k.2 (q, s)) t fun k _ ↦
      ((hasDerivAt_pow (k.2 : ℕ) t).const_mul (C k * q ^ (k.1 : ℕ))).differentiableAt
  rw [partialFst_def, hslice, finiteForceG1_apply]; dsimp only
  rw [deriv_finset_sum]
  · exact Finset.sum_congr rfl fun k _ ↦ partialFst_partialSnd_monomialGaugeTerm (C k) k.1 k.2 x t
  · intro k _
    have hfun : (fun q ↦ partialSnd (monomialGaugeTerm (C k) k.1 k.2) (q, t)) =
        fun q ↦ C k * q ^ (k.1 : ℕ) * ((k.2 : ℕ) * t ^ ((k.2 : ℕ) - 1)) :=
      funext fun q ↦ partialSnd_monomialGaugeTerm (C k) k.1 k.2 q t
    rw [hfun]
    exact (((hasDerivAt_pow (k.1 : ℕ) x).const_mul (C k)).mul_const
      ((k.2 : ℕ) * t ^ ((k.2 : ℕ) - 1))).differentiableAt

/-- Harmonic oscillator modified by `finiteGaugeG1 S C` obeys `x'' + x = F_{g1}(x, t)`. -/
theorem eulerLagrange1D_modified_stdHarmonic_finiteGaugeG1
    (S : Finset (ℕ+ × ℕ+)) (C : ℕ+ × ℕ+ → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    eulerLagrange1D (modifiedLagrangian stdHarmonicLagrangian (-1) (finiteGaugeG1 S C)) x t = 0 ↔
      deriv (deriv x) t + x t = finiteForceG1 S C (x t) t := by
  rw [eulerLagrange1D_modified_stdHarmonic_iff isOpen_univ
    ((contDiff_finiteGaugeG1 S C).contDiffOn.of_le (by simp)) x t (mem_univ _),
    partialFst_partialSnd_finiteGaugeG1]

/-- Infinite bivariate power-series gauge function `\Phi_{g1}(x, t)`. -/
noncomputable def seriesGaugeG1 (C : ℕ+ × ℕ+ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑' k : ℕ+ × ℕ+, monomialGaugeTerm (C k) k.1 k.2 p

theorem seriesGaugeG1_def (C : ℕ+ × ℕ+ → ℝ) (p : ℝ × ℝ) :
    seriesGaugeG1 C p = ∑' k : ℕ+ × ℕ+, monomialGaugeTerm (C k) k.1 k.2 p := rfl
@[simp, grind =] theorem seriesGaugeG1_apply (C : ℕ+ × ℕ+ → ℝ) (x t : ℝ) :
    seriesGaugeG1 C (x, t) = ∑' k : ℕ+ × ℕ+, monomialGaugeTerm (C k) k.1 k.2 (x, t) := rfl

/-- Infinite bivariate power-series null Lagrangian `L_{ng1}`. -/
noncomputable def seriesNullLagG1 (C : ℕ+ × ℕ+ → ℝ) (v x t : ℝ) : ℝ :=
  ∑' k : ℕ+ × ℕ+, monomialNullLagTerm (C k) k.1 k.2 v x t

theorem seriesNullLagG1_def (C : ℕ+ × ℕ+ → ℝ) (v x t : ℝ) :
    seriesNullLagG1 C v x t = ∑' k : ℕ+ × ℕ+, monomialNullLagTerm (C k) k.1 k.2 v x t := rfl
@[simp, grind =] theorem seriesNullLagG1_apply (C : ℕ+ × ℕ+ → ℝ) (v x t : ℝ) :
    seriesNullLagG1 C v x t = ∑' k : ℕ+ × ℕ+, monomialNullLagTerm (C k) k.1 k.2 v x t := rfl

/-- Infinite bivariate power-series force `F_{g1}`. -/
noncomputable def seriesForceG1 (C : ℕ+ × ℕ+ → ℝ) (x t : ℝ) : ℝ :=
  ∑' k : ℕ+ × ℕ+, monomialForceTerm (C k) k.1 k.2 x t

theorem seriesForceG1_def (C : ℕ+ × ℕ+ → ℝ) (x t : ℝ) :
    seriesForceG1 C x t = ∑' k : ℕ+ × ℕ+, monomialForceTerm (C k) k.1 k.2 x t := rfl
@[simp, grind =] theorem seriesForceG1_apply (C : ℕ+ × ℕ+ → ℝ) (x t : ℝ) :
    seriesForceG1 C x t = ∑' k : ℕ+ × ℕ+, monomialForceTerm (C k) k.1 k.2 x t := rfl

/-- Term-by-term first partial derivative of `seriesGaugeG1 C` on `Metric.ball x R`. -/
theorem partialFst_seriesGaugeG1 {C : ℕ+ × ℕ+ → ℝ} {x t R : ℝ} (hR : 0 < R)
    {M₁ : ℕ+ × ℕ+ → ℝ} (hM₁ : Summable M₁)
    (hsum₀ : Summable fun k : ℕ+ × ℕ+ ↦ monomialGaugeTerm (C k) k.1 k.2 (x, t))
    (hbound₁ : ∀ k : ℕ+ × ℕ+, ∀ q ∈ Metric.ball x R,
      ‖C k * ((k.1 : ℕ) * q ^ ((k.1 : ℕ) - 1)) * t ^ (k.2 : ℕ)‖ ≤ M₁ k) :
    partialFst (seriesGaugeG1 C) (x, t) =
      ∑' k : ℕ+ × ℕ+, C k * ((k.1 : ℕ) * x ^ ((k.1 : ℕ) - 1)) * t ^ (k.2 : ℕ) :=
  (hasDerivAt_tsum_of_isPreconnected hM₁ Metric.isOpen_ball (convex_ball x R).isPreconnected
    (fun k q _ ↦ ((hasDerivAt_pow (k.1 : ℕ) q).const_mul (C k)).mul_const (t ^ (k.2 : ℕ)))
    hbound₁ (Metric.mem_ball_self hR) hsum₀ (Metric.mem_ball_self hR)).deriv

/-- Term-by-term second partial derivative of `seriesGaugeG1 C` on `Metric.ball t R`. -/
theorem partialSnd_seriesGaugeG1 {C : ℕ+ × ℕ+ → ℝ} {x t R : ℝ} (hR : 0 < R)
    {M₂ : ℕ+ × ℕ+ → ℝ} (hM₂ : Summable M₂)
    (hsum₀ : Summable fun k : ℕ+ × ℕ+ ↦ monomialGaugeTerm (C k) k.1 k.2 (x, t))
    (hbound₂ : ∀ k : ℕ+ × ℕ+, ∀ s ∈ Metric.ball t R,
      ‖C k * x ^ (k.1 : ℕ) * ((k.2 : ℕ) * s ^ ((k.2 : ℕ) - 1))‖ ≤ M₂ k) :
    partialSnd (seriesGaugeG1 C) (x, t) =
      ∑' k : ℕ+ × ℕ+, C k * x ^ (k.1 : ℕ) * ((k.2 : ℕ) * t ^ ((k.2 : ℕ) - 1)) :=
  (hasDerivAt_tsum_of_isPreconnected hM₂ Metric.isOpen_ball (convex_ball t R).isPreconnected
    (fun k s _ ↦ (hasDerivAt_pow (k.2 : ℕ) s).const_mul (C k * x ^ (k.1 : ℕ)))
    hbound₂ (Metric.mem_ball_self hR) hsum₀ (Metric.mem_ball_self hR)).deriv

/-- Term-by-term total time derivative of `seriesGaugeG1 C` equals `seriesNullLagG1 C`. -/
theorem totalTimeDeriv_seriesGaugeG1 {C : ℕ+ × ℕ+ → ℝ} {v x t R : ℝ} (hR : 0 < R)
    {M₁ M₂ : ℕ+ × ℕ+ → ℝ} (hM₁ : Summable M₁) (hM₂ : Summable M₂)
    (hsum₀ : Summable fun k : ℕ+ × ℕ+ ↦ monomialGaugeTerm (C k) k.1 k.2 (x, t))
    (hbound₁ : ∀ k : ℕ+ × ℕ+, ∀ q ∈ Metric.ball x R,
      ‖C k * ((k.1 : ℕ) * q ^ ((k.1 : ℕ) - 1)) * t ^ (k.2 : ℕ)‖ ≤ M₁ k)
    (hbound₂ : ∀ k : ℕ+ × ℕ+, ∀ s ∈ Metric.ball t R,
      ‖C k * x ^ (k.1 : ℕ) * ((k.2 : ℕ) * s ^ ((k.2 : ℕ) - 1))‖ ≤ M₂ k) :
    totalTimeDeriv (seriesGaugeG1 C) v x t = seriesNullLagG1 C v x t := by
  have hs₁ : Summable fun k : ℕ+ × ℕ+ ↦
      C k * ((k.1 : ℕ) * x ^ ((k.1 : ℕ) - 1)) * t ^ (k.2 : ℕ) :=
    .of_norm_bounded hM₁ fun k ↦ hbound₁ k x (Metric.mem_ball_self hR)
  have hs₂ : Summable fun k : ℕ+ × ℕ+ ↦
      C k * x ^ (k.1 : ℕ) * ((k.2 : ℕ) * t ^ ((k.2 : ℕ) - 1)) :=
    .of_norm_bounded hM₂ fun k ↦ hbound₂ k t (Metric.mem_ball_self hR)
  rw [totalTimeDeriv_def, partialFst_seriesGaugeG1 hR hM₁ hsum₀ hbound₁,
    partialSnd_seriesGaugeG1 hR hM₂ hsum₀ hbound₂, ← tsum_mul_right,
    ← (hs₁.mul_right v).tsum_add hs₂, seriesNullLagG1_apply]
  refine tsum_congr fun k ↦ ?_
  rw [← partialFst_monomialGaugeTerm, ← partialSnd_monomialGaugeTerm, ← totalTimeDeriv_def,
    totalTimeDeriv_monomialGaugeTerm]

/-- Term-by-term mixed partial derivative `∂_x ∂_t (seriesGaugeG1 C) (x, t) = seriesForceG1`. -/
theorem partialFst_partialSnd_seriesGaugeG1 {C : ℕ+ × ℕ+ → ℝ} {x t R : ℝ} (hR : 0 < R)
    {M₃ : ℕ+ × ℕ+ → ℝ} (hM₃ : Summable M₃)
    (hsumSnd₀ : Summable fun k : ℕ+ × ℕ+ ↦
      C k * x ^ (k.1 : ℕ) * ((k.2 : ℕ) * t ^ ((k.2 : ℕ) - 1)))
    (hsndBall : ∀ q ∈ Metric.ball x R, partialSnd (seriesGaugeG1 C) (q, t) =
      ∑' k : ℕ+ × ℕ+, C k * q ^ (k.1 : ℕ) * ((k.2 : ℕ) * t ^ ((k.2 : ℕ) - 1)))
    (hbound₃ : ∀ k : ℕ+ × ℕ+, ∀ q ∈ Metric.ball x R,
      ‖monomialForceTerm (C k) k.1 k.2 q t‖ ≤ M₃ k) :
    partialFst (partialSnd (seriesGaugeG1 C)) (x, t) = seriesForceG1 C x t := by
  have hev : (fun q ↦ partialSnd (seriesGaugeG1 C) (q, t)) =ᶠ[𝓝 x]
      fun q ↦ ∑' k : ℕ+ × ℕ+, C k * q ^ (k.1 : ℕ) * ((k.2 : ℕ) * t ^ ((k.2 : ℕ) - 1)) := by
    filter_upwards [Metric.ball_mem_nhds x hR] with q hq; exact hsndBall q hq
  rw [partialFst_def, hev.deriv_eq, seriesForceG1_apply]
  refine (hasDerivAt_tsum_of_isPreconnected hM₃ Metric.isOpen_ball (convex_ball x R).isPreconnected
    (fun k q _ ↦ ?_) hbound₃ (Metric.mem_ball_self hR) hsumSnd₀
    (Metric.mem_ball_self hR)).deriv
  refine (((hasDerivAt_pow (k.1 : ℕ) q).const_mul (C k)).mul_const
    ((k.2 : ℕ) * t ^ ((k.2 : ℕ) - 1))).congr_deriv ?_
  rw [monomialForceTerm_apply]; ring

end MonomialFamily

/-! ### 2. Polynomial-in-`x` / Smooth-in-`t` Gauge Family (`\Phi_{g2}`, `L_{ng2}`, `F_{g2}`) -/

section PolyTimeFamily

/-- Single term `c * x ^ m * f(t)` (`m : ℕ+`, `f : ℝ → ℝ`) in `\Phi_{g2}`. -/
def polyTimeGaugeTerm (c : ℝ) (m : ℕ+) (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  c * p.1 ^ (m : ℕ) * f p.2

theorem polyTimeGaugeTerm_def (c : ℝ) (m : ℕ+) (f : ℝ → ℝ) (p : ℝ × ℝ) :
    polyTimeGaugeTerm c m f p = c * p.1 ^ (m : ℕ) * f p.2 := rfl
@[simp, grind =] theorem polyTimeGaugeTerm_apply (c : ℝ) (m : ℕ+) (f : ℝ → ℝ) (x t : ℝ) :
    polyTimeGaugeTerm c m f (x, t) = c * x ^ (m : ℕ) * f t := rfl

/-- Single null-Lagrangian term in `L_{ng2}`. -/
noncomputable def polyTimeNullLagTerm (c : ℝ) (m : ℕ+) (f : ℝ → ℝ) (v x t : ℝ) : ℝ :=
  ((m : ℕ) * f t * v + deriv f t * x) * c * x ^ ((m : ℕ) - 1)

theorem polyTimeNullLagTerm_def (c : ℝ) (m : ℕ+) (f : ℝ → ℝ) (v x t : ℝ) :
    polyTimeNullLagTerm c m f v x t =
      ((m : ℕ) * f t * v + deriv f t * x) * c * x ^ ((m : ℕ) - 1) := rfl
@[simp, grind =] theorem polyTimeNullLagTerm_apply (c : ℝ) (m : ℕ+) (f : ℝ → ℝ) (v x t : ℝ) :
    polyTimeNullLagTerm c m f v x t =
      ((m : ℕ) * f t * v + deriv f t * x) * c * x ^ ((m : ℕ) - 1) := rfl

/-- Single force term `m * deriv f t * c * x ^ (m - 1)` in `F_{g2}`. -/
noncomputable def polyTimeForceTerm (c : ℝ) (m : ℕ+) (f : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (m : ℕ) * deriv f t * c * x ^ ((m : ℕ) - 1)

theorem polyTimeForceTerm_def (c : ℝ) (m : ℕ+) (f : ℝ → ℝ) (x t : ℝ) :
    polyTimeForceTerm c m f x t = (m : ℕ) * deriv f t * c * x ^ ((m : ℕ) - 1) := rfl
@[simp, grind =] theorem polyTimeForceTerm_apply (c : ℝ) (m : ℕ+) (f : ℝ → ℝ) (x t : ℝ) :
    polyTimeForceTerm c m f x t = (m : ℕ) * deriv f t * c * x ^ ((m : ℕ) - 1) := rfl

/-- Regularity of `polyTimeGaugeTerm c m f` on `univ ×ˢ J` when `f` is `C^n` on `J`. -/
theorem contDiffOn_polyTimeGaugeTerm {n : WithTop ℕ∞} {J : Set ℝ}
    (c : ℝ) (m : ℕ+) {f : ℝ → ℝ} (hf : ContDiffOn ℝ n f J) :
    ContDiffOn ℝ n (polyTimeGaugeTerm c m f) (univ ×ˢ J) :=
  (contDiffOn_const.mul (contDiffOn_fst.pow (m : ℕ))).mul
    (hf.comp contDiffOn_snd fun _ hp ↦ hp.2)

/-- First partial derivative of `polyTimeGaugeTerm c m f`. -/
theorem partialFst_polyTimeGaugeTerm (c : ℝ) (m : ℕ+) (f : ℝ → ℝ) (x t : ℝ) :
    partialFst (polyTimeGaugeTerm c m f) (x, t) =
      c * ((m : ℕ) * x ^ ((m : ℕ) - 1)) * f t :=
  (((hasDerivAt_pow (m : ℕ) x).const_mul c).mul_const (f t)).deriv

/-- Second partial derivative of `polyTimeGaugeTerm c m f` where `f` is differentiable. -/
theorem partialSnd_polyTimeGaugeTerm (c : ℝ) (m : ℕ+) {f : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (x : ℝ) :
    partialSnd (polyTimeGaugeTerm c m f) (x, t) = c * x ^ (m : ℕ) * deriv f t :=
  (hf.hasDerivAt.const_mul (c * x ^ (m : ℕ))).deriv

/-- Total time derivative of `polyTimeGaugeTerm c m f` equals `polyTimeNullLagTerm c m f`. -/
theorem totalTimeDeriv_polyTimeGaugeTerm (c : ℝ) (m : ℕ+) {f : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (v x : ℝ) :
    totalTimeDeriv (polyTimeGaugeTerm c m f) v x t = polyTimeNullLagTerm c m f v x t := by
  rw [totalTimeDeriv_def, partialFst_polyTimeGaugeTerm, partialSnd_polyTimeGaugeTerm c m hf,
    polyTimeNullLagTerm_apply, pow_eq_mul_pow_sub_one x m]; ring

/-- Each `polyTimeNullLagTerm c m f` is a null Lagrangian on `univ ×ˢ J` for `C²` `f`. -/
theorem eulerLagrange1D_polyTimeNullLagTerm_eq_zero {J : Set ℝ} (hJ : IsOpen J)
    (c : ℝ) (m : ℕ+) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f J) {x : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t) (ht : t ∈ J) :
    eulerLagrange1D (fun (v, q, s) ↦ polyTimeNullLagTerm c m f v q s) x t = 0 := by
  have hcongr : EqOn (fun (v, q, s) ↦ polyTimeNullLagTerm c m f v q s)
      (nullLagrangianOfGauge (polyTimeGaugeTerm c m f)) (univ ×ˢ univ ×ˢ J) := by
    rintro ⟨v, q, s⟩ ⟨_, _, hs⟩
    exact (totalTimeDeriv_polyTimeGaugeTerm c m
      ((hf.contDiffAt (hJ.mem_nhds hs)).differentiableAt two_ne_zero) v q).symm
  rw [eulerLagrange1D_congrOn_open (isOpen_univ.prod (isOpen_univ.prod hJ)) hcongr
    (hx.of_le one_le_two) ⟨mem_univ _, mem_univ _, ht⟩]
  exact eulerLagrange1D_nullLagrangianOfGauge_eq_zero (isOpen_univ.prod hJ)
    (contDiffOn_polyTimeGaugeTerm c m hf) hx ⟨mem_univ _, ht⟩

/-- Mixed partial derivative `∂_x ∂_t` of `polyTimeGaugeTerm c m f` equals `polyTimeForceTerm`. -/
theorem partialFst_partialSnd_polyTimeGaugeTerm (c : ℝ) (m : ℕ+) {f : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (x : ℝ) :
    partialFst (partialSnd (polyTimeGaugeTerm c m f)) (x, t) =
      polyTimeForceTerm c m f x t := by
  have hslice : (fun q ↦ partialSnd (polyTimeGaugeTerm c m f) (q, t)) =
      fun q ↦ c * q ^ (m : ℕ) * deriv f t :=
    funext fun q ↦ partialSnd_polyTimeGaugeTerm c m hf q
  rw [partialFst_def, hslice, polyTimeForceTerm_apply,
    (((hasDerivAt_pow (m : ℕ) x).const_mul c).mul_const (deriv f t)).deriv]; ring

/-- Finite sum gauge function `\sum_{m \in S} c_m x^m f_m(t)`. -/
def finiteGaugeG2 (S : Finset ℕ+) (c : ℕ+ → ℝ) (f : ℕ+ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ m ∈ S, polyTimeGaugeTerm (c m) m (f m) p

theorem finiteGaugeG2_def (S : Finset ℕ+) (c : ℕ+ → ℝ) (f : ℕ+ → ℝ → ℝ) (p : ℝ × ℝ) :
    finiteGaugeG2 S c f p = ∑ m ∈ S, polyTimeGaugeTerm (c m) m (f m) p := rfl
@[simp, grind =] theorem finiteGaugeG2_apply (S : Finset ℕ+) (c : ℕ+ → ℝ) (f : ℕ+ → ℝ → ℝ)
    (x t : ℝ) :
    finiteGaugeG2 S c f (x, t) = ∑ m ∈ S, polyTimeGaugeTerm (c m) m (f m) (x, t) := rfl

/-- Finite sum null Lagrangian `L_{ng2}` associated with `finiteGaugeG2`. -/
noncomputable def finiteNullLagG2 (S : Finset ℕ+) (c : ℕ+ → ℝ) (f : ℕ+ → ℝ → ℝ)
    (v x t : ℝ) : ℝ :=
  ∑ m ∈ S, polyTimeNullLagTerm (c m) m (f m) v x t

theorem finiteNullLagG2_def (S : Finset ℕ+) (c : ℕ+ → ℝ) (f : ℕ+ → ℝ → ℝ) (v x t : ℝ) :
    finiteNullLagG2 S c f v x t = ∑ m ∈ S, polyTimeNullLagTerm (c m) m (f m) v x t := rfl
@[simp, grind =] theorem finiteNullLagG2_apply (S : Finset ℕ+) (c : ℕ+ → ℝ) (f : ℕ+ → ℝ → ℝ)
    (v x t : ℝ) :
    finiteNullLagG2 S c f v x t = ∑ m ∈ S, polyTimeNullLagTerm (c m) m (f m) v x t := rfl

/-- Finite sum force `F_{g2}` associated with `finiteGaugeG2`. -/
noncomputable def finiteForceG2 (S : Finset ℕ+) (c : ℕ+ → ℝ) (f : ℕ+ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∑ m ∈ S, polyTimeForceTerm (c m) m (f m) x t

theorem finiteForceG2_def (S : Finset ℕ+) (c : ℕ+ → ℝ) (f : ℕ+ → ℝ → ℝ) (x t : ℝ) :
    finiteForceG2 S c f x t = ∑ m ∈ S, polyTimeForceTerm (c m) m (f m) x t := rfl
@[simp, grind =] theorem finiteForceG2_apply (S : Finset ℕ+) (c : ℕ+ → ℝ) (f : ℕ+ → ℝ → ℝ)
    (x t : ℝ) :
    finiteForceG2 S c f x t = ∑ m ∈ S, polyTimeForceTerm (c m) m (f m) x t := rfl

/-- Regularity of `finiteGaugeG2 S c f` on `univ ×ˢ J` when each `f m` (`m ∈ S`) is `C^n`. -/
theorem contDiffOn_finiteGaugeG2 {n : WithTop ℕ∞} {J : Set ℝ}
    (S : Finset ℕ+) (c : ℕ+ → ℝ) {f : ℕ+ → ℝ → ℝ} (hf : ∀ m ∈ S, ContDiffOn ℝ n (f m) J) :
    ContDiffOn ℝ n (finiteGaugeG2 S c f) (univ ×ˢ J) :=
  ContDiffOn.sum fun m hm ↦ contDiffOn_polyTimeGaugeTerm (c m) m (hf m hm)

/-- Total time derivative of `finiteGaugeG2 S c f` equals `finiteNullLagG2 S c f`. -/
theorem totalTimeDeriv_finiteGaugeG2 (S : Finset ℕ+) (c : ℕ+ → ℝ) {f : ℕ+ → ℝ → ℝ} {t : ℝ}
    (hf : ∀ m ∈ S, DifferentiableAt ℝ (f m) t) (v x : ℝ) :
    totalTimeDeriv (finiteGaugeG2 S c f) v x t = finiteNullLagG2 S c f v x t := by
  have hfst : partialFst (finiteGaugeG2 S c f) (x, t) =
      ∑ m ∈ S, partialFst (polyTimeGaugeTerm (c m) m (f m)) (x, t) := by
    rw [partialFst_def]; dsimp only
    exact deriv_finset_sum S (fun m q ↦ polyTimeGaugeTerm (c m) m (f m) (q, t)) x fun m _ ↦
      (((hasDerivAt_pow (m.1 : ℕ) x).const_mul (c m)).mul_const (f m t)).differentiableAt
  have hsnd : partialSnd (finiteGaugeG2 S c f) (x, t) =
      ∑ m ∈ S, partialSnd (polyTimeGaugeTerm (c m) m (f m)) (x, t) := by
    rw [partialSnd_def]; dsimp only
    exact deriv_finset_sum S (fun m s ↦ polyTimeGaugeTerm (c m) m (f m) (x, s)) t fun m hm ↦
      (hf m hm).const_mul (c m * x ^ (m.1 : ℕ))
  rw [totalTimeDeriv_def, hfst, hsnd, Finset.sum_mul, ← Finset.sum_add_distrib,
    finiteNullLagG2_apply]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [← totalTimeDeriv_def, totalTimeDeriv_polyTimeGaugeTerm (c m) m (hf m hm)]

/-- `finiteNullLagG2 S c f` identically annihilates `eulerLagrange1D` for `C²` `f m`. -/
theorem eulerLagrange1D_finiteNullLagG2_eq_zero {J : Set ℝ} (hJ : IsOpen J)
    (S : Finset ℕ+) (c : ℕ+ → ℝ) {f : ℕ+ → ℝ → ℝ} (hf : ∀ m ∈ S, ContDiffOn ℝ 2 (f m) J)
    {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 2 x t) (ht : t ∈ J) :
    eulerLagrange1D (fun (v, q, s) ↦ finiteNullLagG2 S c f v q s) x t = 0 := by
  have hcongr : EqOn (fun (v, q, s) ↦ finiteNullLagG2 S c f v q s)
      (nullLagrangianOfGauge (finiteGaugeG2 S c f)) (univ ×ˢ univ ×ˢ J) := by
    rintro ⟨v, q, s⟩ ⟨_, _, hs⟩
    exact (totalTimeDeriv_finiteGaugeG2 S c
      (fun m hm ↦ ((hf m hm).contDiffAt (hJ.mem_nhds hs)).differentiableAt two_ne_zero) v q).symm
  rw [eulerLagrange1D_congrOn_open (isOpen_univ.prod (isOpen_univ.prod hJ)) hcongr
    (hx.of_le one_le_two) ⟨mem_univ _, mem_univ _, ht⟩]
  exact eulerLagrange1D_nullLagrangianOfGauge_eq_zero (isOpen_univ.prod hJ)
    (contDiffOn_finiteGaugeG2 S c hf) hx ⟨mem_univ _, ht⟩

/-- Mixed partial derivative `∂_x ∂_t` of `finiteGaugeG2 S c f` equals `finiteForceG2 S c f`. -/
theorem partialFst_partialSnd_finiteGaugeG2 (S : Finset ℕ+) (c : ℕ+ → ℝ) {f : ℕ+ → ℝ → ℝ} {t : ℝ}
    (hf : ∀ m ∈ S, DifferentiableAt ℝ (f m) t) (x : ℝ) :
    partialFst (partialSnd (finiteGaugeG2 S c f)) (x, t) = finiteForceG2 S c f x t := by
  have hslice : (fun q ↦ partialSnd (finiteGaugeG2 S c f) (q, t)) =
      fun q ↦ ∑ m ∈ S, partialSnd (polyTimeGaugeTerm (c m) m (f m)) (q, t) := by
    ext q; rw [partialSnd_def]; dsimp only
    exact deriv_finset_sum S (fun m s ↦ polyTimeGaugeTerm (c m) m (f m) (q, s)) t fun m hm ↦
      (hf m hm).const_mul (c m * q ^ (m.1 : ℕ))
  rw [partialFst_def, hslice, finiteForceG2_apply]; dsimp only
  rw [deriv_finset_sum]
  · exact Finset.sum_congr rfl fun m hm ↦
      partialFst_partialSnd_polyTimeGaugeTerm (c m) m (hf m hm) x
  · intro m hm
    have hfun : (fun q ↦ partialSnd (polyTimeGaugeTerm (c m) m (f m)) (q, t)) =
        fun q ↦ c m * q ^ (m.1 : ℕ) * deriv (f m) t :=
      funext fun q ↦ partialSnd_polyTimeGaugeTerm (c m) m (hf m hm) q
    rw [hfun]
    exact (((hasDerivAt_pow (m.1 : ℕ) x).const_mul (c m)).mul_const
      (deriv (f m) t)).differentiableAt

/-- Harmonic oscillator modified by `finiteGaugeG2 S c f` obeys `x'' + x = F_{g2}(x, t)`. -/
theorem eulerLagrange1D_modified_stdHarmonic_finiteGaugeG2 {J : Set ℝ} (hJ : IsOpen J)
    (S : Finset ℕ+) (c : ℕ+ → ℝ) {f : ℕ+ → ℝ → ℝ} (hf : ∀ m ∈ S, ContDiffOn ℝ 2 (f m) J)
    (x : ℝ → ℝ) (t : ℝ) (ht : t ∈ J) :
    eulerLagrange1D
        (modifiedLagrangian stdHarmonicLagrangian (-1) (finiteGaugeG2 S c f)) x t = 0 ↔
      deriv (deriv x) t + x t = finiteForceG2 S c f (x t) t := by
  rw [eulerLagrange1D_modified_stdHarmonic_iff (isOpen_univ.prod hJ)
    (contDiffOn_finiteGaugeG2 S c hf) x t ⟨mem_univ _, ht⟩,
    partialFst_partialSnd_finiteGaugeG2 S c
      (fun m hm ↦ ((hf m hm).contDiffAt (hJ.mem_nhds ht)).differentiableAt two_ne_zero)]

/-- Infinite series gauge function `\Phi_{g2}(x, t) = \sum' m : ℕ+, c_m x^m f_m(t)`. -/
noncomputable def seriesGaugeG2 (c : ℕ+ → ℝ) (f : ℕ+ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑' m : ℕ+, polyTimeGaugeTerm (c m) m (f m) p

theorem seriesGaugeG2_def (c : ℕ+ → ℝ) (f : ℕ+ → ℝ → ℝ) (p : ℝ × ℝ) :
    seriesGaugeG2 c f p = ∑' m : ℕ+, polyTimeGaugeTerm (c m) m (f m) p := rfl
@[simp, grind =] theorem seriesGaugeG2_apply (c : ℕ+ → ℝ) (f : ℕ+ → ℝ → ℝ) (x t : ℝ) :
    seriesGaugeG2 c f (x, t) = ∑' m : ℕ+, polyTimeGaugeTerm (c m) m (f m) (x, t) := rfl

/-- Infinite series null Lagrangian `L_{ng2}`. -/
noncomputable def seriesNullLagG2 (c : ℕ+ → ℝ) (f : ℕ+ → ℝ → ℝ) (v x t : ℝ) : ℝ :=
  ∑' m : ℕ+, polyTimeNullLagTerm (c m) m (f m) v x t

theorem seriesNullLagG2_def (c : ℕ+ → ℝ) (f : ℕ+ → ℝ → ℝ) (v x t : ℝ) :
    seriesNullLagG2 c f v x t = ∑' m : ℕ+, polyTimeNullLagTerm (c m) m (f m) v x t := rfl
@[simp, grind =] theorem seriesNullLagG2_apply (c : ℕ+ → ℝ) (f : ℕ+ → ℝ → ℝ) (v x t : ℝ) :
    seriesNullLagG2 c f v x t = ∑' m : ℕ+, polyTimeNullLagTerm (c m) m (f m) v x t := rfl

/-- Infinite series force `F_{g2}`. -/
noncomputable def seriesForceG2 (c : ℕ+ → ℝ) (f : ℕ+ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∑' m : ℕ+, polyTimeForceTerm (c m) m (f m) x t

theorem seriesForceG2_def (c : ℕ+ → ℝ) (f : ℕ+ → ℝ → ℝ) (x t : ℝ) :
    seriesForceG2 c f x t = ∑' m : ℕ+, polyTimeForceTerm (c m) m (f m) x t := rfl
@[simp, grind =] theorem seriesForceG2_apply (c : ℕ+ → ℝ) (f : ℕ+ → ℝ → ℝ) (x t : ℝ) :
    seriesForceG2 c f x t = ∑' m : ℕ+, polyTimeForceTerm (c m) m (f m) x t := rfl

/-- Term-by-term first partial derivative of `seriesGaugeG2 c f` on `Metric.ball x R`. -/
theorem partialFst_seriesGaugeG2 {c : ℕ+ → ℝ} {f : ℕ+ → ℝ → ℝ} {x t R : ℝ} (hR : 0 < R)
    {M₁ : ℕ+ → ℝ} (hM₁ : Summable M₁)
    (hsum₀ : Summable fun m : ℕ+ ↦ polyTimeGaugeTerm (c m) m (f m) (x, t))
    (hbound₁ : ∀ m : ℕ+, ∀ q ∈ Metric.ball x R,
      ‖c m * ((m : ℕ) * q ^ ((m : ℕ) - 1)) * f m t‖ ≤ M₁ m) :
    partialFst (seriesGaugeG2 c f) (x, t) =
      ∑' m : ℕ+, c m * ((m : ℕ) * x ^ ((m : ℕ) - 1)) * f m t :=
  (hasDerivAt_tsum_of_isPreconnected hM₁ Metric.isOpen_ball (convex_ball x R).isPreconnected
    (fun m q _ ↦ ((hasDerivAt_pow (m : ℕ) q).const_mul (c m)).mul_const (f m t))
    hbound₁ (Metric.mem_ball_self hR) hsum₀ (Metric.mem_ball_self hR)).deriv

/-- Term-by-term second partial derivative of `seriesGaugeG2 c f` on `Metric.ball t R`. -/
theorem partialSnd_seriesGaugeG2 {c : ℕ+ → ℝ} {f : ℕ+ → ℝ → ℝ} {x t R : ℝ} (hR : 0 < R)
    (hf : ∀ m : ℕ+, ∀ s ∈ Metric.ball t R, DifferentiableAt ℝ (f m) s)
    {M₂ : ℕ+ → ℝ} (hM₂ : Summable M₂)
    (hsum₀ : Summable fun m : ℕ+ ↦ polyTimeGaugeTerm (c m) m (f m) (x, t))
    (hbound₂ : ∀ m : ℕ+, ∀ s ∈ Metric.ball t R,
      ‖c m * x ^ (m : ℕ) * deriv (f m) s‖ ≤ M₂ m) :
    partialSnd (seriesGaugeG2 c f) (x, t) =
      ∑' m : ℕ+, c m * x ^ (m : ℕ) * deriv (f m) t :=
  (hasDerivAt_tsum_of_isPreconnected hM₂ Metric.isOpen_ball (convex_ball t R).isPreconnected
    (fun m s hs ↦ (hf m s hs).hasDerivAt.const_mul (c m * x ^ (m : ℕ)))
    hbound₂ (Metric.mem_ball_self hR) hsum₀ (Metric.mem_ball_self hR)).deriv

/-- Term-by-term total time derivative of `seriesGaugeG2 c f` equals `seriesNullLagG2`. -/
theorem totalTimeDeriv_seriesGaugeG2 {c : ℕ+ → ℝ} {f : ℕ+ → ℝ → ℝ} {v x t R : ℝ} (hR : 0 < R)
    (hf : ∀ m : ℕ+, ∀ s ∈ Metric.ball t R, DifferentiableAt ℝ (f m) s)
    {M₁ M₂ : ℕ+ → ℝ} (hM₁ : Summable M₁) (hM₂ : Summable M₂)
    (hsum₀ : Summable fun m : ℕ+ ↦ polyTimeGaugeTerm (c m) m (f m) (x, t))
    (hbound₁ : ∀ m : ℕ+, ∀ q ∈ Metric.ball x R,
      ‖c m * ((m : ℕ) * q ^ ((m : ℕ) - 1)) * f m t‖ ≤ M₁ m)
    (hbound₂ : ∀ m : ℕ+, ∀ s ∈ Metric.ball t R,
      ‖c m * x ^ (m : ℕ) * deriv (f m) s‖ ≤ M₂ m) :
    totalTimeDeriv (seriesGaugeG2 c f) v x t = seriesNullLagG2 c f v x t := by
  have hs₁ : Summable fun m : ℕ+ ↦ c m * ((m : ℕ) * x ^ ((m : ℕ) - 1)) * f m t :=
    .of_norm_bounded hM₁ fun m ↦ hbound₁ m x (Metric.mem_ball_self hR)
  have hs₂ : Summable fun m : ℕ+ ↦ c m * x ^ (m : ℕ) * deriv (f m) t :=
    .of_norm_bounded hM₂ fun m ↦ hbound₂ m t (Metric.mem_ball_self hR)
  have hpt : ∀ m : ℕ+, DifferentiableAt ℝ (f m) t := fun m ↦ hf m t (Metric.mem_ball_self hR)
  rw [totalTimeDeriv_def, partialFst_seriesGaugeG2 hR hM₁ hsum₀ hbound₁,
    partialSnd_seriesGaugeG2 hR hf hM₂ hsum₀ hbound₂, ← tsum_mul_right,
    ← (hs₁.mul_right v).tsum_add hs₂, seriesNullLagG2_apply]
  refine tsum_congr fun m ↦ ?_
  rw [← partialFst_polyTimeGaugeTerm, ← partialSnd_polyTimeGaugeTerm (c m) m (hpt m),
    ← totalTimeDeriv_def, totalTimeDeriv_polyTimeGaugeTerm (c m) m (hpt m)]

/-- Term-by-term mixed partial derivative `∂_x ∂_t (seriesGaugeG2 c f) (x, t) = seriesForceG2`. -/
theorem partialFst_partialSnd_seriesGaugeG2 {c : ℕ+ → ℝ} {f : ℕ+ → ℝ → ℝ} {x t R : ℝ} (hR : 0 < R)
    {M₃ : ℕ+ → ℝ} (hM₃ : Summable M₃)
    (hsumSnd₀ : Summable fun m : ℕ+ ↦ c m * x ^ (m : ℕ) * deriv (f m) t)
    (hsndBall : ∀ q ∈ Metric.ball x R, partialSnd (seriesGaugeG2 c f) (q, t) =
      ∑' m : ℕ+, c m * q ^ (m : ℕ) * deriv (f m) t)
    (hbound₃ : ∀ m : ℕ+, ∀ q ∈ Metric.ball x R,
      ‖polyTimeForceTerm (c m) m (f m) q t‖ ≤ M₃ m) :
    partialFst (partialSnd (seriesGaugeG2 c f)) (x, t) = seriesForceG2 c f x t := by
  have hev : (fun q ↦ partialSnd (seriesGaugeG2 c f) (q, t)) =ᶠ[𝓝 x]
      fun q ↦ ∑' m : ℕ+, c m * q ^ (m : ℕ) * deriv (f m) t := by
    filter_upwards [Metric.ball_mem_nhds x hR] with q hq; exact hsndBall q hq
  rw [partialFst_def, hev.deriv_eq, seriesForceG2_apply]
  refine (hasDerivAt_tsum_of_isPreconnected hM₃ Metric.isOpen_ball (convex_ball x R).isPreconnected
    (fun m q _ ↦ ?_) hbound₃ (Metric.mem_ball_self hR) hsumSnd₀
    (Metric.mem_ball_self hR)).deriv
  refine (((hasDerivAt_pow (m : ℕ) q).const_mul (c m)).mul_const (deriv (f m) t)).congr_deriv ?_
  rw [polyTimeForceTerm_apply]; ring

/-- Exact characterization of constant force at `m = 1`: for `c₁ ≠ 0` and differentiable `f`,
`polyTimeForceTerm c₁ 1 f x t = c₁` holds identically iff `f(t) = t + b` for some `b : ℝ`. -/
theorem forall_polyTimeForceTerm_one_eq_iff {c₁ : ℝ} (hc₁ : c₁ ≠ 0) {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) :
    (∀ x t, polyTimeForceTerm c₁ 1 f x t = c₁) ↔ ∃ b : ℝ, ∀ t, f t = t + b := by
  refine ⟨fun h ↦ ⟨f 0, fun t ↦ ?_⟩, ?_⟩
  · have hderiv : ∀ s, deriv f s = 1 := fun s ↦ by
      have hs := h 0 s
      simp only [polyTimeForceTerm_apply, PNat.val_ofNat, Nat.cast_one, one_mul, Nat.sub_self,
        pow_zero, mul_one] at hs
      exact mul_right_cancel₀ hc₁ (by simpa [mul_comm] using hs)
    have hconst : (fun s ↦ f s - s) t = (fun s ↦ f s - s) 0 :=
      isOpen_univ.is_const_of_deriv_eq_zero convex_univ.isPreconnected (f := fun s ↦ f s - s)
        (fun s _ ↦ ((hf s).sub differentiableAt_id).differentiableWithinAt)
        (fun s _ ↦ by
          have hsub : deriv (fun u ↦ f u - u) s = deriv f s - deriv (fun u : ℝ ↦ u) s :=
            deriv_fun_sub (hf s) differentiableAt_id
          rw [hsub, deriv_id'', hderiv s, sub_self]; rfl)
        (mem_univ t) (mem_univ 0)
    dsimp only at hconst; linarith
  · rintro ⟨b, hb⟩ x t
    have hfeq : f = fun s ↦ s + b := funext hb
    simp [polyTimeForceTerm_apply, hfeq]

/-- Counterexample showing `f₁(t) = t + 1` gives the exact same constant force `c₁` at `m = 1`
as `id`, while `f₁ ≠ id` and their null Lagrangians differ for `c₁ ≠ 0` and `v ≠ 0`. -/
theorem erratum_f1_shift_counterexample {c₁ v : ℝ} (hc₁ : c₁ ≠ 0) (hv : v ≠ 0) (x t : ℝ) :
    (∀ q s, polyTimeForceTerm c₁ 1 (fun u ↦ u + 1) q s = c₁) ∧
      (fun u : ℝ ↦ u + 1) ≠ id ∧
      polyTimeNullLagTerm c₁ 1 (fun u ↦ u + 1) v x t ≠
        polyTimeNullLagTerm c₁ 1 id v x t := by
  refine ⟨fun q s ↦ by simp [polyTimeForceTerm_apply], fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congr_fun h 0; simp at h0
  · simp only [polyTimeNullLagTerm_apply, PNat.val_ofNat, Nat.cast_one, one_mul,
      deriv_add_const', deriv_id'', deriv_id, id_eq, Nat.sub_self, pow_zero, mul_one] at h
    have hdiff : c₁ * v = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · exact hc₁ h1
    · exact hv h2

end PolyTimeFamily

/-! ### 3. General Separated Gauge Family (`\Phi_{g3}`, `L_{ng3}`, `F_{g3}`) and Hierarchy -/

section SeparatedFamily

/-- Single separated gauge term `c * f(t) * g(x)` in `\Phi_{g3}`. -/
def sepGaugeTerm (c : ℝ) (f g : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  c * f p.2 * g p.1

theorem sepGaugeTerm_def (c : ℝ) (f g : ℝ → ℝ) (p : ℝ × ℝ) :
    sepGaugeTerm c f g p = c * f p.2 * g p.1 := rfl
@[simp, grind =] theorem sepGaugeTerm_apply (c : ℝ) (f g : ℝ → ℝ) (x t : ℝ) :
    sepGaugeTerm c f g (x, t) = c * f t * g x := rfl

/-- Single separated null-Lagrangian term `c * (deriv f t * g x + v * f t * deriv g x)`. -/
noncomputable def sepNullLagTerm (c : ℝ) (f g : ℝ → ℝ) (v x t : ℝ) : ℝ :=
  c * (deriv f t * g x + v * f t * deriv g x)

theorem sepNullLagTerm_def (c : ℝ) (f g : ℝ → ℝ) (v x t : ℝ) :
    sepNullLagTerm c f g v x t = c * (deriv f t * g x + v * f t * deriv g x) := rfl
@[simp, grind =] theorem sepNullLagTerm_apply (c : ℝ) (f g : ℝ → ℝ) (v x t : ℝ) :
    sepNullLagTerm c f g v x t = c * (deriv f t * g x + v * f t * deriv g x) := rfl

/-- Single separated force term `c * deriv f t * deriv g x` in `F_{g3}`. -/
noncomputable def sepForceTerm (c : ℝ) (f g : ℝ → ℝ) (x t : ℝ) : ℝ :=
  c * deriv f t * deriv g x

theorem sepForceTerm_def (c : ℝ) (f g : ℝ → ℝ) (x t : ℝ) :
    sepForceTerm c f g x t = c * deriv f t * deriv g x := rfl
@[simp, grind =] theorem sepForceTerm_apply (c : ℝ) (f g : ℝ → ℝ) (x t : ℝ) :
    sepForceTerm c f g x t = c * deriv f t * deriv g x := rfl

/-- Regularity of `sepGaugeTerm c f g` on `I ×ˢ J` for `C^n` `g` on `I` and `f` on `J`. -/
theorem contDiffOn_sepGaugeTerm {n : WithTop ℕ∞} {I J : Set ℝ}
    (c : ℝ) {f g : ℝ → ℝ} (hf : ContDiffOn ℝ n f J) (hg : ContDiffOn ℝ n g I) :
    ContDiffOn ℝ n (sepGaugeTerm c f g) (I ×ˢ J) :=
  (contDiffOn_const.mul (hf.comp contDiffOn_snd fun _ hp ↦ (Set.mem_prod.mp hp).2)).mul
    (hg.comp contDiffOn_fst fun _ hp ↦ (Set.mem_prod.mp hp).1)

/-- First partial derivative of `sepGaugeTerm c f g` where `g` is differentiable. -/
theorem partialFst_sepGaugeTerm (c : ℝ) (f : ℝ → ℝ) {g : ℝ → ℝ} {x : ℝ}
    (hg : DifferentiableAt ℝ g x) (t : ℝ) :
    partialFst (sepGaugeTerm c f g) (x, t) = c * f t * deriv g x :=
  (hg.hasDerivAt.const_mul (c * f t)).deriv

/-- Second partial derivative of `sepGaugeTerm c f g` where `f` is differentiable. -/
theorem partialSnd_sepGaugeTerm (c : ℝ) {f : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (g : ℝ → ℝ) (x : ℝ) :
    partialSnd (sepGaugeTerm c f g) (x, t) = c * deriv f t * g x :=
  ((hf.hasDerivAt.const_mul c).mul_const (g x)).deriv

/-- Total time derivative of `sepGaugeTerm c f g` equals `sepNullLagTerm c f g`. -/
theorem totalTimeDeriv_sepGaugeTerm (c : ℝ) {f g : ℝ → ℝ} {x t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g x) (v : ℝ) :
    totalTimeDeriv (sepGaugeTerm c f g) v x t = sepNullLagTerm c f g v x t := by
  rw [totalTimeDeriv_def, partialFst_sepGaugeTerm c f hg t, partialSnd_sepGaugeTerm c hf g x,
    sepNullLagTerm_apply]; ring

/-- Each `sepNullLagTerm c f g` is a null Lagrangian on `I ×ˢ J` for `C²` `g, f`. -/
theorem eulerLagrange1D_sepNullLagTerm_eq_zero {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J)
    (c : ℝ) {f g : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f J) (hg : ContDiffOn ℝ 2 g I)
    {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 2 x t) (hxt : x t ∈ I) (ht : t ∈ J) :
    eulerLagrange1D (fun (v, q, s) ↦ sepNullLagTerm c f g v q s) x t = 0 := by
  have hcongr : EqOn (fun (v, q, s) ↦ sepNullLagTerm c f g v q s)
      (nullLagrangianOfGauge (sepGaugeTerm c f g)) (univ ×ˢ I ×ˢ J) := by
    rintro ⟨v, q, s⟩ ⟨_, hq, hs⟩
    exact (totalTimeDeriv_sepGaugeTerm c
      ((hf.contDiffAt (hJ.mem_nhds hs)).differentiableAt two_ne_zero)
      ((hg.contDiffAt (hI.mem_nhds hq)).differentiableAt two_ne_zero) v).symm
  rw [eulerLagrange1D_congrOn_open (isOpen_univ.prod (hI.prod hJ)) hcongr
    (hx.of_le one_le_two) ⟨mem_univ _, hxt, ht⟩]
  exact eulerLagrange1D_nullLagrangianOfGauge_eq_zero (hI.prod hJ)
    (contDiffOn_sepGaugeTerm c hf hg) hx ⟨hxt, ht⟩

/-- Mixed partial derivative `∂_x ∂_t` of `sepGaugeTerm c f g` equals `sepForceTerm c f g`. -/
theorem partialFst_partialSnd_sepGaugeTerm (c : ℝ) {f g : ℝ → ℝ} {x t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g x) :
    partialFst (partialSnd (sepGaugeTerm c f g)) (x, t) = sepForceTerm c f g x t := by
  have hslice : (fun q ↦ partialSnd (sepGaugeTerm c f g) (q, t)) =
      fun q ↦ c * deriv f t * g q :=
    funext fun q ↦ partialSnd_sepGaugeTerm c hf g q
  rw [partialFst_def, hslice, sepForceTerm_apply]
  exact (hg.hasDerivAt.const_mul (c * deriv f t)).deriv

/-- Finite double sum gauge function `\sum_{(m,n) \in S} c_{m,n} f_m(t) g_n(x)`. -/
def finiteGaugeG3 (S : Finset (ℕ+ × ℕ+)) (c : ℕ+ × ℕ+ → ℝ)
    (f g : ℕ+ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ k ∈ S, sepGaugeTerm (c k) (f k.1) (g k.2) p

theorem finiteGaugeG3_def (S : Finset (ℕ+ × ℕ+)) (c : ℕ+ × ℕ+ → ℝ)
    (f g : ℕ+ → ℝ → ℝ) (p : ℝ × ℝ) :
    finiteGaugeG3 S c f g p = ∑ k ∈ S, sepGaugeTerm (c k) (f k.1) (g k.2) p := rfl
@[simp, grind =] theorem finiteGaugeG3_apply (S : Finset (ℕ+ × ℕ+)) (c : ℕ+ × ℕ+ → ℝ)
    (f g : ℕ+ → ℝ → ℝ) (x t : ℝ) :
    finiteGaugeG3 S c f g (x, t) = ∑ k ∈ S, sepGaugeTerm (c k) (f k.1) (g k.2) (x, t) := rfl

/-- Finite double sum null Lagrangian `L_{ng3}` associated with `finiteGaugeG3`. -/
noncomputable def finiteNullLagG3 (S : Finset (ℕ+ × ℕ+)) (c : ℕ+ × ℕ+ → ℝ)
    (f g : ℕ+ → ℝ → ℝ) (v x t : ℝ) : ℝ :=
  ∑ k ∈ S, sepNullLagTerm (c k) (f k.1) (g k.2) v x t

theorem finiteNullLagG3_def (S : Finset (ℕ+ × ℕ+)) (c : ℕ+ × ℕ+ → ℝ)
    (f g : ℕ+ → ℝ → ℝ) (v x t : ℝ) :
    finiteNullLagG3 S c f g v x t = ∑ k ∈ S, sepNullLagTerm (c k) (f k.1) (g k.2) v x t := rfl
@[simp, grind =] theorem finiteNullLagG3_apply (S : Finset (ℕ+ × ℕ+)) (c : ℕ+ × ℕ+ → ℝ)
    (f g : ℕ+ → ℝ → ℝ) (v x t : ℝ) :
    finiteNullLagG3 S c f g v x t = ∑ k ∈ S, sepNullLagTerm (c k) (f k.1) (g k.2) v x t := rfl

/-- Finite double sum force `F_{g3}` associated with `finiteGaugeG3`. -/
noncomputable def finiteForceG3 (S : Finset (ℕ+ × ℕ+)) (c : ℕ+ × ℕ+ → ℝ)
    (f g : ℕ+ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∑ k ∈ S, sepForceTerm (c k) (f k.1) (g k.2) x t

theorem finiteForceG3_def (S : Finset (ℕ+ × ℕ+)) (c : ℕ+ × ℕ+ → ℝ)
    (f g : ℕ+ → ℝ → ℝ) (x t : ℝ) :
    finiteForceG3 S c f g x t = ∑ k ∈ S, sepForceTerm (c k) (f k.1) (g k.2) x t := rfl
@[simp, grind =] theorem finiteForceG3_apply (S : Finset (ℕ+ × ℕ+)) (c : ℕ+ × ℕ+ → ℝ)
    (f g : ℕ+ → ℝ → ℝ) (x t : ℝ) :
    finiteForceG3 S c f g x t = ∑ k ∈ S, sepForceTerm (c k) (f k.1) (g k.2) x t := rfl

/-- Regularity of `finiteGaugeG3 S c f g` on `I ×ˢ J` for `C^n` components. -/
theorem contDiffOn_finiteGaugeG3 {n : WithTop ℕ∞} {I J : Set ℝ}
    (S : Finset (ℕ+ × ℕ+)) (c : ℕ+ × ℕ+ → ℝ) {f g : ℕ+ → ℝ → ℝ}
    (hf : ∀ k ∈ S, ContDiffOn ℝ n (f k.1) J) (hg : ∀ k ∈ S, ContDiffOn ℝ n (g k.2) I) :
    ContDiffOn ℝ n (finiteGaugeG3 S c f g) (I ×ˢ J) :=
  ContDiffOn.sum fun k hk ↦ contDiffOn_sepGaugeTerm (c k) (hf k hk) (hg k hk)

/-- Total time derivative of `finiteGaugeG3 S c f g` equals `finiteNullLagG3 S c f g`. -/
theorem totalTimeDeriv_finiteGaugeG3 (S : Finset (ℕ+ × ℕ+)) (c : ℕ+ × ℕ+ → ℝ)
    {f g : ℕ+ → ℝ → ℝ} {x t : ℝ}
    (hf : ∀ k ∈ S, DifferentiableAt ℝ (f k.1) t)
    (hg : ∀ k ∈ S, DifferentiableAt ℝ (g k.2) x) (v : ℝ) :
    totalTimeDeriv (finiteGaugeG3 S c f g) v x t = finiteNullLagG3 S c f g v x t := by
  have hfst : partialFst (finiteGaugeG3 S c f g) (x, t) =
      ∑ k ∈ S, partialFst (sepGaugeTerm (c k) (f k.1) (g k.2)) (x, t) := by
    rw [partialFst_def]; dsimp only
    exact deriv_finset_sum S (fun k q ↦ sepGaugeTerm (c k) (f k.1) (g k.2) (q, t)) x fun k hk ↦
      (hg k hk).const_mul (c k * f k.1 t)
  have hsnd : partialSnd (finiteGaugeG3 S c f g) (x, t) =
      ∑ k ∈ S, partialSnd (sepGaugeTerm (c k) (f k.1) (g k.2)) (x, t) := by
    rw [partialSnd_def]; dsimp only
    exact deriv_finset_sum S (fun k s ↦ sepGaugeTerm (c k) (f k.1) (g k.2) (x, s)) t fun k hk ↦
      ((hf k hk).const_mul (c k)).mul_const (g k.2 x)
  rw [totalTimeDeriv_def, hfst, hsnd, Finset.sum_mul, ← Finset.sum_add_distrib,
    finiteNullLagG3_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← totalTimeDeriv_def, totalTimeDeriv_sepGaugeTerm (c k) (hf k hk) (hg k hk)]

/-- `finiteNullLagG3 S c f g` identically annihilates `eulerLagrange1D` for `C²` components. -/
theorem eulerLagrange1D_finiteNullLagG3_eq_zero {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J)
    (S : Finset (ℕ+ × ℕ+)) (c : ℕ+ × ℕ+ → ℝ) {f g : ℕ+ → ℝ → ℝ}
    (hf : ∀ k ∈ S, ContDiffOn ℝ 2 (f k.1) J) (hg : ∀ k ∈ S, ContDiffOn ℝ 2 (g k.2) I)
    {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 2 x t) (hxt : x t ∈ I) (ht : t ∈ J) :
    eulerLagrange1D (fun (v, q, s) ↦ finiteNullLagG3 S c f g v q s) x t = 0 := by
  have hcongr : EqOn (fun (v, q, s) ↦ finiteNullLagG3 S c f g v q s)
      (nullLagrangianOfGauge (finiteGaugeG3 S c f g)) (univ ×ˢ I ×ˢ J) := by
    rintro ⟨v, q, s⟩ ⟨_, hq, hs⟩
    exact (totalTimeDeriv_finiteGaugeG3 S c
      (fun k hk ↦ ((hf k hk).contDiffAt (hJ.mem_nhds hs)).differentiableAt two_ne_zero)
      (fun k hk ↦ ((hg k hk).contDiffAt (hI.mem_nhds hq)).differentiableAt two_ne_zero) v).symm
  rw [eulerLagrange1D_congrOn_open (isOpen_univ.prod (hI.prod hJ)) hcongr
    (hx.of_le one_le_two) ⟨mem_univ _, hxt, ht⟩]
  exact eulerLagrange1D_nullLagrangianOfGauge_eq_zero (hI.prod hJ)
    (contDiffOn_finiteGaugeG3 S c hf hg) hx ⟨hxt, ht⟩

/-- Mixed partial derivative `∂_x ∂_t` of `finiteGaugeG3 S c f g` equals `finiteForceG3 S c f g`. -/
theorem partialFst_partialSnd_finiteGaugeG3 (S : Finset (ℕ+ × ℕ+)) (c : ℕ+ × ℕ+ → ℝ)
    {f g : ℕ+ → ℝ → ℝ} {x t : ℝ}
    (hf : ∀ k ∈ S, DifferentiableAt ℝ (f k.1) t)
    (hg : ∀ k ∈ S, DifferentiableAt ℝ (g k.2) x) :
    partialFst (partialSnd (finiteGaugeG3 S c f g)) (x, t) = finiteForceG3 S c f g x t := by
  have hslice : (fun q ↦ partialSnd (finiteGaugeG3 S c f g) (q, t)) =
      fun q ↦ ∑ k ∈ S, partialSnd (sepGaugeTerm (c k) (f k.1) (g k.2)) (q, t) := by
    ext q; rw [partialSnd_def]; dsimp only
    exact deriv_finset_sum S (fun k s ↦ sepGaugeTerm (c k) (f k.1) (g k.2) (q, s)) t fun k hk ↦
      ((hf k hk).const_mul (c k)).mul_const (g k.2 q)
  rw [partialFst_def, hslice, finiteForceG3_apply]; dsimp only
  rw [deriv_finset_sum]
  · exact Finset.sum_congr rfl fun k hk ↦
      partialFst_partialSnd_sepGaugeTerm (c k) (hf k hk) (hg k hk)
  · intro k hk
    have hfun : (fun q ↦ partialSnd (sepGaugeTerm (c k) (f k.1) (g k.2)) (q, t)) =
        fun q ↦ c k * deriv (f k.1) t * g k.2 q :=
      funext fun q ↦ partialSnd_sepGaugeTerm (c k) (hf k hk) (g k.2) q
    rw [hfun]
    exact (hg k hk).const_mul (c k * deriv (f k.1) t)

/-- Harmonic oscillator modified by `finiteGaugeG3 S c f g` obeys `x'' + x = F_{g3}(x, t)`. -/
theorem eulerLagrange1D_modified_stdHarmonic_finiteGaugeG3
    {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J)
    (S : Finset (ℕ+ × ℕ+)) (c : ℕ+ × ℕ+ → ℝ) {f g : ℕ+ → ℝ → ℝ}
    (hf : ∀ k ∈ S, ContDiffOn ℝ 2 (f k.1) J) (hg : ∀ k ∈ S, ContDiffOn ℝ 2 (g k.2) I)
    (x : ℝ → ℝ) (t : ℝ) (hxt : x t ∈ I) (ht : t ∈ J) :
    eulerLagrange1D
        (modifiedLagrangian stdHarmonicLagrangian (-1) (finiteGaugeG3 S c f g)) x t = 0 ↔
      deriv (deriv x) t + x t = finiteForceG3 S c f g (x t) t := by
  rw [eulerLagrange1D_modified_stdHarmonic_iff (hI.prod hJ)
    (contDiffOn_finiteGaugeG3 S c hf hg) x t ⟨hxt, ht⟩,
    partialFst_partialSnd_finiteGaugeG3 S c
      (fun k hk ↦ ((hf k hk).contDiffAt (hJ.mem_nhds ht)).differentiableAt two_ne_zero)
      (fun k hk ↦ ((hg k hk).contDiffAt (hI.mem_nhds hxt)).differentiableAt two_ne_zero)]

/-- Infinite double series gauge function `\Phi_{g3}(x, t) = \sum' k, c_k f_{k_1}(t) g_{k_2}(x)`. -/
noncomputable def seriesGaugeG3 (c : ℕ+ × ℕ+ → ℝ) (f g : ℕ+ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑' k : ℕ+ × ℕ+, sepGaugeTerm (c k) (f k.1) (g k.2) p

theorem seriesGaugeG3_def (c : ℕ+ × ℕ+ → ℝ) (f g : ℕ+ → ℝ → ℝ) (p : ℝ × ℝ) :
    seriesGaugeG3 c f g p = ∑' k : ℕ+ × ℕ+, sepGaugeTerm (c k) (f k.1) (g k.2) p := rfl
@[simp, grind =] theorem seriesGaugeG3_apply (c : ℕ+ × ℕ+ → ℝ) (f g : ℕ+ → ℝ → ℝ) (x t : ℝ) :
    seriesGaugeG3 c f g (x, t) = ∑' k : ℕ+ × ℕ+, sepGaugeTerm (c k) (f k.1) (g k.2) (x, t) := rfl

/-- Infinite double series null Lagrangian `L_{ng3}`. -/
noncomputable def seriesNullLagG3 (c : ℕ+ × ℕ+ → ℝ) (f g : ℕ+ → ℝ → ℝ) (v x t : ℝ) : ℝ :=
  ∑' k : ℕ+ × ℕ+, sepNullLagTerm (c k) (f k.1) (g k.2) v x t

theorem seriesNullLagG3_def (c : ℕ+ × ℕ+ → ℝ) (f g : ℕ+ → ℝ → ℝ) (v x t : ℝ) :
    seriesNullLagG3 c f g v x t = ∑' k : ℕ+ × ℕ+, sepNullLagTerm (c k) (f k.1) (g k.2) v x t := rfl
@[simp, grind =] theorem seriesNullLagG3_apply (c : ℕ+ × ℕ+ → ℝ) (f g : ℕ+ → ℝ → ℝ) (v x t : ℝ) :
    seriesNullLagG3 c f g v x t = ∑' k : ℕ+ × ℕ+, sepNullLagTerm (c k) (f k.1) (g k.2) v x t := rfl

/-- Infinite double series force `F_{g3}`. -/
noncomputable def seriesForceG3 (c : ℕ+ × ℕ+ → ℝ) (f g : ℕ+ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∑' k : ℕ+ × ℕ+, sepForceTerm (c k) (f k.1) (g k.2) x t

theorem seriesForceG3_def (c : ℕ+ × ℕ+ → ℝ) (f g : ℕ+ → ℝ → ℝ) (x t : ℝ) :
    seriesForceG3 c f g x t = ∑' k : ℕ+ × ℕ+, sepForceTerm (c k) (f k.1) (g k.2) x t := rfl
@[simp, grind =] theorem seriesForceG3_apply (c : ℕ+ × ℕ+ → ℝ) (f g : ℕ+ → ℝ → ℝ) (x t : ℝ) :
    seriesForceG3 c f g x t = ∑' k : ℕ+ × ℕ+, sepForceTerm (c k) (f k.1) (g k.2) x t := rfl

/-- Term-by-term first partial derivative of `seriesGaugeG3 c f g` on `Metric.ball x R`. -/
theorem partialFst_seriesGaugeG3 {c : ℕ+ × ℕ+ → ℝ} {f g : ℕ+ → ℝ → ℝ} {x t R : ℝ} (hR : 0 < R)
    (hg : ∀ n : ℕ+, ∀ q ∈ Metric.ball x R, DifferentiableAt ℝ (g n) q)
    {M₁ : ℕ+ × ℕ+ → ℝ} (hM₁ : Summable M₁)
    (hsum₀ : Summable fun k : ℕ+ × ℕ+ ↦ sepGaugeTerm (c k) (f k.1) (g k.2) (x, t))
    (hbound₁ : ∀ k : ℕ+ × ℕ+, ∀ q ∈ Metric.ball x R,
      ‖c k * f k.1 t * deriv (g k.2) q‖ ≤ M₁ k) :
    partialFst (seriesGaugeG3 c f g) (x, t) =
      ∑' k : ℕ+ × ℕ+, c k * f k.1 t * deriv (g k.2) x :=
  (hasDerivAt_tsum_of_isPreconnected hM₁ Metric.isOpen_ball (convex_ball x R).isPreconnected
    (fun k q hq ↦ (hg k.2 q hq).hasDerivAt.const_mul (c k * f k.1 t))
    hbound₁ (Metric.mem_ball_self hR) hsum₀ (Metric.mem_ball_self hR)).deriv

/-- Term-by-term second partial derivative of `seriesGaugeG3 c f g` on `Metric.ball t R`. -/
theorem partialSnd_seriesGaugeG3 {c : ℕ+ × ℕ+ → ℝ} {f g : ℕ+ → ℝ → ℝ} {x t R : ℝ} (hR : 0 < R)
    (hf : ∀ m : ℕ+, ∀ s ∈ Metric.ball t R, DifferentiableAt ℝ (f m) s)
    {M₂ : ℕ+ × ℕ+ → ℝ} (hM₂ : Summable M₂)
    (hsum₀ : Summable fun k : ℕ+ × ℕ+ ↦ sepGaugeTerm (c k) (f k.1) (g k.2) (x, t))
    (hbound₂ : ∀ k : ℕ+ × ℕ+, ∀ s ∈ Metric.ball t R,
      ‖c k * deriv (f k.1) s * g k.2 x‖ ≤ M₂ k) :
    partialSnd (seriesGaugeG3 c f g) (x, t) =
      ∑' k : ℕ+ × ℕ+, c k * deriv (f k.1) t * g k.2 x :=
  (hasDerivAt_tsum_of_isPreconnected hM₂ Metric.isOpen_ball (convex_ball t R).isPreconnected
    (fun k s hs ↦ ((hf k.1 s hs).hasDerivAt.const_mul (c k)).mul_const (g k.2 x))
    hbound₂ (Metric.mem_ball_self hR) hsum₀ (Metric.mem_ball_self hR)).deriv

/-- Term-by-term total time derivative `totalTimeDeriv (seriesGaugeG3 c f g) = seriesNullLagG3`. -/
theorem totalTimeDeriv_seriesGaugeG3 {c : ℕ+ × ℕ+ → ℝ} {f g : ℕ+ → ℝ → ℝ} {v x t R : ℝ}
    (hR : 0 < R)
    (hf : ∀ m : ℕ+, ∀ s ∈ Metric.ball t R, DifferentiableAt ℝ (f m) s)
    (hg : ∀ n : ℕ+, ∀ q ∈ Metric.ball x R, DifferentiableAt ℝ (g n) q)
    {M₁ M₂ : ℕ+ × ℕ+ → ℝ} (hM₁ : Summable M₁) (hM₂ : Summable M₂)
    (hsum₀ : Summable fun k : ℕ+ × ℕ+ ↦ sepGaugeTerm (c k) (f k.1) (g k.2) (x, t))
    (hbound₁ : ∀ k : ℕ+ × ℕ+, ∀ q ∈ Metric.ball x R,
      ‖c k * f k.1 t * deriv (g k.2) q‖ ≤ M₁ k)
    (hbound₂ : ∀ k : ℕ+ × ℕ+, ∀ s ∈ Metric.ball t R,
      ‖c k * deriv (f k.1) s * g k.2 x‖ ≤ M₂ k) :
    totalTimeDeriv (seriesGaugeG3 c f g) v x t = seriesNullLagG3 c f g v x t := by
  have hs₁ : Summable fun k : ℕ+ × ℕ+ ↦ c k * f k.1 t * deriv (g k.2) x :=
    .of_norm_bounded hM₁ fun k ↦ hbound₁ k x (Metric.mem_ball_self hR)
  have hs₂ : Summable fun k : ℕ+ × ℕ+ ↦ c k * deriv (f k.1) t * g k.2 x :=
    .of_norm_bounded hM₂ fun k ↦ hbound₂ k t (Metric.mem_ball_self hR)
  have hft : ∀ k : ℕ+ × ℕ+, DifferentiableAt ℝ (f k.1) t :=
    fun k ↦ hf k.1 t (Metric.mem_ball_self hR)
  have hgx : ∀ k : ℕ+ × ℕ+, DifferentiableAt ℝ (g k.2) x :=
    fun k ↦ hg k.2 x (Metric.mem_ball_self hR)
  rw [totalTimeDeriv_def, partialFst_seriesGaugeG3 hR hg hM₁ hsum₀ hbound₁,
    partialSnd_seriesGaugeG3 hR hf hM₂ hsum₀ hbound₂, ← tsum_mul_right,
    ← (hs₁.mul_right v).tsum_add hs₂, seriesNullLagG3_apply]
  refine tsum_congr fun k ↦ ?_
  rw [← partialFst_sepGaugeTerm (c k) (f k.1) (hgx k) t,
    ← partialSnd_sepGaugeTerm (c k) (hft k) (g k.2) x,
    ← totalTimeDeriv_def, totalTimeDeriv_sepGaugeTerm (c k) (hft k) (hgx k)]

/-- Term-by-term mixed partial derivative `∂_x ∂_t (seriesGaugeG3 c f g) = seriesForceG3`. -/
theorem partialFst_partialSnd_seriesGaugeG3 {c : ℕ+ × ℕ+ → ℝ} {f g : ℕ+ → ℝ → ℝ} {x t R : ℝ}
    (hR : 0 < R)
    (hg : ∀ n : ℕ+, ∀ q ∈ Metric.ball x R, DifferentiableAt ℝ (g n) q)
    {M₃ : ℕ+ × ℕ+ → ℝ} (hM₃ : Summable M₃)
    (hsumSnd₀ : Summable fun k : ℕ+ × ℕ+ ↦ c k * deriv (f k.1) t * g k.2 x)
    (hsndBall : ∀ q ∈ Metric.ball x R, partialSnd (seriesGaugeG3 c f g) (q, t) =
      ∑' k : ℕ+ × ℕ+, c k * deriv (f k.1) t * g k.2 q)
    (hbound₃ : ∀ k : ℕ+ × ℕ+, ∀ q ∈ Metric.ball x R,
      ‖sepForceTerm (c k) (f k.1) (g k.2) q t‖ ≤ M₃ k) :
    partialFst (partialSnd (seriesGaugeG3 c f g)) (x, t) = seriesForceG3 c f g x t := by
  have hev : (fun q ↦ partialSnd (seriesGaugeG3 c f g) (q, t)) =ᶠ[𝓝 x]
      fun q ↦ ∑' k : ℕ+ × ℕ+, c k * deriv (f k.1) t * g k.2 q := by
    filter_upwards [Metric.ball_mem_nhds x hR] with q hq; exact hsndBall q hq
  rw [partialFst_def, hev.deriv_eq, seriesForceG3_apply]
  refine (hasDerivAt_tsum_of_isPreconnected hM₃ Metric.isOpen_ball (convex_ball x R).isPreconnected
    (fun k q hq ↦ ?_) hbound₃ (Metric.mem_ball_self hR) hsumSnd₀
    (Metric.mem_ball_self hR)).deriv
  exact ((hg k.2 q hq).hasDerivAt.const_mul (c k * deriv (f k.1) t)).congr_deriv
    (sepForceTerm_apply (c k) (f k.1) (g k.2) q t).symm

/-- Embedding of `monomialGaugeTerm C m n` into `polyTimeGaugeTerm`. -/
theorem monomialGaugeTerm_eq_polyTimeGaugeTerm (C : ℝ) (m n : ℕ+) :
    monomialGaugeTerm C m n = polyTimeGaugeTerm C m (fun t ↦ t ^ (n : ℕ)) := rfl

/-- Embedding of `monomialNullLagTerm C m n` into `polyTimeNullLagTerm`. -/
theorem monomialNullLagTerm_eq_polyTimeNullLagTerm (C : ℝ) (m n : ℕ+) (v x t : ℝ) :
    monomialNullLagTerm C m n v x t =
      polyTimeNullLagTerm C m (fun s ↦ s ^ (n : ℕ)) v x t := by
  rw [monomialNullLagTerm_apply, polyTimeNullLagTerm_apply, (hasDerivAt_pow (n : ℕ) t).deriv,
    pow_eq_mul_pow_sub_one t n]; ring

/-- Embedding of `monomialForceTerm C m n` into `polyTimeForceTerm`. -/
theorem monomialForceTerm_eq_polyTimeForceTerm (C : ℝ) (m n : ℕ+) (x t : ℝ) :
    monomialForceTerm C m n x t =
      polyTimeForceTerm C m (fun s ↦ s ^ (n : ℕ)) x t := by
  rw [monomialForceTerm_apply, polyTimeForceTerm_apply, (hasDerivAt_pow (n : ℕ) t).deriv]; ring

/-- Embedding of `monomialGaugeTerm C m n` into `sepGaugeTerm`. -/
theorem monomialGaugeTerm_eq_sepGaugeTerm (C : ℝ) (m n : ℕ+) :
    monomialGaugeTerm C m n =
      sepGaugeTerm C (fun t ↦ t ^ (n : ℕ)) (fun x ↦ x ^ (m : ℕ)) := by
  ext ⟨x, t⟩; simp only [monomialGaugeTerm_apply, sepGaugeTerm_apply]; ring

/-- Embedding of `monomialNullLagTerm C m n` into `sepNullLagTerm`. -/
theorem monomialNullLagTerm_eq_sepNullLagTerm (C : ℝ) (m n : ℕ+) (v x t : ℝ) :
    monomialNullLagTerm C m n v x t =
      sepNullLagTerm C (fun s ↦ s ^ (n : ℕ)) (fun q ↦ q ^ (m : ℕ)) v x t := by
  rw [monomialNullLagTerm_apply, sepNullLagTerm_apply, (hasDerivAt_pow (n : ℕ) t).deriv,
    (hasDerivAt_pow (m : ℕ) x).deriv, pow_eq_mul_pow_sub_one x m,
    pow_eq_mul_pow_sub_one t n]; ring

/-- Embedding of `monomialForceTerm C m n` into `sepForceTerm`. -/
theorem monomialForceTerm_eq_sepForceTerm (C : ℝ) (m n : ℕ+) (x t : ℝ) :
    monomialForceTerm C m n x t =
      sepForceTerm C (fun s ↦ s ^ (n : ℕ)) (fun q ↦ q ^ (m : ℕ)) x t := by
  rw [monomialForceTerm_apply, sepForceTerm_apply, (hasDerivAt_pow (n : ℕ) t).deriv,
    (hasDerivAt_pow (m : ℕ) x).deriv]; ring

/-- Embedding of `polyTimeGaugeTerm c m f` into `sepGaugeTerm`. -/
theorem polyTimeGaugeTerm_eq_sepGaugeTerm (c : ℝ) (m : ℕ+) (f : ℝ → ℝ) :
    polyTimeGaugeTerm c m f = sepGaugeTerm c f (fun x ↦ x ^ (m : ℕ)) := by
  ext ⟨x, t⟩; simp only [polyTimeGaugeTerm_apply, sepGaugeTerm_apply]; ring

/-- Embedding of `polyTimeNullLagTerm c m f` into `sepNullLagTerm`. -/
theorem polyTimeNullLagTerm_eq_sepNullLagTerm (c : ℝ) (m : ℕ+) (f : ℝ → ℝ) (v x t : ℝ) :
    polyTimeNullLagTerm c m f v x t =
      sepNullLagTerm c f (fun q ↦ q ^ (m : ℕ)) v x t := by
  rw [polyTimeNullLagTerm_apply, sepNullLagTerm_apply, (hasDerivAt_pow (m : ℕ) x).deriv,
    pow_eq_mul_pow_sub_one x m]; ring

/-- Embedding of `polyTimeForceTerm c m f` into `sepForceTerm`. -/
theorem polyTimeForceTerm_eq_sepForceTerm (c : ℝ) (m : ℕ+) (f : ℝ → ℝ) (x t : ℝ) :
    polyTimeForceTerm c m f x t = sepForceTerm c f (fun q ↦ q ^ (m : ℕ)) x t := by
  rw [polyTimeForceTerm_apply, sepForceTerm_apply, (hasDerivAt_pow (m : ℕ) x).deriv]; ring

/-- Four-stage hierarchy chain specializing `constForceGauge c₁` inside `\Phi_{g1}`, `\Phi_{g2}`,
and `\Phi_{g3}`. -/
theorem constForceGauge_hierarchy_eq (c₁ : ℝ) :
    constForceGauge c₁ = monomialGaugeTerm c₁ 1 1 ∧
      monomialGaugeTerm c₁ 1 1 = polyTimeGaugeTerm c₁ 1 id ∧
      polyTimeGaugeTerm c₁ 1 id = sepGaugeTerm c₁ id id := by
  refine ⟨(monomialGaugeTerm_one_one c₁).symm, ?_, ?_⟩
  · ext ⟨x, t⟩; simp [monomialGaugeTerm_apply, polyTimeGaugeTerm_apply]
  · ext ⟨x, t⟩
    simp only [polyTimeGaugeTerm_apply, sepGaugeTerm_apply, PNat.val_ofNat, pow_one, id_eq]
    ring

/-- Embedding of `finiteGaugeG1 S C` into `finiteGaugeG3` via index swap. -/
theorem finiteGaugeG1_eq_finiteGaugeG3 (S : Finset (ℕ+ × ℕ+)) (C : ℕ+ × ℕ+ → ℝ) :
    finiteGaugeG1 S C =
      finiteGaugeG3 (S.map ⟨Prod.swap, Prod.swap_injective⟩) (fun k ↦ C k.swap)
        (fun n t ↦ t ^ (n : ℕ)) (fun m x ↦ x ^ (m : ℕ)) := by
  ext ⟨x, t⟩
  simp only [finiteGaugeG1_apply, finiteGaugeG3_apply, Finset.sum_map,
    Function.Embedding.coeFn_mk, Prod.fst_swap, Prod.snd_swap, Prod.swap_swap]
  exact Finset.sum_congr rfl fun k _ ↦
    congr_fun (monomialGaugeTerm_eq_sepGaugeTerm (C k) k.1 k.2) (x, t)

/-- Embedding of `finiteNullLagG1 S C` into `finiteNullLagG3`. -/
theorem finiteNullLagG1_eq_finiteNullLagG3 (S : Finset (ℕ+ × ℕ+)) (C : ℕ+ × ℕ+ → ℝ)
    (v x t : ℝ) :
    finiteNullLagG1 S C v x t =
      finiteNullLagG3 (S.map ⟨Prod.swap, Prod.swap_injective⟩) (fun k ↦ C k.swap)
        (fun n s ↦ s ^ (n : ℕ)) (fun m q ↦ q ^ (m : ℕ)) v x t := by
  simp only [finiteNullLagG1_apply, finiteNullLagG3_apply, Finset.sum_map,
    Function.Embedding.coeFn_mk, Prod.fst_swap, Prod.snd_swap, Prod.swap_swap]
  exact Finset.sum_congr rfl fun k _ ↦ monomialNullLagTerm_eq_sepNullLagTerm (C k) k.1 k.2 v x t

/-- Embedding of `finiteForceG1 S C` into `finiteForceG3`. -/
theorem finiteForceG1_eq_finiteForceG3 (S : Finset (ℕ+ × ℕ+)) (C : ℕ+ × ℕ+ → ℝ) (x t : ℝ) :
    finiteForceG1 S C x t =
      finiteForceG3 (S.map ⟨Prod.swap, Prod.swap_injective⟩) (fun k ↦ C k.swap)
        (fun n s ↦ s ^ (n : ℕ)) (fun m q ↦ q ^ (m : ℕ)) x t := by
  simp only [finiteForceG1_apply, finiteForceG3_apply, Finset.sum_map,
    Function.Embedding.coeFn_mk, Prod.fst_swap, Prod.snd_swap, Prod.swap_swap]
  exact Finset.sum_congr rfl fun k _ ↦ monomialForceTerm_eq_sepForceTerm (C k) k.1 k.2 x t

/-- Embedding of `finiteGaugeG2 S c f` into `finiteGaugeG3` along the diagonal. -/
theorem finiteGaugeG2_eq_finiteGaugeG3 (S : Finset ℕ+) (c : ℕ+ → ℝ) (f : ℕ+ → ℝ → ℝ) :
    finiteGaugeG2 S c f =
      finiteGaugeG3 (S.map ⟨fun m ↦ (m, m), fun _ _ h ↦ (Prod.mk.inj h).1⟩)
        (fun k ↦ c k.1) f (fun m x ↦ x ^ (m : ℕ)) := by
  ext ⟨x, t⟩
  simp only [finiteGaugeG2_apply, finiteGaugeG3_apply, Finset.sum_map]
  exact Finset.sum_congr rfl fun m _ ↦
    congr_fun (polyTimeGaugeTerm_eq_sepGaugeTerm (c m) m (f m)) (x, t)

/-- Embedding of `finiteNullLagG2 S c f` into `finiteNullLagG3`. -/
theorem finiteNullLagG2_eq_finiteNullLagG3 (S : Finset ℕ+) (c : ℕ+ → ℝ) (f : ℕ+ → ℝ → ℝ)
    (v x t : ℝ) :
    finiteNullLagG2 S c f v x t =
      finiteNullLagG3 (S.map ⟨fun m ↦ (m, m), fun _ _ h ↦ (Prod.mk.inj h).1⟩)
        (fun k ↦ c k.1) f (fun m q ↦ q ^ (m : ℕ)) v x t := by
  simp only [finiteNullLagG2_apply, finiteNullLagG3_apply, Finset.sum_map]
  exact Finset.sum_congr rfl fun m _ ↦ polyTimeNullLagTerm_eq_sepNullLagTerm (c m) m (f m) v x t

/-- Embedding of `finiteForceG2 S c f` into `finiteForceG3`. -/
theorem finiteForceG2_eq_finiteForceG3 (S : Finset ℕ+) (c : ℕ+ → ℝ) (f : ℕ+ → ℝ → ℝ)
    (x t : ℝ) :
    finiteForceG2 S c f x t =
      finiteForceG3 (S.map ⟨fun m ↦ (m, m), fun _ _ h ↦ (Prod.mk.inj h).1⟩)
        (fun k ↦ c k.1) f (fun m q ↦ q ^ (m : ℕ)) x t := by
  simp only [finiteForceG2_apply, finiteForceG3_apply, Finset.sum_map]
  exact Finset.sum_congr rfl fun m _ ↦ polyTimeForceTerm_eq_sepForceTerm (c m) m (f m) x t

end SeparatedFamily

end Papers.arxiv_2210_08144

end
