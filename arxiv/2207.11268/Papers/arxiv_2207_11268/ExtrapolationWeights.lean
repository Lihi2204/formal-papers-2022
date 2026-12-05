module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Almudena Carrera Vazquez, Daniel J. Egger,
   David Ochsner, Stefan Woerner, "Well-conditioned multi-product formulas for hardware-friendly
   Hamiltonian simulation", arXiv:2207.11268, https://arxiv.org/abs/2207.11268, DOI:
   https://doi.org/10.22331/q-2023-07-25-1067. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import PaperLib.NumericalAnalysis.RichardsonExtrapolation

import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Product Formula Extrapolation Weights, Conditioning, and Table 3

This module formalizes the linear system for multi-product formula (MPF) extrapolation weights
(`\label{eqn:condition}`, `main.tex:269-272`), its unique solvability for every product-formula
order via generalized Vandermonde matrices, closed-form Lagrange weights for $S_1$ and $S_2$,
scale invariance under $\vec{k} \mapsto \alpha \vec{k}$, exponential ill-conditioning
$\|\vec{a}\|_1 = e^{\Omega(l)}$ of harmonic Trotter sequences (`main.tex:212-215, 313, 698`),
uniform well-conditioning $\|\vec{a}\|_1 < 2$ of geometric $S_2$ sequences (bridging
`PaperLib.NumericalAnalysis.RichardsonExtrapolation`), the $\ell_1$-minimization linear program
of Appendix E (`main.tex:725-776`), and exact verification of all nine rows of Table 3
(`\label{tab:trotter_sequences}`, `main.tex:778-796`), including disproofs and sharp repairs of
three compiled-source typos.

## Main definitions

- `Papers.arxiv_2207_11268.mpfExponent`: error-cancellation exponent
  $\eta = 2\chi + 2n$ (symmetric) or $\eta = \chi + n$ (non-symmetric).
- `Papers.arxiv_2207_11268.IsMPFWeights`: repaired weight system
  $\sum_{j=1}^l a_j = 1$ and $\sum_{j=1}^l a_j / k_j^{\eta_n} = 0$ ($n = 0, \dots, l-2$).
- `Papers.arxiv_2207_11268.conditionNumber`: $\ell_1$-norm $\|\vec{a}\|_1 = \sum_j |a_j|$.
- `Papers.arxiv_2207_11268.mpfWeightFirstOrder` and
  `Papers.arxiv_2207_11268.mpfWeightSecondOrder`: explicit closed-form Lagrange weights for
  $S_1$ and $S_2$.
- `Papers.arxiv_2207_11268.IsL1LPFeasible`: feasible region of the Appendix E linear program.

## Main results

- `Papers.arxiv_2207_11268.existsUnique_isMPFWeights`: existence and uniqueness of MPF weights
  for arbitrary distinct positive Trotter exponents and every order $\chi \ge 1$ (both symmetric
  and non-symmetric).
- `Papers.arxiv_2207_11268.literal_condition_forces_trivial_weights`: Formalization Note disproof
  showing that the literal printed upper summation index $l - 1$ in `\label{eqn:condition}`
  (`main.tex:270`) and Appendix A (`main.tex:597`) forces $a_1 = \dots = a_{l-1} = 0, a_l = 1$.
- `Papers.arxiv_2207_11268.conditionNumber_harmonic_firstOrder_ge_pow_two` and
  `Papers.arxiv_2207_11268.conditionNumber_harmonic_secondOrder_ge_exp`: unconditional
  exponential lower bounds $\|\vec{a}\|_1 = e^{\Omega(l)}$ for every shifted harmonic sequence
  $[k_1, k_1+1, \dots, k_1+l-1]$.
- `Papers.arxiv_2207_11268.conditionNumber_geometric_secondOrder_lt_two`: uniform bound
  $\|\vec{a}\|_1 < 2$ for geometric $S_2$ sequences $k_j = 2^j$.
- `Papers.arxiv_2207_11268.l1_lp_unique_minimizer`: Appendix E LP equivalence and optimality.
- `Papers.arxiv_2207_11268.table3_row_2_5_literal_invalid`,
  `Papers.arxiv_2207_11268.table3_row_3_to_7_literal_invalid`, and exact theorems for all nine
  rows of Table 3.
-/

public section

namespace Papers.arxiv_2207_11268

open Finset Matrix
open scoped Nat

section Definitions

/-- Error-cancellation exponent `η` in Definition 2.2 (`main.tex:272`):
`2χ + 2n` for symmetric `2χ`-order formulas (`symm = true`), and `χ + n` for non-symmetric
`χ`-order formulas (`symm = false`). -/
@[expose]
def mpfExponent (symm : Bool) (χ n : ℕ) : ℕ :=
  if symm then 2 * χ + 2 * n else χ + n

/-- Symmetric specialization `mpfExponent true χ n = 2χ + 2n`. -/
@[simp]
theorem mpfExponent_true (χ n : ℕ) : mpfExponent true χ n = 2 * χ + 2 * n := by rfl

/-- Non-symmetric specialization `mpfExponent false χ n = χ + n`. -/
@[simp]
theorem mpfExponent_false (χ n : ℕ) : mpfExponent false χ n = χ + n := by rfl

/-- Repaired MPF extrapolation-weight constraints (`main.tex:270`,
summing over all `l` extrapolation points): `∑_{j=1}^l a_j = 1` and
`∑_{j=1}^l a_j / k_j^{η(n)} = 0` for `n = 0, ..., l - 2`. -/
@[expose]
def IsMPFWeights (symm : Bool) (χ : ℕ) {l : ℕ} (k : Fin l → ℕ) (a : Fin l → ℝ) : Prop :=
  (∑ j : Fin l, a j = 1) ∧
    ∀ n : Fin (l - 1), ∑ j : Fin l, a j / (k j : ℝ) ^ (mpfExponent symm χ n.1) = 0

/-- Literal printed `\label{eqn:condition}` (`main.tex:270`) and Appendix A (`main.tex:597`)
constraints with upper summation limit `l - 1` in the cancellation equations. -/
@[expose]
def IsLiteralConditionWeights (symm : Bool) (χ : ℕ) {l : ℕ} (k : Fin l → ℕ)
    (a : Fin l → ℝ) : Prop :=
  (∑ j : Fin l, a j = 1) ∧
    ∀ n : Fin (l - 1),
      ∑ j : Fin (l - 1),
        a ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le l 1)⟩ /
          (k ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le l 1)⟩ : ℝ) ^ (mpfExponent symm χ n.1) = 0

/-- Condition number (noise amplification factor) `‖a‖₁ = ∑_j |a_j|` (`main.tex:313`). -/
@[expose]
def conditionNumber {l : ℕ} (a : Fin l → ℝ) : ℝ :=
  ∑ j : Fin l, |a j|

/-- Explicit closed-form Lagrange extrapolation weights for first-order `S₁`-based MPFs:
`a_j = ∏_{m ≠ j} k_j / (k_j - k_m)`. -/
noncomputable def mpfWeightFirstOrder {l : ℕ} (k : Fin l → ℕ) (j : Fin l) : ℝ :=
  ∏ m ∈ Finset.univ.erase j, (k j : ℝ) / ((k j : ℝ) - (k m : ℝ))

/-- Explicit closed-form Lagrange extrapolation weights for second-order `S₂`-based MPFs:
`a_j = ∏_{m ≠ j} k_j² / (k_j² - k_m²)`. -/
noncomputable def mpfWeightSecondOrder {l : ℕ} (k : Fin l → ℕ) (j : Fin l) : ℝ :=
  ∏ m ∈ Finset.univ.erase j, ((k j : ℝ) ^ 2) / ((k j : ℝ) ^ 2 - (k m : ℝ) ^ 2)

/-- Shifted harmonic (arithmetic-progression) Trotter sequence `[k₁, k₁ + 1, ..., k₁ + l - 1]`
(`main.tex:206`, Table 1). -/
@[expose]
def harmonicSeq (k₁ l : ℕ) : Fin l → ℕ :=
  fun j ↦ k₁ + j.1

/-- Dyadic geometric Trotter sequence `[1, 2, 4, ..., 2^(l - 1)]`. -/
@[expose]
def geometricSeq (l : ℕ) : Fin l → ℕ :=
  fun j ↦ 2 ^ j.1

/-- Feasible pair `(a, x)` for the Appendix E `ℓ₁`-minimization linear program
(`main.tex:750-776`): `a` satisfies the MPF weight constraints and `x_j ≥ a_j`, `x_j ≥ -a_j`. -/
@[expose]
def IsL1LPFeasible (symm : Bool) (χ : ℕ) {l : ℕ} (k : Fin l → ℕ) (a x : Fin l → ℝ) : Prop :=
  IsMPFWeights symm χ k a ∧ (∀ j : Fin l, a j ≤ x j) ∧ (∀ j : Fin l, -a j ≤ x j)

/-- The MPF condition number `‖a‖₁` is always non-negative. -/
theorem conditionNumber_nonneg {l : ℕ} (a : Fin l → ℝ) : 0 ≤ conditionNumber a :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Any normalized weight vector `∑_j a_j = 1` has condition number `‖a‖₁ ≥ 1`. -/
theorem conditionNumber_ge_one {l : ℕ} {a : Fin l → ℝ} (hsum : ∑ j : Fin l, a j = 1) :
    1 ≤ conditionNumber a := by
  calc
    (1 : ℝ) = |∑ j : Fin l, a j| := by rw [hsum, abs_one]
    _ ≤ ∑ j : Fin l, |a j| := Finset.abs_sum_le_sum_abs _ _

/-- Squared `ℓ₂`–`ℓ₁` norm comparison: `∑_j a_j² ≤ ‖a‖₁²`. -/
theorem sum_sq_le_conditionNumber_sq {l : ℕ} (a : Fin l → ℝ) :
    ∑ j : Fin l, (a j) ^ 2 ≤ (conditionNumber a) ^ 2 := by
  unfold conditionNumber
  have hsq : ∑ j : Fin l, (a j) ^ 2 = ∑ j : Fin l, |a j| ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ (sq_abs (a j)).symm
  rw [hsq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ abs_nonneg (a j)

/-- Scale invariance of MPF weights under rescaling `k ↦ α • k` (`main.tex:396, 913`). -/
theorem isMPFWeights_scale {symm : Bool} {χ l : ℕ} {k : Fin l → ℕ} {a : Fin l → ℝ}
    (ha : IsMPFWeights symm χ k a) {α : ℕ} (hα : 1 ≤ α) :
    IsMPFWeights symm χ (fun j ↦ α * k j) a := by
  refine ⟨ha.1, fun n ↦ ?_⟩
  have hα0 : (α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrewrite :
      ∑ j : Fin l, a j / (((α * k j : ℕ) : ℝ) ^ (mpfExponent symm χ n.1)) =
        ((α : ℝ) ^ (mpfExponent symm χ n.1))⁻¹ *
          ∑ j : Fin l, a j / (k j : ℝ) ^ (mpfExponent symm χ n.1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    rw [mul_pow, div_mul_eq_div_div]
    ring
  rw [hrewrite, ha.2 n, mul_zero]

end Definitions

section GeneralizedVandermonde

/-- Generalized Vandermonde matrix `(x_j^(e_i))_{i, j}` with exponent list `e` and nodes `x`. -/
def generalizedVandermonde {l : ℕ} (e : Fin l → ℕ) (x : Fin l → ℝ) : Matrix (Fin l) (Fin l) ℝ :=
  Matrix.of fun i j ↦ (x j) ^ (e i)

private lemma real_exponential_poly_eq_zero_of_roots {l : ℕ} :
    ∀ (e : Fin l → ℕ) (_he : StrictMono e) (c : Fin l → ℝ)
      (x : Fin l → ℝ) (_hx_pos : ∀ j, 0 < x j) (_hx_mono : StrictMono x)
      (_hroots : ∀ j : Fin l, ∑ i : Fin l, c i * (x j) ^ (e i) = 0),
      ∀ i : Fin l, c i = 0 := by
  induction l with
  | zero => intro _ _ _ _ _ _ _ i; exact Fin.elim0 i
  | succ m ih =>
    intro e he c x hx_pos hx_mono hroots
    cases m with
    | zero =>
      intro i
      have hi : i = 0 := Fin.ext (by omega)
      subst hi
      have h0 := hroots 0
      rw [Fin.sum_univ_one] at h0
      exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero _ (ne_of_gt (hx_pos 0)))
    | succ m' =>
      set e0 : ℕ := e 0
      set g : ℝ → ℝ := fun t ↦ ∑ i : Fin (m' + 2), c i * t ^ (e i - e0)
      have hg_root : ∀ j : Fin (m' + 2), g (x j) = 0 := by
        intro j
        have hpos : (x j) ^ e0 ≠ 0 := pow_ne_zero _ (ne_of_gt (hx_pos j))
        have hmul : (x j) ^ e0 * g (x j) = ∑ i : Fin (m' + 2), c i * (x j) ^ (e i) := by
          dsimp [g]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hle : e0 ≤ e i := he.monotone (Fin.zero_le i)
          calc
            (x j) ^ e0 * (c i * (x j) ^ (e i - e0))
                = c i * ((x j) ^ e0 * (x j) ^ (e i - e0)) := by ring
            _ = c i * (x j) ^ (e0 + (e i - e0)) := by rw [pow_add]
            _ = c i * (x j) ^ (e i) := by rw [Nat.add_sub_of_le hle]
        exact (mul_eq_zero.mp (hmul.trans (hroots j))).resolve_left hpos
      have hg_deriv : ∀ t : ℝ, HasDerivAt g
          (∑ k : Fin (m' + 1), (c k.succ * ((e k.succ - e0 : ℕ) : ℝ)) *
            t ^ (e k.succ - e0 - 1)) t := by
        intro t
        have hterm : ∀ i : Fin (m' + 2), HasDerivAt (fun s : ℝ ↦ c i * s ^ (e i - e0))
            (c i * (((e i - e0 : ℕ) : ℝ) * t ^ (e i - e0 - 1))) t := by
          intro i
          exact (hasDerivAt_pow (e i - e0) t).const_mul (c i)
        have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i
        convert hsum using 1
        conv_rhs => rw [Fin.sum_univ_succ]
        have h0 : e 0 - e0 = 0 := Nat.sub_self e0
        rw [h0, Nat.cast_zero, zero_mul, mul_zero, zero_add]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hex_y : ∀ j : Fin (m' + 1), ∃ y ∈ Set.Ioo (x j.castSucc) (x j.succ),
          deriv g y = 0 := by
        intro j
        have hlt : x j.castSucc < x j.succ := hx_mono Fin.castSucc_lt_succ
        have hcont : ContinuousOn g (Set.Icc (x j.castSucc) (x j.succ)) := by
          dsimp [g]
          fun_prop
        exact exists_deriv_eq_zero hlt hcont ((hg_root j.castSucc).trans (hg_root j.succ).symm)
      choose y hy_mem hy_deriv using hex_y
      have hy_pos : ∀ j : Fin (m' + 1), 0 < y j := fun j ↦
        lt_trans (hx_pos j.castSucc) (hy_mem j).1
      have hy_mono : StrictMono y := by
        intro j₁ j₂ h12
        have hle : x j₁.succ ≤ x j₂.castSucc := by
          apply hx_mono.monotone
          change (j₁.1 + 1 : ℕ) ≤ j₂.1
          exact h12
        exact lt_trans (lt_of_lt_of_le (hy_mem j₁).2 hle) (hy_mem j₂).1
      set e' : Fin (m' + 1) → ℕ := fun k ↦ e k.succ - e0 - 1
      have he' : StrictMono e' := by
        intro k₁ k₂ h12
        have hlt : e k₁.succ < e k₂.succ := he (Fin.succ_lt_succ_iff.mpr h12)
        have hgt1 : e0 < e k₁.succ := he (Fin.succ_pos k₁)
        dsimp [e']
        omega
      set c' : Fin (m' + 1) → ℝ := fun k ↦ c k.succ * ((e k.succ - e0 : ℕ) : ℝ)
      have hy_roots : ∀ j : Fin (m' + 1), ∑ k : Fin (m' + 1), c' k * (y j) ^ (e' k) = 0 := by
        intro j
        rw [← (hg_deriv (y j)).deriv]
        exact hy_deriv j
      have hc'0 := ih e' he' c' y hy_pos hy_mono hy_roots
      have hsucc0 : ∀ k : Fin (m' + 1), c k.succ = 0 := by
        intro k
        have hgt : e0 < e k.succ := he (Fin.succ_pos k)
        have hne : ((e k.succ - e0 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        exact (mul_eq_zero.mp (hc'0 k)).resolve_right hne
      intro i
      refine Fin.cases ?_ hsucc0 i
      have h0 := hg_root 0
      dsimp [g] at h0
      rw [Fin.sum_univ_succ] at h0
      have hrest : ∑ k : Fin (m' + 1), c k.succ * (x 0) ^ (e k.succ - e0) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [hsucc0 k, zero_mul]
      rw [hrest, add_zero, Nat.sub_self, pow_zero, mul_one] at h0
      exact h0

/-- Nonsingularity of the generalized Vandermonde matrix `(x_j^(e_i))` for any strictly
increasing exponents `e` and injective positive real nodes `x`. -/
theorem det_generalizedVandermonde_ne_zero {l : ℕ} {e : Fin l → ℕ} (he : StrictMono e)
    {x : Fin l → ℝ} (hx_pos : ∀ j, 0 < x j) (hx_inj : Function.Injective x) :
    (generalizedVandermonde e x).det ≠ 0 := by
  -- Sort the nodes into strictly increasing order using `Tuple.sort`
  set σ : Equiv.Perm (Fin l) := Tuple.sort x
  have hmono : StrictMono (x ∘ σ) :=
    (Tuple.monotone_sort x).strictMono_of_injective (hx_inj.comp σ.injective)
  intro hdet0
  have hcol_det : (generalizedVandermonde e x)ᵀ.det = 0 := by
    rw [Matrix.det_transpose]; exact hdet0
  obtain ⟨c, hc_ne, hc_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hcol_det
  have hroots : ∀ j : Fin l, ∑ i : Fin l, c i * ((x ∘ σ) j) ^ (e i) = 0 := by
    intro j
    have hj := congrFun hc_ker (σ j)
    simpa [Matrix.mulVec, dotProduct, generalizedVandermonde, mul_comm] using hj
  have hc0 := real_exponential_poly_eq_zero_of_roots e he c (x ∘ σ)
    (fun j ↦ hx_pos (σ j)) hmono hroots
  exact hc_ne (funext hc0)

/-- Existence and uniqueness of MPF extrapolation weights (`main.tex:270`)
for arbitrary distinct positive Trotter exponents `k₁, ..., k_l` and every formula order `χ ≥ 1`
(both symmetric and non-symmetric). -/
theorem existsUnique_isMPFWeights (symm : Bool) {χ l : ℕ} (hχ : 1 ≤ χ) (hl : 1 ≤ l)
    {k : Fin l → ℕ} (hk_pos : ∀ j, 1 ≤ k j) (hk_inj : Function.Injective k) :
    ∃! a : Fin l → ℝ, IsMPFWeights symm χ k a := by
  set e : Fin l → ℕ := fun i ↦ if h0 : i.1 = 0 then 0 else mpfExponent symm χ (i.1 - 1)
  have he : StrictMono e := by
    intro i₁ i₂ h12
    have hlt : i₁.1 < i₂.1 := h12
    by_cases h1 : i₁.1 = 0
    · have h2 : i₂.1 ≠ 0 := by omega
      simp only [e, h1, ↓reduceDIte, h2, mpfExponent]
      cases symm <;> simp <;> omega
    · have h2 : i₂.1 ≠ 0 := by omega
      simp only [e, h1, ↓reduceDIte, h2, mpfExponent]
      cases symm <;> simp <;> omega
  set x : Fin l → ℝ := fun j ↦ (k j : ℝ)⁻¹
  have hx_pos : ∀ j, 0 < x j := fun j ↦ inv_pos.mpr (by exact_mod_cast hk_pos j)
  have hx_inj : Function.Injective x := by
    intro j₁ j₂ h
    have h1 : (k j₁ : ℝ) = (k j₂ : ℝ) := inv_injective h
    exact hk_inj (Nat.cast_injective h1)
  set V : Matrix (Fin l) (Fin l) ℝ := generalizedVandermonde e x
  have hdet : V.det ≠ 0 := det_generalizedVandermonde_ne_zero he hx_pos hx_inj
  have hunit : IsUnit V.det := isUnit_iff_ne_zero.mpr hdet
  set rhs : Fin l → ℝ := Pi.single ⟨0, hl⟩ 1
  have hequiv : ∀ a : Fin l → ℝ, IsMPFWeights symm χ k a ↔ V *ᵥ a = rhs := by
    intro a
    constructor
    · intro ⟨hsum, hcan⟩
      ext i
      by_cases hi : i.1 = 0
      · have hi0 : i = ⟨0, hl⟩ := Fin.ext hi
        subst hi0
        simp [V, generalizedVandermonde, e, rhs, Matrix.mulVec, dotProduct, hsum]
      · have hne : i ≠ ⟨0, hl⟩ := fun h ↦ hi (congrArg Fin.val h)
        have hlt : i.1 - 1 < l - 1 := by omega
        have hci := hcan ⟨i.1 - 1, hlt⟩
        simp only [V, generalizedVandermonde, e, hi, ↓reduceDIte, rhs,
          Pi.single_eq_of_ne hne, Matrix.mulVec, dotProduct, Matrix.of_apply, x]
        convert hci using 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [inv_pow, div_eq_mul_inv, mul_comm]
    · intro hVa
      refine ⟨?_, fun n ↦ ?_⟩
      · have h0 := congrFun hVa ⟨0, hl⟩
        simpa [V, generalizedVandermonde, e, rhs, Matrix.mulVec, dotProduct] using h0
      · set i : Fin l := ⟨n.1 + 1, by omega⟩
        have hne : i ≠ ⟨0, hl⟩ := fun h ↦ by
          have := congrArg Fin.val h; simp [i] at this
        have hi := congrFun hVa i
        simp only [V, generalizedVandermonde, e, i, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceDIte, Nat.add_sub_cancel, rhs, Pi.single_eq_of_ne hne, Matrix.mulVec, dotProduct,
          Matrix.of_apply, x] at hi
        convert hi using 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [inv_pow, div_eq_mul_inv, mul_comm]
  refine ⟨V⁻¹ *ᵥ rhs, (hequiv _).mpr ?_, fun a ha ↦ ?_⟩
  · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv V hunit, Matrix.one_mulVec]
  · have hVa := (hequiv a).mp ha
    calc
      a = 1 *ᵥ a := (Matrix.one_mulVec a).symm
      _ = (V⁻¹ * V) *ᵥ a := by rw [Matrix.nonsing_inv_mul V hunit]
      _ = V⁻¹ *ᵥ (V *ᵥ a) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = V⁻¹ *ᵥ rhs := by rw [hVa]

/-- Formalization Note disproof (`main.tex:270`, and `main.tex:597`):
with the literal printed upper summation index `l - 1` in the cancellation equations, for every
`l ≥ 2` and distinct positive Trotter exponents `k₁, ..., k_l`, the unique solution is the
trivial vector `a = (0, ..., 0, 1)`, which performs no error cancellation at all. -/
theorem literal_condition_forces_trivial_weights {symm : Bool} {χ l : ℕ} (hl : 2 ≤ l)
    {k : Fin l → ℕ} (hk_pos : ∀ j, 1 ≤ k j) (hk_inj : Function.Injective k)
    {a : Fin l → ℝ} (ha : IsLiteralConditionWeights symm χ k a) :
    (∀ j : Fin l, j.1 < l - 1 → a j = 0) ∧ a ⟨l - 1, by omega⟩ = 1 := by
  set m : ℕ := l - 1
  set e : Fin m → ℕ := fun n ↦ mpfExponent symm χ n.1
  have he : StrictMono e := by
    intro i₁ i₂ h12
    dsimp [e, mpfExponent]
    cases symm <;> simp <;> omega
  set x : Fin m → ℝ := fun j ↦ (k ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le l 1)⟩ : ℝ)⁻¹
  have hx_pos : ∀ j : Fin m, 0 < x j := fun j ↦ inv_pos.mpr (by exact_mod_cast hk_pos _)
  have hx_inj : Function.Injective x := by
    intro j₁ j₂ h
    have h1 : (k ⟨j₁.1, lt_of_lt_of_le j₁.2 (Nat.sub_le l 1)⟩ : ℝ) =
        (k ⟨j₂.1, lt_of_lt_of_le j₂.2 (Nat.sub_le l 1)⟩ : ℝ) := inv_injective h
    have h2 : (⟨j₁.1, lt_of_lt_of_le j₁.2 (Nat.sub_le l 1)⟩ : Fin l) =
        ⟨j₂.1, lt_of_lt_of_le j₂.2 (Nat.sub_le l 1)⟩ := hk_inj (Nat.cast_injective h1)
    exact Fin.ext (congrArg (Fin.val (n := l)) h2)
  set V : Matrix (Fin m) (Fin m) ℝ := generalizedVandermonde e x
  have hdet : V.det ≠ 0 := det_generalizedVandermonde_ne_zero he hx_pos hx_inj
  have hunit : IsUnit V.det := isUnit_iff_ne_zero.mpr hdet
  set aInit : Fin m → ℝ := fun j ↦ a ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le l 1)⟩
  have hVa : V *ᵥ aInit = 0 := by
    ext n
    have hcn := ha.2 n
    simp only [V, generalizedVandermonde, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Pi.zero_apply, e, x, aInit]
    convert hcn using 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inv_pow, div_eq_mul_inv, mul_comm]
  have haInit0 : aInit = 0 := by
    calc
      aInit = (V⁻¹ * V) *ᵥ aInit := by rw [Matrix.nonsing_inv_mul V hunit, Matrix.one_mulVec]
      _ = V⁻¹ *ᵥ (V *ᵥ aInit) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hVa, Matrix.mulVec_zero]
  have hfirst : ∀ j : Fin l, j.1 < l - 1 → a j = 0 := fun j hj ↦ congrFun haInit0 ⟨j.1, hj⟩
  refine ⟨hfirst, ?_⟩
  have hsum := ha.1
  have hsplit : ∑ j : Fin l, a j =
      a ⟨l - 1, by omega⟩ + ∑ j ∈ Finset.univ.erase ⟨l - 1, by omega⟩, a j :=
    (Finset.add_sum_erase Finset.univ a (Finset.mem_univ _)).symm
  have herase : ∑ j ∈ Finset.univ.erase ⟨l - 1, by omega⟩, a j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hne : j ≠ ⟨l - 1, by omega⟩ := (Finset.mem_erase.mp hj).1
    have hlt : j.1 < l - 1 := by
      have : j.1 ≠ l - 1 := fun h ↦ hne (Fin.ext h)
      omega
    exact hfirst j hlt
  linarith

/-- Corollary of `literal_condition_forces_trivial_weights`: the literal printed
`\label{eqn:condition}` (`main.tex:270`) weights do not cancel the leading error term
`∑_{j=1}^l a_j / k_j^{η₀}`. -/
theorem literal_condition_fails_cancel_leading_error {symm : Bool} {χ l : ℕ} (hl : 2 ≤ l)
    {k : Fin l → ℕ} (hk_pos : ∀ j, 1 ≤ k j) (hk_inj : Function.Injective k)
    {a : Fin l → ℝ} (ha : IsLiteralConditionWeights symm χ k a) :
    ∑ j : Fin l, a j / (k j : ℝ) ^ (mpfExponent symm χ 0) ≠ 0 := by
  obtain ⟨h0, hlast⟩ := literal_condition_forces_trivial_weights hl hk_pos hk_inj ha
  have hsplit :
      ∑ j : Fin l, a j / (k j : ℝ) ^ (mpfExponent symm χ 0) =
        a ⟨l - 1, by omega⟩ / (k ⟨l - 1, by omega⟩ : ℝ) ^ (mpfExponent symm χ 0) +
          ∑ j ∈ Finset.univ.erase ⟨l - 1, by omega⟩,
            a j / (k j : ℝ) ^ (mpfExponent symm χ 0) :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ _)).symm
  have herase :
      ∑ j ∈ Finset.univ.erase ⟨l - 1, by omega⟩,
        a j / (k j : ℝ) ^ (mpfExponent symm χ 0) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hne : j ≠ ⟨l - 1, by omega⟩ := (Finset.mem_erase.mp hj).1
    have hlt : j.1 < l - 1 := by
      have : j.1 ≠ l - 1 := fun h ↦ hne (Fin.ext h)
      omega
    rw [h0 j hlt, zero_div]
  rw [hsplit, herase, add_zero, hlast]
  have hk_ne : (k ⟨l - 1, by omega⟩ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := hk_pos ⟨l - 1, by omega⟩; omega)
  exact div_ne_zero one_ne_zero (pow_ne_zero _ hk_ne)

end GeneralizedVandermonde

section ClosedFormLagrangeWeights

private lemma sum_lagrange_basis_eval_zero_mul_pow {l : ℕ} (hl : 1 ≤ l)
    {x : Fin l → ℝ} (hx_inj : Function.Injective x) :
    (∑ j : Fin l, ∏ m ∈ Finset.univ.erase j, (x m / (x m - x j)) = 1) ∧
    (∀ r : ℕ, 1 ≤ r → r < l →
      ∑ j : Fin l, (∏ m ∈ Finset.univ.erase j, (x m / (x m - x j))) * (x j) ^ r = 0) := by
  have hx_injOn : Set.InjOn x (Finset.univ : Finset (Fin l)) := fun _ _ _ _ h ↦ hx_inj h
  have hbasis_eval : ∀ j : Fin l,
      (Lagrange.basis Finset.univ x j).eval 0 =
        ∏ m ∈ Finset.univ.erase j, (x m / (x m - x j)) := by
    intro j
    rw [Lagrange.basis]
    change (Polynomial.evalRingHom (0 : ℝ)) _ = _
    rw [map_prod]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    simp only [Polynomial.coe_evalRingHom, Lagrange.basisDivisor, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub]
    rw [mul_neg, ← neg_mul, ← inv_neg, neg_sub, mul_comm, div_eq_mul_inv]
  constructor
  · have h1 := Lagrange.sum_basis (s := Finset.univ) hx_injOn (by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have : (⟨0, hl⟩ : Fin l) ∈ (∅ : Finset (Fin l)) := hempty ▸ Finset.mem_univ _
      exact Finset.notMem_empty _ this)
    have heval := congrArg (Polynomial.evalRingHom (0 : ℝ)) h1
    rw [map_sum, map_one] at heval
    simpa [Polynomial.coe_evalRingHom, hbasis_eval] using heval
  · intro r hr1 hrl
    have hdeg : ((Polynomial.X : Polynomial ℝ) ^ r).degree <
        (Finset.univ : Finset (Fin l)).card := by
      rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]
      exact_mod_cast hrl
    have hinterp := Lagrange.eq_interpolate (s := Finset.univ) hx_injOn hdeg
    have heval := congrArg (Polynomial.evalRingHom (0 : ℝ)) hinterp
    rw [Lagrange.interpolate_apply, map_sum] at heval
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X,
      zero_pow (by omega : r ≠ 0)] at heval
    symm
    convert heval using 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, hbasis_eval j, mul_comm]

/-- Closed-form verification for first-order `S₁`-based MPF weights (`mpfWeightFirstOrder`). -/
theorem isMPFWeights_mpfWeightFirstOrder {l : ℕ} (hl : 1 ≤ l) {k : Fin l → ℕ}
    (hk_pos : ∀ j, 1 ≤ k j) (hk_inj : Function.Injective k) :
    IsMPFWeights false 1 k (mpfWeightFirstOrder k) := by
  set x : Fin l → ℝ := fun j ↦ (k j : ℝ)⁻¹
  have hx_inj : Function.Injective x := fun j₁ j₂ h ↦ hk_inj (Nat.cast_injective (inv_injective h))
  have hweight_eq : ∀ j : Fin l,
      mpfWeightFirstOrder k j = ∏ m ∈ Finset.univ.erase j, (x m / (x m - x j)) := by
    intro j
    unfold mpfWeightFirstOrder
    refine Finset.prod_congr rfl fun m hm ↦ ?_
    have hne : m ≠ j := (Finset.mem_erase.mp hm).1
    have hkj : (k j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hk_pos j; omega)
    have hkm : (k m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hk_pos m; omega)
    have hdiff : (k j : ℝ) - (k m : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (fun h ↦ hne (hk_inj (Nat.cast_injective h)).symm)
    dsimp [x]
    field_simp [hkj, hkm, hdiff]
  obtain ⟨hsum1, hpow0⟩ := sum_lagrange_basis_eval_zero_mul_pow hl hx_inj
  refine ⟨?_, fun n ↦ ?_⟩
  · simpa [hweight_eq] using hsum1
  · have hr := hpow0 (1 + n.1) (by omega) (by omega)
    convert hr using 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hweight_eq j, mpfExponent]
    simp [x, div_eq_mul_inv, inv_pow]

/-- Uniqueness characterization of `mpfWeightFirstOrder`. -/
theorem eq_mpfWeightFirstOrder_of_isMPFWeights {l : ℕ} (hl : 1 ≤ l) {k : Fin l → ℕ}
    (hk_pos : ∀ j, 1 ≤ k j) (hk_inj : Function.Injective k) {a : Fin l → ℝ}
    (ha : IsMPFWeights false 1 k a) : a = mpfWeightFirstOrder k :=
  (existsUnique_isMPFWeights false le_rfl hl hk_pos hk_inj).unique ha
    (isMPFWeights_mpfWeightFirstOrder hl hk_pos hk_inj)

/-- Closed-form verification for second-order `S₂`-based MPF weights (`mpfWeightSecondOrder`). -/
theorem isMPFWeights_mpfWeightSecondOrder {l : ℕ} (hl : 1 ≤ l) {k : Fin l → ℕ}
    (hk_pos : ∀ j, 1 ≤ k j) (hk_inj : Function.Injective k) :
    IsMPFWeights true 1 k (mpfWeightSecondOrder k) := by
  set x : Fin l → ℝ := fun j ↦ ((k j : ℝ) ^ 2)⁻¹
  have hx_inj : Function.Injective x := by
    intro j₁ j₂ h
    have hsq : (k j₁ : ℝ) ^ 2 = (k j₂ : ℝ) ^ 2 := inv_injective h
    have hnn1 : (0 : ℝ) ≤ (k j₁ : ℝ) := Nat.cast_nonneg _
    have hnn2 : (0 : ℝ) ≤ (k j₂ : ℝ) := Nat.cast_nonneg _
    have heq : (k j₁ : ℝ) = (k j₂ : ℝ) := by nlinarith
    exact hk_inj (Nat.cast_injective heq)
  have hweight_eq : ∀ j : Fin l,
      mpfWeightSecondOrder k j = ∏ m ∈ Finset.univ.erase j, (x m / (x m - x j)) := by
    intro j
    unfold mpfWeightSecondOrder
    refine Finset.prod_congr rfl fun m hm ↦ ?_
    have hne : m ≠ j := (Finset.mem_erase.mp hm).1
    have hkj : (k j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hk_pos j; omega)
    have hkm : (k m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hk_pos m; omega)
    have hdiff : (k j : ℝ) ^ 2 - (k m : ℝ) ^ 2 ≠ 0 := by
      intro h
      have hnn1 : (0 : ℝ) ≤ (k j : ℝ) := Nat.cast_nonneg _
      have hnn2 : (0 : ℝ) ≤ (k m : ℝ) := Nat.cast_nonneg _
      have heq : (k j : ℝ) = (k m : ℝ) := by nlinarith
      exact hne (hk_inj (Nat.cast_injective heq)).symm
    dsimp [x]
    have hkj2 : (k j : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hkj
    have hkm2 : (k m : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hkm
    field_simp [hkj2, hkm2, hdiff]
  obtain ⟨hsum1, hpow0⟩ := sum_lagrange_basis_eval_zero_mul_pow hl hx_inj
  refine ⟨?_, fun n ↦ ?_⟩
  · simpa [hweight_eq] using hsum1
  · have hr := hpow0 (1 + n.1) (by omega) (by omega)
    convert hr using 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hweight_eq j, mpfExponent]
    simp only [↓reduceIte, mul_one, x, inv_pow, div_eq_mul_inv]
    congr 2
    rw [← pow_mul]
    congr 1
    omega

/-- Uniqueness characterization of `mpfWeightSecondOrder`. -/
theorem eq_mpfWeightSecondOrder_of_isMPFWeights {l : ℕ} (hl : 1 ≤ l) {k : Fin l → ℕ}
    (hk_pos : ∀ j, 1 ≤ k j) (hk_inj : Function.Injective k) {a : Fin l → ℝ}
    (ha : IsMPFWeights true 1 k a) : a = mpfWeightSecondOrder k :=
  (existsUnique_isMPFWeights true le_rfl hl hk_pos hk_inj).unique ha
    (isMPFWeights_mpfWeightSecondOrder hl hk_pos hk_inj)

end ClosedFormLagrangeWeights

section ConditioningBounds

private lemma pow_div_factorial_ge_two_pow : ∀ l : ℕ, 1 ≤ l →
    (2 : ℝ) ^ (l - 1) ≤ (l : ℝ) ^ l / (l ! : ℝ) := by
  intro l hl
  induction l with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => norm_num
    | succ r =>
      have hprev := ih (by omega)
      have hpos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
      have hbern : (2 : ℝ) ≤ (1 + 1 / ((r + 1 : ℕ) : ℝ)) ^ (r + 1) := by
        have hge : (-2 : ℝ) ≤ 1 / ((r + 1 : ℕ) : ℝ) := by
          have : (0 : ℝ) ≤ 1 / ((r + 1 : ℕ) : ℝ) := by positivity
          linarith
        have h1 := one_add_mul_le_pow hge (r + 1)
        have hmul : ((r + 1 : ℕ) : ℝ) * (1 / ((r + 1 : ℕ) : ℝ)) = 1 := by
          field_simp [ne_of_gt hpos]
        linarith
      have hstep : ((r + 2 : ℕ) : ℝ) ^ (r + 2) / ((r + 2)! : ℝ) =
          (1 + 1 / ((r + 1 : ℕ) : ℝ)) ^ (r + 1) *
            (((r + 1 : ℕ) : ℝ) ^ (r + 1) / ((r + 1)! : ℝ)) := by
        rw [Nat.factorial_succ, pow_succ]
        have hfac : ((r + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hr2 : ((r + 2 : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) * (1 + 1 / ((r + 1 : ℕ) : ℝ)) := by
          push_cast
          field_simp [ne_of_gt hpos]
          ring
        have hr2_ne : ((r + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast
        have hr1_ne : ((r : ℝ) + 1) ≠ 0 := by positivity
        have h1 : (1 + 1 / ((r : ℝ) + 1)) ^ (r + 1) =
            ((r : ℝ) + 2) ^ (r + 1) / ((r : ℝ) + 1) ^ (r + 1) := by
          rw [← div_pow]
          congr 1
          field_simp [hr1_ne]
          ring
        rw [h1]
        field_simp [hfac, hr1_ne, hr2_ne]
        ring
      rw [hstep]
      have hpow_eq : (2 : ℝ) ^ (r + 1) = 2 * (2 : ℝ) ^ r := by rw [pow_succ']
      simpa [Nat.add_sub_cancel, hpow_eq] using
        mul_le_mul hbern hprev (by positivity) (by positivity)

/-- Exact lower bound on the last extrapolation weight for any shifted harmonic sequence
`[k₁, k₁ + 1, ..., k₁ + l - 1]` with `S₁`: `|a_l| ≥ l^l / l!`. -/
theorem abs_mpfWeightFirstOrder_harmonic_last_ge {k₁ l : ℕ} (hk₁ : 1 ≤ k₁) (hl : 1 ≤ l) :
    (l : ℝ) ^ l / (l ! : ℝ) ≤ |mpfWeightFirstOrder (harmonicSeq k₁ l) ⟨l - 1, by omega⟩| := by
  unfold mpfWeightFirstOrder
  rw [Finset.abs_prod]
  set last : Fin l := ⟨l - 1, by omega⟩
  have hprod_eq :
      ∏ m ∈ Finset.univ.erase last,
          |(harmonicSeq k₁ l last : ℝ) /
            ((harmonicSeq k₁ l last : ℝ) - (harmonicSeq k₁ l m : ℝ))| =
        ((k₁ + (l - 1) : ℕ) : ℝ) ^ (l - 1) / ((l - 1)! : ℝ) := by
    have hpos_num : (0 : ℝ) ≤ ((k₁ + (l - 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    have hterm : ∀ m ∈ Finset.univ.erase last,
        |(harmonicSeq k₁ l last : ℝ) /
          ((harmonicSeq k₁ l last : ℝ) - (harmonicSeq k₁ l m : ℝ))| =
          ((k₁ + (l - 1) : ℕ) : ℝ) / ((l - 1 - m.1 : ℕ) : ℝ) := by
      intro m hm
      have hne : m ≠ last := (Finset.mem_erase.mp hm).1
      have hlt : m.1 < l - 1 := by
        have : m.1 ≠ l - 1 := fun h ↦ hne (Fin.ext h)
        omega
      have hsub : (harmonicSeq k₁ l last : ℝ) - (harmonicSeq k₁ l m : ℝ) =
          ((l - 1 - m.1 : ℕ) : ℝ) := by
        simp only [harmonicSeq, last]
        rw [Nat.cast_sub (le_of_lt hlt)]
        push_cast
        ring
      rw [hsub, abs_div]
      simp only [harmonicSeq, last, abs_of_nonneg hpos_num,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    congr 1
    -- Show `∏ m ∈ univ.erase last, ((l - 1 - m.1 : ℕ) : ℝ) = ((l - 1)! : ℝ)`
    have hnat : ∏ m ∈ Finset.univ.erase last, (l - 1 - m.1) = (l - 1)! := by
      have hbij :
          ∏ m ∈ Finset.univ.erase last, (l - 1 - m.1) =
            ∏ r ∈ Finset.range (l - 1), (r + 1) := by
        refine Finset.prod_bij (fun (m : Fin l) _ ↦ l - 2 - m.1) ?_ ?_ ?_ ?_
        · intro m hm
          have hne : m ≠ last := (Finset.mem_erase.mp hm).1
          have hlt : m.1 < l - 1 := by have : m.1 ≠ l - 1 := fun h ↦ hne (Fin.ext h); omega
          exact Finset.mem_range.mpr (by omega)
        · intro m₁ hm₁ m₂ hm₂ heq
          have h1 : m₁.1 < l - 1 := by
            have : m₁.1 ≠ l - 1 := fun h ↦ (Finset.mem_erase.mp hm₁).1 (Fin.ext h); omega
          have h2 : m₂.1 < l - 1 := by
            have : m₂.1 ≠ l - 1 := fun h ↦ (Finset.mem_erase.mp hm₂).1 (Fin.ext h); omega
          exact Fin.ext (by omega)
        · intro r hr
          have hrl : r < l - 1 := Finset.mem_range.mp hr
          refine ⟨⟨l - 2 - r, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩,
            by dsimp only; omega⟩
          intro h; have := congrArg Fin.val h; dsimp [last] at this; omega
        · intro m hm
          have hlt : m.1 < l - 1 := by
            have : m.1 ≠ l - 1 := fun h ↦ (Finset.mem_erase.mp hm).1 (Fin.ext h); omega
          omega
      rw [hbij]
      exact Finset.prod_range_add_one_eq_factorial (l - 1)
    exact_mod_cast hnat
  rw [hprod_eq]
  have hge_base : (l : ℝ) ≤ ((k₁ + (l - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : l ≤ k₁ + (l - 1))
  have hl_eq : (l : ℝ) ^ l / (l ! : ℝ) = (l : ℝ) ^ (l - 1) / ((l - 1)! : ℝ) := by
    cases l with
    | zero => omega
    | succ r =>
      rw [Nat.add_sub_cancel, Nat.factorial_succ, pow_succ']
      push_cast
      have hr : ((r : ℝ) + 1) ≠ 0 := by positivity
      have hfac : ((r ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      field_simp [hr, hfac]
  rw [hl_eq]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg l) hge_base (l - 1))
    (Nat.cast_nonneg _)

/-- Exponential ill-conditioning of harmonic sequences for `S₁`-based MPFs (`main.tex:313, 215`):
for every `k₁ ≥ 1` and `l ≥ 1`, `‖a‖₁ ≥ 2^(l - 1)`. -/
theorem conditionNumber_harmonic_firstOrder_ge_pow_two {k₁ l : ℕ} (hk₁ : 1 ≤ k₁) (hl : 1 ≤ l) :
    (2 : ℝ) ^ (l - 1) ≤ conditionNumber (mpfWeightFirstOrder (harmonicSeq k₁ l)) := by
  have hterm : |mpfWeightFirstOrder (harmonicSeq k₁ l) ⟨l - 1, by omega⟩| ≤
      conditionNumber (mpfWeightFirstOrder (harmonicSeq k₁ l)) := by
    unfold conditionNumber
    exact Finset.single_le_sum (f := fun j ↦ |mpfWeightFirstOrder (harmonicSeq k₁ l) j|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)
  exact le_trans (pow_div_factorial_ge_two_pow l hl)
    (le_trans (abs_mpfWeightFirstOrder_harmonic_last_ge hk₁ hl) hterm)

/-- Stirling-sharp exponential lower bound for harmonic `S₁`-based MPFs:
`‖a‖₁ ≥ exp(l - 1) / √l` for all `k₁ ≥ 1` and `l ≥ 1`. -/
theorem conditionNumber_harmonic_firstOrder_ge_stirling {k₁ l : ℕ} (hk₁ : 1 ≤ k₁) (hl : 1 ≤ l) :
    Real.exp ((l : ℝ) - 1) / Real.sqrt l ≤
      conditionNumber (mpfWeightFirstOrder (harmonicSeq k₁ l)) := by
  have hstirling : (l ! : ℝ) ≤ Real.exp 1 * Real.sqrt l * ((l : ℝ) / Real.exp 1) ^ l := by
    cases l with
    | zero => omega
    | succ r =>
      have hanti := Stirling.stirlingSeq'_antitone (Nat.zero_le r)
      simp only [Function.comp_apply, Stirling.stirlingSeq_one] at hanti
      have hdef : Stirling.stirlingSeq (r + 1) =
          ((r + 1)! : ℝ) /
            (Real.sqrt (2 * (r + 1 : ℕ)) * (((r + 1 : ℕ) : ℝ) / Real.exp 1) ^ (r + 1)) := by
        rfl
      rw [hdef] at hanti
      have hden_pos : 0 < Real.sqrt (2 * ((r + 1 : ℕ) : ℝ)) *
          (((r + 1 : ℕ) : ℝ) / Real.exp 1) ^ (r + 1) := by positivity
      have hle := (div_le_iff₀ hden_pos).mp hanti
      have hsqrt_mul : Real.sqrt (2 * ((r + 1 : ℕ) : ℝ)) = Real.sqrt 2 * Real.sqrt (r + 1 : ℕ) :=
        Real.sqrt_mul (by norm_num) _
      rw [hsqrt_mul] at hle
      have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      have hsimp : Real.exp 1 / Real.sqrt 2 *
          (Real.sqrt 2 * Real.sqrt (r + 1 : ℕ) * (((r + 1 : ℕ) : ℝ) / Real.exp 1) ^ (r + 1)) =
          Real.exp 1 * Real.sqrt (r + 1 : ℕ) * (((r + 1 : ℕ) : ℝ) / Real.exp 1) ^ (r + 1) := by
        field_simp [hs2]
      linarith
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hexp_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hbound : Real.exp ((l : ℝ) - 1) / Real.sqrt l ≤ (l : ℝ) ^ l / (l ! : ℝ) := by
    have hfac_pos : (0 : ℝ) < (l ! : ℝ) := by exact_mod_cast Nat.factorial_pos l
    have hsq_pos : (0 : ℝ) < Real.sqrt l := Real.sqrt_pos.mpr hl_pos
    rw [div_le_div_iff₀ hsq_pos hfac_pos]
    have hexp_eq : Real.exp ((l : ℝ) - 1) * Real.exp 1 = (Real.exp 1) ^ l := by
      rw [← Real.exp_add, sub_add_cancel, ← Real.exp_nat_mul, mul_one]
    have hpow_div : ((l : ℝ) / Real.exp 1) ^ l * (Real.exp 1) ^ l = (l : ℝ) ^ l := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero l (ne_of_gt hexp_pos))]
    calc
      Real.exp ((l : ℝ) - 1) * (l ! : ℝ)
          ≤ Real.exp ((l : ℝ) - 1) * (Real.exp 1 * Real.sqrt l * ((l : ℝ) / Real.exp 1) ^ l) :=
            mul_le_mul_of_nonneg_left hstirling (le_of_lt (Real.exp_pos _))
      _ = Real.sqrt l * (((l : ℝ) / Real.exp 1) ^ l * (Real.exp ((l : ℝ) - 1) * Real.exp 1)) := by
            ring
      _ = Real.sqrt l * (l : ℝ) ^ l := by rw [hexp_eq, hpow_div]
      _ = (l : ℝ) ^ l * Real.sqrt l := by ring
  have hterm : |mpfWeightFirstOrder (harmonicSeq k₁ l) ⟨l - 1, by omega⟩| ≤
      conditionNumber (mpfWeightFirstOrder (harmonicSeq k₁ l)) := by
    unfold conditionNumber
    exact Finset.single_le_sum (f := fun j ↦ |mpfWeightFirstOrder (harmonicSeq k₁ l) j|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)
  exact le_trans hbound (le_trans (abs_mpfWeightFirstOrder_harmonic_last_ge hk₁ hl) hterm)

/-- Exact lower bound on the last extrapolation weight for any shifted harmonic sequence
`[k₁, k₁ + 1, ..., k₁ + l - 1]` with `S₂`: `|a_l| ≥ 2 l^(2l) / (2l)!`. -/
theorem abs_mpfWeightSecondOrder_harmonic_last_ge {k₁ l : ℕ} (hk₁ : 1 ≤ k₁) (hl : 1 ≤ l) :
    2 * (l : ℝ) ^ (2 * l) / ((2 * l)! : ℝ) ≤
      |mpfWeightSecondOrder (harmonicSeq k₁ l) ⟨l - 1, by omega⟩| := by
  unfold mpfWeightSecondOrder
  rw [Finset.abs_prod]
  set last : Fin l := ⟨l - 1, by omega⟩
  have hmono_factor : ∀ m ∈ Finset.univ.erase last,
      (l : ℝ) ^ 2 / ((l : ℝ) ^ 2 - ((m.1 + 1 : ℕ) : ℝ) ^ 2) ≤
        |(harmonicSeq k₁ l last : ℝ) ^ 2 /
          ((harmonicSeq k₁ l last : ℝ) ^ 2 - (harmonicSeq k₁ l m : ℝ) ^ 2)| := by
    intro m hm
    have hne : m ≠ last := (Finset.mem_erase.mp hm).1
    have hlt : m.1 < l - 1 := by have : m.1 ≠ l - 1 := fun h ↦ hne (Fin.ext h); omega
    set d : ℝ := ((l - 1 - m.1 : ℕ) : ℝ)
    set s : ℝ := ((k₁ - 1 : ℕ) : ℝ)
    have hd_pos : 0 < d := Nat.cast_pos.mpr (by omega)
    have hs_nonneg : 0 ≤ s := Nat.cast_nonneg _
    have hklast : (harmonicSeq k₁ l last : ℝ) = (l : ℝ) + s := by
      simp only [harmonicSeq, last, s]
      have : k₁ + (l - 1) = l + (k₁ - 1) := by omega
      exact_mod_cast this
    have hkm : (harmonicSeq k₁ l m : ℝ) = ((m.1 + 1 : ℕ) : ℝ) + s := by
      simp only [harmonicSeq, s]
      have : k₁ + m.1 = (m.1 + 1) + (k₁ - 1) := by omega
      exact_mod_cast this
    have hdiff_real : (l : ℝ) - ((m.1 + 1 : ℕ) : ℝ) = d := by
      dsimp [d]
      rw [Nat.cast_sub (le_of_lt hlt)]
      have hl1 : 1 ≤ l := hl
      rw [Nat.cast_sub hl1]
      push_cast; ring
    have hdenom1 : (l : ℝ) ^ 2 - ((m.1 + 1 : ℕ) : ℝ) ^ 2 =
        d * ((l : ℝ) + ((m.1 + 1 : ℕ) : ℝ)) := by nlinarith [hdiff_real]
    have hdenom2 : (harmonicSeq k₁ l last : ℝ) ^ 2 - (harmonicSeq k₁ l m : ℝ) ^ 2 =
        d * ((l : ℝ) + ((m.1 + 1 : ℕ) : ℝ) + 2 * s) := by
      rw [hklast, hkm]
      nlinarith [hdiff_real]
    have hpos2 : 0 < (harmonicSeq k₁ l last : ℝ) ^ 2 - (harmonicSeq k₁ l m : ℝ) ^ 2 := by
      rw [hdenom2]
      have : (0 : ℝ) < (l : ℝ) + ((m.1 + 1 : ℕ) : ℝ) + 2 * s := by positivity
      exact mul_pos hd_pos this
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (le_of_lt hpos2)), hdenom1, hdenom2, hklast]
    have hden1_pos : 0 < d * ((l : ℝ) + ((m.1 + 1 : ℕ) : ℝ)) := by positivity
    have hden2_pos : 0 < d * ((l : ℝ) + ((m.1 + 1 : ℕ) : ℝ) + 2 * s) := by positivity
    rw [div_le_div_iff₀ hden1_pos hden2_pos]
    have hm1_nn : (0 : ℝ) ≤ ((m.1 + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hl_nn : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg _
    have hcore : (l : ℝ) ^ 2 * ((l : ℝ) + ((m.1 + 1 : ℕ) : ℝ) + 2 * s) ≤
        ((l : ℝ) + s) ^ 2 * ((l : ℝ) + ((m.1 + 1 : ℕ) : ℝ)) := by
      have hdiff : ((l : ℝ) + s) ^ 2 * ((l : ℝ) + ((m.1 + 1 : ℕ) : ℝ)) -
          (l : ℝ) ^ 2 * ((l : ℝ) + ((m.1 + 1 : ℕ) : ℝ) + 2 * s) =
          2 * (l : ℝ) * s * ((m.1 + 1 : ℕ) : ℝ) + s ^ 2 * ((l : ℝ) + ((m.1 + 1 : ℕ) : ℝ)) := by
        ring
      have hnn : 0 ≤ 2 * (l : ℝ) * s * ((m.1 + 1 : ℕ) : ℝ) +
          s ^ 2 * ((l : ℝ) + ((m.1 + 1 : ℕ) : ℝ)) := by positivity
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcore (le_of_lt hd_pos)
    linarith
  have hprod_le :
      ∏ m ∈ Finset.univ.erase last,
          (l : ℝ) ^ 2 / ((l : ℝ) ^ 2 - ((m.1 + 1 : ℕ) : ℝ) ^ 2) ≤
        ∏ m ∈ Finset.univ.erase last,
          |(harmonicSeq k₁ l last : ℝ) ^ 2 /
            ((harmonicSeq k₁ l last : ℝ) ^ 2 - (harmonicSeq k₁ l m : ℝ) ^ 2)| := by
    refine Finset.prod_le_prod₀ (fun m hm ↦ ?_) hmono_factor
    have hne : m ≠ last := (Finset.mem_erase.mp hm).1
    have hlt : m.1 < l - 1 := by have : m.1 ≠ l - 1 := fun h ↦ hne (Fin.ext h); omega
    have hm_lt : ((m.1 + 1 : ℕ) : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : m.1 + 1 < l)
    have hden_pos : 0 < (l : ℝ) ^ 2 - ((m.1 + 1 : ℕ) : ℝ) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (m.1 + 1)]
    exact div_nonneg (sq_nonneg _) (le_of_lt hden_pos)
  refine le_trans ?_ hprod_le
  -- Evaluate `∏ m ∈ univ.erase last, l² / (l² - (m+1)²) = 2 l^(2l) / (2l)!`
  have heval :
      ∏ m ∈ Finset.univ.erase last, (l : ℝ) ^ 2 / ((l : ℝ) ^ 2 - ((m.1 + 1 : ℕ) : ℝ) ^ 2) =
        2 * (l : ℝ) ^ (2 * l) / ((2 * l)! : ℝ) := by
    rw [Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hden :
        ∏ m ∈ Finset.univ.erase last, ((l : ℝ) ^ 2 - ((m.1 + 1 : ℕ) : ℝ) ^ 2) =
          (((2 * l - 1)! : ℕ) : ℝ) * (((l - 1)! : ℕ) : ℝ) / ((l ! : ℕ) : ℝ) := by
      have hfac : ∀ m ∈ Finset.univ.erase last,
          (l : ℝ) ^ 2 - ((m.1 + 1 : ℕ) : ℝ) ^ 2 =
            ((l - 1 - m.1 : ℕ) : ℝ) * ((l + m.1 + 1 : ℕ) : ℝ) := by
        intro m hm
        have hlt : m.1 < l - 1 := by
          have : m.1 ≠ l - 1 := fun h ↦ (Finset.mem_erase.mp hm).1 (Fin.ext h); omega
        rw [Nat.cast_sub (le_of_lt hlt), Nat.cast_sub hl]
        push_cast; ring
      rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib]
      have hleft_nat : ∏ m ∈ Finset.univ.erase last, (l - 1 - m.1) = (l - 1)! := by
        have hbij :
            ∏ m ∈ Finset.univ.erase last, (l - 1 - m.1) =
              ∏ r ∈ Finset.range (l - 1), (r + 1) := by
          refine Finset.prod_bij (fun (m : Fin l) _ ↦ l - 2 - m.1) ?_ ?_ ?_ ?_
          · intro m hm
            have : m.1 < l - 1 := by
              have : m.1 ≠ l - 1 := fun h ↦ (Finset.mem_erase.mp hm).1 (Fin.ext h); omega
            exact Finset.mem_range.mpr (by omega)
          · intro m₁ hm₁ m₂ hm₂ heq
            have : m₁.1 < l - 1 := by
              have : m₁.1 ≠ l - 1 := fun h ↦ (Finset.mem_erase.mp hm₁).1 (Fin.ext h); omega
            have : m₂.1 < l - 1 := by
              have : m₂.1 ≠ l - 1 := fun h ↦ (Finset.mem_erase.mp hm₂).1 (Fin.ext h); omega
            exact Fin.ext (by omega)
          · intro r hr
            have hrl := Finset.mem_range.mp hr
            refine ⟨⟨l - 2 - r, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩,
            by dsimp only; omega⟩
            intro h; have := congrArg Fin.val h; dsimp [last] at this; omega
          · intro m hm
            have : m.1 < l - 1 := by
              have : m.1 ≠ l - 1 := fun h ↦ (Finset.mem_erase.mp hm).1 (Fin.ext h); omega
            omega
        rw [hbij]
        exact Finset.prod_range_add_one_eq_factorial (l - 1)
      have hright_nat : l ! * ∏ m ∈ Finset.univ.erase last, (l + m.1 + 1) = (2 * l - 1)! := by
        have hbij :
            ∏ m ∈ Finset.univ.erase last, (l + m.1 + 1) =
              ∏ r ∈ Finset.range (l - 1), (l + r + 1) := by
          refine Finset.prod_bij (fun (m : Fin l) _ ↦ m.1) ?_ ?_ ?_ ?_
          · intro m hm
            have : m.1 < l - 1 := by
              have : m.1 ≠ l - 1 := fun h ↦ (Finset.mem_erase.mp hm).1 (Fin.ext h); omega
            exact Finset.mem_range.mpr this
          · intro m₁ _ m₂ _ h; exact Fin.ext h
          · intro r hr
            have hrl := Finset.mem_range.mp hr
            refine ⟨⟨r, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
            intro h; have := congrArg Fin.val h; dsimp [last] at this; omega
          · intro _ _; rfl
        rw [hbij, ← Finset.prod_range_add_one_eq_factorial l,
          ← Finset.prod_range_add_one_eq_factorial (2 * l - 1)]
        have hlen : 2 * l - 1 = l + (l - 1) := by omega
        rw [hlen, Finset.prod_range_add]
      have hleft_r : (∏ m ∈ Finset.univ.erase last, ((l - 1 - m.1 : ℕ) : ℝ)) = ((l - 1)! : ℝ) := by
        exact_mod_cast hleft_nat
      have hright_r : (l ! : ℝ) * ∏ m ∈ Finset.univ.erase last, ((l + m.1 + 1 : ℕ) : ℝ) =
          ((2 * l - 1)! : ℝ) := by
        exact_mod_cast hright_nat
      have hl_fac_ne : (l ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
      rw [hleft_r]
      have hright_eq : ∏ m ∈ Finset.univ.erase last, ((l + m.1 + 1 : ℕ) : ℝ) =
          ((2 * l - 1)! : ℝ) / (l ! : ℝ) := eq_div_of_mul_eq hl_fac_ne (by linarith)
      rw [hright_eq]
      ring
    rw [hden]
    have h2l_fac : ((2 * l)! : ℝ) = (2 * (l : ℝ)) * ((2 * l - 1)! : ℝ) := by
      have hnat : (2 * l)! = (2 * l) * (2 * l - 1)! := by
        cases h2l : 2 * l with
        | zero => omega
        | succ k => simp [Nat.factorial_succ]
      exact_mod_cast hnat
    have hl_fac : (l ! : ℝ) = (l : ℝ) * ((l - 1)! : ℝ) := by
      have hnat : l ! = l * (l - 1)! := by
        cases l with
        | zero => omega
        | succ k => simp [Nat.factorial_succ]
      exact_mod_cast hnat
    have hpow : ((l : ℝ) ^ 2) ^ (l - 1) * (l : ℝ) ^ 2 = (l : ℝ) ^ (2 * l) := by
      rw [← pow_mul, ← pow_add]
      congr 1; omega
    have hne1 : ((2 * l - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : ((l - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne3 : (l ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hl_ne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [h2l_fac, hl_fac] at *
    field_simp [hne1, hne2, hl_ne]
    nlinarith [hpow]
  rw [heval]

/-- Exponential ill-conditioning of harmonic sequences for `S₂`-based MPFs
(`main.tex:212, 215, 313, 698`): for every `k₁ ≥ 1` and `l ≥ 1`,
`‖a‖₁ ≥ √2 / (e √l) * (e / 2)^(2l)` (exponential growth with base `e² / 4 > 1.84`). -/
theorem conditionNumber_harmonic_secondOrder_ge_exp {k₁ l : ℕ} (hk₁ : 1 ≤ k₁) (hl : 1 ≤ l) :
    Real.sqrt 2 / (Real.exp 1 * Real.sqrt l) * (Real.exp 1 / 2) ^ (2 * l) ≤
      conditionNumber (mpfWeightSecondOrder (harmonicSeq k₁ l)) := by
  have hstirling : ((2 * l)! : ℝ) ≤
      Real.exp 1 * Real.sqrt (2 * (l : ℝ)) * ((2 * (l : ℝ)) / Real.exp 1) ^ (2 * l) := by
    have h2l_ge : 1 ≤ 2 * l := by omega
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' h2l_ge
    have hanti := Stirling.stirlingSeq'_antitone (Nat.zero_le r)
    simp only [Function.comp_apply, Stirling.stirlingSeq_one] at hanti
    have hdef : Stirling.stirlingSeq (r + 1) =
        ((r + 1)! : ℝ) /
          (Real.sqrt (2 * (r + 1 : ℕ)) * (((r + 1 : ℕ) : ℝ) / Real.exp 1) ^ (r + 1)) :=
      rfl
    rw [hdef] at hanti
    have hden_pos : 0 < Real.sqrt (2 * ((r + 1 : ℕ) : ℝ)) *
        (((r + 1 : ℕ) : ℝ) / Real.exp 1) ^ (r + 1) := by positivity
    have hle := (div_le_iff₀ hden_pos).mp hanti
    have hsqrt_mul : Real.sqrt (2 * ((r + 1 : ℕ) : ℝ)) = Real.sqrt 2 * Real.sqrt (r + 1 : ℕ) :=
      Real.sqrt_mul (by norm_num) _
    rw [hsqrt_mul] at hle
    have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hsimp : Real.exp 1 / Real.sqrt 2 *
        (Real.sqrt 2 * Real.sqrt (r + 1 : ℕ) * (((r + 1 : ℕ) : ℝ) / Real.exp 1) ^ (r + 1)) =
        Real.exp 1 * Real.sqrt (r + 1 : ℕ) * (((r + 1 : ℕ) : ℝ) / Real.exp 1) ^ (r + 1) := by
      field_simp [hs2]
    rw [← hr] at hle hsimp
    rw [Nat.cast_mul, Nat.cast_ofNat] at hle hsimp
    linarith
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hfac_pos : (0 : ℝ) < ((2 * l)! : ℝ) := by exact_mod_cast Nat.factorial_pos (2 * l)
  have hden_pos : 0 < Real.exp 1 * Real.sqrt l := by positivity
  have hbound :
      Real.sqrt 2 / (Real.exp 1 * Real.sqrt l) * (Real.exp 1 / 2) ^ (2 * l) ≤
        2 * (l : ℝ) ^ (2 * l) / ((2 * l)! : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hden_pos hfac_pos]
    have hsqrt2 : Real.sqrt (2 * (l : ℝ)) = Real.sqrt 2 * Real.sqrt l :=
      Real.sqrt_mul (by norm_num) _
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hexp_cancel :
        (Real.exp 1 / 2) ^ (2 * l) * ((2 * (l : ℝ)) / Real.exp 1) ^ (2 * l) =
          (l : ℝ) ^ (2 * l) := by
      rw [← mul_pow]
      congr 1
      have hene : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
      field_simp [hene]
    calc
      Real.sqrt 2 * (Real.exp 1 / 2) ^ (2 * l) * ((2 * l)! : ℝ)
          ≤ Real.sqrt 2 * (Real.exp 1 / 2) ^ (2 * l) *
              (Real.exp 1 * (Real.sqrt 2 * Real.sqrt l) *
                ((2 * (l : ℝ)) / Real.exp 1) ^ (2 * l)) := by
            rw [← hsqrt2]
            exact mul_le_mul_of_nonneg_left hstirling (by positivity)
      _ = (Real.sqrt 2 * Real.sqrt 2) * (Real.exp 1 * Real.sqrt l) *
            ((Real.exp 1 / 2) ^ (2 * l) * ((2 * (l : ℝ)) / Real.exp 1) ^ (2 * l)) := by ring
      _ = 2 * (l : ℝ) ^ (2 * l) * (Real.exp 1 * Real.sqrt l) := by
            rw [hsq2, hexp_cancel]; ring
  have hterm : |mpfWeightSecondOrder (harmonicSeq k₁ l) ⟨l - 1, by omega⟩| ≤
      conditionNumber (mpfWeightSecondOrder (harmonicSeq k₁ l)) := by
    unfold conditionNumber
    exact Finset.single_le_sum (f := fun j ↦ |mpfWeightSecondOrder (harmonicSeq k₁ l) j|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)
  exact le_trans hbound (le_trans (abs_mpfWeightSecondOrder_harmonic_last_ge hk₁ hl) hterm)

/-- Bridge to `PaperLib.NumericalAnalysis.RichardsonExtrapolation`: for geometric Trotter
exponents `k_j = 2^j`, the `S₂` MPF weights coincide identically with geometric Richardson
weights of step-size ratio `r = 1/4`. -/
theorem mpfWeightSecondOrder_geometric_eq_richardsonWeight (l : ℕ) (j : Fin l) :
    mpfWeightSecondOrder (geometricSeq l) j =
      NumericalAnalysis.richardsonWeight (1 / 4 : ℝ) l j := by
  unfold mpfWeightSecondOrder
  rw [NumericalAnalysis.richardsonWeight_def]
  refine Finset.prod_congr rfl fun m hm ↦ ?_
  have hne : m ≠ j := (Finset.mem_erase.mp hm).1
  have hgeom : ∀ i : Fin l, ((geometricSeq l i : ℝ) ^ 2) = (4 : ℝ) ^ i.1 := by
    intro i
    simp only [geometricSeq, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [hgeom j, hgeom m]
  have hpow_inv : ∀ t : ℕ, ((1 / 4 : ℝ) ^ t) = ((4 : ℝ) ^ t)⁻¹ := fun t ↦ by
    rw [one_div, inv_pow]
  rw [hpow_inv, hpow_inv]
  have h4m : (4 : ℝ) ^ m.1 ≠ 0 := by positivity
  have h4j : (4 : ℝ) ^ j.1 ≠ 0 := by positivity
  have hdiff1 : (4 : ℝ) ^ j.1 - (4 : ℝ) ^ m.1 ≠ 0 := by
    intro h
    have hpow_inj : StrictMono (fun t : ℕ ↦ (4 : ℝ) ^ t) :=
      pow_right_strictMono₀ (by norm_num)
    exact hne (Fin.ext (hpow_inj.injective (sub_eq_zero.mp h)).symm)
  have hdiff2 : ((4 : ℝ) ^ m.1)⁻¹ - ((4 : ℝ) ^ j.1)⁻¹ ≠ 0 := by
    intro h
    have h1 : (4 : ℝ) ^ m.1 = (4 : ℝ) ^ j.1 := inv_injective (sub_eq_zero.mp h)
    have hpow_inj : StrictMono (fun t : ℕ ↦ (4 : ℝ) ^ t) :=
      pow_right_strictMono₀ (by norm_num)
    exact hne (Fin.ext (hpow_inj.injective h1))
  field_simp [h4m, h4j, hdiff1, hdiff2]

private lemma weierstrass_prod_one_sub {N : ℕ} {c : ℕ → ℝ}
    (hc0 : ∀ d, 0 ≤ c d) (hc1 : ∀ d, c d ≤ 1) :
    1 - ∑ d ∈ Finset.range N, c d ≤ ∏ d ∈ Finset.range N, (1 - c d) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hS_nonneg : 0 ≤ ∑ d ∈ Finset.range k, c d := Finset.sum_nonneg fun d _ ↦ hc0 d
    have h1mc : 0 ≤ 1 - c k := sub_nonneg.mpr (hc1 k)
    calc
      1 - (∑ d ∈ Finset.range k, c d + c k)
          ≤ (1 - ∑ d ∈ Finset.range k, c d) * (1 - c k) := by nlinarith [hc0 k, hS_nonneg]
      _ ≤ (∏ d ∈ Finset.range k, (1 - c d)) * (1 - c k) :=
            mul_le_mul_of_nonneg_right ih h1mc

private lemma prod_one_sub_inv_four_pow_ge (N : ℕ) :
    (11 / 16 : ℝ) ≤ ∏ d ∈ Finset.range N, (1 - ((4 : ℝ) ^ (d + 1))⁻¹) := by
  cases N with
  | zero => norm_num
  | succ m =>
    rw [Finset.prod_range_succ']
    have hfirst : 1 - ((4 : ℝ) ^ (0 + 1))⁻¹ = 3 / 4 := by norm_num
    rw [hfirst]
    have htail_ge : (11 / 12 : ℝ) ≤ ∏ d ∈ Finset.range m, (1 - ((4 : ℝ) ^ (d + 2))⁻¹) := by
      have hw := weierstrass_prod_one_sub (N := m) (c := fun d ↦ ((4 : ℝ) ^ (d + 2))⁻¹)
        (fun d ↦ by positivity)
        (fun d ↦ by
          rw [inv_le_one_iff₀]
          right
          exact one_le_pow₀ (by norm_num))
      have hgeom : ∑ d ∈ Finset.range m, ((4 : ℝ) ^ (d + 2))⁻¹ ≤ 1 / 12 := by
        have hsum : ∑ d ∈ Finset.range m, ((4 : ℝ) ^ (d + 2))⁻¹ =
            (1 / 16 : ℝ) * ∑ d ∈ Finset.range m, (1 / 4 : ℝ) ^ d := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [pow_add, mul_inv, ← inv_pow, ← one_div]
          norm_num
          ring
        rw [hsum, geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
        have hden : (1 / 4 : ℝ) - 1 = -(3 / 4) := by norm_num
        rw [hden]
        have hnn : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ m := by positivity
        linarith
      linarith
    have hEq : ∏ d ∈ Finset.range m, (1 - ((4 : ℝ) ^ (d + 1 + 1))⁻¹) =
        ∏ d ∈ Finset.range m, (1 - ((4 : ℝ) ^ (d + 2))⁻¹) := by rfl
    rw [hEq]
    linarith

private lemma prod_inv_one_sub_four_pow_le (N : ℕ) :
    ∏ d ∈ Finset.range N, (1 - ((4 : ℝ) ^ (d + 1))⁻¹)⁻¹ ≤ 16 / 11 := by
  rw [Finset.prod_inv_distrib]
  have hge := prod_one_sub_inv_four_pow_ge N
  have hpos : (0 : ℝ) < 11 / 16 := by norm_num
  have h1 := inv_anti₀ hpos hge
  linarith [show (11 / 16 : ℝ)⁻¹ = 16 / 11 by norm_num]

/-- Uniform well-conditioning of the geometric `S₂` sequence `[1, 2, 4, ..., 2^(l-1)]`:
`‖a‖₁ < 2` for every `l ≥ 1` (`main.tex:213, 216, 335`). -/
theorem conditionNumber_geometric_secondOrder_lt_two {l : ℕ} (hl : 1 ≤ l) :
    conditionNumber (mpfWeightSecondOrder (geometricSeq l)) < 2 := by
  have habs_j : ∀ j : Fin l,
      |mpfWeightSecondOrder (geometricSeq l) j| =
        (∏ d ∈ Finset.range j.1, (1 - ((4 : ℝ) ^ (d + 1))⁻¹)⁻¹) *
        (∏ d ∈ Finset.range (l - 1 - j.1),
          ((4 : ℝ) ^ (d + 1))⁻¹ * (1 - ((4 : ℝ) ^ (d + 1))⁻¹)⁻¹) := by
    intro j
    unfold mpfWeightSecondOrder
    rw [Finset.abs_prod]
    have hgeom : ∀ i : Fin l, ((geometricSeq l i : ℝ) ^ 2) = (4 : ℝ) ^ i.1 := by
      intro i
      simp only [geometricSeq, Nat.cast_pow, Nat.cast_ofNat]
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    set S_lt : Finset (Fin l) := Finset.univ.filter fun m ↦ m.1 < j.1
    set S_gt : Finset (Fin l) := Finset.univ.filter fun m ↦ j.1 < m.1
    have hdisj : Disjoint S_lt S_gt := by
      rw [Finset.disjoint_filter]
      intro m _ h1 h2; omega
    have hunion : S_lt ∪ S_gt = Finset.univ.erase j := by
      ext m
      simp only [S_lt, S_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, and_true]
      constructor
      · rintro (h | h) <;> intro heq <;> subst heq <;> omega
      · intro hne
        have : m.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
        omega
    rw [← hunion, Finset.prod_union hdisj]
    congr 1
    · refine Finset.prod_bij (fun m _ ↦ j.1 - 1 - m.1) ?_ ?_ ?_ ?_
      · intro m hm
        have hlt := (Finset.mem_filter.mp hm).2
        exact Finset.mem_range.mpr (by omega)
      · intro m₁ hm₁ m₂ hm₂ heq
        have h1 := (Finset.mem_filter.mp hm₁).2
        have h2 := (Finset.mem_filter.mp hm₂).2
        exact Fin.ext (by omega)
      · intro d hd
        have hdj := Finset.mem_range.mp hd
        have hjlt := j.2
        refine ⟨⟨j.1 - 1 - d, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          by dsimp only; omega⟩
      · intro m hm
        have hlt := (Finset.mem_filter.mp hm).2
        rw [hgeom j, hgeom m]
        have h4lt : (4 : ℝ) ^ m.1 < (4 : ℝ) ^ j.1 :=
          pow_right_strictMono₀ (by norm_num) hlt
        have hpos : 0 < (4 : ℝ) ^ j.1 - (4 : ℝ) ^ m.1 := sub_pos.mpr h4lt
        rw [abs_of_nonneg (div_nonneg (by positivity) (le_of_lt hpos))]
        have hj_eq : j.1 = m.1 + (j.1 - 1 - m.1 + 1) := by omega
        have h4m_ne : (4 : ℝ) ^ m.1 ≠ 0 := by positivity
        have h4d_ne : (4 : ℝ) ^ (j.1 - 1 - m.1 + 1) ≠ 0 := by positivity
        have h4d_gt : (1 : ℝ) < (4 : ℝ) ^ (j.1 - 1 - m.1 + 1) :=
          one_lt_pow₀ (by norm_num) (by omega)
        have h1m_ne : 1 - ((4 : ℝ) ^ (j.1 - 1 - m.1 + 1))⁻¹ ≠ 0 := by
          have : ((4 : ℝ) ^ (j.1 - 1 - m.1 + 1))⁻¹ < 1 := inv_lt_one_of_one_lt₀ h4d_gt
          linarith
        conv_lhs => rw [hj_eq, pow_add]
        field_simp [h4m_ne, h4d_ne, h1m_ne]
    · refine Finset.prod_bij (fun m _ ↦ m.1 - j.1 - 1) ?_ ?_ ?_ ?_
      · intro m hm
        have hgt := (Finset.mem_filter.mp hm).2
        exact Finset.mem_range.mpr (by omega)
      · intro m₁ hm₁ m₂ hm₂ heq
        have h1 := (Finset.mem_filter.mp hm₁).2
        have h2 := (Finset.mem_filter.mp hm₂).2
        exact Fin.ext (by omega)
      · intro d hd
        have hdl := Finset.mem_range.mp hd
        have hjlt := j.2
        refine ⟨⟨j.1 + d + 1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          by dsimp only; omega⟩
      · intro m hm
        have hgt := (Finset.mem_filter.mp hm).2
        rw [hgeom j, hgeom m]
        have h4gt : (4 : ℝ) ^ j.1 < (4 : ℝ) ^ m.1 :=
          pow_right_strictMono₀ (by norm_num) hgt
        have hneg : (4 : ℝ) ^ j.1 - (4 : ℝ) ^ m.1 < 0 := sub_neg.mpr h4gt
        rw [abs_div, abs_of_nonneg (by positivity), abs_of_neg hneg, neg_sub]
        have hm_eq : m.1 = j.1 + (m.1 - j.1 - 1 + 1) := by omega
        have h4j_ne : (4 : ℝ) ^ j.1 ≠ 0 := by positivity
        have h4d_ne : (4 : ℝ) ^ (m.1 - j.1 - 1 + 1) ≠ 0 := by positivity
        have h4d_gt : (1 : ℝ) < (4 : ℝ) ^ (m.1 - j.1 - 1 + 1) :=
          one_lt_pow₀ (by norm_num) (by omega)
        have h1m_ne : 1 - ((4 : ℝ) ^ (m.1 - j.1 - 1 + 1))⁻¹ ≠ 0 := by
          have : ((4 : ℝ) ^ (m.1 - j.1 - 1 + 1))⁻¹ < 1 := inv_lt_one_of_one_lt₀ h4d_gt
          linarith
        conv_lhs => rw [hm_eq, pow_add]
        field_simp [h4j_ne, h4d_ne, h1m_ne]
  -- Bound each term by index `r = l - 1 - j.1`
  have hterm_bound : ∀ j : Fin l,
      |mpfWeightSecondOrder (geometricSeq l) j| ≤
        if l - 1 - j.1 = 0 then (16 / 11 : ℝ)
        else if l - 1 - j.1 = 1 then (16 / 33 : ℝ)
        else (4 / 121 : ℝ) * (1 / 4 : ℝ) ^ (l - 1 - j.1 - 2) := by
    intro j
    rw [habs_j j]
    set r : ℕ := l - 1 - j.1
    have hL : ∏ d ∈ Finset.range j.1, (1 - ((4 : ℝ) ^ (d + 1))⁻¹)⁻¹ ≤ 16 / 11 :=
      prod_inv_one_sub_four_pow_le j.1
    have hL_nn : 0 ≤ ∏ d ∈ Finset.range j.1, (1 - ((4 : ℝ) ^ (d + 1))⁻¹)⁻¹ := by
      refine Finset.prod_nonneg fun d _ ↦ inv_nonneg.mpr ?_
      have : ((4 : ℝ) ^ (d + 1))⁻¹ ≤ 1 := by
        rw [inv_le_one_iff₀]; right; exact one_le_pow₀ (by norm_num)
      linarith
    by_cases hr0 : r = 0
    · simp only [hr0, ↓reduceIte, Finset.range_zero, Finset.prod_empty, mul_one]
      exact hL
    · by_cases hr1 : r = 1
      · simp only [hr1, one_ne_zero, ↓reduceIte, Finset.range_one, Finset.prod_singleton]
        have hc : ((4 : ℝ) ^ (0 + 1))⁻¹ * (1 - ((4 : ℝ) ^ (0 + 1))⁻¹)⁻¹ = 1 / 3 := by norm_num
        rw [hc]
        have hmul := mul_le_mul_of_nonneg_right hL (by norm_num : (0 : ℝ) ≤ 1 / 3)
        linarith
      · simp only [hr0, hr1, ↓reduceIte]
        have hr2 : 2 ≤ r := by omega
        rw [Finset.prod_mul_distrib]
        have hR2 : ∏ d ∈ Finset.range r, (1 - ((4 : ℝ) ^ (d + 1))⁻¹)⁻¹ ≤ 16 / 11 :=
          prod_inv_one_sub_four_pow_le r
        have hR1 : ∏ d ∈ Finset.range r, ((4 : ℝ) ^ (d + 1))⁻¹ ≤
            (1 / 64 : ℝ) * (1 / 4 : ℝ) ^ (r - 2) := by
          have hpow_prod : ∏ d ∈ Finset.range r, ((4 : ℝ) ^ (d + 1))⁻¹ =
              ((4 : ℝ) ^ (∑ d ∈ Finset.range r, (d + 1)))⁻¹ := by
            rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
          rw [hpow_prod]
          have hsum_ge : 3 + (r - 2) ≤ ∑ d ∈ Finset.range r, (d + 1) := by
            have hs : ∑ d ∈ Finset.range r, (d + 1) = r * (r + 1) / 2 := by
              have h1 := Finset.sum_range_id (r + 1)
              have h2 : ∑ d ∈ Finset.range r, (d + 1) = ∑ i ∈ Finset.range (r + 1), i := by
                rw [Finset.sum_range_succ']
                simp
              rw [h2, h1]
              have : (r + 1) * r = r * (r + 1) := mul_comm _ _
              simp [this]
            rw [hs]
            have : 2 * (3 + (r - 2)) ≤ r * (r + 1) := by
              have hsub : r = (r - 2) + 2 := by omega
              set t := r - 2
              rw [hsub]
              nlinarith
            omega
          have hpow_le : (4 : ℝ) ^ (3 + (r - 2)) ≤ (4 : ℝ) ^ (∑ d ∈ Finset.range r, (d + 1)) :=
            pow_le_pow_right₀ (by norm_num) hsum_ge
          have hinv := inv_anti₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ (3 + (r - 2))) hpow_le
          have hrhs : ((4 : ℝ) ^ (3 + (r - 2)))⁻¹ = (1 / 64 : ℝ) * (1 / 4 : ℝ) ^ (r - 2) := by
            rw [pow_add, mul_inv]
            have h1 : ((4 : ℝ) ^ 3)⁻¹ = (1 / 64 : ℝ) := by norm_num
            have h2 : ((4 : ℝ) ^ (r - 2))⁻¹ = (1 / 4 : ℝ) ^ (r - 2) := by
              rw [one_div, inv_pow]
            rw [h1, h2]
          linarith
        have hR1_nn : 0 ≤ ∏ d ∈ Finset.range r, ((4 : ℝ) ^ (d + 1))⁻¹ :=
          Finset.prod_nonneg fun _ _ ↦ by positivity
        have hR2_nn : 0 ≤ ∏ d ∈ Finset.range r, (1 - ((4 : ℝ) ^ (d + 1))⁻¹)⁻¹ := by
          refine Finset.prod_nonneg fun d _ ↦ inv_nonneg.mpr ?_
          have : ((4 : ℝ) ^ (d + 1))⁻¹ ≤ 1 := by
            rw [inv_le_one_iff₀]; right; exact one_le_pow₀ (by norm_num)
          linarith
        have hprod_R : (∏ d ∈ Finset.range r, ((4 : ℝ) ^ (d + 1))⁻¹) *
            (∏ d ∈ Finset.range r, (1 - ((4 : ℝ) ^ (d + 1))⁻¹)⁻¹) ≤
            ((1 / 64 : ℝ) * (1 / 4 : ℝ) ^ (r - 2)) * (16 / 11 : ℝ) :=
          mul_le_mul hR1 hR2 hR2_nn (by positivity)
        calc
          (∏ d ∈ Finset.range j.1, (1 - ((4 : ℝ) ^ (d + 1))⁻¹)⁻¹) *
              ((∏ d ∈ Finset.range r, ((4 : ℝ) ^ (d + 1))⁻¹) *
                (∏ d ∈ Finset.range r, (1 - ((4 : ℝ) ^ (d + 1))⁻¹)⁻¹))
              ≤ (16 / 11 : ℝ) * (((1 / 64 : ℝ) * (1 / 4 : ℝ) ^ (r - 2)) * (16 / 11 : ℝ)) :=
                mul_le_mul hL hprod_R (mul_nonneg hR1_nn hR2_nn) (by norm_num)
          _ = (4 / 121 : ℝ) * (1 / 4 : ℝ) ^ (r - 2) := by ring
  unfold conditionNumber
  have hsum_le : ∑ j : Fin l, |mpfWeightSecondOrder (geometricSeq l) j| ≤
      ∑ r ∈ Finset.range l,
        (if r = 0 then (16 / 11 : ℝ)
         else if r = 1 then (16 / 33 : ℝ)
         else (4 / 121 : ℝ) * (1 / 4 : ℝ) ^ (r - 2)) := by
    have h1 : ∑ j : Fin l, |mpfWeightSecondOrder (geometricSeq l) j| ≤
        ∑ j : Fin l,
          (if l - 1 - j.1 = 0 then (16 / 11 : ℝ)
           else if l - 1 - j.1 = 1 then (16 / 33 : ℝ)
           else (4 / 121 : ℝ) * (1 / 4 : ℝ) ^ (l - 1 - j.1 - 2)) :=
      Finset.sum_le_sum fun j _ ↦ hterm_bound j
    refine le_trans h1 (le_of_eq ?_)
    refine Finset.sum_bij (fun (j : Fin l) _ ↦ l - 1 - j.1) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_range.mpr (by omega)
    · intro j₁ _ j₂ _ h; exact Fin.ext (by omega)
    · intro r hr
      have hrl := Finset.mem_range.mp hr
      exact ⟨⟨l - 1 - r, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
    · intro _ _; rfl
  refine lt_of_le_of_lt hsum_le ?_
  cases l with
  | zero => omega
  | succ m =>
    cases m with
    | zero => norm_num
    | succ m' =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      have htail : ∑ x ∈ Finset.range m',
          (if x + 1 + 1 = 1 then (16 / 33 : ℝ)
           else (4 / 121 : ℝ) * (1 / 4 : ℝ) ^ (x + 1 + 1 - 2)) < 16 / 363 := by
        have hrew : ∑ x ∈ Finset.range m',
            (if x + 1 + 1 = 1 then (16 / 33 : ℝ)
             else (4 / 121 : ℝ) * (1 / 4 : ℝ) ^ (x + 1 + 1 - 2)) =
            (4 / 121 : ℝ) * ∑ x ∈ Finset.range m', (1 / 4 : ℝ) ^ x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp
        rw [hrew, geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
        have hden : (1 / 4 : ℝ) - 1 = -(3 / 4) := by norm_num
        rw [hden]
        have hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ m' := by positivity
        linarith
      linarith

end ConditioningBounds

section AppendixELPAndTableII

/-- Lower bound for the Appendix E `ℓ₁`-minimization LP (`main.tex:750-776`): every feasible
`(a, x)` satisfies `‖a‖₁ ≤ ∑_j x_j`. -/
theorem l1_lp_lower_bound {symm : Bool} {χ l : ℕ} {k : Fin l → ℕ} {a x : Fin l → ℝ}
    (hfeas : IsL1LPFeasible symm χ k a x) :
    conditionNumber a ≤ ∑ j : Fin l, x j :=
  Finset.sum_le_sum fun j _ ↦ abs_le.mpr ⟨by linarith [hfeas.2.2 j], hfeas.2.1 j⟩

/-- Exact equivalence and unique optimality of the Appendix E LP (`main.tex:725-776`): for any
distinct positive Trotter exponents `k`, the LP has a unique optimal solution `(a*, |a*|)` whose
objective value equals `conditionNumber a*`. -/
theorem l1_lp_unique_minimizer (symm : Bool) {χ l : ℕ} (hχ : 1 ≤ χ) (hl : 1 ≤ l)
    {k : Fin l → ℕ} (hk_pos : ∀ j, 1 ≤ k j) (hk_inj : Function.Injective k) :
    ∃ aStar : Fin l → ℝ,
      IsL1LPFeasible symm χ k aStar (fun j ↦ |aStar j|) ∧
      (∀ a x : Fin l → ℝ, IsL1LPFeasible symm χ k a x →
        a = aStar ∧ conditionNumber aStar ≤ ∑ j : Fin l, x j) ∧
      (∀ a x : Fin l → ℝ, IsL1LPFeasible symm χ k a x →
        ∑ j : Fin l, x j = conditionNumber aStar → x = fun j ↦ |aStar j|) := by
  obtain ⟨aStar, haStar, huniq⟩ := existsUnique_isMPFWeights symm hχ hl hk_pos hk_inj
  refine ⟨aStar, ⟨haStar, fun j ↦ le_abs_self _, fun j ↦ neg_le_abs _⟩, ?_, ?_⟩
  · intro a x hfeas
    have heq : a = aStar := huniq a hfeas.1
    subst heq
    exact ⟨rfl, l1_lp_lower_bound hfeas⟩
  · intro a x hfeas hsum_eq
    have heq : a = aStar := huniq a hfeas.1
    rw [heq] at hfeas
    have hle : ∀ j : Fin l, |aStar j| ≤ x j := fun j ↦
      abs_le.mpr ⟨by linarith [hfeas.2.2 j], hfeas.2.1 j⟩
    have hdiff0 : ∑ j : Fin l, (x j - |aStar j|) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_eq]
      exact sub_self _
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sub_nonneg.mpr (hle j))).mp hdiff0
    ext j
    exact sub_eq_zero.mp (hzero j (Finset.mem_univ j))

/-! ### Exact Verification of Table 3 (`\label{tab:trotter_sequences}`, `main.tex:778-796`) -/

/-- Table 3 Row 1 (`main.tex:784`): `k = [1, 2]`, `a = [-1, 2]`, `‖a‖₁ = 3 ≤ 3`. -/
theorem table3_row_1_2 :
    IsMPFWeights false 1 ![1, 2] ![-1, 2] ∧ conditionNumber ![-1, 2] = 3 := by
  refine ⟨⟨?_, fun n ↦ ?_⟩, ?_⟩
  · simp [Fin.sum_univ_two]; norm_num
  · fin_cases n
    simp [Fin.sum_univ_two, mpfExponent]
  · simp [conditionNumber, Fin.sum_univ_two]; norm_num

/-- Table 3 Row 2 (`main.tex:785`): `k = [1, 3]`, `a = [-1/2, 3/2]`, `‖a‖₁ = 2 ≤ 3`. -/
theorem table3_row_1_3 :
    IsMPFWeights false 1 ![1, 3] ![-(1 / 2), 3 / 2] ∧
      conditionNumber ![-(1 / 2), 3 / 2] = 2 := by
  refine ⟨⟨?_, fun n ↦ ?_⟩, ?_⟩
  · simp [Fin.sum_univ_two]; norm_num
  · fin_cases n
    simp [Fin.sum_univ_two, mpfExponent]; norm_num
  · simp [conditionNumber, Fin.sum_univ_two]; norm_num

/-- Table 3 Row 3 (`main.tex:786`): `k = [2, 4]`, `a = [-1, 2]`, `‖a‖₁ = 3 ≤ 3`. -/
theorem table3_row_2_4 :
    IsMPFWeights false 1 ![2, 4] ![-1, 2] ∧ conditionNumber ![-1, 2] = 3 := by
  refine ⟨⟨?_, fun n ↦ ?_⟩, ?_⟩
  · simp [Fin.sum_univ_two]; norm_num
  · fin_cases n
    simp [Fin.sum_univ_two, mpfExponent]; norm_num
  · simp [conditionNumber, Fin.sum_univ_two]; norm_num

/-- Table 3 Row 4 Formalization Note disproof (`main.tex:787`): the printed positive weights
`[2/3, 5/3]` for `k = [2, 5]` violate the MPF constraints (`∑ a_j = 7/3 ≠ 1`). -/
theorem table3_row_2_5_literal_invalid :
    ¬ IsMPFWeights false 1 ![2, 5] ![2 / 3, 5 / 3] := by
  intro h
  have h1 := h.1
  simp [Fin.sum_univ_two] at h1
  norm_num at h1

/-- Table 3 Row 4 repaired (`main.tex:787`): `k = [2, 5]`, `a = [-2/3, 5/3]`, `‖a‖₁ = 7/3 ≤ 3`. -/
theorem table3_row_2_5_repaired :
    IsMPFWeights false 1 ![2, 5] ![-(2 / 3), 5 / 3] ∧
      conditionNumber ![-(2 / 3), 5 / 3] = 7 / 3 := by
  refine ⟨⟨?_, fun n ↦ ?_⟩, ?_⟩
  · simp [Fin.sum_univ_two]; norm_num
  · fin_cases n
    simp [Fin.sum_univ_two, mpfExponent]; norm_num
  · simp [conditionNumber, Fin.sum_univ_two]; norm_num

/-- Table 3 Row 5 (`main.tex:788`): `k = [1, 2, 6]`, `a = [1/5, -1, 9/5]`, `‖a‖₁ = 3 ≤ 3`. -/
theorem table3_row_1_2_6 :
    IsMPFWeights false 1 ![1, 2, 6] ![1 / 5, -1, 9 / 5] ∧
      conditionNumber ![1 / 5, -1, 9 / 5] = 3 := by
  refine ⟨⟨?_, fun n ↦ ?_⟩, ?_⟩
  · simp [Fin.sum_univ_three]; norm_num
  · fin_cases n <;> (simp [Fin.sum_univ_three, mpfExponent]; norm_num)
  · simp [conditionNumber, Fin.sum_univ_three]; norm_num

/-- Table 3 Row 6 (`main.tex:789`): `k = [1, 2, 7]`, `a = [1/6, -4/5, 49/30]`,
`‖a‖₁ = 13/5 = 2.6 ≤ 3`. -/
theorem table3_row_1_2_7 :
    IsMPFWeights false 1 ![1, 2, 7] ![1 / 6, -(4 / 5), 49 / 30] ∧
      conditionNumber ![1 / 6, -(4 / 5), 49 / 30] = 13 / 5 := by
  refine ⟨⟨?_, fun n ↦ ?_⟩, ?_⟩
  · simp [Fin.sum_univ_three]; norm_num
  · fin_cases n <;> (simp [Fin.sum_univ_three, mpfExponent]; norm_num)
  · simp [conditionNumber, Fin.sum_univ_three]; norm_num

/-- Table 3 Row 7 (`main.tex:791`): `k = [6, 7]`, `a = [-6, 7]`, `‖a‖₁ = 13 > 3`. -/
theorem table3_row_6_7 :
    IsMPFWeights false 1 ![6, 7] ![-6, 7] ∧ conditionNumber ![-6, 7] = 13 := by
  refine ⟨⟨?_, fun n ↦ ?_⟩, ?_⟩
  · simp [Fin.sum_univ_two]; norm_num
  · fin_cases n
    simp [Fin.sum_univ_two, mpfExponent]
  · simp [conditionNumber, Fin.sum_univ_two]; norm_num

/-- Table 3 Row 8 Formalization Note disproof (`main.tex:792`): the printed third entry `375/4`
for `k = [3, 4, 5, 6, 7]` violates `∑ a_j = 1` (yielding `-123/2`). -/
theorem table3_row_3_to_7_literal_invalid :
    ¬ IsMPFWeights false 1 ![3, 4, 5, 6, 7] ![27 / 8, -(128 / 3), 375 / 4, -216, 2401 / 24] := by
  intro h
  have h1 := h.1
  simp [Fin.sum_univ_five] at h1
  norm_num at h1

/-- Table 3 Row 8 repaired (`main.tex:792`): `k = [3, 4, 5, 6, 7]`,
`a = [27/8, -128/3, 625/4, -216, 2401/24]`, matching the paper's `‖a‖₁ = 1555/3 ≈ 518.33`. -/
theorem table3_row_3_to_7_repaired :
    IsMPFWeights false 1 ![3, 4, 5, 6, 7] ![27 / 8, -(128 / 3), 625 / 4, -216, 2401 / 24] ∧
      conditionNumber ![27 / 8, -(128 / 3), 625 / 4, -216, 2401 / 24] = 1555 / 3 := by
  refine ⟨⟨?_, fun n ↦ ?_⟩, ?_⟩
  · simp [Fin.sum_univ_five]; norm_num
  · fin_cases n <;> (simp [Fin.sum_univ_five, mpfExponent]; norm_num)
  · simp [conditionNumber, Fin.sum_univ_five]; norm_num

/-- Table 3 Row 9 (`main.tex:793`): `k = [1, 2, 3, 4, 5, 6, 7]`,
`a = [1/720, -8/15, 243/16, -1024/9, 15625/48, -3888/10, 117649/720]`,
`‖a‖₁ = 9065/9 ≈ 1007.22`. -/
theorem table3_row_1_to_7 :
    IsMPFWeights false 1 ![1, 2, 3, 4, 5, 6, 7]
        ![1 / 720, -(8 / 15), 243 / 16, -(1024 / 9), 15625 / 48, -(3888 / 10), 117649 / 720] ∧
      conditionNumber
        ![1 / 720, -(8 / 15), 243 / 16, -(1024 / 9), 15625 / 48, -(3888 / 10), 117649 / 720] =
        9065 / 9 := by
  refine ⟨⟨?_, fun n ↦ ?_⟩, ?_⟩
  · simp [Fin.sum_univ_seven]; norm_num
  · fin_cases n <;> (simp [Fin.sum_univ_seven, mpfExponent]; norm_num)
  · simp [conditionNumber, Fin.sum_univ_seven]; norm_num

end AppendixELPAndTableII

end Papers.arxiv_2207_11268
