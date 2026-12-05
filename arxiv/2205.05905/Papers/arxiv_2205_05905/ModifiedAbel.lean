module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arjun K. Rathie, John M. Campbell,
   "Generalizations and variants of Knuth's old sum", arXiv:2205.05905 (v1),
   https://arxiv.org/abs/2205.05905. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/
public import Papers.arxiv_2205_05905.ComplexGammaBinomial
public import Papers.arxiv_2205_05905.Defs

import Papers.arxiv_2205_05905.HypergeometricProofs

/-!
# Section 5: Modified Abel Summation-by-Parts Identities (`arXiv:2205.05905v1`)

This module formalizes under standard Lean axioms Section 5 (`\label{sectionAbel}`, lines 428–467)
of Arjun K. Rathie and John M. Campbell, *Generalizations and variants of Knuth's old sum*
(`arXiv:2205.05905v1`): the modified Abel lemma on summation by parts (`\eqref{modifiedAbel}`) in
finite, improper-limit, and `tsum` forms, both Reed Dawson-like applications deduced from
Proposition 1, a concrete counterexample to the boundary-limit convergence of the printed constant
shift in the second ansatz, the repaired second ansatz, and concrete joint evaluation witnesses.

## Main declarations

* `Papers.arxiv_2205_05905.modifiedAbel_sum_Icc`,
  `Papers.arxiv_2205_05905.modifiedAbel_tendsto_of_left`,
  `Papers.arxiv_2205_05905.modifiedAbel_tendsto_of_right`,
  `Papers.arxiv_2205_05905.modifiedAbel_tsum`,
  `Papers.arxiv_2205_05905.modifiedAbel_tsum_of_eventually_zero`: finite, improper-limit, and
  `tsum` forms of `\eqref{modifiedAbel}`.
* `Papers.arxiv_2205_05905.firstAbelA`, `Papers.arxiv_2205_05905.firstAbelA_def`,
  `Papers.arxiv_2205_05905.firstAbelA_apply`, `Papers.arxiv_2205_05905.firstAbelB`,
  `Papers.arxiv_2205_05905.firstAbelB_def`, `Papers.arxiv_2205_05905.firstAbelB_apply`,
  `Papers.arxiv_2205_05905.firstAbelA_eq_choose`,
  `Papers.arxiv_2205_05905.firstAbelA_eq_zero_of_le`,
  `Papers.arxiv_2205_05905.nablaDiff_firstAbelA_succ`,
  `Papers.arxiv_2205_05905.dotDeltaDiff_firstAbelB`,
  `Papers.arxiv_2205_05905.abel_knuthOldSum_first`,
  `Papers.arxiv_2205_05905.abel_knuthOldSum_first_of_norm_lt`: first Section 5 application
  (lines 439–450).
* `Papers.arxiv_2205_05905.secondAbelPrintedA`,
  `Papers.arxiv_2205_05905.secondAbelPrintedA_def`,
  `Papers.arxiv_2205_05905.secondAbelPrintedA_apply`,
  `Papers.arxiv_2205_05905.secondAbelRepairedA`,
  `Papers.arxiv_2205_05905.secondAbelRepairedA_def`,
  `Papers.arxiv_2205_05905.secondAbelRepairedA_apply`,
  `Papers.arxiv_2205_05905.secondAbelB`, `Papers.arxiv_2205_05905.secondAbelB_def`,
  `Papers.arxiv_2205_05905.secondAbelB_apply`,
  `Papers.arxiv_2205_05905.nablaDiff_secondAbelPrintedA_eq_repaired`,
  `Papers.arxiv_2205_05905.secondAbelRepairedA_eq_zero_of_le`,
  `Papers.arxiv_2205_05905.secondAbelRepairedA_one`,
  `Papers.arxiv_2205_05905.nablaDiff_secondAbelRepairedA_one_succ`,
  `Papers.arxiv_2205_05905.dotDeltaDiff_secondAbelB_one`,
  `Papers.arxiv_2205_05905.erratum_secondAbel_ansatz_not_tendsto`,
  `Papers.arxiv_2205_05905.abel_knuthOldSum_second`,
  `Papers.arxiv_2205_05905.abel_knuthOldSum_witness`: second Section 5 application, boundary-limit
  counterexample, repaired derivation, and concrete evaluation witnesses (lines 452–466).

## Source correspondence

* `main.tex`, Section 5 (`\eqref{modifiedAbel}`, lines 430–438):
  `modifiedAbel_sum_Icc`, `modifiedAbel_tendsto_of_left`, `modifiedAbel_tendsto_of_right`,
  `modifiedAbel_tsum`, `modifiedAbel_tsum_of_eventually_zero`.
* `main.tex`, Section 5 (lines 439–450):
  `firstAbelA`, `firstAbelB`, `abel_knuthOldSum_first`, `abel_knuthOldSum_first_of_norm_lt`.
* `main.tex`, Section 5 (lines 452–466):
  `secondAbelPrintedA`, `secondAbelRepairedA`, `secondAbelB`,
  `erratum_secondAbel_ansatz_not_tendsto`, `abel_knuthOldSum_second`.

## Formalization Notes

In `main.tex` (Section 5, lines 452–454, `arXiv:2205.05905v1`), the
printed sequence `A_k` includes an additive constant `ℓ * binom(ℓ + n, ℓ) / (ℓ + n)` which cancels
in `∇ A_k` but prevents `A_k` from vanishing for `k ≥ n`. At `n = 1` and both `ℓ = 1` (used for
lines 458–465) and `ℓ = 1 / 4` (`‖ℓ‖ < 1 / 2`), `A_m B_{m + 1}` fails to converge as `m → ∞`
(`erratum_secondAbel_ansatz_not_tendsto`). Omitting the constant shift yields `secondAbelRepairedA`,
which preserves `∇ A_k` for `k ≥ 1`, vanishes for `k ≥ n`, and proves `abel_knuthOldSum_second`.
-/

public section

namespace Papers.arxiv_2205_05905

open Finset Filter Polynomial
open scoped Nat Topology

/-! ### 1. Modified Abel Lemma on Summation by Parts (`\eqref{modifiedAbel}`) -/

private lemma sum_range_shift_eq_sum_Icc {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ i ∈ range n, f (i + 1) = ∑ i ∈ Icc 1 n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, sum_Icc_succ_top (Nat.succ_pos n)]

private lemma succ_mul_choose_eq' (n k : ℕ) :
    (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) := by
  rcases le_or_gt k n with hkn | hnk
  · have hfac := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ hkn)
    have hfac' := Nat.choose_mul_factorial_mul_factorial hkn
    rw [Nat.succ_sub_succ_eq_sub, Nat.factorial_succ, Nat.factorial_succ] at hfac
    have hpos : 0 < k ! * (n - k)! := Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos _)
    have heq : (n + 1) * n.choose k * (k ! * (n - k)!) =
        (n + 1).choose (k + 1) * (k + 1) * (k ! * (n - k)!) := by
      calc (n + 1) * n.choose k * (k ! * (n - k)!)
          = (n + 1) * (n.choose k * k ! * (n - k)!) := by ring
        _ = (n + 1) * n ! := by rw [hfac']
        _ = (n + 1).choose (k + 1) * ((k + 1) * k !) * (n - k)! := hfac.symm
        _ = (n + 1).choose (k + 1) * (k + 1) * (k ! * (n - k)!) := by ring
    exact Nat.eq_of_mul_eq_mul_right hpos heq
  · rw [Nat.choose_eq_zero_of_lt hnk, Nat.choose_eq_zero_of_lt (Nat.succ_lt_succ hnk), mul_zero,
      zero_mul]

/-- Finite modified Abel summation-by-parts identity over any commutative ring `R`:
`∑_{i=1}^M B_i (A_i - A_{i-1}) = A_M B_{M+1} - A_0 B_1 + ∑_{i=1}^M A_i (B_i - B_{i+1})`. -/
theorem modifiedAbel_sum_Icc {R : Type*} [CommRing R] (A B : ℕ → R) (M : ℕ) :
    ∑ i ∈ Icc 1 M, B i * nablaDiff A i =
      A M * B (M + 1) - A 0 * B 1 + ∑ i ∈ Icc 1 M, A i * dotDeltaDiff B i := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_Icc_succ_top (Nat.succ_pos M), sum_Icc_succ_top (Nat.succ_pos M), ih, nablaDiff_succ,
      dotDeltaDiff_apply]
    ring

/-- Improper-limit modified Abel lemma (`\eqref{modifiedAbel}`), deducing convergence of the right
partial sums from convergence of `A_m B_{m+1} → L` and the left partial sums. -/
theorem modifiedAbel_tendsto_of_left {𝕜 : Type*} [TopologicalSpace 𝕜] [CommRing 𝕜]
    [IsTopologicalAddGroup 𝕜] {A B : ℕ → 𝕜} {L S₁ : 𝕜}
    (hlim : Tendsto (fun m : ℕ ↦ A m * B (m + 1)) atTop (𝓝 L))
    (hS₁ : Tendsto (fun M : ℕ ↦ ∑ i ∈ Icc 1 M, B i * nablaDiff A i) atTop (𝓝 S₁)) :
    ∃ S₂ : 𝕜,
      Tendsto (fun M : ℕ ↦ ∑ i ∈ Icc 1 M, A i * dotDeltaDiff B i) atTop (𝓝 S₂) ∧
        S₁ = L - A 0 * B 1 + S₂ := by
  refine ⟨S₁ - (L - A 0 * B 1), ?_, by ring⟩
  have hfun : (fun M : ℕ ↦ ∑ i ∈ Icc 1 M, A i * dotDeltaDiff B i) =
      fun M : ℕ ↦ (∑ i ∈ Icc 1 M, B i * nablaDiff A i) - (A M * B (M + 1) - A 0 * B 1) := by
    funext M; rw [modifiedAbel_sum_Icc A B M]; ring
  rw [hfun]
  exact hS₁.sub (hlim.sub tendsto_const_nhds)

/-- Improper-limit modified Abel lemma (`\eqref{modifiedAbel}`), deducing convergence of the left
partial sums to `L - A_0 B_1 + S₂` from convergence of `A_m B_{m+1} → L` and the right partial
sums to `S₂`. -/
theorem modifiedAbel_tendsto_of_right {𝕜 : Type*} [TopologicalSpace 𝕜] [CommRing 𝕜]
    [IsTopologicalAddGroup 𝕜] {A B : ℕ → 𝕜} {L S₂ : 𝕜}
    (hlim : Tendsto (fun m : ℕ ↦ A m * B (m + 1)) atTop (𝓝 L))
    (hS₂ : Tendsto (fun M : ℕ ↦ ∑ i ∈ Icc 1 M, A i * dotDeltaDiff B i) atTop (𝓝 S₂)) :
    Tendsto (fun M : ℕ ↦ ∑ i ∈ Icc 1 M, B i * nablaDiff A i) atTop
      (𝓝 (L - A 0 * B 1 + S₂)) := by
  rw [show (fun M : ℕ ↦ ∑ i ∈ Icc 1 M, B i * nablaDiff A i) =
      fun M : ℕ ↦ A M * B (M + 1) - A 0 * B 1 + ∑ i ∈ Icc 1 M, A i * dotDeltaDiff B i from
    funext (modifiedAbel_sum_Icc A B)]
  exact (hlim.sub tendsto_const_nhds).add hS₂

/-- `tsum` form of `\eqref{modifiedAbel}` over any Hausdorff topological commutative ring `𝕜`. -/
theorem modifiedAbel_tsum {𝕜 : Type*} [TopologicalSpace 𝕜] [CommRing 𝕜] [IsTopologicalAddGroup 𝕜]
    [T2Space 𝕜] {A B : ℕ → 𝕜} {L : 𝕜}
    (hlim : Tendsto (fun m : ℕ ↦ A m * B (m + 1)) atTop (𝓝 L))
    (h₁ : Summable fun i : ℕ ↦ B (i + 1) * nablaDiff A (i + 1))
    (h₂ : Summable fun i : ℕ ↦ A (i + 1) * dotDeltaDiff B (i + 1)) :
    (∑' i : ℕ, B (i + 1) * nablaDiff A (i + 1)) =
      L - A 0 * B 1 + ∑' i : ℕ, A (i + 1) * dotDeltaDiff B (i + 1) := by
  have ht₁ : Tendsto (fun M : ℕ ↦ ∑ i ∈ Icc 1 M, B i * nablaDiff A i) atTop
      (𝓝 (∑' i : ℕ, B (i + 1) * nablaDiff A (i + 1))) := by
    simpa only [sum_range_shift_eq_sum_Icc (fun i ↦ B i * nablaDiff A i)] using
      h₁.hasSum.tendsto_sum_nat
  have ht₂ : Tendsto (fun M : ℕ ↦ ∑ i ∈ Icc 1 M, A i * dotDeltaDiff B i) atTop
      (𝓝 (∑' i : ℕ, A (i + 1) * dotDeltaDiff B (i + 1))) := by
    simpa only [sum_range_shift_eq_sum_Icc (fun i ↦ A i * dotDeltaDiff B i)] using
      h₂.hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique ht₁ (modifiedAbel_tendsto_of_right hlim ht₂)

/-- Terminating-sequence specialization of `modifiedAbel_tsum`: when `A i = 0` for all `i > N`,
both series are summable, the boundary limit is `0`, and
`∑' i, B (i + 1) * ∇ A (i + 1) = -A 0 * B 1 + ∑' i, A (i + 1) * Δ̇ B (i + 1)`. -/
theorem modifiedAbel_tsum_of_eventually_zero {𝕜 : Type*} [TopologicalSpace 𝕜] [CommRing 𝕜]
    [IsTopologicalAddGroup 𝕜] [T2Space 𝕜] {A B : ℕ → 𝕜} {N : ℕ} (hA : ∀ i > N, A i = 0) :
    Summable (fun i : ℕ ↦ B (i + 1) * nablaDiff A (i + 1)) ∧
      Summable (fun i : ℕ ↦ A (i + 1) * dotDeltaDiff B (i + 1)) ∧
      (∑' i : ℕ, B (i + 1) * nablaDiff A (i + 1)) =
        -A 0 * B 1 + ∑' i : ℕ, A (i + 1) * dotDeltaDiff B (i + 1) := by
  have h₁ : Summable fun i : ℕ ↦ B (i + 1) * nablaDiff A (i + 1) :=
    summable_of_ne_finset_zero (s := range (N + 1)) fun i hi ↦ by
      simp only [mem_range, not_lt] at hi
      rw [nablaDiff_succ, hA (i + 1) (by omega), hA i (by omega), sub_self, mul_zero]
  have h₂ : Summable fun i : ℕ ↦ A (i + 1) * dotDeltaDiff B (i + 1) :=
    summable_of_ne_finset_zero (s := range N) fun i hi ↦ by
      simp only [mem_range, not_lt] at hi
      rw [hA (i + 1) (by omega), zero_mul]
  have hlim : Tendsto (fun m : ℕ ↦ A m * B (m + 1)) atTop (𝓝 0) :=
    tendsto_atTop_of_eventually_const (i₀ := N + 1) fun m hm ↦ by rw [hA m (by omega), zero_mul]
  have heq := modifiedAbel_tsum hlim h₁ h₂
  rw [zero_sub, ← neg_mul] at heq
  exact ⟨h₁, h₂, heq⟩

/-! ### 2. First Application of the Modified Abel Lemma (`main.tex`, lines 439–450) -/

private lemma two_mul_add_one_ne_neg_nat_of_norm_lt' {ℓ : ℂ} (hℓ : ‖ℓ‖ < 1 / 2) (m : ℕ) :
    2 * ℓ + 1 ≠ -(m : ℂ) := by
  intro hm
  have h1 : ‖(1 : ℂ) + (m : ℂ)‖ ≤ 2 * ‖ℓ‖ := by
    rw [show (1 : ℂ) + (m : ℂ) = -(2 * ℓ) by linear_combination hm, norm_neg, norm_mul,
      Complex.norm_ofNat]
  have hre : (1 : ℝ) + (m : ℝ) ≤ ‖(1 : ℂ) + (m : ℂ)‖ := by
    simpa using Complex.re_le_norm ((1 : ℂ) + (m : ℂ))
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma add_one_ne_neg_nat_of_two_mul' {ℓ : ℂ} (hℓ : ∀ m : ℕ, 2 * ℓ + 1 ≠ -(m : ℂ))
    (m : ℕ) : ℓ + 1 ≠ -(m : ℂ) := fun h ↦
  hℓ (2 * m + 1) (by push_cast; linear_combination 2 * h)

private lemma ascPochhammer_eval_ne_zero' {z : ℂ} (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) (k : ℕ) :
    (ascPochhammer ℂ k).eval z ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨m, _, hm⟩; exact hz m (by linear_combination hm)

private lemma ascPochhammer_eval_neg_natCast (n i : ℕ) :
    (ascPochhammer ℂ i).eval (-(n : ℂ)) = (-1 : ℂ) ^ i * (n.choose i : ℂ) * (i ! : ℂ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [ascPochhammer_succ_eval, ih, pow_succ, Nat.factorial_succ]
    have hchoose : ((n : ℂ) - (i : ℂ)) * (n.choose i : ℂ) =
        (n.choose (i + 1) : ℂ) * ((i : ℂ) + 1) := by
      rcases lt_or_ge i n with hlt | hge
      · have hcast : (n.choose (i + 1) : ℂ) * ((i + 1 : ℕ) : ℂ) =
            (n.choose i : ℂ) * ((n - i : ℕ) : ℂ) := by
          exact_mod_cast Nat.choose_succ_right_eq n i
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hlt.le] at hcast
        linear_combination -hcast
      · rcases eq_or_lt_of_le hge with rfl | hgt
        · simp
        · simp [Nat.choose_eq_zero_of_lt hgt, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt hgt)]
    push_cast; linear_combination -(i ! : ℂ) * (-1 : ℂ) ^ i * hchoose

private lemma sub_mul_choose_eq_mul_choose_pred {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    ((n : ℂ) - (i : ℂ)) * (n.choose i : ℂ) = (n : ℂ) * (((n - 1).choose i : ℕ) : ℂ) := by
  rcases lt_or_ge i n with hlt | hge
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have him : i ≤ m := Nat.lt_succ_iff.mp hlt
    have hnat := succ_mul_choose_eq' m (m - i)
    rw [Nat.choose_symm him, show m - i + 1 = m + 1 - i by omega,
      Nat.choose_symm (Nat.le_succ_of_le him)] at hnat
    have hcast : ((m + 1 : ℕ) : ℂ) * (m.choose i : ℂ) =
        ((m + 1).choose i : ℂ) * ((m + 1 - i : ℕ) : ℂ) := by exact_mod_cast hnat
    rw [Nat.cast_sub (Nat.le_succ_of_le him)] at hcast
    simpa [Nat.succ_sub_one, mul_comm] using hcast.symm
  · rcases eq_or_lt_of_le hge with rfl | hgt
    · simp [Nat.choose_eq_zero_of_lt (by omega : n - 1 < n)]
    · simp [Nat.choose_eq_zero_of_lt hgt, Nat.choose_eq_zero_of_lt (by omega : n - 1 < i)]

/-- First sequence `A_i := -((i - n) * (-n)_i) / (n * Γ(i + 1))` (`main.tex`, line 440). -/
noncomputable def firstAbelA (n : ℕ) (i : ℕ) : ℂ :=
  -(((i : ℂ) - (n : ℂ)) * (ascPochhammer ℂ i).eval (-(n : ℂ))) /
    ((n : ℂ) * Complex.Gamma ((i : ℂ) + 1))

/-- Function-level definitional expansion of `firstAbelA`. -/
theorem firstAbelA_def (n : ℕ) :
    firstAbelA n = fun i : ℕ ↦
      -(((i : ℂ) - (n : ℂ)) * (ascPochhammer ℂ i).eval (-(n : ℂ))) /
        ((n : ℂ) * Complex.Gamma ((i : ℂ) + 1)) := by rfl

/-- Pointwise evaluation of `firstAbelA`. -/
@[simp]
theorem firstAbelA_apply (n i : ℕ) :
    firstAbelA n i =
      -(((i : ℂ) - (n : ℂ)) * (ascPochhammer ℂ i).eval (-(n : ℂ))) /
        ((n : ℂ) * Complex.Gamma ((i : ℂ) + 1)) := by rfl

/-- Second sequence `B_i := 2^i * (ℓ + 1 / 2)_i / (2 * ℓ + 1)_i` (`main.tex`, line 441). -/
noncomputable def firstAbelB (ℓ : ℂ) (i : ℕ) : ℂ :=
  (2 : ℂ) ^ i * (ascPochhammer ℂ i).eval (ℓ + 1 / 2) / (ascPochhammer ℂ i).eval (2 * ℓ + 1)

/-- Function-level definitional expansion of `firstAbelB`. -/
theorem firstAbelB_def (ℓ : ℂ) :
    firstAbelB ℓ = fun i : ℕ ↦
      (2 : ℂ) ^ i * (ascPochhammer ℂ i).eval (ℓ + 1 / 2) /
        (ascPochhammer ℂ i).eval (2 * ℓ + 1) := by rfl

/-- Pointwise evaluation of `firstAbelB`. -/
@[simp]
theorem firstAbelB_apply (ℓ : ℂ) (i : ℕ) :
    firstAbelB ℓ i =
      (2 : ℂ) ^ i * (ascPochhammer ℂ i).eval (ℓ + 1 / 2) /
        (ascPochhammer ℂ i).eval (2 * ℓ + 1) := by rfl

/-- Closed binomial form of `firstAbelA`: for `n ≥ 1`,
`firstAbelA n i = (-1)^i * ((n - 1).choose i)`. -/
theorem firstAbelA_eq_choose {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    firstAbelA n i = (-1 : ℂ) ^ i * (((n - 1).choose i : ℕ) : ℂ) := by
  rw [firstAbelA_apply, ascPochhammer_eval_neg_natCast, Complex.Gamma_nat_eq_factorial]
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hi_ne : (i ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  rw [div_eq_iff (mul_ne_zero hn_ne hi_ne)]
  linear_combination (-1 : ℂ) ^ i * (i ! : ℂ) * sub_mul_choose_eq_mul_choose_pred hn i

/-- Termination of `firstAbelA`: for `n ≥ 1` and `i ≥ n`, `firstAbelA n i = 0`. -/
theorem firstAbelA_eq_zero_of_le {n i : ℕ} (hn : 1 ≤ n) (hi : n ≤ i) :
    firstAbelA n i = 0 := by
  rw [firstAbelA_eq_choose hn, Nat.choose_eq_zero_of_lt (by omega : n - 1 < i), Nat.cast_zero,
    mul_zero]

/-- Backward difference of `firstAbelA`: for `n ≥ 1`,
`∇ (firstAbelA n) (i + 1) = (-1)^(i + 1) * (n.choose (i + 1))`. -/
theorem nablaDiff_firstAbelA_succ {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    nablaDiff (firstAbelA n) (i + 1) = (-1 : ℂ) ^ (i + 1) * (n.choose (i + 1) : ℂ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [nablaDiff_succ, firstAbelA_eq_choose hn, firstAbelA_eq_choose hn, Nat.succ_sub_one,
    Nat.choose_succ_succ m i, Nat.cast_add, pow_succ]; ring

/-- Reverse-forward difference of `firstAbelB`: for `2 * ℓ + 1 ∉ -ℕ`,
`Δ̇ (firstAbelB ℓ) i = -(i / (i + 2 * ℓ + 1)) * firstAbelB ℓ i`. -/
theorem dotDeltaDiff_firstAbelB {ℓ : ℂ} (hℓ : ∀ m : ℕ, 2 * ℓ + 1 ≠ -(m : ℂ)) (i : ℕ) :
    dotDeltaDiff (firstAbelB ℓ) i = -((i : ℂ) / ((i : ℂ) + 2 * ℓ + 1)) * firstAbelB ℓ i := by
  have hpoch : (ascPochhammer ℂ i).eval (2 * ℓ + 1) ≠ 0 := ascPochhammer_eval_ne_zero' hℓ i
  have hlin : (i : ℂ) + 2 * ℓ + 1 ≠ 0 := fun h ↦ hℓ i (by linear_combination h)
  have hstep : firstAbelB ℓ (i + 1) =
      (2 * (ℓ + 1 / 2 + (i : ℂ)) / ((i : ℂ) + 2 * ℓ + 1)) * firstAbelB ℓ i := by
    rw [firstAbelB_apply, firstAbelB_apply, pow_succ, ascPochhammer_succ_eval,
      ascPochhammer_succ_eval, show 2 * ℓ + 1 + (i : ℂ) = (i : ℂ) + 2 * ℓ + 1 by ring]
    field_simp [hpoch, hlin]
  rw [dotDeltaDiff_apply, hstep]
  field_simp [hlin]
  ring

private lemma firstAbel_prop1_summand {n k : ℕ} (hkn : k ≤ n) {ℓ : ℂ}
    (hℓ : ∀ m : ℕ, 2 * ℓ + 1 ≠ -(m : ℂ)) :
    (-1 / 2 : ℂ) ^ k * gammaChoose ((n : ℂ) + ℓ) ((k : ℂ) + ℓ) *
        gammaChoose (2 * (k : ℂ) + 2 * ℓ) (k : ℂ) =
      gammaChoose ((n : ℂ) + ℓ) ℓ *
        ((-1 : ℂ) ^ k * (n.choose k : ℂ) * firstAbelB ℓ k) := by
  have hℓ1 : ∀ m : ℕ, ℓ + 1 ≠ -(m : ℂ) := add_one_ne_neg_nat_of_two_mul' hℓ
  have hGℓ : Complex.Gamma (ℓ + 1) ≠ 0 := Complex.Gamma_ne_zero hℓ1
  have hGkℓ : Complex.Gamma ((k : ℂ) + ℓ + 1) =
      (ascPochhammer ℂ k).eval (ℓ + 1) * Complex.Gamma (ℓ + 1) := by
    have h := Complex.Gamma_add_nat_div_Gamma_eq (n := k) (ℓ + 1) hℓ1
    rw [show ℓ + 1 + (k : ℂ) = (k : ℂ) + ℓ + 1 by ring] at h
    exact (div_eq_iff hGℓ).1 h
  have hpoch1 : (ascPochhammer ℂ k).eval (ℓ + 1) ≠ 0 := ascPochhammer_eval_ne_zero' hℓ1 k
  have hpoch2 : (ascPochhammer ℂ k).eval (2 * ℓ + 1) ≠ 0 := ascPochhammer_eval_ne_zero' hℓ k
  have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk_ne : ((n - k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2k : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  have hfac : (n.choose k : ℂ) * (k ! : ℂ) * ((n - k)! : ℂ) = (n ! : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hbinom : gammaChoose ((n : ℂ) + ℓ) ((k : ℂ) + ℓ) =
      gammaChoose ((n : ℂ) + ℓ) ℓ * (n ! : ℂ) /
        ((ascPochhammer ℂ k).eval (ℓ + 1) * ((n - k)! : ℂ)) := by
    rw [gammaChoose_def, gammaChoose_def,
      show (n : ℂ) + ℓ - ((k : ℂ) + ℓ) + 1 = ((n - k : ℕ) : ℂ) + 1 by rw [Nat.cast_sub hkn]; ring,
      show (n : ℂ) + ℓ - ℓ + 1 = (n : ℂ) + 1 by ring, Complex.Gamma_nat_eq_factorial,
      Complex.Gamma_nat_eq_factorial, hGkℓ]
    field_simp [hGℓ, hpoch1, hnk_ne, hn_ne]
  rw [hbinom, ← hfac, gammaChoose_two_mul_add_two_mul k hℓ, firstAbelB_apply,
    show (-1 / 2 : ℂ) ^ k = (-1 : ℂ) ^ k / (2 : ℂ) ^ k by rw [div_pow],
    show (2 : ℂ) ^ (2 * k) = (2 : ℂ) ^ k * (2 : ℂ) ^ k by rw [← pow_add, two_mul]]
  field_simp [hpoch1, hpoch2, hk_ne, hnk_ne, h2k]

/-- **First Section 5 Reed Dawson-like identity** (`main.tex`,
lines 443–450): deduced from `modifiedAbel_tsum_of_eventually_zero` applied to `firstAbelA`,
`firstAbelB` together with Proposition 1 (`prop1_knuthOldSum_gammaChoose`). -/
theorem abel_knuthOldSum_first (n : ℕ) {ℓ : ℂ} (hℓ : ∀ m : ℕ, 2 * ℓ + 1 ≠ -(m : ℂ)) :
    ∑ k ∈ range (n + 1),
        (-1 / 2 : ℂ) ^ k * gammaChoose ((n : ℂ) + ℓ) ((k : ℂ) + ℓ) *
          gammaChoose (2 * (k : ℂ) + 2 * ℓ) (k : ℂ) *
          (((k : ℂ) * ((n : ℂ) - (k : ℂ))) / ((k : ℂ) + 2 * ℓ + 1)) =
      if Even n then
        -(2 : ℂ)⁻¹ ^ n * (n : ℂ) * gammaChoose ((n : ℂ) + ℓ) (((n / 2 : ℕ) : ℂ))
      else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have habel := (modifiedAbel_tsum_of_eventually_zero (A := firstAbelA n) (B := firstAbelB ℓ)
      (N := n) (fun i hi ↦ firstAbelA_eq_zero_of_le hn (Nat.le_of_lt hi))).2.2
    rw [tsum_eq_sum (s := range n) fun i hi ↦ by
        rw [mem_range, not_lt] at hi
        rw [nablaDiff_firstAbelA_succ hn, Nat.choose_eq_zero_of_lt (by omega : n < i + 1),
          Nat.cast_zero, mul_zero, mul_zero],
      tsum_eq_sum (s := range n) fun i hi ↦ by
        rw [mem_range, not_lt] at hi
        rw [firstAbelA_eq_zero_of_le hn (by omega : n ≤ i + 1), zero_mul]] at habel
    have hA0 : firstAbelA n 0 = 1 := by rw [firstAbelA_eq_choose hn]; simp
    have hB0 : firstAbelB ℓ 0 = 1 := by simp
    have hB1 : firstAbelB ℓ 1 = 1 := by
      have h2ℓ1 : 2 * ℓ + 1 ≠ 0 := by simpa using hℓ 0
      rw [firstAbelB_apply, pow_one, ascPochhammer_one, eval_X, eval_X]; field_simp [h2ℓ1]
    have hsum_eq :
        (∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * (n.choose k : ℂ) * firstAbelB ℓ k) =
          ∑ k ∈ range (n + 1), firstAbelA n k * dotDeltaDiff (firstAbelB ℓ) k := by
      rw [sum_range_succ' (fun k ↦ (-1 : ℂ) ^ k * (n.choose k : ℂ) * firstAbelB ℓ k),
        sum_range_succ' (fun k ↦ firstAbelA n k * dotDeltaDiff (firstAbelB ℓ) k)]
      have hl : (∑ k ∈ range n, (-1 : ℂ) ^ (k + 1) * (n.choose (k + 1) : ℂ) *
          firstAbelB ℓ (k + 1)) =
            ∑ i ∈ range n, firstAbelB ℓ (i + 1) * nablaDiff (firstAbelA n) (i + 1) :=
        sum_congr rfl fun k _ ↦ by rw [nablaDiff_firstAbelA_succ hn, mul_comm]
      have hdot0 : dotDeltaDiff (firstAbelB ℓ) 0 = 0 := by
        rw [dotDeltaDiff_apply, hB0, hB1, sub_self]
      rw [hl, habel, hA0, hB0, hB1, hdot0]; simp
    have hprop_rw :
        (∑ k ∈ range (n + 1),
            (-1 / 2 : ℂ) ^ k * gammaChoose ((n : ℂ) + ℓ) ((k : ℂ) + ℓ) *
              gammaChoose (2 * (k : ℂ) + 2 * ℓ) (k : ℂ)) =
          gammaChoose ((n : ℂ) + ℓ) ℓ *
            ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * (n.choose k : ℂ) * firstAbelB ℓ k := by
      rw [mul_sum]
      exact sum_congr rfl fun k hk ↦
        firstAbel_prop1_summand (Nat.lt_succ_iff.mp (mem_range.mp hk)) hℓ
    have htarget :
        (∑ k ∈ range (n + 1),
            (-1 / 2 : ℂ) ^ k * gammaChoose ((n : ℂ) + ℓ) ((k : ℂ) + ℓ) *
              gammaChoose (2 * (k : ℂ) + 2 * ℓ) (k : ℂ) *
              (((k : ℂ) * ((n : ℂ) - (k : ℂ))) / ((k : ℂ) + 2 * ℓ + 1))) =
          -(n : ℂ) * (gammaChoose ((n : ℂ) + ℓ) ℓ *
            ∑ k ∈ range (n + 1), firstAbelA n k * dotDeltaDiff (firstAbelB ℓ) k) := by
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun k hk ↦ ?_
      rw [firstAbel_prop1_summand (Nat.lt_succ_iff.mp (mem_range.mp hk)) hℓ,
        firstAbelA_eq_choose hn, dotDeltaDiff_firstAbelB hℓ]
      have hsub := sub_mul_choose_eq_mul_choose_pred hn k
      have hcalc : gammaChoose ((n : ℂ) + ℓ) ℓ *
            ((-1 : ℂ) ^ k * (n.choose k : ℂ) * firstAbelB ℓ k) *
            ((k : ℂ) * ((n : ℂ) - (k : ℂ))) =
          -(n : ℂ) * (gammaChoose ((n : ℂ) + ℓ) ℓ *
            ((-1 : ℂ) ^ k * (((n - 1).choose k : ℕ) : ℂ) * (-(k : ℂ) * firstAbelB ℓ k))) := by
        linear_combination
          gammaChoose ((n : ℂ) + ℓ) ℓ * (-1 : ℂ) ^ k * firstAbelB ℓ k * (k : ℂ) * hsub
      calc
        gammaChoose ((n : ℂ) + ℓ) ℓ * ((-1 : ℂ) ^ k * (n.choose k : ℂ) * firstAbelB ℓ k) *
            (((k : ℂ) * ((n : ℂ) - (k : ℂ))) / ((k : ℂ) + 2 * ℓ + 1))
            = (gammaChoose ((n : ℂ) + ℓ) ℓ *
                ((-1 : ℂ) ^ k * (n.choose k : ℂ) * firstAbelB ℓ k) *
                ((k : ℂ) * ((n : ℂ) - (k : ℂ)))) / ((k : ℂ) + 2 * ℓ + 1) := by ring
        _ = (-(n : ℂ) * (gammaChoose ((n : ℂ) + ℓ) ℓ *
                ((-1 : ℂ) ^ k * (((n - 1).choose k : ℕ) : ℂ) * (-(k : ℂ) * firstAbelB ℓ k)))) /
              ((k : ℂ) + 2 * ℓ + 1) := by rw [hcalc]
        _ = -(n : ℂ) * (gammaChoose ((n : ℂ) + ℓ) ℓ *
              ((-1 : ℂ) ^ k * (((n - 1).choose k : ℕ) : ℂ) *
                (-((k : ℂ) / ((k : ℂ) + 2 * ℓ + 1)) * firstAbelB ℓ k))) := by ring
    rw [htarget, ← hsum_eq, ← hprop_rw, prop1_knuthOldSum_gammaChoose n hℓ]
    split_ifs
    · rw [inv_pow]; ring
    · ring

/-- Bounded-disk (`‖ℓ‖ < 1 / 2`) specialization of `abel_knuthOldSum_first`. -/
theorem abel_knuthOldSum_first_of_norm_lt (n : ℕ) {ℓ : ℂ} (hℓ : ‖ℓ‖ < 1 / 2) :
    ∑ k ∈ range (n + 1),
        (-1 / 2 : ℂ) ^ k * gammaChoose ((n : ℂ) + ℓ) ((k : ℂ) + ℓ) *
          gammaChoose (2 * (k : ℂ) + 2 * ℓ) (k : ℂ) *
          (((k : ℂ) * ((n : ℂ) - (k : ℂ))) / ((k : ℂ) + 2 * ℓ + 1)) =
      if Even n then
        -(2 : ℂ)⁻¹ ^ n * (n : ℂ) * gammaChoose ((n : ℂ) + ℓ) (((n / 2 : ℕ) : ℂ))
      else 0 :=
  abel_knuthOldSum_first n (two_mul_add_one_ne_neg_nat_of_norm_lt' hℓ)

/-! ### 3. Second Application of Modified Abel Lemma & Printed-Ansatz Discrepancy -/

/-- Literally printed second ansatz `A_k` (`main.tex`, line 453). -/
noncomputable def secondAbelPrintedA (n : ℕ) (ℓ : ℂ) (k : ℕ) : ℂ :=
  ((-1 : ℂ) ^ k * ((k : ℂ) + ℓ + 1) * gammaChoose (ℓ + (n : ℂ)) ((k : ℂ) + ℓ + 1) +
      ℓ * gammaChoose (ℓ + (n : ℂ)) ℓ) /
    (ℓ + (n : ℂ))

/-- Function-level definitional expansion of `secondAbelPrintedA`. -/
theorem secondAbelPrintedA_def (n : ℕ) (ℓ : ℂ) :
    secondAbelPrintedA n ℓ = fun k : ℕ ↦
      ((-1 : ℂ) ^ k * ((k : ℂ) + ℓ + 1) * gammaChoose (ℓ + (n : ℂ)) ((k : ℂ) + ℓ + 1) +
          ℓ * gammaChoose (ℓ + (n : ℂ)) ℓ) /
        (ℓ + (n : ℂ)) := by rfl

/-- Pointwise evaluation of `secondAbelPrintedA`. -/
@[simp]
theorem secondAbelPrintedA_apply (n : ℕ) (ℓ : ℂ) (k : ℕ) :
    secondAbelPrintedA n ℓ k =
      ((-1 : ℂ) ^ k * ((k : ℂ) + ℓ + 1) * gammaChoose (ℓ + (n : ℂ)) ((k : ℂ) + ℓ + 1) +
          ℓ * gammaChoose (ℓ + (n : ℂ)) ℓ) /
        (ℓ + (n : ℂ)) := by rfl

/-- Repaired second ansatz omitting the constant shift `ℓ * gammaChoose (ℓ + n) ℓ / (ℓ + n)`. -/
noncomputable def secondAbelRepairedA (n : ℕ) (ℓ : ℂ) (k : ℕ) : ℂ :=
  (-1 : ℂ) ^ k * ((k : ℂ) + ℓ + 1) * gammaChoose (ℓ + (n : ℂ)) ((k : ℂ) + ℓ + 1) /
    (ℓ + (n : ℂ))

/-- Function-level definitional expansion of `secondAbelRepairedA`. -/
theorem secondAbelRepairedA_def (n : ℕ) (ℓ : ℂ) :
    secondAbelRepairedA n ℓ = fun k : ℕ ↦
      (-1 : ℂ) ^ k * ((k : ℂ) + ℓ + 1) * gammaChoose (ℓ + (n : ℂ)) ((k : ℂ) + ℓ + 1) /
        (ℓ + (n : ℂ)) := by rfl

/-- Pointwise evaluation of `secondAbelRepairedA`. -/
@[simp]
theorem secondAbelRepairedA_apply (n : ℕ) (ℓ : ℂ) (k : ℕ) :
    secondAbelRepairedA n ℓ k =
      (-1 : ℂ) ^ k * ((k : ℂ) + ℓ + 1) * gammaChoose (ℓ + (n : ℂ)) ((k : ℂ) + ℓ + 1) /
        (ℓ + (n : ℂ)) := by rfl

/-- Second sequence `B_k := (1 / 2)^k * gammaChoose (2 * k + 2 * ℓ) k` (`main.tex`, line 454). -/
noncomputable def secondAbelB (ℓ : ℂ) (k : ℕ) : ℂ :=
  (1 / 2 : ℂ) ^ k * gammaChoose (2 * (k : ℂ) + 2 * ℓ) (k : ℂ)

/-- Function-level definitional expansion of `secondAbelB`. -/
theorem secondAbelB_def (ℓ : ℂ) :
    secondAbelB ℓ = fun k : ℕ ↦
      (1 / 2 : ℂ) ^ k * gammaChoose (2 * (k : ℂ) + 2 * ℓ) (k : ℂ) := by rfl

/-- Pointwise evaluation of `secondAbelB`. -/
@[simp]
theorem secondAbelB_apply (ℓ : ℂ) (k : ℕ) :
    secondAbelB ℓ k =
      (1 / 2 : ℂ) ^ k * gammaChoose (2 * (k : ℂ) + 2 * ℓ) (k : ℂ) := by
  rfl

/-- The constant shift in `secondAbelPrintedA` cancels identically under `nablaDiff`. -/
theorem nablaDiff_secondAbelPrintedA_eq_repaired (n : ℕ) (ℓ : ℂ) (k : ℕ) :
    nablaDiff (secondAbelPrintedA n ℓ) (k + 1) =
      nablaDiff (secondAbelRepairedA n ℓ) (k + 1) := by
  simp only [nablaDiff_succ, secondAbelPrintedA_apply, secondAbelRepairedA_apply]; ring

/-- Termination of `secondAbelRepairedA`: for all `k ≥ n`, `secondAbelRepairedA n ℓ k = 0`. -/
theorem secondAbelRepairedA_eq_zero_of_le (n : ℕ) (ℓ : ℂ) {k : ℕ} (hk : n ≤ k) :
    secondAbelRepairedA n ℓ k = 0 := by
  rw [secondAbelRepairedA_apply, gammaChoose_def,
    show ℓ + (n : ℂ) - ((k : ℂ) + ℓ + 1) + 1 = -((k - n : ℕ) : ℂ) by rw [Nat.cast_sub hk]; ring,
    Complex.Gamma_neg_nat_eq_zero, mul_zero, div_zero, mul_zero, zero_div]

private lemma secondAbelPrintedA_one_of_pos {ℓ : ℝ} (hℓ : 0 < ℓ) {m : ℕ} (hm : 1 ≤ m) :
    secondAbelPrintedA 1 (ℓ : ℂ) m = (ℓ : ℂ) := by
  have hzero : gammaChoose ((ℓ : ℂ) + (1 : ℕ)) ((m : ℂ) + (ℓ : ℂ) + 1) = 0 := by
    rw [gammaChoose_def,
      show (ℓ : ℂ) + (1 : ℕ) - ((m : ℂ) + (ℓ : ℂ) + 1) + 1 = -((m - 1 : ℕ) : ℂ) by
        rw [Nat.cast_sub hm]; push_cast; ring,
      Complex.Gamma_neg_nat_eq_zero, mul_zero, div_zero]
  have hGℓ1 : Complex.Gamma ((ℓ : ℂ) + 1) ≠ 0 := Complex.Gamma_ne_zero fun j hj ↦ by
    have hre := congrArg Complex.re hj
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.neg_re,
      Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hchoose : gammaChoose ((ℓ : ℂ) + (1 : ℕ)) (ℓ : ℂ) = (ℓ : ℂ) + 1 := by
    rw [Nat.cast_one, ← gammaChoose_sub, show (ℓ : ℂ) + 1 - (ℓ : ℂ) = 1 by ring,
      gammaChoose_one_right hGℓ1]
  have hden : (ℓ : ℂ) + 1 ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.zero_re] at hre; linarith
  rw [secondAbelPrintedA_apply, hzero, mul_zero, zero_add, hchoose, Nat.cast_one,
    mul_div_cancel_right₀ _ hden]

private lemma real_secondAbelB_succ (ℓ : ℝ) (hℓ : 0 < ℓ) (k : ℕ) :
    (1 / 2 : ℝ) ^ (k + 1) * Real.gammaChoose (2 * ((k + 1 : ℕ) : ℝ) + 2 * ℓ) ((k + 1 : ℕ) : ℝ) =
      (((k : ℝ) + ℓ + 1) * (2 * (k : ℝ) + 2 * ℓ + 1) /
          (((k : ℝ) + 1) * ((k : ℝ) + 2 * ℓ + 1))) *
        ((1 / 2 : ℝ) ^ k * Real.gammaChoose (2 * (k : ℝ) + 2 * ℓ) (k : ℝ)) := by
  have h1 : 2 * (k : ℝ) + 2 * ℓ + 1 ≠ 0 := by positivity
  have h3 : (k : ℝ) + 2 * ℓ + 1 ≠ 0 := by positivity
  have h4 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hstep1 := Real.gammaChoose_add_one_left (a := 2 * (k : ℝ) + 2 * ℓ) (b := (k : ℝ)) h1
    (by linarith [Nat.cast_nonneg (α := ℝ) k] : 2 * (k : ℝ) + 2 * ℓ - (k : ℝ) + 1 ≠ 0)
  have hstep2 := Real.gammaChoose_add_one_add_one (a := 2 * (k : ℝ) + 2 * ℓ + 1) (b := (k : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) h4
  rw [show 2 * ((k + 1 : ℕ) : ℝ) + 2 * ℓ = (2 * (k : ℝ) + 2 * ℓ + 1) + 1 by push_cast; ring,
    show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring, hstep2, hstep1, pow_succ,
    show 2 * (k : ℝ) + 2 * ℓ - (k : ℝ) + 1 = (k : ℝ) + 2 * ℓ + 1 by ring]
  field_simp [h3, h4]; ring

private lemma real_secondAbelB_ge_one (ℓ : ℝ) (hℓ : 0 < ℓ) {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ (1 / 2 : ℝ) ^ k * Real.gammaChoose (2 * (k : ℝ) + 2 * ℓ) (k : ℝ) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hG : Real.Gamma (2 + 2 * ℓ) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    rw [Nat.cast_one, pow_one, show (2 : ℝ) * 1 + 2 * ℓ = 2 + 2 * ℓ by ring,
      Real.gammaChoose_one_right hG]; linarith
  | succ k hk ih =>
    rw [real_secondAbelB_succ ℓ hℓ k]
    have hden_pos : 0 < ((k : ℝ) + 1) * ((k : ℝ) + 2 * ℓ + 1) := by positivity
    have hratio : 1 ≤ (((k : ℝ) + ℓ + 1) * (2 * (k : ℝ) + 2 * ℓ + 1)) /
        (((k : ℝ) + 1) * ((k : ℝ) + 2 * ℓ + 1)) := by
      rw [one_le_div hden_pos]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    nlinarith

private lemma secondAbelPrinted_not_tendsto_of_pos {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ¬ ∃ L : ℂ, Tendsto (fun m : ℕ ↦ secondAbelPrintedA 1 (ℓ : ℂ) m * secondAbelB (ℓ : ℂ) (m + 1))
      atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  let b : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k * Real.gammaChoose (2 * (k : ℝ) + 2 * ℓ) (k : ℝ)
  have hre_eq : ∀ m : ℕ, 1 ≤ m →
      (secondAbelPrintedA 1 (ℓ : ℂ) m * secondAbelB (ℓ : ℂ) (m + 1)).re = ℓ * b (m + 1) := by
    intro m hm
    rw [secondAbelPrintedA_one_of_pos hℓ hm, secondAbelB_apply]
    have hcast : (ℓ : ℂ) * ((1 / 2 : ℂ) ^ (m + 1) *
          gammaChoose (2 * ((m + 1 : ℕ) : ℂ) + 2 * (ℓ : ℂ)) ((m + 1 : ℕ) : ℂ)) =
        ((ℓ * b (m + 1) : ℝ) : ℂ) := by
      have hg := gammaChoose_ofReal (2 * ((m + 1 : ℕ) : ℝ) + 2 * ℓ) ((m + 1 : ℕ) : ℝ)
      simp only [b]; push_cast at hg ⊢; rw [hg]
    rw [hcast, Complex.ofReal_re]
  have hre : Tendsto (fun m : ℕ ↦ (secondAbelPrintedA 1 (ℓ : ℂ) m *
      secondAbelB (ℓ : ℂ) (m + 1)).re) atTop (𝓝 L.re) :=
    (Complex.continuous_re.tendsto L).comp hL
  have hdiff : Tendsto (fun m : ℕ ↦
      (secondAbelPrintedA 1 (ℓ : ℂ) (m + 1) * secondAbelB (ℓ : ℂ) (m + 2)).re -
        (secondAbelPrintedA 1 (ℓ : ℂ) m * secondAbelB (ℓ : ℂ) (m + 1)).re) atTop (𝓝 0) := by
    have hshift : Tendsto (fun m : ℕ ↦ (secondAbelPrintedA 1 (ℓ : ℂ) (m + 1) *
        secondAbelB (ℓ : ℂ) (m + 2)).re) atTop (𝓝 L.re) :=
      hre.comp (tendsto_add_atTop_nat 1)
    simpa only [sub_self] using hshift.sub hre
  have hbound : ∀ᶠ m : ℕ in atTop, ℓ / 2 ≤
      (secondAbelPrintedA 1 (ℓ : ℂ) (m + 1) * secondAbelB (ℓ : ℂ) (m + 2)).re -
        (secondAbelPrintedA 1 (ℓ : ℂ) m * secondAbelB (ℓ : ℂ) (m + 1)).re := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [hre_eq (m + 1) (by omega), hre_eq m hm]
    have hb_ge : 1 ≤ b (m + 1) := real_secondAbelB_ge_one ℓ hℓ (Nat.succ_pos m)
    have hsucc := real_secondAbelB_succ ℓ hℓ (m + 1)
    have hden_pos : 0 < (((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 2 * ℓ + 1) := by positivity
    have hratio : 3 / 2 ≤ ((((m + 1 : ℕ) : ℝ) + ℓ + 1) *
        (2 * ((m + 1 : ℕ) : ℝ) + 2 * ℓ + 1)) /
          ((((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 2 * ℓ + 1)) := by
      rw [le_div_iff₀ hden_pos]
      have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      nlinarith
    have hbdiff : 1 / 2 ≤ b (m + 2) - b (m + 1) := by nlinarith
    nlinarith
  linarith [ge_of_tendsto hdiff hbound]

/-- **Section 5 second-ansatz boundary-limit counterexample**: for the printed `A_k` of
`main.tex` (line 453), `A_m B_{m + 1}` fails to converge at
`(n, ℓ) = (1, 1)` (used for lines 458–465) and at `(n, ℓ) = (1, 1 / 4)` (`‖ℓ‖ < 1 / 2`). -/
theorem erratum_secondAbel_ansatz_not_tendsto :
    (¬ ∃ L : ℂ, Tendsto (fun m : ℕ ↦ secondAbelPrintedA 1 1 m * secondAbelB 1 (m + 1))
        atTop (𝓝 L)) ∧
      ‖(1 / 4 : ℂ)‖ < 1 / 2 ∧
      (¬ ∃ L : ℂ, Tendsto (fun m : ℕ ↦ secondAbelPrintedA 1 (1 / 4) m *
        secondAbelB (1 / 4) (m + 1)) atTop (𝓝 L)) := by
  refine ⟨?_, by norm_num, ?_⟩
  · simpa using secondAbelPrinted_not_tendsto_of_pos (ℓ := (1 : ℝ)) (by norm_num)
  · simpa using secondAbelPrinted_not_tendsto_of_pos (ℓ := (1 / 4 : ℝ)) (by norm_num)

/-- At `ℓ = 1`, `secondAbelRepairedA n 1 k = (-1)^k * (n.choose (k + 1))`. -/
theorem secondAbelRepairedA_one (n k : ℕ) :
    secondAbelRepairedA n 1 k = (-1 : ℂ) ^ k * (n.choose (k + 1) : ℂ) := by
  rw [secondAbelRepairedA_apply,
    show (1 : ℂ) + (n : ℂ) = ((n + 1 : ℕ) : ℂ) by push_cast; ring,
    show (k : ℂ) + 1 + 1 = ((k + 2 : ℕ) : ℂ) by push_cast; ring, gammaChoose_natCast]
  have hcast : ((n + 1 : ℕ) : ℂ) * (n.choose (k + 1) : ℂ) =
      ((n + 1).choose (k + 2) : ℂ) * ((k + 2 : ℕ) : ℂ) := by
    exact_mod_cast succ_mul_choose_eq' n (k + 1)
  rw [div_eq_iff (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))]
  linear_combination -(-1 : ℂ) ^ k * hcast

/-- At `ℓ = 1`, `∇ (secondAbelRepairedA n 1) (k + 1) = (-1)^(k + 1) * ((n + 1).choose (k + 2))`. -/
theorem nablaDiff_secondAbelRepairedA_one_succ (n k : ℕ) :
    nablaDiff (secondAbelRepairedA n 1) (k + 1) =
      (-1 : ℂ) ^ (k + 1) * ((n + 1).choose (k + 2) : ℂ) := by
  rw [nablaDiff_succ, secondAbelRepairedA_one, secondAbelRepairedA_one,
    Nat.choose_succ_succ n (k + 1), Nat.cast_add, pow_succ]; ring

/-- At `ℓ = 1`, `Δ̇ (secondAbelB 1) k` in rational-function factored form. -/
theorem dotDeltaDiff_secondAbelB_one (k : ℕ) :
    dotDeltaDiff (secondAbelB 1) k =
      -2 * (1 / 2 : ℂ) ^ k * ((2 * k).choose k : ℂ) *
        (((2 * (k : ℂ) + 1) * ((k : ℂ) ^ 2 + 3 * (k : ℂ) + 3)) /
          (((k : ℂ) + 1) * ((k : ℂ) + 2) * ((k : ℂ) + 3))) := by
  rw [dotDeltaDiff_apply, secondAbelB_apply, secondAbelB_apply,
    show 2 * (k : ℂ) + 2 * 1 = ((2 * k + 2 : ℕ) : ℂ) by push_cast; ring,
    show 2 * ((k + 1 : ℕ) : ℂ) + 2 * 1 = ((2 * (k + 1) + 2 : ℕ) : ℂ) by push_cast; ring,
    gammaChoose_natCast, gammaChoose_natCast]
  have hc1 : (((k + 2 : ℕ) : ℂ) * ((2 * k + 2).choose k : ℂ)) =
      2 * ((2 * k + 1 : ℕ) : ℂ) * ((2 * k).choose k : ℂ) := by
    exact_mod_cast Nat.add_two_mul_choose_two_mul_add_two k
  have hc2 : (((k + 3 : ℕ) : ℂ) * ((2 * (k + 1) + 2).choose (k + 1) : ℂ)) =
      2 * ((2 * (k + 1) + 1 : ℕ) : ℂ) * ((2 * (k + 1)).choose (k + 1) : ℂ) := by
    exact_mod_cast Nat.add_two_mul_choose_two_mul_add_two (k + 1)
  have hcb : (((k + 1 : ℕ) : ℂ) * ((2 * (k + 1)).choose (k + 1) : ℂ)) =
      2 * ((2 * k + 1 : ℕ) : ℂ) * ((2 * k).choose k : ℂ) := by
    have hnat : (2 * k + 2).choose (k + 1) * (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
      have ha := succ_mul_choose_eq' (2 * k) k
      have hb := succ_mul_choose_eq' (2 * k + 1) k
      have hsym : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
        rw [← Nat.choose_symm (by omega : k ≤ 2 * k + 1), show 2 * k + 1 - k = k + 1 by omega]
      rw [hsym] at ha
      refine Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) ?_
      calc (2 * k + 2).choose (k + 1) * (k + 1) * (k + 1)
          = (2 * k + 2) * ((2 * k + 1).choose k * (k + 1)) := by rw [← hb]; ring
        _ = (2 * k + 2) * ((2 * k + 1) * (2 * k).choose k) := by rw [← ha]
        _ = 2 * (2 * k + 1) * (2 * k).choose k * (k + 1) := by ring
    have hcast : (((2 * k + 2).choose (k + 1) * (k + 1) : ℕ) : ℂ) =
        ((2 * (2 * k + 1) * (2 * k).choose k : ℕ) : ℂ) := by exact_mod_cast hnat
    push_cast at hcast ⊢; linear_combination hcast
  have hk1 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hk2 : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + 1)
  have hk3 : (k : ℂ) + 3 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + 2)
  have hb1 : ((2 * k + 2).choose k : ℂ) =
      2 * (2 * (k : ℂ) + 1) * ((2 * k).choose k : ℂ) / ((k : ℂ) + 2) := by
    rw [eq_div_iff hk2]; push_cast at hc1; linear_combination hc1
  have hb2 : ((2 * (k + 1)).choose (k + 1) : ℂ) =
      2 * (2 * (k : ℂ) + 1) * ((2 * k).choose k : ℂ) / ((k : ℂ) + 1) := by
    rw [eq_div_iff hk1]; push_cast at hcb; linear_combination hcb
  have hb3 : ((2 * (k + 1) + 2).choose (k + 1) : ℂ) =
      2 * (2 * (k : ℂ) + 3) * ((2 * (k + 1)).choose (k + 1) : ℂ) / ((k : ℂ) + 3) := by
    rw [eq_div_iff hk3]; push_cast at hc2; linear_combination hc2
  rw [hb3, hb2, hb1, pow_succ]; field_simp [hk1, hk2, hk3]; ring

private lemma abel_knuthOldSum_second_complex (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (-1 / 2 : ℂ) ^ k * ((2 * k).choose k : ℂ) * (n.choose k : ℂ) *
          (((2 * (k : ℂ) + 1) * ((k : ℂ) ^ 2 + 3 * (k : ℂ) + 3) * ((n : ℂ) - (k : ℂ))) /
            (((k : ℂ) + 1) ^ 2 * ((k : ℂ) + 2) * ((k : ℂ) + 3))) =
      if Even n then
        1 / 2 - ((n.choose (n / 2) : ℂ) * ((n : ℂ) + 1)) / ((2 : ℂ) ^ n * ((n : ℂ) + 2))
      else 1 / 2 := by
  have habel := (modifiedAbel_tsum_of_eventually_zero (A := secondAbelRepairedA n 1)
    (B := secondAbelB 1) (N := n)
    (fun i hi ↦ secondAbelRepairedA_eq_zero_of_le n 1 (Nat.le_of_lt hi))).2.2
  rw [tsum_eq_sum (s := range n) fun i hi ↦ by
      rw [mem_range, not_lt] at hi
      rw [nablaDiff_secondAbelRepairedA_one_succ,
        Nat.choose_eq_zero_of_lt (by omega : n + 1 < i + 2), Nat.cast_zero, mul_zero, mul_zero],
    tsum_eq_sum (s := range n) fun i hi ↦ by
      rw [mem_range, not_lt] at hi
      rw [secondAbelRepairedA_eq_zero_of_le n 1 (by omega : n ≤ i + 1), zero_mul]] at habel
  have h1_reg : ∀ m : ℕ, 2 * (1 : ℂ) + 1 ≠ -(m : ℂ) := fun m hm ↦ by
    have hre := congrArg Complex.re hm; norm_num at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hprop := prop1_knuthOldSum_gammaChoose n (ℓ := 1) h1_reg
  have hprop_split :
      (∑ k ∈ range (n + 1),
          (-1 / 2 : ℂ) ^ k * gammaChoose ((n : ℂ) + 1) ((k : ℂ) + 1) *
            gammaChoose (2 * (k : ℂ) + 2 * 1) (k : ℂ)) =
        (∑ i ∈ range n, secondAbelB 1 (i + 1) * nablaDiff (secondAbelRepairedA n 1) (i + 1)) +
          ((n : ℂ) + 1) := by
    rw [sum_range_succ']
    have h0 : (-1 / 2 : ℂ) ^ 0 * gammaChoose ((n : ℂ) + 1) ((0 : ℕ) + 1) *
        gammaChoose (2 * ((0 : ℕ) : ℂ) + 2 * 1) ((0 : ℕ) : ℂ) = (n : ℂ) + 1 := by
      rw [pow_zero, one_mul, Nat.cast_zero, zero_add, mul_zero, zero_add,
        show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; ring,
        show (2 : ℂ) * 1 = ((2 : ℕ) : ℂ) by norm_num,
        show (1 : ℂ) = ((1 : ℕ) : ℂ) by norm_num, show (0 : ℂ) = ((0 : ℕ) : ℂ) by norm_num,
        gammaChoose_natCast, gammaChoose_natCast, Nat.choose_one_right,
        Nat.choose_zero_right]; push_cast; ring
    rw [h0]; congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    rw [secondAbelB_apply, nablaDiff_secondAbelRepairedA_one_succ,
      show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; ring,
      show ((i + 1 : ℕ) : ℂ) + 1 = ((i + 2 : ℕ) : ℂ) by push_cast; ring,
      gammaChoose_natCast,
      show (-1 / 2 : ℂ) ^ (i + 1) = (-1 : ℂ) ^ (i + 1) * (1 / 2 : ℂ) ^ (i + 1) by
        rw [← mul_pow]; norm_num]; ring
  have hA0 : secondAbelRepairedA n 1 0 = (n : ℂ) := by
    rw [secondAbelRepairedA_one, pow_zero, one_mul, Nat.choose_one_right]
  have hB0 : secondAbelB 1 0 = 1 := by
    rw [secondAbelB_apply, pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_add,
      show (2 : ℂ) * 1 = ((2 : ℕ) : ℂ) by norm_num, show (0 : ℂ) = ((0 : ℕ) : ℂ) by norm_num,
      gammaChoose_natCast]; norm_num
  have hB1 : secondAbelB 1 1 = 2 := by
    rw [secondAbelB_apply, pow_one, Nat.cast_one,
      show (2 : ℂ) * 1 + 2 * 1 = ((4 : ℕ) : ℂ) by norm_num,
      show (1 : ℂ) = ((1 : ℕ) : ℂ) by norm_num, gammaChoose_natCast]; norm_num [Nat.choose]
  have hrhs_full :
      (∑ k ∈ range (n + 1), secondAbelRepairedA n 1 k * dotDeltaDiff (secondAbelB 1) k) =
        (if Even n then gammaChoose ((n : ℂ) + 1) ((n / 2 : ℕ) : ℂ) / (2 : ℂ) ^ n else 0) -
          1 := by
    rw [sum_range_succ' (fun k ↦ secondAbelRepairedA n 1 k * dotDeltaDiff (secondAbelB 1) k),
      dotDeltaDiff_apply, hA0, hB0, hB1]
    rw [hprop_split] at hprop; rw [hA0, hB1] at habel
    linear_combination hprop - habel
  have hterm :
      (∑ k ∈ range (n + 1), secondAbelRepairedA n 1 k * dotDeltaDiff (secondAbelB 1) k) =
        -2 * ∑ k ∈ range (n + 1),
          (-1 / 2 : ℂ) ^ k * ((2 * k).choose k : ℂ) * (n.choose k : ℂ) *
            (((2 * (k : ℂ) + 1) * ((k : ℂ) ^ 2 + 3 * (k : ℂ) + 3) * ((n : ℂ) - (k : ℂ))) /
              (((k : ℂ) + 1) ^ 2 * ((k : ℂ) + 2) * ((k : ℂ) + 3))) := by
    rw [mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [secondAbelRepairedA_one, dotDeltaDiff_secondAbelB_one,
      show (-1 / 2 : ℂ) ^ k = (-1 : ℂ) ^ k * (1 / 2 : ℂ) ^ k by rw [← mul_pow]; norm_num]
    have hch : (n.choose (k + 1) : ℂ) * ((k : ℂ) + 1) = (n.choose k : ℂ) * ((n : ℂ) - (k : ℂ)) := by
      have hcast : (n.choose (k + 1) : ℂ) * ((k + 1 : ℕ) : ℂ) =
          (n.choose k : ℂ) * ((n - k : ℕ) : ℂ) := by exact_mod_cast Nat.choose_succ_right_eq n k
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hkn] at hcast; exact hcast
    have hk1 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hk2 : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + 1)
    have hk3 : (k : ℂ) + 3 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + 2)
    rw [(eq_div_iff hk1).2 hch]; field_simp [hk1, hk2, hk3]
  rw [hterm] at hrhs_full
  have hsol :
      (∑ k ∈ range (n + 1),
          (-1 / 2 : ℂ) ^ k * ((2 * k).choose k : ℂ) * (n.choose k : ℂ) *
            (((2 * (k : ℂ) + 1) * ((k : ℂ) ^ 2 + 3 * (k : ℂ) + 3) * ((n : ℂ) - (k : ℂ))) /
              (((k : ℂ) + 1) ^ 2 * ((k : ℂ) + 2) * ((k : ℂ) + 3)))) =
        1 / 2 - (if Even n then
          gammaChoose ((n : ℂ) + 1) ((n / 2 : ℕ) : ℂ) / (2 : ℂ) ^ n else 0) / 2 := by
    linear_combination -(1 / 2 : ℂ) * hrhs_full
  rw [hsol]
  split_ifs with hev
  · obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp hev
    rw [Nat.mul_div_right m two_pos,
      show ((2 * m : ℕ) : ℂ) + 1 = ((2 * m + 1 : ℕ) : ℂ) by push_cast; ring,
      gammaChoose_natCast]
    have hnat : (2 * m + 1) * (2 * m).choose m = (2 * m + 1).choose m * (m + 1) := by
      have ha := succ_mul_choose_eq' (2 * m) m
      have hb : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
        rw [← Nat.choose_symm (by omega : m ≤ 2 * m + 1), show 2 * m + 1 - m = m + 1 by omega]
      rwa [hb] at ha
    have hcast : ((2 * m + 1 : ℕ) : ℂ) * ((2 * m).choose m : ℂ) =
        ((2 * m + 1).choose m : ℂ) * ((m + 1 : ℕ) : ℂ) := by exact_mod_cast hnat
    have h2pow : (2 : ℂ) ^ (2 * m) ≠ 0 := pow_ne_zero (2 * m) two_ne_zero
    have hm2 : ((2 * m : ℕ) : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * m + 1)
    have hch_eq : ((2 * m + 1).choose m : ℂ) =
        2 * ((2 * m).choose m : ℂ) * (((2 * m : ℕ) : ℂ) + 1) / (((2 * m : ℕ) : ℂ) + 2) := by
      rw [eq_div_iff hm2]; push_cast at hcast ⊢; linear_combination -2 * hcast
    rw [hch_eq]; field_simp [h2pow, hm2]; push_cast; ring
  · ring

/-- **Second Section 5 Reed Dawson-like identity** (`main.tex`,
lines 458–466): over any characteristic-zero field `K` (including `ℚ`) and for all `n : ℕ`,
`∑_{k=0}^n (-1 / 2)^k * (2k choose k) * (n choose k) * (2k + 1)(k^2 + 3k + 3)(n - k)` divided by
`(k + 1)^2 (k + 2)(k + 3)` equals `1 / 2 - (n choose (n / 2)) * (n + 1) / (2^n * (n + 2))` when
`n` is even and `1 / 2` when `n` is odd. -/
theorem abel_knuthOldSum_second {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (-1 / 2 : K) ^ k * ((2 * k).choose k : K) * (n.choose k : K) *
          (((2 * (k : K) + 1) * ((k : K) ^ 2 + 3 * (k : K) + 3) * ((n : K) - (k : K))) /
            (((k : K) + 1) ^ 2 * ((k : K) + 2) * ((k : K) + 3))) =
      if Even n then
        1 / 2 - ((n.choose (n / 2) : K) * ((n : K) + 1)) / ((2 : K) ^ n * ((n : K) + 2))
      else 1 / 2 := by
  have hQ :
      (∑ k ∈ range (n + 1),
          (-1 / 2 : ℚ) ^ k * ((2 * k).choose k : ℚ) * (n.choose k : ℚ) *
            (((2 * (k : ℚ) + 1) * ((k : ℚ) ^ 2 + 3 * (k : ℚ) + 3) * ((n : ℚ) - (k : ℚ))) /
              (((k : ℚ) + 1) ^ 2 * ((k : ℚ) + 2) * ((k : ℚ) + 3)))) =
        if Even n then
          1 / 2 - ((n.choose (n / 2) : ℚ) * ((n : ℚ) + 1)) / ((2 : ℚ) ^ n * ((n : ℚ) + 2))
        else 1 / 2 := by
    apply Rat.cast_injective (α := ℂ)
    have hC := abel_knuthOldSum_second_complex n
    push_cast; split_ifs at hC ⊢ <;> simpa using hC
  have hK := congrArg (Rat.cast (K := K)) hQ
  push_cast at hK; split_ifs at hK ⊢ <;> simpa using hK

/-! ### 4. Concrete Joint Evaluation Witnesses -/

/-- Concrete joint evaluation witness for Section 5:
1. `‖(1 / 4 : ℂ)‖ < 1 / 2` and `abel_knuthOldSum_first` at `(n, ℓ) = (2, 1 / 4)` equals `-9 / 8`;
2. `abel_knuthOldSum_second` over `ℚ` equals `1 / 8` at `n = 2` and `1 / 2` at `n = 3`. -/
theorem abel_knuthOldSum_witness :
    ‖(1 / 4 : ℂ)‖ < 1 / 2 ∧
      (∑ k ∈ range (2 + 1),
          (-1 / 2 : ℂ) ^ k * gammaChoose ((2 : ℂ) + 1 / 4) ((k : ℂ) + 1 / 4) *
            gammaChoose (2 * (k : ℂ) + 2 * (1 / 4)) (k : ℂ) *
            (((k : ℂ) * ((2 : ℂ) - (k : ℂ))) / ((k : ℂ) + 2 * (1 / 4) + 1))) = -9 / 8 ∧
      (∑ k ∈ range (2 + 1),
          (-1 / 2 : ℚ) ^ k * ((2 * k).choose k : ℚ) * (Nat.choose 2 k : ℚ) *
            (((2 * (k : ℚ) + 1) * ((k : ℚ) ^ 2 + 3 * (k : ℚ) + 3) * ((2 : ℚ) - (k : ℚ))) /
              (((k : ℚ) + 1) ^ 2 * ((k : ℚ) + 2) * ((k : ℚ) + 3)))) = 1 / 8 ∧
      (∑ k ∈ range (3 + 1),
          (-1 / 2 : ℚ) ^ k * ((2 * k).choose k : ℚ) * (Nat.choose 3 k : ℚ) *
            (((2 * (k : ℚ) + 1) * ((k : ℚ) ^ 2 + 3 * (k : ℚ) + 3) * ((3 : ℚ) - (k : ℚ))) /
              (((k : ℚ) + 1) ^ 2 * ((k : ℚ) + 2) * ((k : ℚ) + 3)))) = 1 / 2 := by
  have hnorm : ‖(1 / 4 : ℂ)‖ < 1 / 2 := by norm_num
  refine ⟨hnorm, ?_, ?_, ?_⟩
  · have h1 := abel_knuthOldSum_first_of_norm_lt 2 hnorm
    rw [Nat.cast_ofNat] at h1
    have hreg : ∀ m : ℕ, ((2 : ℂ) + 1 / 4) + 1 ≠ -(m : ℂ) := fun m hm ↦ by
      have hre := congrArg Complex.re hm; norm_num at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [h1, ite_eq_left_iff.mpr fun h ↦ (h (by decide)).elim, show (2 / 2 : ℕ) = 1 by decide,
      gammaChoose_natCast_right_eq_ringChoose hreg 1, Ring.choose_one_right]; norm_num
  · have h2 := abel_knuthOldSum_second (K := ℚ) 2
    rw [ite_eq_left_iff.mpr fun h ↦ (h (by decide)).elim, show (2 / 2 : ℕ) = 1 by decide,
      show Nat.choose 2 1 = 2 by decide] at h2
    norm_num at h2 ⊢; exact h2
  · have h3 := abel_knuthOldSum_second (K := ℚ) 3
    rw [ite_eq_right_iff.mpr fun h ↦ ((by decide : ¬Even 3) h).elim] at h3
    norm_num at h3 ⊢; exact h3

end Papers.arxiv_2205_05905
