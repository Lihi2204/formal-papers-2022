module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gamaliel Cerda-Morales, "Third-order
   $k$-Jacobsthal matrix sequence: Another way of demonstrating their properties",
   arXiv:2202.03615 (v1), https://arxiv.org/abs/2202.03615. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03615.MatrixSequences
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Negative-Index Properties of Third-Order $k$-Jacobsthal Matrix Sequences

This module formalizes Section 3 ("Matrix sequence properties for negative indices") of Gamaliel
Cerda-Morales, *"Third-order $k$-Jacobsthal matrix sequence: Another way of demonstrating their
properties"* (`arXiv:2202.03615v1`), together with source discrepancy counterexamples and an
intended-domain joint consistency benchmark, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2202_03615.kJacobsthalMatrixSeq_one_zpow_neg_one`,
  `kJacobsthalMatrixSeq_one_zpow_neg_two`, `kJacobsthal_neg_natCast`: explicit inverse powers
  $(\mathrm{M}_{k,1}^{(3)})^{-1}$ and $(\mathrm{M}_{k,1}^{(3)})^{-2}$ and the negative-index
  scalar backward recurrence for $J_{-n}^{(3)}(k)$.
* `Papers.arxiv_2202_03615.kJacobsthalMatrix_eq_entryMatrix`,
  `kJacobsthalMatrix_neg_natCast_eq_entryMatrix`, `kJacobsthalAux_neg_natCast`,
  `kJacobsthalMatrix_neg_natCast_pow_chain`, `kJacobsthalEntryMatrix_neg_natCast_eq_inv_pow`:
  entrywise representation and inverse power identities for $\mathrm{J}_{-n}(k)$.
* `Papers.arxiv_2202_03615.kJacobsthalAux_two_neg_three_ne_printed_rec`,
  `not_exists_aux_satisfying_printed_rec_and_inv_at_two`: counterexamples at $k = 2$ witnessing
  the typographical discrepancy in the printed auxiliary clause of the first theorem of Section 3.
* `Papers.arxiv_2202_03615.kJacobsthal_complex_binet`,
  `kJacobsthal_neg_natCast_complex_binet`, `kJacobsthal_neg_natCast_cubeRootOmega_binet`:
  two-sided and negative-index complex Binet formulas for $J_m^{(3)}(k)$ and $J_{-n}^{(3)}(k)$.
* `Papers.arxiv_2202_03615.kJacobsthalLucas_eq_linear_comb_kJacobsthal`,
  `kJacobsthalLucas_neg_natCast_eq_kJacobsthal`: two-sided and negative-index linear expressions
  of $j_m^{(3)}(k)$ in terms of $J_{m+1}^{(3)}(k)$, $J_m^{(3)}(k)$, and $J_{m-1}^{(3)}(k)$.
* `Papers.arxiv_2202_03615.kJacobsthalLucasEntryMatrix_eq_linear_comb`,
  `kJacobsthalLucasMatrix_eq_entryMatrix`, `kJacobsthalLucasAux_neg_natCast`,
  `kJacobsthalLucasMatrix_eq_zero_mul_zpow`, `kJacobsthalLucasMatrix_eq_zpow_mul_zero`,
  `kJacobsthalLucasMatrix_neg_natCast_eq_zpow_mul_and_comm`, `isUnit_det_kJacobsthalLucasMatrix`,
  `kJacobsthalLucasMatrix_natCast_mul_inv_formula`, `kJacobsthalLucasMatrix_natCast_inv`:
  generating-matrix factorizations and inverse identity for $\mathrm{j}_{-n}(k)$ and
  $(\mathrm{j}_n(k))^{-1}$.
* `Papers.arxiv_2202_03615.kJacobsthalMatrix_zpow_add`, `kJacobsthalMatrix_mul_comm`,
  `kJacobsthalLucasMatrix_add_eq_mul`, `kJacobsthalMatrix_mul_kJacobsthalLucasMatrix_comm`,
  `kJacobsthalLucasMatrix_mul_comm`: two-sided addition and commutativity laws across all integer
  indices $m, n \in \mathbb{Z}$.
* `Papers.arxiv_2202_03615.classical_k_two_benchmark`: joint witness at $k = 2$, $n = 2$
  verifying all standing hypotheses and concrete matrix/scalar evaluations.

## Source correspondence

* Section 3, preliminary negative-index formulas (`main.tex` lines 480–496):
  `kJacobsthalMatrixSeq_one_zpow_neg_one`, `kJacobsthalMatrixSeq_one_zpow_neg_two`,
  `kJacobsthal_neg_natCast`.
* Section 3, Theorem 3.1 (`main.tex` lines 498–511, repaired auxiliary definition on line 535):
  `kJacobsthalMatrix_eq_entryMatrix`, `kJacobsthalMatrix_neg_natCast_eq_entryMatrix`,
  `kJacobsthalAux_neg_natCast`, `kJacobsthalMatrix_neg_natCast_pow_chain`,
  `kJacobsthalEntryMatrix_neg_natCast_eq_inv_pow`,
  `kJacobsthalAux_two_neg_three_ne_printed_rec`,
  `not_exists_aux_satisfying_printed_rec_and_inv_at_two`.
* Section 3, Theorem 3.2 (`main.tex` lines 602–617):
  `kJacobsthal_complex_binet`, `kJacobsthal_neg_natCast_complex_binet`,
  `kJacobsthal_neg_natCast_cubeRootOmega_binet`.
* Section 3, Theorem 3.3 (`main.tex` lines 621–635):
  `kJacobsthalLucas_eq_linear_comb_kJacobsthal`, `kJacobsthalLucas_neg_natCast_eq_kJacobsthal`.
* Section 3, preliminary $\mathrm{j}_{-n}(k)$ definition and Theorem 3.4 (`main.tex` lines
  637–708), together with two-sided commutative matrix properties (Abstract and Section 3):
  `kJacobsthalLucasAux_neg_natCast`, `kJacobsthalLucasEntryMatrix_eq_linear_comb`,
  `kJacobsthalLucasMatrix_eq_entryMatrix`, `kJacobsthalLucasMatrix_eq_zero_mul_zpow`,
  `kJacobsthalLucasMatrix_eq_zpow_mul_zero`,
  `kJacobsthalLucasMatrix_neg_natCast_eq_zpow_mul_and_comm`, `isUnit_det_kJacobsthalLucasMatrix`,
  `kJacobsthalLucasMatrix_natCast_mul_inv_formula`, `kJacobsthalLucasMatrix_natCast_inv`,
  `kJacobsthalMatrix_zpow_add`, `kJacobsthalMatrix_mul_comm`,
  `kJacobsthalLucasMatrix_add_eq_mul`, `kJacobsthalMatrix_mul_kJacobsthalLucasMatrix_comm`,
  `kJacobsthalLucasMatrix_mul_comm`.
* Section 3 intended-domain non-vacuity check ($k = 2$, $n = 2$): `classical_k_two_benchmark`.

## Formalization Notes

* In `arXiv:2202.03615v1`, Section 3, Theorem 3.1 (`main.tex` line 510), the auxiliary clause is
  printed with $T$ in place of $J$ on the right-hand side as
  $T_{-n}^{(3)}(k) = (k - 1) T_{-(n-1)}^{(3)}(k) + k J_{-n}^{(3)}(k)$, whereas the proof
  immediately below (`main.tex` lines 523–526 and line 535) uses the intended non-recursive
  definition $T_{-n}^{(3)}(k) = (k - 1) J_{-(n-1)}^{(3)}(k) + k J_{-n}^{(3)}(k)$. At $k = 2 > 0$,
  `kJacobsthalAux_two_neg_three_ne_printed_rec` shows that $T_{-3}^{(3)}(2) = 0 \ne \frac{1}{2}$,
  and `not_exists_aux_satisfying_printed_rec_and_inv_at_two` shows that no sequence $T : \mathbb{Z}
  \to \mathbb{R}$ can simultaneously satisfy the printed recurrence for $m \ge 1$ and the displayed
  entrywise formula for $\mathrm{J}_{-1}(2)$.
-/

public section

namespace Papers.arxiv_2202_03615

/-! ### Private two-sided induction and $3 \times 3$ matrix helpers -/

private lemma nat_ind3 {P : ℕ → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (hstep : ∀ n, P n → P (n + 1) → P (n + 2) → P (n + 3)) : ∀ n, P n
  | 0 => h0
  | 1 => h1
  | 2 => h2
  | n + 3 =>
    hstep n (nat_ind3 h0 h1 h2 hstep n) (nat_ind3 h0 h1 h2 hstep (n + 1))
      (nat_ind3 h0 h1 h2 hstep (n + 2))

private lemma int_rec3_eq {F : Type*} [Field F] {a b c : F} (hc : c ≠ 0) {f g : ℤ → F}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2)
    (hf : ∀ m : ℤ, f (m + 3) = a * f (m + 2) + b * f (m + 1) + c * f m)
    (hg : ∀ m : ℤ, g (m + 3) = a * g (m + 2) + b * g (m + 1) + c * g m) (m : ℤ) :
    f m = g m := by
  suffices hd : ∀ z : ℤ, f z - g z = 0 from sub_eq_zero.mp (hd m)
  have hrec : ∀ z : ℤ,
      f (z + 3) - g (z + 3) =
        a * (f (z + 2) - g (z + 2)) + b * (f (z + 1) - g (z + 1)) + c * (f z - g z) := by
    intro z; rw [hf z, hg z]; ring
  have hnat : ∀ n : ℕ, f (n : ℤ) - g (n : ℤ) = 0 := by
    refine nat_ind3 (by simpa using sub_eq_zero.mpr h0) (by simpa using sub_eq_zero.mpr h1)
      (by simpa using sub_eq_zero.mpr h2) (fun n ih0 ih1 ih2 => ?_)
    have hn3 : ((n + 3 : ℕ) : ℤ) = (n : ℤ) + 3 := by push_cast; ring
    have hn2 : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
    have hn1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
    rw [hn3, hrec (n : ℤ), ← hn2, ← hn1, ih0, ih1, ih2]; ring
  have hneg : ∀ n : ℕ,
      f (-(n : ℤ)) - g (-(n : ℤ)) = 0 ∧
        f (-(n : ℤ) + 1) - g (-(n : ℤ) + 1) = 0 ∧
        f (-(n : ℤ) + 2) - g (-(n : ℤ) + 2) = 0 := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simpa using hnat 0, by simpa using hnat 1, by simpa using hnat 2⟩
    | succ n ih =>
      rcases ih with ⟨ih0, ih1, ih2⟩
      have hs1 : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by push_cast; ring
      have hs2 : -((n + 1 : ℕ) : ℤ) + 2 = -(n : ℤ) + 1 := by push_cast; ring
      have hs3 : -((n + 1 : ℕ) : ℤ) + 3 = -(n : ℤ) + 2 := by push_cast; ring
      refine ⟨?_, by rwa [hs1], by rwa [hs2]⟩
      have hstep := hrec (-((n + 1 : ℕ) : ℤ))
      rw [hs3, hs2, hs1, ih2, ih1, ih0] at hstep
      have hmul : c * (f (-((n + 1 : ℕ) : ℤ)) - g (-((n + 1 : ℕ) : ℤ))) = 0 := by
        linear_combination -hstep
      exact (mul_eq_zero.mp hmul).resolve_left hc
  intro z
  rcases z with n | n
  · exact hnat n
  · exact (hneg (n + 1)).1

private lemma matrix_fin3_eq_iff (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    A = B ↔
      A 0 0 = B 0 0 ∧ A 0 1 = B 0 1 ∧ A 0 2 = B 0 2 ∧
      A 1 0 = B 1 0 ∧ A 1 1 = B 1 1 ∧ A 1 2 = B 1 2 ∧
      A 2 0 = B 2 0 ∧ A 2 1 = B 2 1 ∧ A 2 2 = B 2 2 := by
  refine ⟨fun h => ?_, fun ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ => ?_⟩
  · subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · ext i j; fin_cases i <;> fin_cases j <;> assumption

/-! ### Preliminary negative-index matrix powers and backward recurrence -/

/-- Explicit $3 \times 3$ matrix formula for $(\mathrm{M}_{k,1}^{(3)})^{-1}$ as an integer power
when $0 < k$. -/
theorem kJacobsthalMatrixSeq_one_zpow_neg_one {k : ℝ} (hk : 0 < k) :
    (kJacobsthalMatrixSeq k 1) ^ (-1 : ℤ) =
      Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1 / k, (1 - k) / k, (1 - k) / k]] := by
  rw [Matrix.zpow_neg_one, kJacobsthalMatrixSeq_one_inv hk]

/-- Explicit $3 \times 3$ matrix formula for $(\mathrm{M}_{k,1}^{(3)})^{-2}$ when $0 < k$. -/
theorem kJacobsthalMatrixSeq_one_zpow_neg_two {k : ℝ} (hk : 0 < k) :
    (kJacobsthalMatrixSeq k 1) ^ (-2 : ℤ) = Matrix.of ![![0, 0, 1],
      ![1 / k, (1 - k) / k, (1 - k) / k],
      ![(1 - k) / k ^ 2, (1 - k + k ^ 2) / k ^ 2, (1 - k) / k ^ 2]] := by
  change (kJacobsthalMatrixSeq k 1) ^ (-((2 : ℕ) : ℤ)) = _
  rw [Matrix.zpow_neg_natCast, ← Matrix.inv_pow', kJacobsthalMatrixSeq_one_inv_sq hk]

/-- Backward recurrence for negative-indexed third-order $k$-Jacobsthal numbers $J_{-n}^{(3)}(k)$
when $0 < k$. -/
theorem kJacobsthal_neg_natCast {k : ℝ} (hk : 0 < k) (n : ℕ) :
    kJacobsthal k (-(n : ℤ)) =
      ((1 - k) / k) * kJacobsthal k (-((n : ℤ) - 1)) +
        ((1 - k) / k) * kJacobsthal k (-((n : ℤ) - 2)) +
        (1 / k) * kJacobsthal k (-((n : ℤ) - 3)) := by
  have h1 : -((n : ℤ) - 1) = -(n : ℤ) + 1 := by ring
  have h2 : -((n : ℤ) - 2) = -(n : ℤ) + 2 := by ring
  have h3 : -((n : ℤ) - 3) = -(n : ℤ) + 3 := by ring
  rw [h1, h2, h3]
  exact kJacobsthal_backward hk (-(n : ℤ))

/-! ### Entrywise representation of $\mathrm{J}_{-n}(k)$ and errata counterexamples -/

/-- For $0 < k$ and every $m \in \mathbb{Z}$, the $k$-Jacobsthal matrix $\mathrm{J}_m(k)$ coincides
with the entrywise matrix built from $J^{(3)}(k)$ and $T^{(3)}(k)$. -/
theorem kJacobsthalMatrix_eq_entryMatrix {k : ℝ} (hk : 0 < k) (m : ℤ) :
    kJacobsthalMatrix k m = kJacobsthalEntryMatrix k m := by
  have hdet : IsUnit (kJacobsthalMatrixSeq k 1).det := isUnit_det_kJacobsthalMatrixSeq_one hk
  have hinv_step : ∀ z : ℤ,
      kJacobsthalEntryMatrix k z * (kJacobsthalMatrixSeq k 1)⁻¹ =
        kJacobsthalEntryMatrix k (z - 1) := by
    intro z
    have hmul := congrArg (· * (kJacobsthalMatrixSeq k 1)⁻¹)
      (kJacobsthalEntryMatrix_mul_one hk (z - 1))
    rw [mul_assoc, Matrix.mul_nonsing_inv _ hdet, mul_one, sub_add_cancel] at hmul
    exact hmul.symm
  have hneg : ∀ n : ℕ, kJacobsthalMatrix k (-(n : ℤ)) = kJacobsthalEntryMatrix k (-(n : ℤ)) := by
    intro n
    induction n with
    | zero =>
      simpa using kJacobsthalMatrixSeq_one_pow_eq_entryMatrix hk 0
    | succ n ih =>
      have hs : -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 := by push_cast; ring
      rw [hs, kJacobsthalMatrix_def, Matrix.zpow_sub_one hdet, ← kJacobsthalMatrix_def, ih,
        hinv_step]
  rcases m with n | n
  · rw [Int.ofNat_eq_natCast, kJacobsthalMatrix_natCast,
      kJacobsthalMatrixSeq_one_pow_eq_entryMatrix hk]
  · exact hneg (n + 1)

/-- Entrywise representation of the negative-indexed $k$-Jacobsthal matrix $\mathrm{J}_{-n}(k)$
when $0 < k$. -/
theorem kJacobsthalMatrix_neg_natCast_eq_entryMatrix {k : ℝ} (hk : 0 < k) (n : ℕ) :
    kJacobsthalMatrix k (-(n : ℤ)) = kJacobsthalEntryMatrix k (-(n : ℤ)) :=
  kJacobsthalMatrix_eq_entryMatrix hk (-(n : ℤ))

/-- Explicit negative-index formula $T_{-n}^{(3)}(k) = (k - 1) J_{-(n-1)}^{(3)}(k) +
k J_{-n}^{(3)}(k)$ for the auxiliary sequence. -/
theorem kJacobsthalAux_neg_natCast (k : ℝ) (n : ℕ) :
    kJacobsthalAux k (-(n : ℤ)) =
      (k - 1) * kJacobsthal k (-((n : ℤ) - 1)) + k * kJacobsthal k (-(n : ℤ)) := by
  have hs : -(n : ℤ) + 1 = -((n : ℤ) - 1) := by ring
  rw [kJacobsthalAux_def, hs]

/-- Chain of inverse matrix power identities $\mathrm{J}_{-n}(k) = (\mathrm{M}_{k,1}^{(3)})^{-n} =
((\mathrm{M}_{k,1}^{(3)})^{-1})^n = ((\mathrm{M}_{k,1}^{(3)})^n)^{-1}$. -/
theorem kJacobsthalMatrix_neg_natCast_pow_chain (k : ℝ) (n : ℕ) :
    kJacobsthalMatrix k (-(n : ℤ)) = (kJacobsthalMatrixSeq k 1) ^ (-(n : ℤ)) ∧
      (kJacobsthalMatrixSeq k 1) ^ (-(n : ℤ)) = ((kJacobsthalMatrixSeq k 1)⁻¹) ^ n ∧
      ((kJacobsthalMatrixSeq k 1)⁻¹) ^ n = ((kJacobsthalMatrixSeq k 1) ^ n)⁻¹ := by
  refine ⟨kJacobsthalMatrix_def k (-(n : ℤ)), ?_, Matrix.inv_pow' (kJacobsthalMatrixSeq k 1) n⟩
  rw [Matrix.zpow_neg_natCast, Matrix.inv_pow']

/-- Entrywise negative-index matrix representation equated with
$((\mathrm{M}_{k,1}^{(3)})^{-1})^n$ and $((\mathrm{M}_{k,1}^{(3)})^n)^{-1}$ for $0 < k$. -/
theorem kJacobsthalEntryMatrix_neg_natCast_eq_inv_pow {k : ℝ} (hk : 0 < k) (n : ℕ) :
    kJacobsthalEntryMatrix k (-(n : ℤ)) = ((kJacobsthalMatrixSeq k 1)⁻¹) ^ n ∧
      ((kJacobsthalMatrixSeq k 1)⁻¹) ^ n = ((kJacobsthalMatrixSeq k 1) ^ n)⁻¹ := by
  refine ⟨?_, Matrix.inv_pow' (kJacobsthalMatrixSeq k 1) n⟩
  rw [← kJacobsthalMatrix_neg_natCast_eq_entryMatrix hk,
    (kJacobsthalMatrix_neg_natCast_pow_chain k n).1,
    (kJacobsthalMatrix_neg_natCast_pow_chain k n).2.1]

/-- At the genuine parameter $k = 2 > 0$, the auxiliary sequence $T^{(3)}(2)$ satisfies
$T_{-3}^{(3)}(2) = 0$, whereas $(2 - 1) T_{-2}^{(3)}(2) + 2 J_{-3}^{(3)}(2) = \frac{1}{2}$. -/
theorem kJacobsthalAux_two_neg_three_ne_printed_rec :
    kJacobsthalAux 2 (-3) ≠ (2 - 1) * kJacobsthalAux 2 (-2) + 2 * kJacobsthal 2 (-3) := by
  have h3 : (-3 : ℤ) + 1 = -2 := by norm_num
  have h2 : (-2 : ℤ) + 1 = -1 := by norm_num
  rw [kJacobsthalAux_def, kJacobsthalAux_def, h3, h2, kJacobsthal_neg_one, kJacobsthal_neg_two,
    kJacobsthal_neg_three]
  norm_num

/-- At $k = 2 > 0$, no sequence $T : \mathbb{Z} \to \mathbb{R}$ satisfies both the recurrence
$T_{-m} = (2 - 1) T_{-(m-1)} + 2 J_{-m}^{(3)}(2)$ for all $m \ge 1$ and the entrywise matrix
identity for $\mathrm{J}_{-1}(2)$. -/
theorem not_exists_aux_satisfying_printed_rec_and_inv_at_two :
    ¬ ∃ T : ℤ → ℝ,
      (∀ m : ℕ, 1 ≤ m →
        T (-(m : ℤ)) = (2 - 1) * T (-((m : ℤ) - 1)) + 2 * kJacobsthal 2 (-(m : ℤ))) ∧
      kJacobsthalMatrix 2 (-1) =
        Matrix.of ![![kJacobsthal 2 0, T (-2), 2 * kJacobsthal 2 (-1)],
          ![kJacobsthal 2 (-1), T (-3), 2 * kJacobsthal 2 (-2)],
          ![kJacobsthal 2 (-2), T (-4), 2 * kJacobsthal 2 (-3)]] := by
  rintro ⟨T, hrec, hmat⟩
  have hk2 : (0 : ℝ) < 2 := by norm_num
  rw [kJacobsthalMatrix_def, kJacobsthalMatrixSeq_one_zpow_neg_one hk2] at hmat
  have hT2 : (1 : ℝ) = T (-2) := by
    simpa [Matrix.of_apply, Matrix.cons_val] using congr_fun (congr_fun hmat 0) 1
  have hT3 : (0 : ℝ) = T (-3) := by
    simpa [Matrix.of_apply, Matrix.cons_val] using congr_fun (congr_fun hmat 1) 1
  have hr3 := hrec 3 (by omega)
  have hs : -(((3 : ℕ) : ℤ) - 1) = (-2 : ℤ) := by norm_num
  have hs3 : -((3 : ℕ) : ℤ) = (-3 : ℤ) := by norm_num
  rw [hs3, hs, ← hT2, ← hT3, kJacobsthal_neg_three] at hr3
  norm_num at hr3

/-! ### Complex Binet formulas for two-sided and negative indices -/

private lemma cubeRoot_zpow_rec {ω : ℂ} (h : ω ^ 2 + ω + 1 = 0) (c : ℂ) (z : ℤ) :
    ω ^ (z + 3) = (c - 1) * ω ^ (z + 2) + (c - 1) * ω ^ (z + 1) + c * ω ^ z := by
  have hω : ω ≠ 0 := cubeRoot_ne_zero h
  have h3 : ω ^ (z + 3) = ω ^ z * ω ^ (3 : ℕ) := by
    rw [show z + 3 = z + (3 : ℕ) by ring, zpow_add₀ hω, zpow_natCast]
  have h2 : ω ^ (z + 2) = ω ^ z * ω ^ (2 : ℕ) := by
    rw [show z + 2 = z + (2 : ℕ) by ring, zpow_add₀ hω, zpow_natCast]
  have h1 : ω ^ (z + 1) = ω ^ z * ω := by rw [zpow_add₀ hω, zpow_one]
  rw [h3, h2, h1]
  linear_combination ω ^ z * (ω - c) * h

/-- Two-sided complex Binet formula for the third-order $k$-Jacobsthal sequence $J_m^{(3)}(k)$
across all $m \in \mathbb{Z}$, when $0 < k$ and $\omega_1, \omega_2 \in \mathbb{C}$ are distinct
roots of $x^2 + x + 1 = 0$. -/
theorem kJacobsthal_complex_binet {k : ℝ} (hk : 0 < k) {ω₁ ω₂ : ℂ}
    (h₁ : ω₁ ^ 2 + ω₁ + 1 = 0) (h₂ : ω₂ ^ 2 + ω₂ + 1 = 0) (hne : ω₁ ≠ ω₂) (m : ℤ) :
    (kJacobsthal k m : ℂ) =
      (1 / ((k : ℂ) ^ 2 + k + 1)) *
        ((k : ℂ) ^ (m + 1) - (((ω₁ * k - 1) * ω₁ ^ m - (ω₂ * k - 1) * ω₂ ^ m) / (ω₁ - ω₂))) := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hden_real : 0 < k ^ 2 + k + 1 := by positivity
  have hden : (k : ℂ) ^ 2 + k + 1 ≠ 0 := by
    have hcast : ((k ^ 2 + k + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_real.ne'
    simpa using hcast
  have hsub : ω₁ - ω₂ ≠ 0 := sub_ne_zero.mpr hne
  have hsum : ω₁ + ω₂ = -1 := cubeRoot_add_eq_neg_one h₁ h₂ hne
  have hω1_cube : ω₁ ^ 3 = 1 := cubeRoot_pow_three h₁
  have hω2_cube : ω₂ ^ 3 = 1 := cubeRoot_pow_three h₂
  refine int_rec3_eq (a := (k : ℂ) - 1) (b := (k : ℂ) - 1) (c := (k : ℂ)) hkC
    (f := fun z => (kJacobsthal k z : ℂ))
    (g := fun z => (1 / ((k : ℂ) ^ 2 + k + 1)) *
      ((k : ℂ) ^ (z + 1) - (((ω₁ * k - 1) * ω₁ ^ z - (ω₂ * k - 1) * ω₂ ^ z) / (ω₁ - ω₂))))
    ?_ ?_ ?_ ?_ ?_ m
  · simp only [kJacobsthal_zero, Complex.ofReal_zero, zero_add, zpow_one, zpow_zero]
    have hnum0 : (ω₁ * (k : ℂ) - 1) * 1 - (ω₂ * (k : ℂ) - 1) * 1 = (k : ℂ) * (ω₁ - ω₂) := by
      ring
    rw [hnum0, mul_div_cancel_right₀ _ hsub, sub_self, mul_zero]
  · simp only [kJacobsthal_one, Complex.ofReal_one, zpow_one]
    change (1 : ℂ) = (1 / ((k : ℂ) ^ 2 + k + 1)) *
      ((k : ℂ) ^ (2 : ℕ) - (((ω₁ * k - 1) * ω₁ - (ω₂ * k - 1) * ω₂) / (ω₁ - ω₂)))
    have hnum1 : (ω₁ * (k : ℂ) - 1) * ω₁ - (ω₂ * (k : ℂ) - 1) * ω₂ =
        (-(k : ℂ) - 1) * (ω₁ - ω₂) := by
      linear_combination (k : ℂ) * (ω₁ - ω₂) * hsum
    have hdiff1 : (k : ℂ) ^ (2 : ℕ) - (-(k : ℂ) - 1) = (k : ℂ) ^ 2 + k + 1 := by ring
    rw [hnum1, mul_div_cancel_right₀ _ hsub, hdiff1, one_div_mul_cancel hden]
  · simp only [kJacobsthal_two, Complex.ofReal_sub, Complex.ofReal_one]
    change (k : ℂ) - 1 = (1 / ((k : ℂ) ^ 2 + k + 1)) *
      ((k : ℂ) ^ (3 : ℕ) -
        (((ω₁ * k - 1) * ω₁ ^ (2 : ℕ) - (ω₂ * k - 1) * ω₂ ^ (2 : ℕ)) / (ω₁ - ω₂)))
    have hnum2 : (ω₁ * (k : ℂ) - 1) * ω₁ ^ (2 : ℕ) - (ω₂ * (k : ℂ) - 1) * ω₂ ^ (2 : ℕ) =
        (1 : ℂ) * (ω₁ - ω₂) := by
      linear_combination (k : ℂ) * (hω1_cube - hω2_cube) - (ω₁ - ω₂) * hsum
    have hdiff2 : (k : ℂ) ^ (3 : ℕ) - 1 = ((k : ℂ) ^ 2 + k + 1) * ((k : ℂ) - 1) := by ring
    rw [hnum2, mul_div_cancel_right₀ _ hsub, hdiff2, ← mul_assoc, one_div_mul_cancel hden,
      one_mul]
  · intro z
    have hstep := kJacobsthal_add_three hk z
    exact_mod_cast hstep
  · intro z
    have hk_rec : (k : ℂ) ^ (z + 3 + 1) =
        ((k : ℂ) - 1) * (k : ℂ) ^ (z + 2 + 1) + ((k : ℂ) - 1) * (k : ℂ) ^ (z + 1 + 1) +
          (k : ℂ) * (k : ℂ) ^ (z + 1) := by
      have hk3 : (k : ℂ) ^ (z + 3 + 1) = (k : ℂ) ^ (z + 1) * (k : ℂ) ^ (3 : ℕ) := by
        rw [show z + 3 + 1 = (z + 1) + (3 : ℕ) by ring, zpow_add₀ hkC, zpow_natCast]
      have hk2 : (k : ℂ) ^ (z + 2 + 1) = (k : ℂ) ^ (z + 1) * (k : ℂ) ^ (2 : ℕ) := by
        rw [show z + 2 + 1 = (z + 1) + (2 : ℕ) by ring, zpow_add₀ hkC, zpow_natCast]
      have hk1 : (k : ℂ) ^ (z + 1 + 1) = (k : ℂ) ^ (z + 1) * (k : ℂ) := by
        rw [show z + 1 + 1 = (z + 1) + 1 by ring, zpow_add₀ hkC, zpow_one]
      rw [hk3, hk2, hk1]
      ring
    rw [hk_rec, cubeRoot_zpow_rec h₁ (k : ℂ) z, cubeRoot_zpow_rec h₂ (k : ℂ) z]
    ring

/-- Complex Binet formula for negative-indexed third-order $k$-Jacobsthal numbers $J_{-n}^{(3)}(k)$
when $0 < k$ and $\omega_1, \omega_2 \in \mathbb{C}$ are distinct roots of $x^2 + x + 1 = 0$. -/
theorem kJacobsthal_neg_natCast_complex_binet {k : ℝ} (hk : 0 < k) {ω₁ ω₂ : ℂ}
    (h₁ : ω₁ ^ 2 + ω₁ + 1 = 0) (h₂ : ω₂ ^ 2 + ω₂ + 1 = 0) (hne : ω₁ ≠ ω₂) (n : ℕ) :
    (kJacobsthal k (-(n : ℤ)) : ℂ) =
      (1 / ((k : ℂ) ^ 2 + k + 1)) *
        ((k : ℂ) * (1 / (k : ℂ)) ^ n +
          (((ω₂ * k - 1) * ω₁ ^ n - (ω₁ * k - 1) * ω₂ ^ n) / (ω₁ - ω₂))) := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hprod : ω₁ * ω₂ = 1 := cubeRoot_mul_eq_one h₁ h₂ hne
  have hω1_inv : ω₁⁻¹ = ω₂ := inv_eq_of_mul_eq_one_right hprod
  have hω2_inv : ω₂⁻¹ = ω₁ := inv_eq_of_mul_eq_one_left hprod
  have hkpow : (k : ℂ) ^ (-(n : ℤ) + 1) = (k : ℂ) * (1 / (k : ℂ)) ^ n := by
    rw [show -(n : ℤ) + 1 = 1 + -(n : ℤ) by ring, zpow_add₀ hkC, zpow_one, zpow_neg, zpow_natCast,
      ← inv_pow, one_div]
  have hw1 : ω₁ ^ (-(n : ℤ)) = ω₂ ^ n := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, hω1_inv]
  have hw2 : ω₂ ^ (-(n : ℤ)) = ω₁ ^ n := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, hω2_inv]
  rw [kJacobsthal_complex_binet hk h₁ h₂ hne (-(n : ℤ)), hkpow, hw1, hw2]
  ring

/-- Specialization of the negative-index complex Binet formula for $J_{-n}^{(3)}(k)$ to the
primitive cube roots $\omega_1$ and $\omega_2$ when $0 < k$. -/
theorem kJacobsthal_neg_natCast_cubeRootOmega_binet {k : ℝ} (hk : 0 < k) (n : ℕ) :
    (kJacobsthal k (-(n : ℤ)) : ℂ) =
      (1 / ((k : ℂ) ^ 2 + k + 1)) *
        ((k : ℂ) * (1 / (k : ℂ)) ^ n +
          (((cubeRootOmega2 * k - 1) * cubeRootOmega1 ^ n -
            (cubeRootOmega1 * k - 1) * cubeRootOmega2 ^ n) /
            (cubeRootOmega1 - cubeRootOmega2))) :=
  kJacobsthal_neg_natCast_complex_binet hk cubeRootOmega1_sq_add_self_add_one
    cubeRootOmega2_sq_add_self_add_one cubeRootOmega1_ne_cubeRootOmega2 n

/-! ### Linear relation between $k$-Jacobsthal--Lucas and $k$-Jacobsthal terms -/

/-- Two-sided linear expression of $j_m^{(3)}(k)$ in terms of $J_{m+1}^{(3)}(k)$, $J_m^{(3)}(k)$,
and $J_{m-1}^{(3)}(k)$ across all $m \in \mathbb{Z}$ when $0 < k$. -/
theorem kJacobsthalLucas_eq_linear_comb_kJacobsthal {k : ℝ} (hk : 0 < k) (m : ℤ) :
    kJacobsthalLucas k m =
      2 * kJacobsthal k (m + 1) + (1 - k) * kJacobsthal k m + 2 * kJacobsthal k (m - 1) := by
  refine int_rec3_eq (a := k - 1) (b := k - 1) (c := k) hk.ne'
    (f := kJacobsthalLucas k)
    (g := fun z => 2 * kJacobsthal k (z + 1) + (1 - k) * kJacobsthal k z +
      2 * kJacobsthal k (z - 1)) ?_ ?_ ?_ ?_ ?_ m
  · norm_num [kJacobsthalLucas_zero, kJacobsthal_one, kJacobsthal_zero, kJacobsthal_neg_one]
  · norm_num [kJacobsthalLucas_one, kJacobsthal_two, kJacobsthal_one, kJacobsthal_zero]; ring
  · have h3 := kJacobsthal_add_three hk 0
    norm_num [kJacobsthal_two, kJacobsthal_one, kJacobsthal_zero] at h3
    norm_num [kJacobsthalLucas_two, h3, kJacobsthal_two, kJacobsthal_one]; ring
  · exact kJacobsthalLucas_add_three hk
  · intro z
    have h_p1 : kJacobsthal k (z + 3 + 1) =
        (k - 1) * kJacobsthal k (z + 2 + 1) + (k - 1) * kJacobsthal k (z + 1 + 1) +
          k * kJacobsthal k (z + 1) := by
      simpa [add_assoc, add_comm, add_left_comm] using kJacobsthal_add_three hk (z + 1)
    have h_0 := kJacobsthal_add_three hk z
    have h_m1 : kJacobsthal k (z + 3 - 1) =
        (k - 1) * kJacobsthal k (z + 2 - 1) + (k - 1) * kJacobsthal k (z + 1 - 1) +
          k * kJacobsthal k (z - 1) := by
      have hm := kJacobsthal_add_three hk (z - 1)
      rw [show z - 1 + 3 = z + 3 - 1 by ring, show z - 1 + 2 = z + 2 - 1 by ring,
        show z - 1 + 1 = z + 1 - 1 by ring] at hm
      exact hm
    rw [h_p1, h_0, h_m1]
    ring

/-- Negative-index expression $j_{-n}^{(3)}(k) = 2 J_{-(n-1)}^{(3)}(k) + (1 - k) J_{-n}^{(3)}(k) +
2 J_{-(n+1)}^{(3)}(k)$ for $0 < k$. -/
theorem kJacobsthalLucas_neg_natCast_eq_kJacobsthal {k : ℝ} (hk : 0 < k) (n : ℕ) :
    kJacobsthalLucas k (-(n : ℤ)) =
      2 * kJacobsthal k (-((n : ℤ) - 1)) + (1 - k) * kJacobsthal k (-(n : ℤ)) +
        2 * kJacobsthal k (-((n : ℤ) + 1)) := by
  have hs1 : -(n : ℤ) + 1 = -((n : ℤ) - 1) := by ring
  have hs2 : -(n : ℤ) - 1 = -((n : ℤ) + 1) := by ring
  rw [kJacobsthalLucas_eq_linear_comb_kJacobsthal hk (-(n : ℤ)), hs1, hs2]

/-! ### Generating-matrix factorizations, inverses, and two-sided commutativity -/

/-- Explicit negative-index formula $t_{-n}^{(3)}(k) = (k - 1) j_{-(n-1)}^{(3)}(k) +
k j_{-n}^{(3)}(k)$ for the $k$-Jacobsthal--Lucas auxiliary sequence. -/
theorem kJacobsthalLucasAux_neg_natCast (k : ℝ) (n : ℕ) :
    kJacobsthalLucasAux k (-(n : ℤ)) =
      (k - 1) * kJacobsthalLucas k (-((n : ℤ) - 1)) + k * kJacobsthalLucas k (-(n : ℤ)) := by
  have hs : -(n : ℤ) + 1 = -((n : ℤ) - 1) := by ring
  rw [kJacobsthalLucasAux_def, hs]

private lemma kJacobsthalLucasAux_eq_linear_comb {k : ℝ} (hk : 0 < k) (m : ℤ) :
    kJacobsthalLucasAux k m =
      2 * kJacobsthalAux k (m + 1) + (1 - k) * kJacobsthalAux k m +
        2 * kJacobsthalAux k (m - 1) := by
  rw [kJacobsthalLucasAux_def, kJacobsthalAux_def, kJacobsthalAux_def, kJacobsthalAux_def,
    kJacobsthalLucas_eq_linear_comb_kJacobsthal hk (m + 1),
    kJacobsthalLucas_eq_linear_comb_kJacobsthal hk m,
    show m + 1 - 1 = m by ring, show m - 1 + 1 = m by ring]
  ring

private lemma kJacobsthalLucas_shift_comb {k : ℝ} (hk : 0 < k) (a b c : ℤ)
    (hb : b = a + 1) (hc : c = a - 1) :
    kJacobsthalLucas k a =
      2 * kJacobsthal k b + (1 - k) * kJacobsthal k a + 2 * kJacobsthal k c := by
  subst hb hc; exact kJacobsthalLucas_eq_linear_comb_kJacobsthal hk a

private lemma kJacobsthalLucasAux_shift_comb {k : ℝ} (hk : 0 < k) (a b c : ℤ)
    (hb : b = a + 1) (hc : c = a - 1) :
    kJacobsthalLucasAux k a =
      2 * kJacobsthalAux k b + (1 - k) * kJacobsthalAux k a + 2 * kJacobsthalAux k c := by
  subst hb hc; exact kJacobsthalLucasAux_eq_linear_comb hk a

/-- Linear decomposition of the $k$-Jacobsthal--Lucas entry matrix in terms of three consecutive
$k$-Jacobsthal entry matrices across all $m \in \mathbb{Z}$ when $0 < k$. -/
theorem kJacobsthalLucasEntryMatrix_eq_linear_comb {k : ℝ} (hk : 0 < k) (m : ℤ) :
    kJacobsthalLucasEntryMatrix k m =
      (2 : ℝ) • kJacobsthalEntryMatrix k (m + 1) +
        (1 - k) • kJacobsthalEntryMatrix k m +
        (2 : ℝ) • kJacobsthalEntryMatrix k (m - 1) := by
  rw [kJacobsthalLucasEntryMatrix_def, kJacobsthalEntryMatrix_def, kJacobsthalEntryMatrix_def,
    kJacobsthalEntryMatrix_def, matrix_fin3_eq_iff]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact kJacobsthalLucas_shift_comb hk (m + 1) (m + 1 + 1) (m - 1 + 1) rfl (by ring)
  · exact kJacobsthalLucasAux_shift_comb hk (m - 1) (m + 1 - 1) (m - 1 - 1) (by ring) (by ring)
  · linear_combination k * kJacobsthalLucas_shift_comb hk m (m + 1) (m - 1) rfl rfl
  · exact kJacobsthalLucas_shift_comb hk m (m + 1) (m - 1) rfl rfl
  · exact kJacobsthalLucasAux_shift_comb hk (m - 2) (m + 1 - 2) (m - 1 - 2) (by ring) (by ring)
  · linear_combination
      k * kJacobsthalLucas_shift_comb hk (m - 1) (m + 1 - 1) (m - 1 - 1) (by ring) (by ring)
  · exact kJacobsthalLucas_shift_comb hk (m - 1) (m + 1 - 1) (m - 1 - 1) (by ring) (by ring)
  · exact kJacobsthalLucasAux_shift_comb hk (m - 3) (m + 1 - 3) (m - 1 - 3) (by ring) (by ring)
  · linear_combination
      k * kJacobsthalLucas_shift_comb hk (m - 2) (m + 1 - 2) (m - 1 - 2) (by ring) (by ring)

private lemma kJacobsthalLucasEntryMatrix_eq_zpow_mul_zero_seq {k : ℝ} (hk : 0 < k) (m : ℤ) :
    kJacobsthalLucasEntryMatrix k m =
      (kJacobsthalMatrixSeq k 1) ^ m * kJacobsthalLucasMatrixSeq k 0 := by
  have hdet : IsUnit (kJacobsthalMatrixSeq k 1).det := isUnit_det_kJacobsthalMatrixSeq_one hk
  rw [kJacobsthalLucasEntryMatrix_eq_linear_comb hk m,
    ← kJacobsthalMatrix_eq_entryMatrix hk (m + 1), ← kJacobsthalMatrix_eq_entryMatrix hk m,
    ← kJacobsthalMatrix_eq_entryMatrix hk (m - 1),
    kJacobsthalMatrix_def, kJacobsthalMatrix_def, kJacobsthalMatrix_def,
    Matrix.zpow_add_one hdet m, Matrix.zpow_sub_one hdet m,
    ← kJacobsthalLucasMatrixSeq_zero_eq_laurent_comb hk]
  simp only [mul_add, Matrix.mul_smul, mul_one]

/-- For $0 < k$ and every $m \in \mathbb{Z}$, the $k$-Jacobsthal--Lucas matrix $\mathrm{j}_m(k)$
coincides with the entrywise matrix built from $j^{(3)}(k)$ and $t^{(3)}(k)$. -/
theorem kJacobsthalLucasMatrix_eq_entryMatrix {k : ℝ} (hk : 0 < k) (m : ℤ) :
    kJacobsthalLucasMatrix k m = kJacobsthalLucasEntryMatrix k m := by
  rcases m with n | n
  · rw [Int.ofNat_eq_natCast, kJacobsthalLucasMatrix_natCast,
      kJacobsthalLucasMatrixSeq_zero_mul_pow_eq_entryMatrix hk]
  · exact kJacobsthalLucasMatrix_negSucc k n

/-- Unified right-power factorization $\mathrm{j}_m(k) = \mathrm{j}_0(k) (\mathrm{J}_1(k))^m$ across
all $m \in \mathbb{Z}$ when $0 < k$. -/
theorem kJacobsthalLucasMatrix_eq_zero_mul_zpow {k : ℝ} (hk : 0 < k) (m : ℤ) :
    kJacobsthalLucasMatrix k m = kJacobsthalLucasMatrix k 0 * (kJacobsthalMatrix k 1) ^ m := by
  have hcomm : Commute (kJacobsthalLucasMatrixSeq k 0) ((kJacobsthalMatrixSeq k 1) ^ m) :=
    Matrix.Commute.zpow_right (kJacobsthalLucasMatrixSeq_zero_mul_one_comm hk) m
  rw [kJacobsthalLucasMatrix_eq_entryMatrix hk m,
    kJacobsthalLucasEntryMatrix_eq_zpow_mul_zero_seq hk m, kJacobsthalLucasMatrix_zero,
    kJacobsthalMatrix_one, hcomm.eq]

/-- Unified left-power factorization $\mathrm{j}_m(k) = (\mathrm{J}_1(k))^m \mathrm{j}_0(k)$ across
all $m \in \mathbb{Z}$ when $0 < k$. -/
theorem kJacobsthalLucasMatrix_eq_zpow_mul_zero {k : ℝ} (hk : 0 < k) (m : ℤ) :
    kJacobsthalLucasMatrix k m = (kJacobsthalMatrix k 1) ^ m * kJacobsthalLucasMatrix k 0 := by
  rw [kJacobsthalLucasMatrix_eq_entryMatrix hk m,
    kJacobsthalLucasEntryMatrix_eq_zpow_mul_zero_seq hk m, kJacobsthalLucasMatrix_zero,
    kJacobsthalMatrix_one]

/-- Negative-index generating-matrix factorization
$\mathrm{j}_{-n}(k) = (\mathrm{J}_1(k))^{-n} \mathrm{j}_0(k) = \mathrm{j}_0(k)
(\mathrm{J}_1(k))^{-n}$ when $0 < k$. -/
theorem kJacobsthalLucasMatrix_neg_natCast_eq_zpow_mul_and_comm {k : ℝ} (hk : 0 < k) (n : ℕ) :
    kJacobsthalLucasMatrix k (-(n : ℤ)) =
        (kJacobsthalMatrix k 1) ^ (-(n : ℤ)) * kJacobsthalLucasMatrix k 0 ∧
      (kJacobsthalMatrix k 1) ^ (-(n : ℤ)) * kJacobsthalLucasMatrix k 0 =
        kJacobsthalLucasMatrix k 0 * (kJacobsthalMatrix k 1) ^ (-(n : ℤ)) :=
  ⟨kJacobsthalLucasMatrix_eq_zpow_mul_zero hk (-(n : ℤ)),
    (kJacobsthalLucasMatrix_eq_zpow_mul_zero hk (-(n : ℤ))).symm.trans
      (kJacobsthalLucasMatrix_eq_zero_mul_zpow hk (-(n : ℤ)))⟩

/-- Every $k$-Jacobsthal--Lucas matrix $\mathrm{j}_m(k)$ ($m \in \mathbb{Z}$) has unit determinant
when $0 < k$. -/
theorem isUnit_det_kJacobsthalLucasMatrix {k : ℝ} (hk : 0 < k) (m : ℤ) :
    IsUnit (kJacobsthalLucasMatrix k m).det := by
  rw [kJacobsthalLucasMatrix_eq_zero_mul_zpow hk m, Matrix.det_mul, kJacobsthalLucasMatrix_zero,
    kJacobsthalMatrix_one]
  exact (isUnit_det_kJacobsthalLucasMatrixSeq_zero hk).mul
    ((isUnit_det_kJacobsthalMatrixSeq_one hk).det_zpow m)

/-- Direct right-inverse verification $\mathrm{j}_n(k) \cdot ((\mathrm{j}_0(k))^{-1}
\mathrm{j}_{-n}(k) (\mathrm{j}_0(k))^{-1}) = I$ for $0 < k$ and $n \in \mathbb{N}$. -/
theorem kJacobsthalLucasMatrix_natCast_mul_inv_formula {k : ℝ} (hk : 0 < k) (n : ℕ) :
    kJacobsthalLucasMatrix k (n : ℤ) *
        ((kJacobsthalLucasMatrix k 0)⁻¹ * kJacobsthalLucasMatrix k (-(n : ℤ)) *
          (kJacobsthalLucasMatrix k 0)⁻¹) = 1 := by
  have hj0 : IsUnit (kJacobsthalLucasMatrix k 0).det := isUnit_det_kJacobsthalLucasMatrix hk 0
  have hJ1 : IsUnit (kJacobsthalMatrix k 1).det := by
    rw [kJacobsthalMatrix_one]; exact isUnit_det_kJacobsthalMatrixSeq_one hk
  calc
    kJacobsthalLucasMatrix k (n : ℤ) *
        ((kJacobsthalLucasMatrix k 0)⁻¹ * kJacobsthalLucasMatrix k (-(n : ℤ)) *
          (kJacobsthalLucasMatrix k 0)⁻¹)
      = (kJacobsthalMatrix k 1) ^ (n : ℤ) *
          (kJacobsthalLucasMatrix k 0 * (kJacobsthalLucasMatrix k 0)⁻¹) *
          (kJacobsthalMatrix k 1) ^ (-(n : ℤ)) *
          (kJacobsthalLucasMatrix k 0 * (kJacobsthalLucasMatrix k 0)⁻¹) := by
        rw [kJacobsthalLucasMatrix_eq_zpow_mul_zero hk (n : ℤ),
          kJacobsthalLucasMatrix_eq_zpow_mul_zero hk (-(n : ℤ))]
        simp only [mul_assoc]
    _ = (kJacobsthalMatrix k 1) ^ (n : ℤ) * (kJacobsthalMatrix k 1) ^ (-(n : ℤ)) := by
        rw [Matrix.mul_nonsing_inv _ hj0, mul_one, mul_one]
    _ = 1 := by rw [← Matrix.zpow_add hJ1, add_neg_cancel, zpow_zero]

/-- Inverse formula $(\mathrm{j}_n(k))^{-1} = (\mathrm{j}_0(k))^{-1} \mathrm{j}_{-n}(k)
(\mathrm{j}_0(k))^{-1}$ for $0 < k$ and $n \in \mathbb{N}$. -/
theorem kJacobsthalLucasMatrix_natCast_inv {k : ℝ} (hk : 0 < k) (n : ℕ) :
    (kJacobsthalLucasMatrix k (n : ℤ))⁻¹ =
      (kJacobsthalLucasMatrix k 0)⁻¹ * kJacobsthalLucasMatrix k (-(n : ℤ)) *
        (kJacobsthalLucasMatrix k 0)⁻¹ :=
  Matrix.inv_eq_right_inv (kJacobsthalLucasMatrix_natCast_mul_inv_formula hk n)

/-- Two-sided index-addition law $\mathrm{J}_{m+n}(k) = \mathrm{J}_m(k) \mathrm{J}_n(k)$ across all
$m, n \in \mathbb{Z}$ when $0 < k$. -/
theorem kJacobsthalMatrix_zpow_add {k : ℝ} (hk : 0 < k) (m n : ℤ) :
    kJacobsthalMatrix k (m + n) = kJacobsthalMatrix k m * kJacobsthalMatrix k n := by
  rw [kJacobsthalMatrix_def, kJacobsthalMatrix_def, kJacobsthalMatrix_def]
  exact Matrix.zpow_add (isUnit_det_kJacobsthalMatrixSeq_one hk) m n

/-- Two-sided commutativity $\mathrm{J}_m(k) \mathrm{J}_n(k) = \mathrm{J}_n(k) \mathrm{J}_m(k)$
across all $m, n \in \mathbb{Z}$ when $0 < k$. -/
theorem kJacobsthalMatrix_mul_comm {k : ℝ} (hk : 0 < k) (m n : ℤ) :
    kJacobsthalMatrix k m * kJacobsthalMatrix k n =
      kJacobsthalMatrix k n * kJacobsthalMatrix k m := by
  rw [← kJacobsthalMatrix_zpow_add hk, ← kJacobsthalMatrix_zpow_add hk, add_comm]

/-- Two-sided mixed index-addition law $\mathrm{j}_{m+n}(k) = \mathrm{j}_m(k) \mathrm{J}_n(k)$
across all $m, n \in \mathbb{Z}$ when $0 < k$. -/
theorem kJacobsthalLucasMatrix_add_eq_mul {k : ℝ} (hk : 0 < k) (m n : ℤ) :
    kJacobsthalLucasMatrix k (m + n) = kJacobsthalLucasMatrix k m * kJacobsthalMatrix k n := by
  rw [kJacobsthalLucasMatrix_eq_zero_mul_zpow hk (m + n),
    kJacobsthalLucasMatrix_eq_zero_mul_zpow hk m, kJacobsthalMatrix_one,
    Matrix.zpow_add (isUnit_det_kJacobsthalMatrixSeq_one hk) m n, ← kJacobsthalMatrix_def,
    ← kJacobsthalMatrix_def, mul_assoc]

/-- Two-sided mixed commutativity $\mathrm{J}_m(k) \mathrm{j}_n(k) = \mathrm{j}_n(k)
\mathrm{J}_m(k)$ across all $m, n \in \mathbb{Z}$ when $0 < k$. -/
theorem kJacobsthalMatrix_mul_kJacobsthalLucasMatrix_comm {k : ℝ} (hk : 0 < k) (m n : ℤ) :
    kJacobsthalMatrix k m * kJacobsthalLucasMatrix k n =
      kJacobsthalLucasMatrix k n * kJacobsthalMatrix k m := by
  calc
    kJacobsthalMatrix k m * kJacobsthalLucasMatrix k n
      = (kJacobsthalMatrix k m * kJacobsthalMatrix k n) * kJacobsthalLucasMatrix k 0 := by
        rw [kJacobsthalLucasMatrix_eq_zpow_mul_zero hk n, kJacobsthalMatrix_one,
          ← kJacobsthalMatrix_def, mul_assoc]
    _ = kJacobsthalLucasMatrix k (m + n) := by
        rw [← kJacobsthalMatrix_zpow_add hk m n,
          kJacobsthalLucasMatrix_eq_zpow_mul_zero hk (m + n), kJacobsthalMatrix_one,
          ← kJacobsthalMatrix_def]
    _ = kJacobsthalLucasMatrix k n * kJacobsthalMatrix k m := by
        rw [add_comm, kJacobsthalLucasMatrix_add_eq_mul hk n m]

/-- Two-sided commutativity $\mathrm{j}_m(k) \mathrm{j}_n(k) = \mathrm{j}_n(k) \mathrm{j}_m(k)$
across all $m, n \in \mathbb{Z}$ when $0 < k$. -/
theorem kJacobsthalLucasMatrix_mul_comm {k : ℝ} (hk : 0 < k) (m n : ℤ) :
    kJacobsthalLucasMatrix k m * kJacobsthalLucasMatrix k n =
      kJacobsthalLucasMatrix k n * kJacobsthalLucasMatrix k m := by
  calc
    kJacobsthalLucasMatrix k m * kJacobsthalLucasMatrix k n
      = (kJacobsthalLucasMatrix k 0 * kJacobsthalMatrix k m) * kJacobsthalLucasMatrix k n := by
        rw [← kJacobsthalLucasMatrix_add_eq_mul hk 0 m, zero_add]
    _ = kJacobsthalLucasMatrix k 0 * kJacobsthalLucasMatrix k (n + m) := by
        rw [mul_assoc, kJacobsthalMatrix_mul_kJacobsthalLucasMatrix_comm hk m n,
          ← kJacobsthalLucasMatrix_add_eq_mul hk n m]
    _ = kJacobsthalLucasMatrix k 0 * (kJacobsthalMatrix k n * kJacobsthalLucasMatrix k m) := by
        rw [add_comm, kJacobsthalLucasMatrix_add_eq_mul hk m n,
          kJacobsthalMatrix_mul_kJacobsthalLucasMatrix_comm hk n m]
    _ = kJacobsthalLucasMatrix k n * kJacobsthalLucasMatrix k m := by
        rw [← mul_assoc, ← kJacobsthalLucasMatrix_add_eq_mul hk 0 n, zero_add]

/-! ### Intended-domain joint non-vacuity benchmark ($k = 2$, $n = 2$) -/

/-- Joint intended-domain benchmark at $k = 2$, $n = 2$ witnessing all standing hypotheses
($0 < 2$, non-singularity of $\mathrm{M}_{2,1}^{(3)}$ and $\mathrm{j}_0(2)$, distinct primitive
cube roots $\omega_1 \ne \omega_2$) together with concrete evaluations $J_{-2}^{(3)}(2) =
\frac{1}{2}$, $j_{-2}^{(3)}(2) = -1$, $\det(\mathrm{j}_2(2)) = 144$, and $\mathrm{J}_{-2}(2) \ne
I$. -/
theorem classical_k_two_benchmark :
    0 < (2 : ℝ) ∧
      IsUnit (kJacobsthalMatrixSeq 2 1).det ∧
      IsUnit (kJacobsthalLucasMatrix 2 0).det ∧
      cubeRootOmega1 ^ 2 + cubeRootOmega1 + 1 = 0 ∧
      cubeRootOmega2 ^ 2 + cubeRootOmega2 + 1 = 0 ∧
      cubeRootOmega1 ≠ cubeRootOmega2 ∧
      kJacobsthal 2 (-2) = 1 / 2 ∧
      kJacobsthalLucas 2 (-2) = -1 ∧
      (kJacobsthalLucasMatrix 2 2).det = 144 ∧
      kJacobsthalMatrix 2 (-2) ≠ 1 := by
  have hk2 : (0 : ℝ) < 2 := by norm_num
  refine ⟨hk2, isUnit_det_kJacobsthalMatrixSeq_one hk2, isUnit_det_kJacobsthalLucasMatrix hk2 0,
    cubeRootOmega1_sq_add_self_add_one, cubeRootOmega2_sq_add_self_add_one,
    cubeRootOmega1_ne_cubeRootOmega2, ?_, ?_, ?_, ?_⟩
  · rw [kJacobsthal_neg_two]
  · rw [kJacobsthalLucas_neg_two hk2]; norm_num
  · change (kJacobsthalLucasMatrix 2 ((2 : ℕ) : ℤ)).det = 144
    rw [kJacobsthalLucasMatrix_natCast, det_kJacobsthalLucasMatrixSeq_zero_mul_pow hk2 (by omega)]
    norm_num
  · intro h
    rw [kJacobsthalMatrix_def, kJacobsthalMatrixSeq_one_zpow_neg_two hk2] at h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [Matrix.of_apply] at h00

end Papers.arxiv_2202_03615
