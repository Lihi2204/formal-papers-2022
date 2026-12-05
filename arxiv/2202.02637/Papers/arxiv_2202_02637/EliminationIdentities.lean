module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Castillo, D. Mbouna, "Proof of two
   conjectures on Askey-Wilson polynomials", arXiv:2202.02637, https://arxiv.org/abs/2202.02637,
   DOI: https://doi.org/10.1090/proc/16250. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.AskeyWilson.Operator
public import PaperLib.Analysis.OrthogonalPolynomials.FormalMoment

import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Algebraic Elimination Identities for Higher-Order Askey–Wilson Derivatives

This module establishes the recurrence and elimination identities from Section 2 of K. Castillo
and D. Mbouna, *Proof of two conjectures on Askey–Wilson polynomials* (`arXiv:2202.02637`), under
standard Lean axioms over any field `K` of characteristic zero with `r ≠ 0` and `(r ^ 2) ^ m ≠ 1`
(`m ≥ 1`). Given monic polynomial sequences `(P_n)` and
`P_n^{[k]} = (γ_n! / γ_{n+k}!) D_q^k P_{n+k}` (`k ≥ 1`) satisfying three-term recurrences, we
construct the elimination coefficients and derive all intermediate identities leading to the
polynomial relations for `P_n^{[k-1]}` and `P_{n+1}^{[k-1]}` without dividing by `F_n` or `D_n`.

## Main declarations

* `Papers.arxiv_2202_02637.exists_monic_threeTerm_of_isOrthogonalFamily`,
  `Papers.arxiv_2202_02637.coprime_consecutive_of_threeTerm`,
  `Papers.arxiv_2202_02637.not_common_root_consecutive_of_threeTerm`.
* `Papers.arxiv_2202_02637.monicAWDerivSeq` with `monicAWDerivSeq_def`, `monicAWDerivSeq_zero`,
  `awDeriv_monicAWDerivSeq_succ`, `monicAWDerivSeq_succ_eq_awDeriv`, `natDegree_monicAWDerivSeq`,
  `monic_monicAWDerivSeq`, `monicAWDerivSeq_at_zero`, `awGamma_ne_zero_of_pow`,
  `awGammaFact_ne_zero_of_pow`, and `awDelta_ne_zero_of_pow`.
* `Papers.arxiv_2202_02637.elimD`, `elimE`, `elimF`, `elimDTilde`, `elimETilde`, `elimPolyF`,
  `elimPolyG`, degree bounds `natDegree_elim*_le`, `elimETilde_ne_zero`, and recurrence identities
  `awDeriv_rec1`, `awDeriv_rec2`, `elim_eq_three`, `elim_eq_three_b`, `elim_eq_four`,
  `elim_eq_three_a`, `elim_eq_six`, `elim_eq_seven`.

## Source correspondence

* `main.tex` (Section 2, lines 172–236):
  `\eqref{1a}` (`awDeriv_rec1`), `\eqref{1b}` (`awDeriv_rec2`), `\eqref{3}` (`elim_eq_three`),
  `\eqref{4}` (`elim_eq_four`), `\eqref{3b}` (`elim_eq_three_b`), `\eqref{3a}` (`elim_eq_three_a`),
  `\eqref{6}` (`elim_eq_six`), `\eqref{7}` (`elim_eq_seven`).

## Formalization Notes

Two statement discrepancies in Section 2 of `main.tex`
(`arXiv:2202.02637`) are resolved here under standard Lean axioms without extra hypotheses:
(1) line 206 printed the linear `X`-coefficient of `γ_{n+2} Dtilde_n(x)` as `δ_k γ_n / γ_{n+1}`,
whereas the exact coefficient produced by `\eqref{1a}`–`\eqref{1b}` is `δ_n γ_k / γ_{n+1}` (used
in `elimDTilde`); (2) `\eqref{6}` (`elim_eq_six`) and shifted `\eqref{7}` (`elim_eq_seven`) are
formulated polynomial-multiply without assuming `F_n ≠ 0` or dividing by `D_n(x)` upfront.
-/

@[expose] public section

namespace Papers.arxiv_2202_02637

open Polynomial PaperLib.Polynomial
open scoped Polynomial

/-! ### Section 1: Monic Three-Term Recurrence from Orthogonality and Consecutive Coprimality -/

section OrthogonalityAndThreeTerm

variable {K : Type*} [Field K]

private lemma monic_eq_one_of_natDegree_eq_zero {p : K[X]} (hm : p.Monic) (hd : p.natDegree = 0) :
    p = 1 := by
  have hlc : p.coeff 0 = 1 := by simpa [leadingCoeff, hd] using hm.leadingCoeff
  rw [eq_C_of_natDegree_eq_zero hd, hlc, map_one]

/-- Every formal orthogonal polynomial family `P` over a field `K` has monic normalization
`M n = C (P n).leadingCoeff⁻¹ * P n` satisfying a monic three-term recurrence with nonzero
off-diagonal coefficients `C_rec n ≠ 0` for all `n ≥ 1`. -/
theorem exists_monic_threeTerm_of_isOrthogonalFamily {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hP : IsOrthogonalFamily L P) :
    ∃ B C_rec : ℕ → K,
      let M : ℕ → K[X] := fun n ↦ C (P n).leadingCoeff⁻¹ * P n
      (∀ n, (M n).Monic ∧ (M n).natDegree = n) ∧
      M 0 = 1 ∧ M 1 = X - C (B 0) ∧
      (∀ n, 1 ≤ n → C_rec n ≠ 0) ∧
      (∀ n, 1 ≤ n → X * M n = M (n + 1) + C (B n) * M n + C (C_rec n) * M (n - 1)) := by
  let M : ℕ → K[X] := fun n ↦ C (P n).leadingCoeff⁻¹ * P n
  have hMm : ∀ n, (M n).Monic := fun n ↦ by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ (hP.leadingCoeff_ne_zero n)]
  have hMd : ∀ n, (M n).natDegree = n := fun n ↦ by
    rw [natDegree_C_mul (inv_ne_zero (hP.leadingCoeff_ne_zero n)), hP.natDegree_eq n]
  have hMo : IsOrthogonalFamily L M :=
    ⟨fun n ↦ ⟨hMd n, (hMm n).ne_zero⟩, fun i j hij ↦ by
      rw [show M i * M j = ((P i).leadingCoeff⁻¹ * (P j).leadingCoeff⁻¹) • (P i * P j) by
        simp only [M, smul_eq_C_mul, map_mul]; ring, map_smul, hP.apply_mul_eq_zero hij, smul_zero],
     fun i ↦ by
      rw [show M i ^ 2 = ((P i).leadingCoeff⁻¹ ^ 2) • (P i ^ 2) by
        simp only [M, smul_eq_C_mul, map_pow]; ring, map_smul, smul_eq_mul]
      exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (hP.leadingCoeff_ne_zero i)))
        (hP.apply_sq_ne_zero i)⟩
  have hM0 : M 0 = 1 := monic_eq_one_of_natDegree_eq_zero (hMm 0) (hMd 0)
  let B : ℕ → K := fun n ↦ L (X * M n ^ 2) / L (M n ^ 2)
  let C_rec : ℕ → K := fun n ↦ if n = 0 then 0 else L (M n ^ 2) / L (M (n - 1) ^ 2)
  have hM_span : ∀ (m : ℕ) (q : K[X]), q.degree < (m : ℕ) →
      q = ∑ j ∈ Finset.range m, C (L (q * M j) / L (M j ^ 2)) * M j := by
    intro m q hq
    let S : Polynomial.Sequence K := ⟨M, fun k ↦
      (degree_eq_natDegree (hMm k).ne_zero).trans (congrArg Nat.cast (hMd k))⟩
    have hmem : q ∈ Submodule.span K (S '' Set.Iio m) := by
      rw [S.span_degreeLT fun j _ ↦ by simp [S, (hMm j).leadingCoeff], mem_degreeLT]; exact hq
    have hlin : ∃ c : ℕ → K, q = ∑ j ∈ Finset.range m, C (c j) * M j := by
      refine Submodule.span_induction (fun _ hp ↦ ?_) ⟨fun _ ↦ 0, by simp⟩
        (fun _ _ _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨fun j ↦ c₁ j + c₂ j, by
          rw [h₁, h₂, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [map_add, add_mul]⟩)
        (fun a _ _ ⟨c, hc⟩ ↦ ⟨fun j ↦ a * c j, by
          rw [hc, smul_eq_C_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, mul_assoc]⟩) hmem
      rcases hp with ⟨j, hj, rfl⟩
      exact ⟨fun i ↦ if i = j then 1 else 0, by
        rw [Finset.sum_eq_single j (fun b _ hbj ↦ by simp [hbj])
          (fun hnot ↦ absurd (Finset.mem_range.mpr (Set.mem_Iio.mp hj)) hnot)]; simp [S]⟩
    rcases hlin with ⟨c, hc⟩; rw [hc]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hcoeff : L ((∑ i ∈ Finset.range m, C (c i) * M i) * M j) = c j * L (M j ^ 2) := by
      rw [Finset.sum_mul, map_sum, Finset.sum_eq_single j
        (fun i _ hij ↦ by rw [show C (c i) * M i * M j = c i • (M i * M j) by
          rw [smul_eq_C_mul]; ring, map_smul, hMo.apply_mul_eq_zero hij, smul_zero])
        (fun hnot ↦ absurd hj hnot)]
      rw [show C (c j) * M j * M j = c j • (M j ^ 2) by rw [smul_eq_C_mul, sq]; ring,
        map_smul, smul_eq_mul]
    rw [hcoeff, mul_div_cancel_right₀ _ (hMo.apply_sq_ne_zero j)]
  refine ⟨B, C_rec, fun n ↦ ⟨hMm n, hMd n⟩, hM0, ?_, ?_, ?_⟩
  · have h1 : (X : K[X]).degree = (M 1).degree := by
      rw [degree_X, degree_eq_natDegree (hMm 1).ne_zero, hMd 1]; rfl
    have hsub : (X - M 1).degree < ((1 : ℕ) : WithBot ℕ) := by
      simpa [degree_X] using degree_sub_lt_left h1 X_ne_zero
        (by rw [leadingCoeff_X, (hMm 1).leadingCoeff])
    have hcomb := hM_span 1 (X - M 1) hsub
    simp only [Finset.range_one, Finset.sum_singleton, hM0, mul_one, one_pow] at hcomb
    rw [show L (X - M 1) = L (X * 1 ^ 2) by rw [map_sub, one_pow, mul_one,
      show L (M 1) = 0 by simpa [hM0] using hMo.apply_mul_eq_zero one_ne_zero, sub_zero]] at hcomb
    rw [show B 0 = L (X * 1 ^ 2) / L 1 by simp [B, hM0]]; linear_combination -hcomb
  · intro n hn; simp only [C_rec, show n ≠ 0 by omega, ↓reduceIte]
    exact div_ne_zero (hMo.apply_sq_ne_zero n) (hMo.apply_sq_ne_zero (n - 1))
  · intro n hn
    have hXM_m : (X * M n).Monic := monic_X.mul (hMm n)
    have hXM_d : (X * M n).natDegree = n + 1 := by
      rw [monic_X.natDegree_mul (hMm n), natDegree_X, hMd n, add_comm]
    have hsub : (X * M n - M (n + 1)).degree < ((n + 1 : ℕ) : WithBot ℕ) := by
      have hd : (X * M n).degree = (M (n + 1)).degree := by
        rw [degree_eq_natDegree hXM_m.ne_zero, hXM_d, degree_eq_natDegree (hMm (n + 1)).ne_zero,
          hMd (n + 1)]
      simpa [degree_eq_natDegree hXM_m.ne_zero, hXM_d] using
        degree_sub_lt_left hd hXM_m.ne_zero (by rw [hXM_m.leadingCoeff, (hMm (n + 1)).leadingCoeff])
    have hcomb := hM_span (n + 1) (X * M n - M (n + 1)) hsub
    have hsum_pair : ∑ j ∈ Finset.range (n + 1),
          C (L ((X * M n - M (n + 1)) * M j) / L (M j ^ 2)) * M j =
        C (L ((X * M n - M (n + 1)) * M n) / L (M n ^ 2)) * M n +
          C (L ((X * M n - M (n + 1)) * M (n - 1)) / L (M (n - 1) ^ 2)) * M (n - 1) := by
      rw [← Finset.sum_subset (show ({n, n - 1} : Finset ℕ) ⊆ Finset.range (n + 1) from
        fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega))]
      · exact Finset.sum_pair (by omega)
      · intro j hj hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hjlt := Finset.mem_range.mp hj
        have h1 : L (M n * (X * M j)) = 0 := hMo.apply_mul_eq_zero_of_degree_lt <| by
          rw [degree_eq_natDegree (monic_X.mul (hMm j)).ne_zero,
            monic_X.natDegree_mul (hMm j), natDegree_X, hMd j, add_comm]
          exact_mod_cast (show j + 1 < n by omega)
        rw [sub_mul, map_sub, show X * M n * M j = M n * (X * M j) by ring, h1,
          hMo.apply_mul_eq_zero (show n + 1 ≠ j by omega), sub_self, zero_div, map_zero, zero_mul]
    rw [hsum_pair] at hcomb
    have hBn : L ((X * M n - M (n + 1)) * M n) / L (M n ^ 2) = B n := by
      rw [sub_mul, map_sub, hMo.apply_mul_eq_zero (by omega), sub_zero,
        show X * M n * M n = X * M n ^ 2 by ring]
    have hCn : L ((X * M n - M (n + 1)) * M (n - 1)) / L (M (n - 1) ^ 2) = C_rec n := by
      have hsub1 : (X * M (n - 1) - M n).degree < ((n : ℕ) : WithBot ℕ) := by
        have hm := monic_X.mul (hMm (n - 1))
        have hd1 : (X * M (n - 1)).natDegree = n := by
          rw [monic_X.natDegree_mul (hMm (n - 1)), natDegree_X, hMd (n - 1)]; omega
        simpa [degree_eq_natDegree hm.ne_zero, hd1] using degree_sub_lt_left
          (by rw [degree_eq_natDegree hm.ne_zero, hd1, degree_eq_natDegree (hMm n).ne_zero, hMd n])
          hm.ne_zero (by rw [hm.leadingCoeff, (hMm n).leadingCoeff])
      have hXMn : L (X * M n * M (n - 1)) = L (M n ^ 2) := by
        have horth := hMo.apply_mul_eq_zero_of_degree_lt hsub1
        rwa [mul_sub, map_sub, sub_eq_zero,
          show M n * (X * M (n - 1)) = X * M n * M (n - 1) by ring, ← sq] at horth
      rw [sub_mul, map_sub, hMo.apply_mul_eq_zero (by omega), sub_zero, hXMn]
      simp [C_rec, show n ≠ 0 by omega]
    rw [hBn, hCn] at hcomb; linear_combination hcomb

/-- For any monic three-term recurrence `M 0 = 1`,
`X * M n = M (n + 1) + C (B n) * M n + C (C_rec n) * M (n - 1)` with `C_rec n ≠ 0` (`n ≥ 1`),
consecutive polynomials `M n` and `M (n + 1)` are coprime in `K[X]`. -/
theorem coprime_consecutive_of_threeTerm {M : ℕ → K[X]} {B C_rec : ℕ → K}
    (h0 : M 0 = 1) (hC : ∀ n, 1 ≤ n → C_rec n ≠ 0)
    (hrec : ∀ n, 1 ≤ n → X * M n = M (n + 1) + C (B n) * M n + C (C_rec n) * M (n - 1))
    (n : ℕ) : IsCoprime (M n) (M (n + 1)) := by
  induction n with
  | zero => rw [h0]; exact isCoprime_one_left
  | succ m ih =>
    have hstep := hrec (m + 1) (by omega); rw [Nat.add_sub_cancel] at hstep
    have hCm := hC (m + 1) (by omega)
    have hrearr : M m = C (C_rec (m + 1))⁻¹ * ((X - C (B (m + 1))) * M (m + 1) - M (m + 2)) := by
      have h1 : C (C_rec (m + 1)) * M m = (X - C (B (m + 1))) * M (m + 1) - M (m + 2) := by
        rw [show m + 2 = m + 1 + 1 by omega]; linear_combination -hstep
      rw [← one_mul (M m), ← map_one C, ← inv_mul_cancel₀ hCm, map_mul, mul_assoc, h1]
    rcases ih with ⟨a, b, hab⟩
    refine ⟨b + a * C (C_rec (m + 1))⁻¹ * (X - C (B (m + 1))), -(a * C (C_rec (m + 1))⁻¹), ?_⟩
    rw [show m + 1 + 1 = m + 2 by omega]; linear_combination hab - a * hrearr

/-- Consecutive polynomials in a monic three-term recurrence with nonzero `C_rec` share no common
root in any field extension `L` of `K`. -/
theorem not_common_root_consecutive_of_threeTerm {L : Type*} [Field L] (φ : K →+* L)
    {M : ℕ → K[X]} {B C_rec : ℕ → K}
    (h0 : M 0 = 1) (hC : ∀ n, 1 ≤ n → C_rec n ≠ 0)
    (hrec : ∀ n, 1 ≤ n → X * M n = M (n + 1) + C (B n) * M n + C (C_rec n) * M (n - 1))
    (n : ℕ) {x : L} (hx1 : (M n).eval₂ φ x = 0) (hx2 : (M (n + 1)).eval₂ φ x = 0) : False := by
  rcases coprime_consecutive_of_threeTerm h0 hC hrec n with ⟨a, b, hab⟩
  have h1 := congrArg (eval₂ φ x) hab
  simp only [eval₂_add, eval₂_mul, eval₂_one, hx1, hx2, mul_zero, add_zero] at h1
  exact zero_ne_one h1

end OrthogonalityAndThreeTerm

/-! ### Section 2: Normalized Higher-Order Askey–Wilson Derivatives `P_n^{[k]}` -/

section MonicAWDerivSeq

variable {K : Type*} [Field K]

/-- Nonvanishing of `awGamma r m` for `1 ≤ m` when `r ≠ 0` and `(r ^ 2) ^ m ≠ 1` for all `m ≥ 1`. -/
theorem awGamma_ne_zero_of_pow {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) {m : ℕ} (hm : 1 ≤ m) : awGamma r m ≠ 0 :=
  awGamma_ne_zero hr0 (by simpa using hr_pow 1 le_rfl) (by rw [pow_mul]; exact hr_pow m hm)

/-- Nonvanishing of `awGammaFact r n` when `r ≠ 0` and `(r ^ 2) ^ m ≠ 1` for all `m ≥ 1`. -/
theorem awGammaFact_ne_zero_of_pow {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) (n : ℕ) : awGammaFact r n ≠ 0 :=
  awGammaFact_ne_zero_of_forall fun _ hm _ ↦ awGamma_ne_zero_of_pow hr0 hr_pow hm

variable [CharZero K]

/-- Nonvanishing of `awDelta r m` for every `m : ℕ` when `r ≠ 0` and `(r ^ 2) ^ m ≠ 1` (`m ≥ 1`). -/
theorem awDelta_ne_zero_of_pow {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) (m : ℕ) : awDelta r m ≠ 0 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · refine awDelta_ne_zero hr0 fun h ↦ hr_pow (2 * m) (by omega) ?_
    calc (r ^ 2) ^ (2 * m) = (r ^ (2 * m)) ^ 2 := by rw [← pow_mul, ← pow_mul]; ring_nf
      _ = 1 := by rw [h]; ring

/-- The monic normalized `k`-th Askey–Wilson derivative sequence
`P_n^{[k]} = C (γ_n! / γ_{n+k}!) * D_q^k (P_{n+k})`. -/
noncomputable def monicAWDerivSeq (r : K) (P : ℕ → K[X]) (k n : ℕ) : K[X] :=
  C (awGammaFact r n / awGammaFact r (n + k)) * (awDeriv r)^[k] (P (n + k))

/-- Explicit formula for `monicAWDerivSeq`. -/
theorem monicAWDerivSeq_def (r : K) (P : ℕ → K[X]) (k n : ℕ) : monicAWDerivSeq r P k n =
    C (awGammaFact r n / awGammaFact r (n + k)) * (awDeriv r)^[k] (P (n + k)) := rfl

/-- At `k = 0`, `monicAWDerivSeq r P 0 n = P n` whenever `(r ^ 2) ^ m ≠ 1` for `m ≥ 1`. -/
@[simp, grind =] theorem monicAWDerivSeq_zero {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) (P : ℕ → K[X]) (n : ℕ) :
    monicAWDerivSeq r P 0 n = P n := by
  rw [monicAWDerivSeq_def, Nat.add_zero, Function.iterate_zero, id_eq,
    div_self (awGammaFact_ne_zero_of_pow hr0 hr_pow n), map_one, one_mul]

/-- Step relation `awDeriv r (P_{n+1}^{[k]}) = C (awGamma r (n + 1)) * P_n^{[k+1]}`. -/
theorem awDeriv_monicAWDerivSeq_succ (r : K) (P : ℕ → K[X]) (k n : ℕ) :
    awDeriv r (monicAWDerivSeq r P k (n + 1)) =
      C (awGamma r (n + 1)) * monicAWDerivSeq r P (k + 1) n := by
  rw [monicAWDerivSeq_def, monicAWDerivSeq_def, awDeriv_C_mul,
    ← Function.iterate_succ_apply' (awDeriv r) k,
    show n + 1 + k = n + (k + 1) by omega, awGammaFact_succ, ← mul_assoc, ← map_mul]
  congr 2; ring

/-- Equivalent form of the step relation for `1 ≤ k`:
`P_n^{[k]} = C (awGamma r (n + 1))⁻¹ * awDeriv r (P_{n+1}^{[k-1]})`. -/
theorem monicAWDerivSeq_succ_eq_awDeriv {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) (P : ℕ → K[X]) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    monicAWDerivSeq r P k n =
      C (awGamma r (n + 1))⁻¹ * awDeriv r (monicAWDerivSeq r P (k - 1) (n + 1)) := by
  have hstep := awDeriv_monicAWDerivSeq_succ r P (k - 1) n
  rw [show k - 1 + 1 = k by omega] at hstep
  have hγ := awGamma_ne_zero_of_pow hr0 hr_pow (show 1 ≤ n + 1 by omega)
  rw [hstep, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hγ, map_one, one_mul]

/-- Exact `natDegree` of `monicAWDerivSeq r P k n` for a monic degree-graded sequence `P`. -/
theorem natDegree_monicAWDerivSeq {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) {P : ℕ → K[X]}
    (hP : ∀ n, (P n).Monic ∧ (P n).natDegree = n) (k n : ℕ) :
    (monicAWDerivSeq r P k n).natDegree = n := by
  rw [monicAWDerivSeq_def, natDegree_C_mul (div_ne_zero (awGammaFact_ne_zero_of_pow hr0 hr_pow n)
      (awGammaFact_ne_zero_of_pow hr0 hr_pow (n + k))),
    natDegree_awDeriv_iterate (fun _ hm ↦ awGamma_ne_zero_of_pow hr0 hr_pow hm)
      (hP (n + k)).1.ne_zero (by rw [(hP (n + k)).2]; omega), (hP (n + k)).2]; omega

/-- Every polynomial `monicAWDerivSeq r P k n` is monic when `P` is monic and degree-graded. -/
theorem monic_monicAWDerivSeq {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) {P : ℕ → K[X]}
    (hP : ∀ n, (P n).Monic ∧ (P n).natDegree = n) (k n : ℕ) :
    (monicAWDerivSeq r P k n).Monic := by
  rw [monicAWDerivSeq_def, Monic, leadingCoeff_mul, leadingCoeff_C,
    leadingCoeff_awDeriv_iterate (fun _ hm ↦ awGamma_ne_zero_of_pow hr0 hr_pow hm)
      (hP (n + k)).1.ne_zero (by rw [(hP (n + k)).2]; omega),
    (hP (n + k)).2, Nat.add_sub_cancel, (hP (n + k)).1.leadingCoeff, mul_one]
  field_simp [awGammaFact_ne_zero_of_pow hr0 hr_pow n,
    awGammaFact_ne_zero_of_pow hr0 hr_pow (n + k)]

/-- At `n = 0`, `monicAWDerivSeq r P k 0 = 1`. -/
theorem monicAWDerivSeq_at_zero {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) {P : ℕ → K[X]}
    (hP : ∀ n, (P n).Monic ∧ (P n).natDegree = n) (k : ℕ) : monicAWDerivSeq r P k 0 = 1 :=
  monic_eq_one_of_natDegree_eq_zero (monic_monicAWDerivSeq hr0 hr_pow hP k 0)
    (natDegree_monicAWDerivSeq hr0 hr_pow hP k 0)

end MonicAWDerivSeq

/-! ### Section 3: Elimination Coefficients and Recurrence Elimination Identities -/

section EliminationIdentities

variable {K : Type*} [Field K]

/-- Linear polynomial `D_n(x)` eliminating `D_q P_{n-1}^{[k-1]}` between the two recurrences. -/
noncomputable def elimD (r : K) (B C_rec B_k C_k : ℕ → K) (k n : ℕ) : K[X] :=
  C (awDelta r (k + 1) / awGamma r (n - 1) * C_k (n - 1) -
      awAlpha r / awGamma r (n + k - 1) * C_rec (n + k - 1)) * X +
    C (-B (n + k - 1) * C_k (n - 1) / awGamma r (n - 1) +
      B_k (n - 1) * C_rec (n + k - 1) / awGamma r (n + k - 1))

/-- Explicit formula for `elimD`. -/
theorem elimD_def (r : K) (B C_rec B_k C_k : ℕ → K) (k n : ℕ) :
    elimD r B C_rec B_k C_k k n = C (awDelta r (k + 1) / awGamma r (n - 1) * C_k (n - 1) -
        awAlpha r / awGamma r (n + k - 1) * C_rec (n + k - 1)) * X +
      C (-B (n + k - 1) * C_k (n - 1) / awGamma r (n - 1) +
        B_k (n - 1) * C_rec (n + k - 1) / awGamma r (n + k - 1)) := rfl

/-- Scalar `E_n` multiplying `U_2 D_q^2 P_n^{[k-1]}` and `S_q D_q P_n^{[k-1]}` after eliminating
`D_q P_{n-1}^{[k-1]}`. -/
def elimE (r : K) (C_rec C_k : ℕ → K) (k n : ℕ) : K :=
  awGamma r (k + 1) / awGamma r (n - 1) * C_k (n - 1) - C_rec (n + k - 1) / awGamma r (n + k - 1)

/-- Explicit formula for `elimE`. -/
theorem elimE_def (r : K) (C_rec C_k : ℕ → K) (k n : ℕ) :
    elimE r C_rec C_k k n = awGamma r (k + 1) / awGamma r (n - 1) * C_k (n - 1) -
      C_rec (n + k - 1) / awGamma r (n + k - 1) := rfl

/-- Scalar `F_n` coupling consecutive indices `n` and `n + 1` in the elimination system. -/
def elimF (r : K) (C_rec C_k : ℕ → K) (k n : ℕ) : K :=
  awGamma r (n + k) / (awGamma r (n + 1) * awGamma r (n - 1)) * C_k (n - 1) -
    awGamma r n / (awGamma r (n + 1) * awGamma r (n + k - 1)) * C_rec (n + k - 1)

/-- Explicit formula for `elimF`. -/
theorem elimF_def (r : K) (C_rec C_k : ℕ → K) (k n : ℕ) :
    elimF r C_rec C_k k n = awGamma r (n + k) / (awGamma r (n + 1) * awGamma r (n - 1)) *
      C_k (n - 1) - awGamma r n / (awGamma r (n + 1) * awGamma r (n + k - 1)) *
      C_rec (n + k - 1) := rfl

/-- Exact linear polynomial `Dtilde_n(x)` eliminating `D_q P_{n+2}^{[k-1]}` between the shifted
recurrences, with leading coefficient `δ_n γ_k / (γ_{n+1} γ_{n+2})`. -/
noncomputable def elimDTilde (r : K) (B B_k : ℕ → K) (k n : ℕ) : K[X] :=
  C (awDelta r n * awGamma r k / (awGamma r (n + 1) * awGamma r (n + 2))) * X +
    C ((B (n + k) - awGamma r (n + k + 1) / awGamma r (n + 1) * B_k n) / awGamma r (n + 2))

/-- Explicit formula for `elimDTilde`. -/
theorem elimDTilde_def (r : K) (B B_k : ℕ → K) (k n : ℕ) : elimDTilde r B B_k k n =
    C (awDelta r n * awGamma r k / (awGamma r (n + 1) * awGamma r (n + 2))) * X +
      C ((B (n + k) - awGamma r (n + k + 1) / awGamma r (n + 1) * B_k n) / awGamma r (n + 2)) := rfl

/-- Scalar `Etilde_n = γ_n γ_k / (γ_{n+1} γ_{n+2})` in the shifted elimination identity. -/
def elimETilde (r : K) (k n : ℕ) : K :=
  awGamma r n * awGamma r k / (awGamma r (n + 1) * awGamma r (n + 2))

/-- Explicit formula for `elimETilde`. -/
theorem elimETilde_def (r : K) (k n : ℕ) : elimETilde r k n =
    awGamma r n * awGamma r k / (awGamma r (n + 1) * awGamma r (n + 2)) := rfl

/-- Quadratic polynomial `f_n(x) = E_n Etilde_n U_2 - D_n Dtilde_n + F_n F_{n+1}`. -/
noncomputable def elimPolyF (r : K) (B C_rec B_k C_k : ℕ → K) (k n : ℕ) : K[X] :=
  C (elimE r C_rec C_k k n * elimETilde r k n) * awU2 r -
    elimD r B C_rec B_k C_k k n * elimDTilde r B B_k k n +
    C (elimF r C_rec C_k k n * elimF r C_rec C_k k (n + 1))

/-- Explicit formula for `elimPolyF`. -/
theorem elimPolyF_def (r : K) (B C_rec B_k C_k : ℕ → K) (k n : ℕ) :
    elimPolyF r B C_rec B_k C_k k n = C (elimE r C_rec C_k k n * elimETilde r k n) * awU2 r -
      elimD r B C_rec B_k C_k k n * elimDTilde r B B_k k n +
      C (elimF r C_rec C_k k n * elimF r C_rec C_k k (n + 1)) := rfl

/-- Linear polynomial `g_n(x) = Etilde_n D_n - E_n Dtilde_n`. -/
noncomputable def elimPolyG (r : K) (B C_rec B_k C_k : ℕ → K) (k n : ℕ) : K[X] :=
  C (elimETilde r k n) * elimD r B C_rec B_k C_k k n -
    C (elimE r C_rec C_k k n) * elimDTilde r B B_k k n

/-- Explicit formula for `elimPolyG`. -/
theorem elimPolyG_def (r : K) (B C_rec B_k C_k : ℕ → K) (k n : ℕ) :
    elimPolyG r B C_rec B_k C_k k n = C (elimETilde r k n) * elimD r B C_rec B_k C_k k n -
      C (elimE r C_rec C_k k n) * elimDTilde r B B_k k n := rfl

private lemma natDegree_C_mul_X_add_C_le (a b : K) : (C a * X + C b).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le a X).trans (by simp)) (by simp))

/-- Degree bound `(elimD r B C_rec B_k C_k k n).natDegree ≤ 1`. -/
theorem natDegree_elimD_le (r : K) (B C_rec B_k C_k : ℕ → K) (k n : ℕ) :
    (elimD r B C_rec B_k C_k k n).natDegree ≤ 1 := natDegree_C_mul_X_add_C_le _ _

/-- Degree bound `(elimDTilde r B B_k k n).natDegree ≤ 1`. -/
theorem natDegree_elimDTilde_le (r : K) (B B_k : ℕ → K) (k n : ℕ) :
    (elimDTilde r B B_k k n).natDegree ≤ 1 := natDegree_C_mul_X_add_C_le _ _

private lemma natDegree_awU2_le (r : K) : (awU2 r).natDegree ≤ 2 := by
  rw [awU2_def]; exact (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (by simp))

/-- Degree bound `(elimPolyF r B C_rec B_k C_k k n).natDegree ≤ 2`. -/
theorem natDegree_elimPolyF_le (r : K) (B C_rec B_k C_k : ℕ → K) (k n : ℕ) :
    (elimPolyF r B C_rec B_k C_k k n).natDegree ≤ 2 := by
  rw [elimPolyF_def]
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans (natDegree_awU2_le r)) (natDegree_mul_le.trans ?_)))
    (by rw [natDegree_C]; omega))
  have := natDegree_elimD_le r B C_rec B_k C_k k n
  have := natDegree_elimDTilde_le r B B_k k n; omega

/-- Degree bound `(elimPolyG r B C_rec B_k C_k k n).natDegree ≤ 1`. -/
theorem natDegree_elimPolyG_le (r : K) (B C_rec B_k C_k : ℕ → K) (k n : ℕ) :
    (elimPolyG r B C_rec B_k C_k k n).natDegree ≤ 1 := by
  rw [elimPolyG_def]; exact (natDegree_sub_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans (natDegree_elimD_le r B C_rec B_k C_k k n))
    ((natDegree_C_mul_le _ _).trans (natDegree_elimDTilde_le r B B_k k n)))

/-- Nonvanishing of `elimETilde r k n` when `1 ≤ k` and `1 ≤ n`. -/
theorem elimETilde_ne_zero {r : K} (hr0 : r ≠ 0) (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1)
    {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) : elimETilde r k n ≠ 0 := by
  rw [elimETilde_def]; exact div_ne_zero
    (mul_ne_zero (awGamma_ne_zero_of_pow hr0 hr_pow hn) (awGamma_ne_zero_of_pow hr0 hr_pow hk))
    (mul_ne_zero (awGamma_ne_zero_of_pow hr0 hr_pow (by omega))
      (awGamma_ne_zero_of_pow hr0 hr_pow (by omega)))

section CharZeroElim

variable [CharZero K]

private lemma awDeriv_iterate_add {r : K} (k : ℕ) (p q : K[X]) :
    (awDeriv r)^[k] (p + q) = (awDeriv r)^[k] p + (awDeriv r)^[k] q := by
  induction k with | zero => rfl | succ k ih => simp [Function.iterate_succ_apply', ih]

private lemma awDeriv_iterate_C_mul {r : K} (k : ℕ) (c : K) (p : K[X]) :
    (awDeriv r)^[k] (C c * p) = C c * (awDeriv r)^[k] p := by
  induction k with | zero => rfl | succ k ih => simp [Function.iterate_succ_apply', ih]

/-- Normalized `k`-th Askey–Wilson derivative of the three-term recurrence for `P` at index
`n + k - 1`, valid for all `k ≥ 1` and `n ≥ 1`. -/
theorem awDeriv_rec1 {r : K} (hr0 : r ≠ 0) (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1)
    {P : ℕ → K[X]} {B C_rec : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    C (awGamma r k) * awAvg r (monicAWDerivSeq r P (k - 1) n) +
      C (awDelta r k) * X * awDeriv r (monicAWDerivSeq r P (k - 1) n) =
    C (awGamma r (n + k) / awGamma r (n + 1)) * awDeriv r (monicAWDerivSeq r P (k - 1) (n + 1)) +
      C (B (n + k - 1)) * awDeriv r (monicAWDerivSeq r P (k - 1) n) +
      C (awGamma r n / awGamma r (n + k - 1) * C_rec (n + k - 1)) *
        awDeriv r (monicAWDerivSeq r P (k - 1) (n - 1)) := by
  have hr2 : r ^ 2 ≠ 1 := by simpa using hr_pow 1 le_rfl
  have hfn := awGammaFact_ne_zero_of_pow hr0 hr_pow n
  have hfnkm1 := awGammaFact_ne_zero_of_pow hr0 hr_pow (n + k - 1)
  have hγn1 := awGamma_ne_zero_of_pow hr0 hr_pow (show 1 ≤ n + 1 by omega)
  have hγnk := awGamma_ne_zero_of_pow hr0 hr_pow (show 1 ≤ n + k by omega)
  have hrec := congrArg (awDeriv r)^[k] (hrec1 (n + k - 1) (by omega))
  rw [awDeriv_iterate_X_mul hr0 hr2 hk, awDeriv_iterate_add, awDeriv_iterate_add,
    awDeriv_iterate_C_mul, awDeriv_iterate_C_mul, show n + k - 1 + 1 = n + k by omega] at hrec
  have hscale := congrArg (C (awGammaFact r n / awGammaFact r (n + k - 1)) * ·) hrec
  simp only [mul_add] at hscale
  have hD_km1 : ∀ m, awDeriv r (monicAWDerivSeq r P (k - 1) m) =
      C (awGammaFact r m / awGammaFact r (m + (k - 1))) * (awDeriv r)^[k] (P (m + (k - 1))) :=
    fun m ↦ by rw [monicAWDerivSeq_def, awDeriv_C_mul,
      ← Function.iterate_succ_apply' (awDeriv r) (k - 1), show (k - 1).succ = k by omega]
  have hGF_succ : ∀ {a : ℕ}, 1 ≤ a → awGammaFact r a = awGammaFact r (a - 1) * awGamma r a :=
    fun {a} ha ↦ by
      conv_lhs => rw [show a = (a - 1) + 1 by omega]
      rw [awGammaFact_succ, show a - 1 + 1 = a by omega]
  have hL1 : C (awGammaFact r n / awGammaFact r (n + k - 1)) *
      (C (awGamma r k) * awAvg r ((awDeriv r)^[k - 1] (P (n + k - 1)))) =
      C (awGamma r k) * awAvg r (monicAWDerivSeq r P (k - 1) n) := by
    rw [monicAWDerivSeq_def, awAvg_C_mul, show n + (k - 1) = n + k - 1 by omega]; ring
  have hL2 : C (awGammaFact r n / awGammaFact r (n + k - 1)) *
      (C (awDelta r k) * X * (awDeriv r)^[k] (P (n + k - 1))) =
      C (awDelta r k) * X * awDeriv r (monicAWDerivSeq r P (k - 1) n) := by
    rw [hD_km1 n, show n + (k - 1) = n + k - 1 by omega]; ring
  have hR1 : C (awGammaFact r n / awGammaFact r (n + k - 1)) * (awDeriv r)^[k] (P (n + k)) =
      C (awGamma r (n + k) / awGamma r (n + 1)) *
        awDeriv r (monicAWDerivSeq r P (k - 1) (n + 1)) := by
    rw [hD_km1 (n + 1), show n + 1 + (k - 1) = n + k by omega, ← mul_assoc, ← map_mul]; congr 2
    rw [awGammaFact_succ r n, hGF_succ (show 1 ≤ n + k by omega)]
    field_simp [hfn, hfnkm1, hγn1, hγnk]
  have hR2 : C (awGammaFact r n / awGammaFact r (n + k - 1)) *
      (C (B (n + k - 1)) * (awDeriv r)^[k] (P (n + k - 1))) =
      C (B (n + k - 1)) * awDeriv r (monicAWDerivSeq r P (k - 1) n) := by
    rw [hD_km1 n, show n + (k - 1) = n + k - 1 by omega]; ring
  have hR3 : C (awGammaFact r n / awGammaFact r (n + k - 1)) *
      (C (C_rec (n + k - 1)) * (awDeriv r)^[k] (P (n + k - 1 - 1))) =
      C (awGamma r n / awGamma r (n + k - 1) * C_rec (n + k - 1)) *
        awDeriv r (monicAWDerivSeq r P (k - 1) (n - 1)) := by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · rw [awDeriv_iterate_eq_zero_of_natDegree_lt r (by rw [(hP _).2]; omega), Nat.sub_self,
        monicAWDerivSeq_at_zero hr0 hr_pow hP (k - 1), awDeriv_one, mul_zero, mul_zero, mul_zero]
    · rw [hD_km1 (n - 1), show n - 1 + (k - 1) = n + k - 1 - 1 by omega,
        ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]; congr 2
      rw [hGF_succ hn, hGF_succ (show 1 ≤ n + k - 1 by omega)]
      field_simp [awGammaFact_ne_zero_of_pow hr0 hr_pow (n - 1),
        awGammaFact_ne_zero_of_pow hr0 hr_pow (n + k - 1 - 1),
        awGamma_ne_zero_of_pow hr0 hr_pow hn,
        awGamma_ne_zero_of_pow hr0 hr_pow (show 1 ≤ n + k - 1 by omega)]
  rw [hL1, hL2, hR1, hR2, hR3] at hscale; exact hscale

/-- Three-term recurrence for `P^{[k]}` rewritten in terms of `D_q P_m^{[k-1]}` at index `n - 1`,
valid for all `k ≥ 1` and `n ≥ 2`. -/
theorem awDeriv_rec2 {r : K} (hr0 : r ≠ 0) (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1)
    {P : ℕ → K[X]} {B_k C_k : ℕ → K} {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicAWDerivSeq r P k m =
        monicAWDerivSeq r P k (m + 1) + C (B_k m) * monicAWDerivSeq r P k m +
          C (C_k m) * monicAWDerivSeq r P k (m - 1)) :
    C (awGamma r n)⁻¹ * X * awDeriv r (monicAWDerivSeq r P (k - 1) n) =
      C (awGamma r (n + 1))⁻¹ * awDeriv r (monicAWDerivSeq r P (k - 1) (n + 1)) +
        C (B_k (n - 1) / awGamma r n) * awDeriv r (monicAWDerivSeq r P (k - 1) n) +
        C (C_k (n - 1) / awGamma r (n - 1)) * awDeriv r (monicAWDerivSeq r P (k - 1) (n - 1)) := by
  have h := hrec2 (n - 1) (by omega)
  have h1 := monicAWDerivSeq_succ_eq_awDeriv hr0 hr_pow P hk (n - 1)
  have h3 := monicAWDerivSeq_succ_eq_awDeriv hr0 hr_pow P hk (n - 1 - 1)
  rw [show n - 1 + 1 = n by omega] at h1 h; rw [show n - 1 - 1 + 1 = n - 1 by omega] at h3
  rw [h1, monicAWDerivSeq_succ_eq_awDeriv hr0 hr_pow P hk n, h3] at h
  simp only [div_eq_mul_inv, map_mul]; linear_combination h

private lemma elim_step_prev {r : K} (hr0 : r ≠ 0) (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1)
    {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicAWDerivSeq r P k m =
        monicAWDerivSeq r P k (m + 1) + C (B_k m) * monicAWDerivSeq r P k m +
          C (C_k m) * monicAWDerivSeq r P k (m - 1)) :
    C (awGamma r k / awGamma r (n - 1) * C_k (n - 1)) * awAvg r (monicAWDerivSeq r P (k - 1) n) +
      C (awDelta r k / awGamma r (n - 1) * C_k (n - 1) -
          C_rec (n + k - 1) / awGamma r (n + k - 1)) *
        X * awDeriv r (monicAWDerivSeq r P (k - 1) n) +
      C (-B (n + k - 1) * C_k (n - 1) / awGamma r (n - 1) +
          B_k (n - 1) * C_rec (n + k - 1) / awGamma r (n + k - 1)) *
        awDeriv r (monicAWDerivSeq r P (k - 1) n) =
    C (elimF r C_rec C_k k n) * awDeriv r (monicAWDerivSeq r P (k - 1) (n + 1)) := by
  have h1a := awDeriv_rec1 hr0 hr_pow hP hrec1 hk (show 1 ≤ n by omega)
  have h1b := awDeriv_rec2 hr0 hr_pow hk hn hrec2
  have hγ : ∀ m, 1 ≤ m → awGamma r m ≠ 0 := fun _ hm ↦ awGamma_ne_zero_of_pow hr0 hr_pow hm
  have hγn := hγ n (by omega); have hγnm1 := hγ (n - 1) (by omega)
  have hγn1 := hγ (n + 1) (by omega); have hγnkm1 := hγ (n + k - 1) (by omega)
  have hc1 := congrArg (C (C_k (n - 1) / awGamma r (n - 1)) * ·) h1a
  have hc2 := congrArg (C (awGamma r n / awGamma r (n + k - 1) * C_rec (n + k - 1)) * ·) h1b
  rw [elimF_def]
  have hC1 : C (C_k (n - 1) / awGamma r (n - 1)) * C (awGamma r k) =
      C (awGamma r k / awGamma r (n - 1) * C_k (n - 1)) := by
    rw [← map_mul]; congr 1; ring
  have hC2 : C (C_k (n - 1) / awGamma r (n - 1)) * C (awDelta r k) -
      C (awGamma r n / awGamma r (n + k - 1) * C_rec (n + k - 1)) * C (awGamma r n)⁻¹ =
      C (awDelta r k / awGamma r (n - 1) * C_k (n - 1) -
        C_rec (n + k - 1) / awGamma r (n + k - 1)) := by
    rw [← map_mul, ← map_mul, ← map_sub]; congr 1; field_simp [hγn, hγnm1, hγnkm1]
  have hC3 : C (C_k (n - 1) / awGamma r (n - 1)) * C (awGamma r (n + k) / awGamma r (n + 1)) -
      C (awGamma r n / awGamma r (n + k - 1) * C_rec (n + k - 1)) * C (awGamma r (n + 1))⁻¹ =
      C (awGamma r (n + k) / (awGamma r (n + 1) * awGamma r (n - 1)) * C_k (n - 1) -
        awGamma r n / (awGamma r (n + 1) * awGamma r (n + k - 1)) * C_rec (n + k - 1)) := by
    rw [← map_mul, ← map_mul, ← map_sub]; congr 1; field_simp [hγnm1, hγn1, hγnkm1]
  have hC4 : C (C_k (n - 1) / awGamma r (n - 1)) * C (B (n + k - 1)) -
      C (awGamma r n / awGamma r (n + k - 1) * C_rec (n + k - 1)) * C (B_k (n - 1) / awGamma r n) =
      -C (-B (n + k - 1) * C_k (n - 1) / awGamma r (n - 1) +
        B_k (n - 1) * C_rec (n + k - 1) / awGamma r (n + k - 1)) := by
    rw [← map_mul, ← map_mul, ← map_sub, ← map_neg]; congr 1; field_simp [hγn, hγnm1, hγnkm1]; ring
  linear_combination hc1 - hc2 - hC1 * awAvg r (monicAWDerivSeq r P (k - 1) n) -
    hC2 * (X * awDeriv r (monicAWDerivSeq r P (k - 1) n)) +
    hC3 * awDeriv r (monicAWDerivSeq r P (k - 1) (n + 1)) +
    hC4 * awDeriv r (monicAWDerivSeq r P (k - 1) n)

private lemma elim_step_next {r : K} (hr0 : r ≠ 0) (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1)
    {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicAWDerivSeq r P k m =
        monicAWDerivSeq r P k (m + 1) + C (B_k m) * monicAWDerivSeq r P k m +
          C (C_k m) * monicAWDerivSeq r P k (m - 1)) :
    C (awDelta r (n + 1) * awGamma r k / (awGamma r (n + 1) * awGamma r (n + 2))) * X *
        awDeriv r (monicAWDerivSeq r P (k - 1) (n + 1)) -
      C (awGamma r k / awGamma r (n + 2)) * awAvg r (monicAWDerivSeq r P (k - 1) (n + 1)) +
      C ((B (n + k) - awGamma r (n + k + 1) / awGamma r (n + 1) * B_k n) / awGamma r (n + 2)) *
        awDeriv r (monicAWDerivSeq r P (k - 1) (n + 1)) =
    C (elimF r C_rec C_k k (n + 1)) * awDeriv r (monicAWDerivSeq r P (k - 1) n) := by
  have hr2 : r ^ 2 ≠ 1 := by simpa using hr_pow 1 le_rfl
  have h1a := awDeriv_rec1 hr0 hr_pow hP hrec1 hk (show 1 ≤ n + 1 by omega)
  have h1b := awDeriv_rec2 hr0 hr_pow hk (show 2 ≤ n + 1 by omega) hrec2
  simp only [Nat.add_sub_cancel, show n + 1 + k = n + k + 1 by omega] at h1a h1b
  have hγ : ∀ m, 1 ≤ m → awGamma r m ≠ 0 := fun _ hm ↦ awGamma_ne_zero_of_pow hr0 hr_pow hm
  have hγn := hγ n hn; have hγn1 := hγ (n + 1) (by omega)
  have hγn2 := hγ (n + 2) (by omega); have hγnk := hγ (n + k) (by omega)
  have hc1 := congrArg (C (awGamma r (n + k + 1) / awGamma r (n + 2)) * ·) h1b
  have hc2 := congrArg (C (awGamma r (n + 2))⁻¹ * ·) h1a
  have hadd : awGamma r (n + k + 1) =
      awGamma r (n + 1) * awDelta r k + awDelta r (n + 1) * awGamma r k := by
    rw [show n + k + 1 = (n + 1) + k by omega, awGamma_add hr0 hr2]
  rw [elimF_def]; simp only [Nat.add_sub_cancel, show n + 1 + k = n + k + 1 by omega]
  have hC1 : C (awGamma r (n + k + 1) / awGamma r (n + 2)) * C (awGamma r (n + 1))⁻¹ -
      C (awGamma r (n + 2))⁻¹ * C (awDelta r k) =
      C (awDelta r (n + 1) * awGamma r k / (awGamma r (n + 1) * awGamma r (n + 2))) := by
    rw [← map_mul, ← map_mul, ← map_sub]; congr 1; rw [hadd]; field_simp [hγn1, hγn2]; ring
  have hC2 : C (awGamma r (n + 2))⁻¹ * C (awGamma r k) = C (awGamma r k / awGamma r (n + 2)) := by
    rw [← map_mul, mul_comm, div_eq_mul_inv]
  have hC4 : C (awGamma r (n + k + 1) / awGamma r (n + 2)) * C (B_k n / awGamma r (n + 1)) -
      C (awGamma r (n + 2))⁻¹ * C (B (n + k)) =
      -C ((B (n + k) - awGamma r (n + k + 1) / awGamma r (n + 1) * B_k n) / awGamma r (n + 2)) := by
    rw [← map_mul, ← map_mul, ← map_sub, ← map_neg]; congr 1; field_simp [hγn1, hγn2]; ring
  have hC5 : C (awGamma r (n + k + 1) / awGamma r (n + 2)) * C (C_k n / awGamma r n) -
      C (awGamma r (n + 2))⁻¹ * C (awGamma r (n + 1) / awGamma r (n + k) * C_rec (n + k)) =
      C (awGamma r (n + k + 1) / (awGamma r (n + 2) * awGamma r n) * C_k n -
        awGamma r (n + 1) / (awGamma r (n + 2) * awGamma r (n + k)) * C_rec (n + k)) := by
    rw [← map_mul, ← map_mul, ← map_sub]; congr 1; field_simp [hγn, hγn2, hγnk]
  linear_combination hc1 - hc2 - hC1 * (X * awDeriv r (monicAWDerivSeq r P (k - 1) (n + 1))) +
    hC2 * awAvg r (monicAWDerivSeq r P (k - 1) (n + 1)) +
    hC4 * awDeriv r (monicAWDerivSeq r P (k - 1) (n + 1)) +
    hC5 * awDeriv r (monicAWDerivSeq r P (k - 1) n)

private lemma elimD_coeff_identities {r : K} (hr0 : r ≠ 0) (hr2 : r ^ 2 ≠ 1)
    (C_rec C_k : ℕ → K) (k n : ℕ) :
    C (awGamma r k / awGamma r (n - 1) * C_k (n - 1)) * C (awAlpha r ^ 2 - 1) +
        C (awDelta r k / awGamma r (n - 1) * C_k (n - 1) -
          C_rec (n + k - 1) / awGamma r (n + k - 1)) * C (awAlpha r) =
      C (awDelta r (k + 1) / awGamma r (n - 1) * C_k (n - 1) -
        awAlpha r / awGamma r (n + k - 1) * C_rec (n + k - 1)) ∧
    C (awGamma r k / awGamma r (n - 1) * C_k (n - 1)) * C (awAlpha r) +
        C (awDelta r k / awGamma r (n - 1) * C_k (n - 1) -
          C_rec (n + k - 1) / awGamma r (n + k - 1)) =
      C (awGamma r (k + 1) / awGamma r (n - 1) * C_k (n - 1) -
        C_rec (n + k - 1) / awGamma r (n + k - 1)) :=
  ⟨by rw [← map_mul, ← map_mul, ← map_add]; congr 1; rw [awDelta_add_one hr0 hr2 k]; ring,
   by rw [← map_mul, ← map_add]; congr 1; rw [awGamma_add_one hr0 hr2 k]; ring⟩

private lemma elimDTilde_coeff_identities {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) (k n : ℕ) :
    C (awDelta r (n + 1) * awGamma r k / (awGamma r (n + 1) * awGamma r (n + 2))) *
          C (awAlpha r) -
        C (awGamma r k / awGamma r (n + 2)) * C (awAlpha r ^ 2 - 1) =
      C (awDelta r n * awGamma r k / (awGamma r (n + 1) * awGamma r (n + 2))) ∧
    C (awDelta r (n + 1) * awGamma r k / (awGamma r (n + 1) * awGamma r (n + 2))) -
        C (awGamma r k / awGamma r (n + 2)) * C (awAlpha r) =
      -C (awGamma r n * awGamma r k / (awGamma r (n + 1) * awGamma r (n + 2))) := by
  have hr2 : r ^ 2 ≠ 1 := by simpa using hr_pow 1 le_rfl
  have hγn1 := awGamma_ne_zero_of_pow hr0 hr_pow (show 1 ≤ n + 1 by omega)
  have hγn2 := awGamma_ne_zero_of_pow hr0 hr_pow (show 1 ≤ n + 2 by omega)
  refine ⟨?_, ?_⟩
  · rw [← map_mul, ← map_mul, ← map_sub]; congr 1; field_simp [hγn1, hγn2]
    linear_combination awGamma r k * awDelta_mul_awAlpha_sub hr0 hr2 n
  · rw [← map_mul, ← map_sub, ← map_neg]; congr 1; field_simp [hγn1, hγn2]
    linear_combination awGamma r k * awDelta_sub_awAlpha_mul_awGamma hr0 hr2 n

/-- Averaging elimination identity relating `S_q D_q P_n^{[k-1]}`, `D_q^2 P_n^{[k-1]}`, and
`P_n^{[k-1]}` to `F_n S_q D_q P_{n+1}^{[k-1]}` for all `k ≥ 1` and `n ≥ 2`. -/
theorem elim_eq_three {r : K} (hr0 : r ≠ 0) (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1)
    {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicAWDerivSeq r P k m =
        monicAWDerivSeq r P k (m + 1) + C (B_k m) * monicAWDerivSeq r P k m +
          C (C_k m) * monicAWDerivSeq r P k (m - 1)) :
    elimD r B C_rec B_k C_k k n * awAvg r (awDeriv r (monicAWDerivSeq r P (k - 1) n)) +
      C (elimE r C_rec C_k k n) * awU2 r * awDeriv r (awDeriv r (monicAWDerivSeq r P (k - 1) n)) +
      C (awGamma r k / awGamma r (n - 1) * C_k (n - 1)) * monicAWDerivSeq r P (k - 1) n =
    C (elimF r C_rec C_k k n) * awAvg r (awDeriv r (monicAWDerivSeq r P (k - 1) (n + 1))) := by
  have hr2 : r ^ 2 ≠ 1 := by simpa using hr_pow 1 le_rfl
  have h := congrArg (awAvg r) (elim_step_prev hr0 hr_pow hP hrec1 hk hn hrec2)
  simp only [(awAvg r).map_add, awAvg_C_mul, mul_assoc, awAvg_awAvg hr0 hr2, awAvg_X_mul hr0 hr2,
    awU1_def] at h; rw [elimD_def, elimE_def]
  obtain ⟨hC1, hC2⟩ := elimD_coeff_identities hr0 hr2 C_rec C_k k n
  linear_combination h - hC1 * (X * awAvg r (awDeriv r (monicAWDerivSeq r P (k - 1) n))) -
    hC2 * (awU2 r * awDeriv r (awDeriv r (monicAWDerivSeq r P (k - 1) n)))

/-- Derivative elimination identity relating `D_q^2 P_n^{[k-1]}` and `S_q D_q P_n^{[k-1]}` to
`F_n D_q^2 P_{n+1}^{[k-1]}` for all `k ≥ 1` and `n ≥ 2`. -/
theorem elim_eq_three_b {r : K} (hr0 : r ≠ 0) (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1)
    {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicAWDerivSeq r P k m =
        monicAWDerivSeq r P k (m + 1) + C (B_k m) * monicAWDerivSeq r P k m +
          C (C_k m) * monicAWDerivSeq r P k (m - 1)) :
    elimD r B C_rec B_k C_k k n * awDeriv r (awDeriv r (monicAWDerivSeq r P (k - 1) n)) +
      C (elimE r C_rec C_k k n) * awAvg r (awDeriv r (monicAWDerivSeq r P (k - 1) n)) =
    C (elimF r C_rec C_k k n) * awDeriv r (awDeriv r (monicAWDerivSeq r P (k - 1) (n + 1))) := by
  have hr2 : r ^ 2 ≠ 1 := by simpa using hr_pow 1 le_rfl
  have h := congrArg (awDeriv r) (elim_step_prev hr0 hr_pow hP hrec1 hk hn hrec2)
  simp only [(awDeriv r).map_add, awDeriv_C_mul, mul_assoc, awDeriv_awAvg hr0 hr2,
    awDeriv_X_mul hr0 hr2, awU1_def] at h
  rw [elimD_def, elimE_def]; obtain ⟨hC1, hC2⟩ := elimD_coeff_identities hr0 hr2 C_rec C_k k n
  linear_combination h - hC1 * (X * awDeriv r (awDeriv r (monicAWDerivSeq r P (k - 1) n))) -
    hC2 * awAvg r (awDeriv r (monicAWDerivSeq r P (k - 1) n))

/-- Dual averaging elimination identity relating `S_q D_q P_{n+1}^{[k-1]}`, `D_q^2 P_{n+1}^{[k-1]}`,
and `P_{n+1}^{[k-1]}` to `F_{n+1} S_q D_q P_n^{[k-1]}` for all `k ≥ 1` and `n ≥ 1`. -/
theorem elim_eq_four {r : K} (hr0 : r ≠ 0) (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1)
    {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicAWDerivSeq r P k m =
        monicAWDerivSeq r P k (m + 1) + C (B_k m) * monicAWDerivSeq r P k m +
          C (C_k m) * monicAWDerivSeq r P k (m - 1)) :
    elimDTilde r B B_k k n * awAvg r (awDeriv r (monicAWDerivSeq r P (k - 1) (n + 1))) -
      C (elimETilde r k n) * awU2 r * awDeriv r (awDeriv r (monicAWDerivSeq r P (k - 1) (n + 1))) -
      C (awGamma r k / awGamma r (n + 2)) * monicAWDerivSeq r P (k - 1) (n + 1) =
    C (elimF r C_rec C_k k (n + 1)) * awAvg r (awDeriv r (monicAWDerivSeq r P (k - 1) n)) := by
  have hr2 : r ^ 2 ≠ 1 := by simpa using hr_pow 1 le_rfl
  have h := congrArg (awAvg r) (elim_step_next hr0 hr_pow hP hrec1 hk hn hrec2)
  simp only [(awAvg r).map_add, (awAvg r).map_sub, awAvg_C_mul, mul_assoc, awAvg_awAvg hr0 hr2,
    awAvg_X_mul hr0 hr2, awU1_def] at h
  rw [elimDTilde_def, elimETilde_def]
  obtain ⟨hC1, hC2⟩ := elimDTilde_coeff_identities hr0 hr_pow k n
  linear_combination h - hC1 * (X * awAvg r (awDeriv r (monicAWDerivSeq r P (k - 1) (n + 1)))) -
    hC2 * (awU2 r * awDeriv r (awDeriv r (monicAWDerivSeq r P (k - 1) (n + 1))))

/-- Dual derivative elimination identity relating `D_q^2 P_{n+1}^{[k-1]}` and
`S_q D_q P_{n+1}^{[k-1]}` to `F_{n+1} D_q^2 P_n^{[k-1]}` for all `k ≥ 1` and `n ≥ 1`. -/
theorem elim_eq_three_a {r : K} (hr0 : r ≠ 0) (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1)
    {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicAWDerivSeq r P k m =
        monicAWDerivSeq r P k (m + 1) + C (B_k m) * monicAWDerivSeq r P k m +
          C (C_k m) * monicAWDerivSeq r P k (m - 1)) :
    elimDTilde r B B_k k n * awDeriv r (awDeriv r (monicAWDerivSeq r P (k - 1) (n + 1))) -
      C (elimETilde r k n) * awAvg r (awDeriv r (monicAWDerivSeq r P (k - 1) (n + 1))) =
    C (elimF r C_rec C_k k (n + 1)) * awDeriv r (awDeriv r (monicAWDerivSeq r P (k - 1) n)) := by
  have hr2 : r ^ 2 ≠ 1 := by simpa using hr_pow 1 le_rfl
  have h := congrArg (awDeriv r) (elim_step_next hr0 hr_pow hP hrec1 hk hn hrec2)
  simp only [(awDeriv r).map_add, (awDeriv r).map_sub, awDeriv_C_mul, mul_assoc,
    awDeriv_awAvg hr0 hr2, awDeriv_X_mul hr0 hr2, awU1_def] at h
  rw [elimDTilde_def, elimETilde_def]
  obtain ⟨hC1, hC2⟩ := elimDTilde_coeff_identities hr0 hr_pow k n
  linear_combination h - hC1 * (X * awDeriv r (awDeriv r (monicAWDerivSeq r P (k - 1) (n + 1)))) -
    hC2 * awAvg r (awDeriv r (monicAWDerivSeq r P (k - 1) (n + 1)))

/-- Second-order difference-derivative relation satisfied by `P_n^{[k-1]}` with coefficients
`elimPolyF` and `elimPolyG` for all `k ≥ 1` and `n ≥ 2`, valid without assuming `F_n ≠ 0`. -/
theorem elim_eq_six {r : K} (hr0 : r ≠ 0) (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1)
    {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicAWDerivSeq r P k m =
        monicAWDerivSeq r P k (m + 1) + C (B_k m) * monicAWDerivSeq r P k m +
          C (C_k m) * monicAWDerivSeq r P k (m - 1)) :
    elimPolyF r B C_rec B_k C_k k n * awDeriv r (awDeriv r (monicAWDerivSeq r P (k - 1) n)) +
      elimPolyG r B C_rec B_k C_k k n * awAvg r (awDeriv r (monicAWDerivSeq r P (k - 1) n)) +
      C (awGamma r k / awGamma r (n - 1) * elimETilde r k n * C_k (n - 1)) *
        monicAWDerivSeq r P (k - 1) n = 0 := by
  have h3 := elim_eq_three hr0 hr_pow hP hrec1 hk hn hrec2
  have h3b := elim_eq_three_b hr0 hr_pow hP hrec1 hk hn hrec2
  have h3a := elim_eq_three_a hr0 hr_pow hP hrec1 hk (show 1 ≤ n by omega) hrec2
  rw [elimPolyF_def, elimPolyG_def]; simp only [map_mul] at h3 h3a ⊢
  linear_combination C (elimETilde r k n) * h3 -
    elimDTilde r B B_k k n * h3b - C (elimF r C_rec C_k k n) * h3a

/-- Companion second-order difference-derivative relation satisfied by `P_{n+1}^{[k-1]}` with the
same coefficients `elimPolyF` and `elimPolyG` at index `n`, valid for all `k ≥ 1` and `n ≥ 2`
without dividing by `D_n` or `F_n`. -/
theorem elim_eq_seven {r : K} (hr0 : r ≠ 0) (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1)
    {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicAWDerivSeq r P k m =
        monicAWDerivSeq r P k (m + 1) + C (B_k m) * monicAWDerivSeq r P k m +
          C (C_k m) * monicAWDerivSeq r P k (m - 1)) :
    elimPolyF r B C_rec B_k C_k k n * awDeriv r (awDeriv r (monicAWDerivSeq r P (k - 1) (n + 1))) +
      elimPolyG r B C_rec B_k C_k k n * awAvg r (awDeriv r (monicAWDerivSeq r P (k - 1) (n + 1))) +
      C (awGamma r k / awGamma r (n + 2) * elimE r C_rec C_k k n) *
        monicAWDerivSeq r P (k - 1) (n + 1) = 0 := by
  have h4 := elim_eq_four hr0 hr_pow hP hrec1 hk (show 1 ≤ n by omega) hrec2
  have h3a := elim_eq_three_a hr0 hr_pow hP hrec1 hk (show 1 ≤ n by omega) hrec2
  have h3b := elim_eq_three_b hr0 hr_pow hP hrec1 hk hn hrec2
  rw [elimPolyF_def, elimPolyG_def]; simp only [map_mul] at h4 ⊢
  linear_combination -C (elimE r C_rec C_k k n) * h4 - elimD r B C_rec B_k C_k k n * h3a -
    C (elimF r C_rec C_k k (n + 1)) * h3b

end CharZeroElim

end EliminationIdentities

end Papers.arxiv_2202_02637
