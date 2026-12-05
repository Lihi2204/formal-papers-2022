module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey P. Suetin, "On Some Algebraic
   Properties of Hermite--Pad\'e Polynomials", arXiv:2202.11809 (v1),
   https://arxiv.org/abs/2202.11809. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.Exp
public import Papers.arxiv_2202_11809.HermitePadeMatrix
public import Papers.arxiv_2202_11809.PadeCaseMOne

import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Exponential Perfection, Non-Vacuity Witnesses, and Statement-Discrepancy Counterexamples

Establishes Hermite--Mahler perfection (`IsGeneralPosition`) of formal exponential systems
$(\exp(c_0 \zeta), \dots, \exp(c_{r-1} \zeta))$ with pairwise distinct parameters over any
characteristic-zero field, constructs concrete intended-domain non-vacuity witnesses for the
two-function Padé (`m = 1`) and Hermite--Padé (`m = 2`) polynomial matrix inversion theorems
(including closed-form Type I and Type II families satisfying $M_1(z) M_2(z) = I_3$), proves
uniqueness of zero-normalized Type I rows and Type II columns, and provides explicit compiling
counterexamples for the two statement discrepancies in `main.tex`.

## Main declarations

* `Papers.«arxiv-2202.11809».expPowerSeries`,
  `Papers.«arxiv-2202.11809».isGeneralPosition_expPowerSeries`: rescaled formal exponential series
  $\exp(c \zeta) \in K\llbracket X \rrbracket$ and Hermite--Mahler perfection (`IsGeneralPosition`)
  for any injective parameter tuple `c : Fin r → K` over `[Field K] [CharZero K]`.
* `Papers.«arxiv-2202.11809».eq_of_isSuetinTypeIRow_eval_zero_eq_one`,
  `Papers.«arxiv-2202.11809».eq_of_isSuetinTypeIICol_eval_zero_eq_one`: uniqueness of Type I rows
  and Type II columns normalized by $Q^{(k)}_k(0) = 1$ and $P^{(s)}_s(0) = 1$ under uniform Type I
  normality `IsTypeINormal f (fun _ ↦ n)`.
* `Papers.«arxiv-2202.11809».expPair`, `Papers.«arxiv-2202.11809».expPairGeneralPosition`,
  `Papers.«arxiv-2202.11809».expTripleSym`, `Papers.«arxiv-2202.11809».expTriple012`,
  `Papers.«arxiv-2202.11809».expTripleSymTypeIQ`, `Papers.«arxiv-2202.11809».expTripleSymTypeIIP`,
  `Papers.«arxiv-2202.11809».suetinMatrix1_mul_suetinMatrix2_expTripleSym`: concrete `m = 1` and
  `m = 2` exponential general-position witnesses and closed-form Type I / Type II polynomial
  families satisfying $M_1(z) M_2(z) = I_3$.
* `Papers.«arxiv-2202.11809».counterexample315Row`,
  `Papers.«arxiv-2202.11809».counterexample_main_tex_315`: counterexample on
  `[1, exp(ζ), exp(2ζ)]` (`m = 2, n = 1, k = 1`) in general position where the unique normalized
  Type I row has $\deg Q^{(1)}_1 = 0$, refuting both the literal $\deg Q^{(k)}_k = k$ and the
  intended $\deg Q^{(k)}_k = n$.
* `Papers.«arxiv-2202.11809».counterexample324Tuple`,
  `Papers.«arxiv-2202.11809».counterexample324Col`,
  `Papers.«arxiv-2202.11809».counterexample_main_tex_324`: polynomial-series tuple (`m = 2, n = 2,
  s = 0`) that is Type I normal at both `(2, 2, 2)` and `(4, 4, 4)` and Type II normal at
  `(mn - 1, mn - 1, mn - 1) = (3, 3, 3)`, yet whose unique normalized Type II column has
  $\deg P^{(0)}_0 = 3 < 4 = mn$.

## Source correspondence

`main.tex` (`arXiv:2202.11809v1`):
* Section 2 (`main.tex:252-302`): intended-domain `m = 1` general-position instantiation via
  `[1, exp(1/z)]` (`expPair`, `expPairGeneralPosition`).
* Section 3 (`main.tex:304-369`, `\label{the1}`): intended-domain `m = 2` general-position
  instantiations via `[1, exp(-1/z), exp(1/z)]` and `[1, exp(1/z), exp(2/z)]`, plus explicit
  `n = 1` closed-form matrices $M_1(z), M_2(z) \in \mathrm{GL}(3, \mathbb{Q}[z])$.
-/

public section

namespace Papers.arxiv_2202_11809

open scoped PowerSeries Polynomial Matrix

/-! ### 1. Rescaled exponential power series and Hermite--Mahler general position -/

section ExponentialPerfection

/-- Formal exponential power series $\exp(c X) = \sum_{n \ge 0} \frac{c^n}{n!} X^n$ in `K⟦X⟧`,
defined by rescaling `PowerSeries.exp K` by `c`. -/
noncomputable def expPowerSeries (K : Type*) [CommRing K] [Algebra ℚ K] (c : K) : K⟦X⟧ :=
  PowerSeries.rescale c (PowerSeries.exp K)

/-- Unfolding identity for `expPowerSeries`. -/
theorem expPowerSeries_def (K : Type*) [CommRing K] [Algebra ℚ K] (c : K) :
    expPowerSeries K c = PowerSeries.rescale c (PowerSeries.exp K) := by rfl

/-- The `n`-th coefficient of `expPowerSeries K c` is `c ^ n * algebraMap ℚ K (1 / n!)`. -/
theorem coeff_expPowerSeries (K : Type*) [CommRing K] [Algebra ℚ K] (c : K) (n : ℕ) :
    (expPowerSeries K c).coeff n = c ^ n * algebraMap ℚ K (1 / (n.factorial : ℚ)) := by
  rw [expPowerSeries_def, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]

/-- The degree-zero coefficient of `expPowerSeries K c` is `1`. -/
@[simp]
theorem coeff_zero_expPowerSeries (K : Type*) [CommRing K] [Algebra ℚ K] (c : K) :
    (expPowerSeries K c).coeff 0 = 1 := by
  rw [coeff_expPowerSeries]
  simp

/-- The constant coefficient of `expPowerSeries K c` is `1`. -/
@[simp]
theorem constantCoeff_expPowerSeries (K : Type*) [CommRing K] [Algebra ℚ K] (c : K) :
    PowerSeries.constantCoeff (expPowerSeries K c) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_expPowerSeries]

/-- Rescaling `exp` by `0` gives the constant power series `1`. -/
@[simp]
theorem expPowerSeries_zero (K : Type*) [CommRing K] [Algebra ℚ K] :
    expPowerSeries K 0 = 1 := by
  rw [expPowerSeries_def, PowerSeries.rescale_zero_apply, PowerSeries.constantCoeff_exp, map_one]

/-- Rescaling `exp` by `1` recovers `PowerSeries.exp K`. -/
@[simp]
theorem expPowerSeries_one (K : Type*) [CommRing K] [Algebra ℚ K] :
    expPowerSeries K 1 = PowerSeries.exp K := by
  simp [expPowerSeries_def]

/-- Addition law $\exp(a X) \exp(b X) = \exp((a + b) X)$ for `expPowerSeries`. -/
theorem expPowerSeries_mul (K : Type*) [CommRing K] [Algebra ℚ K] (a b : K) :
    expPowerSeries K a * expPowerSeries K b = expPowerSeries K (a + b) :=
  PowerSeries.exp_mul_exp_eq_exp_add a b

/-- Formal differential equation $\frac{d}{dX} \exp(c X) = c \exp(c X)$. -/
theorem derivative_expPowerSeries (K : Type*) [CommRing K] [Algebra ℚ K] (c : K) :
    PowerSeries.derivative (expPowerSeries K c) = PowerSeries.C c * expPowerSeries K c := by
  ext n
  have hexp := congrArg (PowerSeries.coeff n) (PowerSeries.derivative_exp K)
  rw [PowerSeries.coeff_derivative] at hexp
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, expPowerSeries_def,
    PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, pow_succ', mul_assoc, hexp]
  ring

private noncomputable def expDiffPoly {K : Type*} [CommRing K] (a : K) : ℕ → K[X] → K[X]
  | 0, P => P
  | d + 1, P => Polynomial.derivative (expDiffPoly a d P) + Polynomial.C a * expDiffPoly a d P

private lemma iterate_derivative_add {K : Type*} [CommRing K] (d : ℕ) (f g : K⟦X⟧) :
    (PowerSeries.derivative (R := K))^[d] (f + g) =
      (PowerSeries.derivative (R := K))^[d] f + (PowerSeries.derivative (R := K))^[d] g := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [Function.iterate_succ_apply', ih, map_add]

private lemma iterate_derivative_sum {K ι : Type*} [CommRing K] (d : ℕ) (s : Finset ι)
    (f : ι → K⟦X⟧) :
    (PowerSeries.derivative (R := K))^[d] (∑ i ∈ s, f i) =
      ∑ i ∈ s, (PowerSeries.derivative (R := K))^[d] (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    induction d with
    | zero => simp
    | succ d ih => rw [Function.iterate_succ_apply', ih, Finset.sum_empty, map_zero,
        Finset.sum_empty]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, iterate_derivative_add, ih, Finset.sum_insert hx]

private lemma iterate_derivative_poly_mul_expPowerSeries {K : Type*} [CommRing K] [Algebra ℚ K]
    (a : K) (d : ℕ) (P : K[X]) :
    (PowerSeries.derivative (R := K))^[d] ((P : K⟦X⟧) * expPowerSeries K a) =
      ((expDiffPoly a d P : K[X]) : K⟦X⟧) * expPowerSeries K a := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      PowerSeries.derivative_coe, derivative_expPowerSeries]
    simp only [expDiffPoly, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C]
    ring

private lemma degree_expDiffPoly {K : Type*} [Field K] {a : K} (ha : a ≠ 0) (d : ℕ) (P : K[X]) :
    (expDiffPoly a d P).degree = P.degree := by
  induction d with
  | zero => rfl
  | succ d ih =>
    dsimp only [expDiffPoly]
    set Q := expDiffPoly a d P
    by_cases hQ : Q = 0
    · rw [← ih, hQ]
      simp
    · have hC : (Polynomial.C a * Q).degree = Q.degree := Polynomial.degree_C_mul ha
      have hlt : (Polynomial.derivative Q).degree < (Polynomial.C a * Q).degree := by
        rw [hC]
        exact Polynomial.degree_derivative_lt hQ
      rw [Polynomial.degree_add_eq_right_of_degree_lt hlt, hC, ih]

private lemma expDiffPoly_mem_degreeLT {K : Type*} [Field K] {a : K} (ha : a ≠ 0) (d M : ℕ)
    {P : K[X]} (hP : P ∈ Polynomial.degreeLT K M) :
    expDiffPoly a d P ∈ Polynomial.degreeLT K M := by
  rw [Polynomial.mem_degreeLT, degree_expDiffPoly ha d P]
  exact Polynomial.mem_degreeLT.mp hP

private lemma expDiffPoly_eq_zero_of_eq_zero {K : Type*} [Field K] {a : K} (ha : a ≠ 0) (d : ℕ)
    {P : K[X]} (h : expDiffPoly a d P = 0) : P = 0 := by
  rw [← Polynomial.degree_eq_bot, ← degree_expDiffPoly ha d P, h, Polynomial.degree_zero]

private lemma iterate_derivative_coe_eq_zero {K : Type*} [CommRing K] {M : ℕ} {P : K[X]}
    (hP : P ∈ Polynomial.degreeLT K M) :
    (PowerSeries.derivative (R := K))^[M] (P : K⟦X⟧) = 0 := by
  ext k
  rw [PowerSeries.coeff_iterate_derivative, Polynomial.coeff_coe, map_zero]
  have hlt : P.degree < ((k + M : ℕ) : WithBot ℕ) :=
    lt_of_lt_of_le (Polynomial.mem_degreeLT.mp hP) (Nat.cast_le.mpr (Nat.le_add_left M k))
  rw [Polynomial.coeff_eq_zero_of_degree_lt hlt, mul_zero]

/-- Hermite--Mahler perfection of exponential systems: for any pairwise distinct family
`c : Fin r → K` over a characteristic-zero field `K`, the formal exponential tuple
`fun j ↦ expPowerSeries K (c j)` is in general position (`IsGeneralPosition`), i.e., every Type I
multi-index `N : Fin r → ℕ` is normal. -/
theorem isGeneralPosition_expPowerSeries {K : Type*} [Field K] [CharZero K] {r : ℕ}
    {c : Fin r → K} (hc : Function.Injective c) :
    IsGeneralPosition (fun j ↦ expPowerSeries K (c j)) := by
  induction r with
  | zero =>
    rw [isGeneralPosition_iff]
    intro N
    rw [isTypeINormal_iff]
    intro A _ _ j
    exact Fin.elim0 j
  | succ r ih =>
    rw [isGeneralPosition_iff]
    intro N
    rw [isTypeINormal_iff]
    intro A hAdeg hAvan
    let c' : Fin (r + 1) → K := fun j ↦ c j - c 0
    have hc'_zero : c' 0 = 0 := sub_self (c 0)
    have hc'_succ_ne : ∀ i : Fin r, c' i.succ ≠ 0 := fun i h0 ↦
      Fin.succ_ne_zero i (hc (sub_eq_zero.mp h0))
    have hc'_inj : Function.Injective (fun i : Fin r ↦ c' i.succ) := fun i₁ i₂ heq ↦
      Fin.succ_injective r (hc (by dsimp only [c'] at heq; exact sub_left_inj.mp heq))
    let S : K⟦X⟧ := ∑ j : Fin (r + 1), (A j : K⟦X⟧) * expPowerSeries K (c j)
    let S' : K⟦X⟧ := ∑ j : Fin (r + 1), (A j : K⟦X⟧) * expPowerSeries K (c' j)
    have hS'_eq : S' = S * expPowerSeries K (-c 0) := by
      dsimp only [S, S', c']
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_assoc, expPowerSeries_mul, ← sub_eq_add_neg]
    have hS'_van : ∀ k < ∑ j : Fin (r + 1), N j, S'.coeff k = 0 := by
      intro k hk
      rw [hS'_eq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx' := Finset.mem_range.mp hx
      rw [hAvan x (by omega), zero_mul]
    have hS'_split : S' = (A 0 : K⟦X⟧) +
        ∑ i : Fin r, (A i.succ : K⟦X⟧) * expPowerSeries K (c' i.succ) := by
      dsimp only [S']
      rw [Fin.sum_univ_succ, hc'_zero, expPowerSeries_zero, mul_one]
    let B : Fin r → K[X] := fun i ↦ expDiffPoly (c' i.succ) (N 0) (A i.succ)
    have hD_S' : (PowerSeries.derivative (R := K))^[N 0] S' =
        ∑ i : Fin r, (B i : K⟦X⟧) * expPowerSeries K (c' i.succ) := by
      rw [hS'_split, iterate_derivative_add, iterate_derivative_coe_eq_zero (hAdeg 0), zero_add,
        iterate_derivative_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact iterate_derivative_poly_mul_expPowerSeries (c' i.succ) (N 0) (A i.succ)
    have hB_deg : ∀ i : Fin r, B i ∈ Polynomial.degreeLT K (N i.succ) := fun i ↦
      expDiffPoly_mem_degreeLT (hc'_succ_ne i) (N 0) (N i.succ) (hAdeg i.succ)
    have hB_van : ∀ k < ∑ i : Fin r, N i.succ,
        (∑ i : Fin r, (B i : K⟦X⟧) * expPowerSeries K (c' i.succ)).coeff k = 0 := by
      intro k hk
      rw [← hD_S', PowerSeries.coeff_iterate_derivative]
      have hkN : k + N 0 < ∑ j : Fin (r + 1), N j := by
        rw [Fin.sum_univ_succ]
        omega
      rw [hS'_van (k + N 0) hkN, mul_zero]
    have hB_zero : ∀ i : Fin r, B i = 0 :=
      (isTypeINormal_iff _ _).mp ((isGeneralPosition_iff _).mp (ih hc'_inj) (fun i ↦ N i.succ))
        B hB_deg hB_van
    have hA_succ : ∀ i : Fin r, A i.succ = 0 := fun i ↦
      expDiffPoly_eq_zero_of_eq_zero (hc'_succ_ne i) (N 0) (hB_zero i)
    have hS'_A0 : S' = (A 0 : K⟦X⟧) := by
      rw [hS'_split]
      have hsum0 : (∑ i : Fin r, (A i.succ : K⟦X⟧) * expPowerSeries K (c' i.succ)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [hA_succ i]
      rw [hsum0, add_zero]
    have hA0 : A 0 = 0 := by
      ext k
      rw [Polynomial.coeff_zero]
      by_cases hk : k < N 0
      · have hk' : k < ∑ j : Fin (r + 1), N j := by
          rw [Fin.sum_univ_succ]
          omega
        have hc0 := hS'_van k hk'
        rwa [hS'_A0, Polynomial.coeff_coe] at hc0
      · have hlt : (A 0).degree < (k : WithBot ℕ) :=
          lt_of_lt_of_le (Polynomial.mem_degreeLT.mp (hAdeg 0)) (Nat.cast_le.mpr (by omega))
        exact Polynomial.coeff_eq_zero_of_degree_lt hlt
    intro j
    exact Fin.cases hA0 hA_succ j

end ExponentialPerfection

/-! ### 2. Uniqueness of normalized Type I rows and Type II columns -/

section NormalizedUniqueness

/-- Closure of `IsSuetinTypeIRow` under subtraction of two Type I row tuples. -/
theorem isSuetinTypeIRow_sub {K : Type*} [CommRing K] {m n : ℕ} {f : Fin (m + 1) → K⟦X⟧}
    {k : Fin (m + 1)} {Q₁ Q₂ : Fin (m + 1) → K[X]}
    (h₁ : IsSuetinTypeIRow f n k Q₁) (h₂ : IsSuetinTypeIRow f n k Q₂) :
    IsSuetinTypeIRow f n k (Q₁ - Q₂) := by
  rcases (isSuetinTypeIRow_iff f n k Q₁).mp h₁ with ⟨hoff₁, hself₁, hbig₁⟩
  rcases (isSuetinTypeIRow_iff f n k Q₂).mp h₂ with ⟨hoff₂, hself₂, hbig₂⟩
  refine (isSuetinTypeIRow_iff f n k (Q₁ - Q₂)).mpr ⟨?_, ?_, ?_⟩
  · intro j hj
    exact Polynomial.natDegree_sub_le (Q₁ j) (Q₂ j) |>.trans (max_le (hoff₁ j hj) (hoff₂ j hj))
  · exact Polynomial.natDegree_sub_le (Q₁ k) (Q₂ k) |>.trans (max_le hself₁ hself₂)
  · have hdiff :
        (∑ j : Fin (m + 1),
          (if j = k then polyAtInfty K ((Q₁ - Q₂) j)
            else zInfty K * polyAtInfty K ((Q₁ - Q₂) j)) * (f j : LaurentSeries K)) =
          (∑ j : Fin (m + 1),
            (if j = k then polyAtInfty K (Q₁ j) else zInfty K * polyAtInfty K (Q₁ j)) *
              (f j : LaurentSeries K)) -
            ∑ j : Fin (m + 1),
              (if j = k then polyAtInfty K (Q₂ j) else zInfty K * polyAtInfty K (Q₂ j)) *
                (f j : LaurentSeries K) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j = k
      · simp only [hj, ↓reduceIte, Pi.sub_apply, map_sub]
        ring
      · simp only [hj, ↓reduceIte, Pi.sub_apply, map_sub]
        ring
    rw [hdiff]
    exact isBigOInfty_sub hbig₁ hbig₂

/-- Under uniform Type I normality `IsTypeINormal f (fun _ ↦ n)`, the Type I row tuple `Q`
normalized by `(Q k).eval 0 = 1` is unique. -/
theorem eq_of_isSuetinTypeIRow_eval_zero_eq_one {K : Type*} [CommRing K] {m n : ℕ}
    (hn : 1 ≤ n) {f : Fin (m + 1) → K⟦X⟧} (hN : IsTypeINormal f (fun _ ↦ n))
    {k : Fin (m + 1)} {Q₁ Q₂ : Fin (m + 1) → K[X]}
    (hQ₁ : IsSuetinTypeIRow f n k Q₁) (hev₁ : (Q₁ k).eval 0 = 1)
    (hQ₂ : IsSuetinTypeIRow f n k Q₂) (hev₂ : (Q₂ k).eval 0 = 1) :
    Q₁ = Q₂ := by
  by_contra hne
  have hsub_ne : Q₁ - Q₂ ≠ 0 := sub_ne_zero.mpr hne
  have hsub_row : IsSuetinTypeIRow f n k (Q₁ - Q₂) := isSuetinTypeIRow_sub hQ₁ hQ₂
  have hev_ne : ((Q₁ - Q₂) k).eval 0 ≠ 0 :=
    eval_zero_self_ne_zero_of_isSuetinTypeIRow hn hN hsub_ne hsub_row
  apply hev_ne
  simp [hev₁, hev₂]

/-- Closure of `IsSuetinTypeIICol` under subtraction of two Type II column tuples. -/
theorem isSuetinTypeIICol_sub {K : Type*} [CommRing K] {m n : ℕ} {f : Fin (m + 1) → K⟦X⟧}
    {s : Fin (m + 1)} {P₁ P₂ : Fin (m + 1) → K[X]}
    (h₁ : IsSuetinTypeIICol f n s P₁) (h₂ : IsSuetinTypeIICol f n s P₂) :
    IsSuetinTypeIICol f n s (P₁ - P₂) := by
  rcases (isSuetinTypeIICol_iff f n s P₁).mp h₁ with ⟨hoff₁, hself₁, hbig₁⟩
  rcases (isSuetinTypeIICol_iff f n s P₂).mp h₂ with ⟨hoff₂, hself₂, hbig₂⟩
  refine (isSuetinTypeIICol_iff f n s (P₁ - P₂)).mpr ⟨?_, ?_, ?_⟩
  · intro j hj
    exact Polynomial.natDegree_sub_le (P₁ j) (P₂ j) |>.trans (max_le (hoff₁ j hj) (hoff₂ j hj))
  · exact Polynomial.natDegree_sub_le (P₁ s) (P₂ s) |>.trans (max_le hself₁ hself₂)
  · intro j hj
    have hdiff :
        zInfty K * (f s : LaurentSeries K) * polyAtInfty K ((P₁ - P₂) j) -
            (f j : LaurentSeries K) * polyAtInfty K ((P₁ - P₂) s) =
          (zInfty K * (f s : LaurentSeries K) * polyAtInfty K (P₁ j) -
            (f j : LaurentSeries K) * polyAtInfty K (P₁ s)) -
            (zInfty K * (f s : LaurentSeries K) * polyAtInfty K (P₂ j) -
              (f j : LaurentSeries K) * polyAtInfty K (P₂ s)) := by
      simp only [Pi.sub_apply, map_sub]
      ring
    rw [hdiff]
    exact isBigOInfty_sub (hbig₁ j hj) (hbig₂ j hj)

/-- Under uniform Type I normality `IsTypeINormal f (fun _ ↦ n)` and `(f s).coeff 0 ≠ 0`, the
Type II column tuple `P` normalized by `(P s).eval 0 = 1` is unique. -/
theorem eq_of_isSuetinTypeIICol_eval_zero_eq_one {K : Type*} [Field K] {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) {f : Fin (m + 1) → K⟦X⟧} {s : Fin (m + 1)}
    (hfs : (f s).coeff 0 ≠ 0) (hN : IsTypeINormal f (fun _ ↦ n))
    {P₁ P₂ : Fin (m + 1) → K[X]}
    (hP₁ : IsSuetinTypeIICol f n s P₁) (hev₁ : (P₁ s).eval 0 = 1)
    (hP₂ : IsSuetinTypeIICol f n s P₂) (hev₂ : (P₂ s).eval 0 = 1) :
    P₁ = P₂ := by
  by_contra hne
  have hsub_ne : P₁ - P₂ ≠ 0 := sub_ne_zero.mpr hne
  have hsub_col : IsSuetinTypeIICol f n s (P₁ - P₂) := isSuetinTypeIICol_sub hP₁ hP₂
  have hev_ne : ((P₁ - P₂) s).eval 0 ≠ 0 :=
    eval_zero_self_ne_zero_of_isSuetinTypeIICol hm hn hfs hN hsub_ne hsub_col
  apply hev_ne
  simp [hev₁, hev₂]

end NormalizedUniqueness

/-! ### 3. Concrete general-position witnesses (`m = 1`, `m = 2`) and closed-form matrices -/

section ConcreteWitnesses

private lemma zInfty_pow_mul_powerSeries_X_pow {K : Type*} [CommRing K] (d : ℕ) :
    zInfty K ^ d * ((PowerSeries.X : K⟦X⟧) : LaurentSeries K) ^ d = 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc
      zInfty K ^ (d + 1) * ((PowerSeries.X : K⟦X⟧) : LaurentSeries K) ^ (d + 1)
        = zInfty K ^ d * (zInfty K * ((PowerSeries.X : K⟦X⟧) : LaurentSeries K)) *
            ((PowerSeries.X : K⟦X⟧) : LaurentSeries K) ^ d := by ring
      _ = 1 := by rw [zInfty_mul_powerSeries_X, mul_one, ih]

private lemma isBigOInfty_of_powerSeries_X_pow_mul_coeff {K : Type*} [CommRing K] {d M : ℕ}
    {g : LaurentSeries K} {φ : K⟦X⟧}
    (hφ : ((PowerSeries.X : K⟦X⟧) : LaurentSeries K) ^ d * g = (φ : LaurentSeries K))
    (hvan : ∀ t < d + M, φ.coeff t = 0) :
    IsBigOInfty g M := by
  have hg : g = HahnSeries.single (-(d : ℤ)) 1 * (φ : LaurentSeries K) := by
    calc
      g = (zInfty K ^ d * ((PowerSeries.X : K⟦X⟧) : LaurentSeries K) ^ d) * g := by
        rw [zInfty_pow_mul_powerSeries_X_pow, one_mul]
      _ = zInfty K ^ d * (((PowerSeries.X : K⟦X⟧) : LaurentSeries K) ^ d * g) := by
        rw [mul_assoc]
      _ = HahnSeries.single (-(d : ℤ)) 1 * (φ : LaurentSeries K) := by
        rw [hφ, zInfty_pow]
  rw [hg]
  have hpow : IsBigOInfty (φ : LaurentSeries K) (d + M) :=
    (isBigOInfty_powerSeries_iff φ (d + M)).mpr hvan
  exact isBigOInfty_mono (by omega) (isBigOInfty_single_mul (1 : K) (-(d : ℤ)) hpow)

private lemma laurent_coe_C {K : Type*} [CommRing K] (c : K) :
    (((Polynomial.C c : K[X]) : K⟦X⟧) : LaurentSeries K) = HahnSeries.C c := by
  rw [Polynomial.coe_C, HahnSeries.ofPowerSeries_C]

private noncomputable def quadPoly (α β γ : ℚ) : ℚ[X] :=
  Polynomial.C α + Polynomial.C β * Polynomial.X + Polynomial.C γ * Polynomial.X ^ 2

private lemma natDegree_linear_le (c₀ c₁ : ℚ) :
    (Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X).natDegree ≤ 1 := by
  compute_degree!

private lemma natDegree_quad_eq_two {c₀ c₁ c₂ : ℚ} (hc₂ : c₂ ≠ 0) :
    (Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X +
      Polynomial.C c₂ * Polynomial.X ^ 2).natDegree = 2 := by
  compute_degree!

private lemma laurent_rev_const (α : ℚ) :
    ((PowerSeries.X : ℚ⟦X⟧) : LaurentSeries ℚ) * (zInfty ℚ * polyAtInfty ℚ (Polynomial.C α)) =
      (((quadPoly α 0 0 : ℚ[X]) : ℚ⟦X⟧) : LaurentSeries ℚ) := by
  rw [← mul_assoc, powerSeries_X_mul_zInfty, one_mul, polyAtInfty_C, ← laurent_coe_C]
  congr 2
  simp [quadPoly]

private lemma laurent_rev_linear (c₀ c₁ : ℚ) :
    ((PowerSeries.X : ℚ⟦X⟧) : LaurentSeries ℚ) *
        polyAtInfty ℚ (Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X) =
      (((quadPoly c₁ c₀ 0 : ℚ[X]) : ℚ⟦X⟧) : LaurentSeries ℚ) := by
  simp only [quadPoly, map_zero, zero_mul, add_zero, map_add, map_mul, polyAtInfty_C,
    polyAtInfty_X, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_X, laurent_coe_C]
  calc
    ((PowerSeries.X : ℚ⟦X⟧) : LaurentSeries ℚ) * (HahnSeries.C c₀ + HahnSeries.C c₁ * zInfty ℚ)
      = HahnSeries.C c₁ * (((PowerSeries.X : ℚ⟦X⟧) : LaurentSeries ℚ) * zInfty ℚ) +
          HahnSeries.C c₀ * ((PowerSeries.X : ℚ⟦X⟧) : LaurentSeries ℚ) := by ring
    _ = HahnSeries.C c₁ + HahnSeries.C c₀ * ((PowerSeries.X : ℚ⟦X⟧) : LaurentSeries ℚ) := by
        rw [powerSeries_X_mul_zInfty, mul_one]

private lemma laurent_rev_quad (c₀ c₁ c₂ : ℚ) :
    ((PowerSeries.X : ℚ⟦X⟧) : LaurentSeries ℚ) ^ 2 *
        polyAtInfty ℚ
          (Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X +
            Polynomial.C c₂ * Polynomial.X ^ 2) =
      (((quadPoly c₂ c₁ c₀ : ℚ[X]) : ℚ⟦X⟧) : LaurentSeries ℚ) := by
  set x : LaurentSeries ℚ := ((PowerSeries.X : ℚ⟦X⟧) : LaurentSeries ℚ)
  have hx : x * zInfty ℚ = 1 := powerSeries_X_mul_zInfty ℚ
  simp only [quadPoly, map_add, map_mul, map_pow, polyAtInfty_C, polyAtInfty_X,
    Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, laurent_coe_C]
  calc
    x ^ 2 * (HahnSeries.C c₀ + HahnSeries.C c₁ * zInfty ℚ + HahnSeries.C c₂ * zInfty ℚ ^ 2)
      = HahnSeries.C c₂ * (x * zInfty ℚ) ^ 2 + HahnSeries.C c₁ * x * (x * zInfty ℚ) +
          HahnSeries.C c₀ * x ^ 2 := by ring
    _ = HahnSeries.C c₂ + HahnSeries.C c₁ * x + HahnSeries.C c₀ * x ^ 2 := by
        rw [hx, one_pow, mul_one, mul_one]

private lemma coeff_quadPoly_zero (α β γ : ℚ) : (quadPoly α β γ).coeff 0 = α := by
  simp [quadPoly]

private lemma coeff_quadPoly_one (α β γ : ℚ) : (quadPoly α β γ).coeff 1 = β := by
  simp [quadPoly]

private lemma coeff_quadPoly_two (α β γ : ℚ) : (quadPoly α β γ).coeff 2 = γ := by
  simp [quadPoly]

private lemma coeff_zero_quadPoly_mul_exp (α β γ c : ℚ) :
    (((quadPoly α β γ : ℚ[X]) : ℚ⟦X⟧) * expPowerSeries ℚ c).coeff 0 = α := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [coeff_quadPoly_zero]

private lemma coeff_one_quadPoly_mul_exp (α β γ c : ℚ) :
    (((quadPoly α β γ : ℚ[X]) : ℚ⟦X⟧) * expPowerSeries ℚ c).coeff 1 = α * c + β := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp [coeff_quadPoly_zero, coeff_quadPoly_one, coeff_expPowerSeries, Nat.factorial]

private lemma coeff_two_quadPoly_mul_exp (α β γ c : ℚ) :
    (((quadPoly α β γ : ℚ[X]) : ℚ⟦X⟧) * expPowerSeries ℚ c).coeff 2 =
      α * (c ^ 2 / 2) + β * c + γ := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.reduceSub, Polynomial.coeff_coe, coeff_quadPoly_zero,
    coeff_quadPoly_one, coeff_quadPoly_two, coeff_expPowerSeries, Nat.factorial, Nat.mul_one,
    Nat.cast_one, Algebra.algebraMap_self, RingHom.id_apply, one_div, pow_zero, pow_one]
  ring

private lemma isSuetinTypeIRow_exp_m2_n1 {c : Fin 3 → ℚ} {f : Fin 3 → ℚ⟦X⟧}
    (hf : ∀ j, f j = expPowerSeries ℚ (c j)) (k : Fin 3) (Q : Fin 3 → ℚ[X])
    (α β : Fin 3 → ℚ)
    (hoff : ∀ j, j ≠ k → Q j = Polynomial.C (α j) ∧ β j = 0)
    (hself : Q k = Polynomial.C 1 + Polynomial.C (α k) * Polynomial.X ∧ β k = 1)
    (h0 : ∑ j : Fin 3, α j = 0)
    (h1 : ∑ j : Fin 3, (α j * c j + β j) = 0)
    (h2 : ∑ j : Fin 3, (α j * (c j ^ 2 / 2) + β j * c j) = 0) :
    IsSuetinTypeIRow f 1 k Q ∧ (Q k).eval 0 = 1 := by
  refine ⟨(isSuetinTypeIRow_iff f 1 k Q).mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · intro j hj
    rw [(hoff j hj).1]
    simp
  · rw [hself.1]
    exact natDegree_linear_le 1 (α k)
  · refine isBigOInfty_of_powerSeries_X_pow_mul_coeff (d := 1) (M := 2 * 1)
      (φ := ∑ j : Fin 3, ((quadPoly (α j) (β j) 0 : ℚ[X]) : ℚ⟦X⟧) * expPowerSeries ℚ (c j))
      ?_ ?_
    · rw [pow_one, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hf j, ← mul_assoc]
      by_cases hj : j = k
      · subst hj
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hself.1, laurent_rev_linear, hself.2,
          map_mul]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj), (hoff j hj).1, laurent_rev_const,
          (hoff j hj).2, map_mul]
    · intro t ht
      rw [map_sum]
      interval_cases t
      · simp_rw [coeff_zero_quadPoly_mul_exp]
        exact h0
      · simp_rw [coeff_one_quadPoly_mul_exp]
        exact h1
      · simp_rw [coeff_two_quadPoly_mul_exp, add_zero]
        exact h2
  · rw [hself.1]
    simp

private lemma isSuetinTypeIICol_exp_m2_n1 {c : Fin 3 → ℚ} {f : Fin 3 → ℚ⟦X⟧}
    (hf : ∀ j, f j = expPowerSeries ℚ (c j)) (s : Fin 3) (P : Fin 3 → ℚ[X])
    (b₀ b₁ : Fin 3 → ℚ) (r₁ r₂ : ℚ) (hr₂ : r₂ ≠ 0)
    (hoff : ∀ j, j ≠ s → P j = Polynomial.C (b₀ j) + Polynomial.C (b₁ j) * Polynomial.X)
    (hself : P s = Polynomial.C 1 + Polynomial.C r₁ * Polynomial.X +
      Polynomial.C r₂ * Polynomial.X ^ 2)
    (h0 : ∀ j, j ≠ s → b₁ j - r₂ = 0)
    (h1 : ∀ j, j ≠ s → (b₁ j * c s + b₀ j) - (r₂ * c j + r₁) = 0)
    (h2 : ∀ j, j ≠ s →
      (b₁ j * (c s ^ 2 / 2) + b₀ j * c s) - (r₂ * (c j ^ 2 / 2) + r₁ * c j + 1) = 0) :
    IsSuetinTypeIICol f 1 s P ∧ (P s).eval 0 = 1 ∧ (P s).natDegree = 2 := by
  have hdeg_s : (P s).natDegree = 2 := by
    rw [hself]
    exact natDegree_quad_eq_two hr₂
  refine ⟨(isSuetinTypeIICol_iff f 1 s P).mpr ⟨?_, ?_, ?_⟩, by rw [hself]; simp, hdeg_s⟩
  · intro j hj
    rw [hoff j hj]
    exact natDegree_linear_le (b₀ j) (b₁ j)
  · omega
  · intro j hj
    set x : LaurentSeries ℚ := ((PowerSeries.X : ℚ⟦X⟧) : LaurentSeries ℚ)
    have hxz : x * zInfty ℚ = 1 := powerSeries_X_mul_zInfty ℚ
    refine isBigOInfty_of_powerSeries_X_pow_mul_coeff (d := 2) (M := 1)
      (φ := ((quadPoly (b₁ j) (b₀ j) 0 : ℚ[X]) : ℚ⟦X⟧) * expPowerSeries ℚ (c s) -
        ((quadPoly r₂ r₁ 1 : ℚ[X]) : ℚ⟦X⟧) * expPowerSeries ℚ (c j)) ?_ ?_
    · rw [hf s, hf j, hoff j hj, hself, mul_sub, map_sub, map_mul, map_mul]
      have hB : x ^ 2 * (zInfty ℚ * (expPowerSeries ℚ (c s) : LaurentSeries ℚ) *
          polyAtInfty ℚ (Polynomial.C (b₀ j) + Polynomial.C (b₁ j) * Polynomial.X)) =
          (((quadPoly (b₁ j) (b₀ j) 0 : ℚ[X]) : ℚ⟦X⟧) : LaurentSeries ℚ) *
            (expPowerSeries ℚ (c s) : LaurentSeries ℚ) := by
        calc
          x ^ 2 * (zInfty ℚ * (expPowerSeries ℚ (c s) : LaurentSeries ℚ) *
              polyAtInfty ℚ (Polynomial.C (b₀ j) + Polynomial.C (b₁ j) * Polynomial.X))
            = (x * zInfty ℚ) *
                (x * polyAtInfty ℚ (Polynomial.C (b₀ j) + Polynomial.C (b₁ j) * Polynomial.X)) *
                (expPowerSeries ℚ (c s) : LaurentSeries ℚ) := by ring
          _ = _ := by rw [hxz, one_mul, laurent_rev_linear]
      have hR : x ^ 2 * ((expPowerSeries ℚ (c j) : LaurentSeries ℚ) *
          polyAtInfty ℚ
            (Polynomial.C 1 + Polynomial.C r₁ * Polynomial.X +
              Polynomial.C r₂ * Polynomial.X ^ 2)) =
          (((quadPoly r₂ r₁ 1 : ℚ[X]) : ℚ⟦X⟧) : LaurentSeries ℚ) *
            (expPowerSeries ℚ (c j) : LaurentSeries ℚ) := by
        calc
          x ^ 2 * ((expPowerSeries ℚ (c j) : LaurentSeries ℚ) *
              polyAtInfty ℚ
                (Polynomial.C 1 + Polynomial.C r₁ * Polynomial.X +
                  Polynomial.C r₂ * Polynomial.X ^ 2))
            = (x ^ 2 * polyAtInfty ℚ
                (Polynomial.C 1 + Polynomial.C r₁ * Polynomial.X +
                  Polynomial.C r₂ * Polynomial.X ^ 2)) *
                (expPowerSeries ℚ (c j) : LaurentSeries ℚ) := by ring
          _ = _ := by rw [laurent_rev_quad]
      rw [hB, hR]
    · intro t ht
      rw [map_sub]
      interval_cases t
      · rw [coeff_zero_quadPoly_mul_exp, coeff_zero_quadPoly_mul_exp]
        exact h0 j hj
      · rw [coeff_one_quadPoly_mul_exp, coeff_one_quadPoly_mul_exp]
        exact h1 j hj
      · rw [coeff_two_quadPoly_mul_exp, coeff_two_quadPoly_mul_exp, add_zero]
        exact h2 j hj

/-- Concrete formal exponential pair `![1, PowerSeries.exp ℚ]` for `m = 1` Padé matrix inversion. -/
noncomputable def expPair : Fin 2 → ℚ⟦X⟧ :=
  ![1, PowerSeries.exp ℚ]

/-- Unfolding identity for `expPair`. -/
theorem expPair_def : expPair = ![1, PowerSeries.exp ℚ] := by rfl

/-- Nonvanishing constant coefficient `(expPair 0).coeff 0 ≠ 0`. -/
theorem coeff_zero_expPair_zero : (expPair 0).coeff 0 ≠ 0 := by
  simp [expPair_def]

/-- Nonvanishing constant coefficient `(expPair 1).coeff 0 ≠ 0`. -/
theorem coeff_zero_expPair_one : (expPair 1).coeff 0 ≠ 0 := by
  simp [expPair_def]

/-- General position (`IsGeneralPosition`) of `expPair = ![1, PowerSeries.exp ℚ]`. -/
theorem isGeneralPosition_expPair : IsGeneralPosition expPair := by
  have heq : expPair = fun j : Fin 2 ↦ expPowerSeries ℚ (![0, 1] j) := by
    ext j k
    fin_cases j <;> simp [expPair_def]
  rw [heq]
  refine isGeneralPosition_expPowerSeries fun i j hij ↦ ?_
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hij

/-- Joint intended-domain non-vacuity witness for the two-function Padé (`m = 1`) hypotheses on
`expPair = ![1, PowerSeries.exp ℚ]`: both components have nonzero constant terms and the pair is
in general position, yielding the unimodular Padé matrix `padeSection2MatrixGL`. -/
theorem expPairGeneralPosition :
    expPair = ![1, PowerSeries.exp ℚ] ∧
      (expPair 0).coeff 0 ≠ 0 ∧
      (expPair 1).coeff 0 ≠ 0 ∧
      IsGeneralPosition expPair ∧
      ∀ (n : ℕ) (hn : 1 ≤ n),
        ((padeSection2MatrixGL expPair hn coeff_zero_expPair_zero coeff_zero_expPair_one
          isGeneralPosition_expPair : Matrix.GeneralLinearGroup (Fin 2) ℚ[X]) :
            Matrix (Fin 2) (Fin 2) ℚ[X]).det = 1 :=
  ⟨expPair_def, coeff_zero_expPair_zero, coeff_zero_expPair_one, isGeneralPosition_expPair,
    fun _ hn ↦ by
      rw [coe_padeSection2MatrixGL]
      exact padeSection2_det_eq_one_of_isGeneralPosition hn coeff_zero_expPair_zero
        coeff_zero_expPair_one isGeneralPosition_expPair⟩

/-- Symmetric exponential triple `![1, exp(-X), exp(X)]` in `ℚ⟦X⟧` (`m = 2`). -/
noncomputable def expTripleSym : Fin 3 → ℚ⟦X⟧ :=
  ![1, expPowerSeries ℚ (-1), expPowerSeries ℚ 1]

/-- Unfolding identity for `expTripleSym`. -/
theorem expTripleSym_def :
    expTripleSym = ![1, expPowerSeries ℚ (-1), expPowerSeries ℚ 1] := by rfl

private lemma expTripleSym_eq_exp (j : Fin 3) :
    expTripleSym j = expPowerSeries ℚ (![0, -1, 1] j) := by
  fin_cases j <;> simp [expTripleSym_def]

/-- Every component of `expTripleSym` has constant coefficient `1` (hence nonzero). -/
theorem coeff_zero_expTripleSym_ne_zero (s : Fin 3) : (expTripleSym s).coeff 0 ≠ 0 := by
  rw [expTripleSym_eq_exp]
  simp

/-- General position (`IsGeneralPosition`) of `expTripleSym = ![1, exp(-X), exp(X)]`. -/
theorem isGeneralPosition_expTripleSym : IsGeneralPosition expTripleSym := by
  have heq : expTripleSym = fun j : Fin 3 ↦ expPowerSeries ℚ (![0, -1, 1] j) :=
    funext expTripleSym_eq_exp
  rw [heq]
  refine isGeneralPosition_expPowerSeries fun i j hij ↦ ?_
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hij

/-- Non-vacuity instantiation of `suetin_theorem1_of_isGeneralPosition` on `expTripleSym` for
every `n ≥ 1`. -/
theorem suetin_theorem1_expTripleSym {n : ℕ} (hn : 1 ≤ n) :
    ∃ Q P : Fin 3 → Fin 3 → ℚ[X],
      (∀ k, IsSuetinTypeIRow expTripleSym n k (Q k) ∧ (Q k k).eval 0 = 1) ∧
        (∀ s, IsSuetinTypeIICol expTripleSym n s (P s) ∧ (P s s).eval 0 = 1 ∧
          (P s s).natDegree = 2 * n) ∧
        suetinMatrix1 Q * suetinMatrix2 P = 1 := by
  obtain ⟨Q, P, hQ, hP, hmul, _, _, _, _⟩ :=
    suetin_theorem1_of_isGeneralPosition (m := 2) (by omega) hn
      coeff_zero_expTripleSym_ne_zero isGeneralPosition_expTripleSym
  exact ⟨Q, P, hQ, hP, hmul⟩

/-- Arithmetic-progression exponential triple `![1, exp(X), exp(2X)]` in `ℚ⟦X⟧` (`m = 2`). -/
noncomputable def expTriple012 : Fin 3 → ℚ⟦X⟧ :=
  ![1, expPowerSeries ℚ 1, expPowerSeries ℚ 2]

/-- Unfolding identity for `expTriple012`. -/
theorem expTriple012_def :
    expTriple012 = ![1, expPowerSeries ℚ 1, expPowerSeries ℚ 2] := by rfl

private lemma expTriple012_eq_exp (j : Fin 3) :
    expTriple012 j = expPowerSeries ℚ (![0, 1, 2] j) := by
  fin_cases j <;> simp [expTriple012_def]

/-- Every component of `expTriple012` has constant coefficient `1` (hence nonzero). -/
theorem coeff_zero_expTriple012_ne_zero (s : Fin 3) : (expTriple012 s).coeff 0 ≠ 0 := by
  rw [expTriple012_eq_exp]
  simp

/-- General position (`IsGeneralPosition`) of `expTriple012 = ![1, exp(X), exp(2X)]`. -/
theorem isGeneralPosition_expTriple012 : IsGeneralPosition expTriple012 := by
  have heq : expTriple012 = fun j : Fin 3 ↦ expPowerSeries ℚ (![0, 1, 2] j) :=
    funext expTriple012_eq_exp
  rw [heq]
  refine isGeneralPosition_expPowerSeries fun i j hij ↦ ?_
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hij

/-- Non-vacuity instantiation of `suetin_theorem1_of_isGeneralPosition` on `expTriple012` for
every `n ≥ 1`. -/
theorem suetin_theorem1_expTriple012 {n : ℕ} (hn : 1 ≤ n) :
    ∃ Q P : Fin 3 → Fin 3 → ℚ[X],
      (∀ k, IsSuetinTypeIRow expTriple012 n k (Q k) ∧ (Q k k).eval 0 = 1) ∧
        (∀ s, IsSuetinTypeIICol expTriple012 n s (P s) ∧ (P s s).eval 0 = 1 ∧
          (P s s).natDegree = 2 * n) ∧
        suetinMatrix1 Q * suetinMatrix2 P = 1 := by
  obtain ⟨Q, P, hQ, hP, hmul, _, _, _, _⟩ :=
    suetin_theorem1_of_isGeneralPosition (m := 2) (by omega) hn
      coeff_zero_expTriple012_ne_zero isGeneralPosition_expTriple012
  exact ⟨Q, P, hQ, hP, hmul⟩

/-- Explicit closed-form `m = 2, n = 1` Type I polynomial family `Q` on
`expTripleSym = ![1, exp(-X), exp(X)]`. -/
noncomputable def expTripleSymTypeIQ : Fin 3 → Fin 3 → ℚ[X]
  | 0 => ![1, Polynomial.C (1 / 2), Polynomial.C (-1 / 2)]
  | 1 => ![Polynomial.C (-2), 1 + Polynomial.C (3 / 2) * Polynomial.X, Polynomial.C (1 / 2)]
  | 2 => ![Polynomial.C 2, Polynomial.C (-1 / 2), 1 - Polynomial.C (3 / 2) * Polynomial.X]

/-- Explicit closed-form `m = 2, n = 1` Type II polynomial family `P` on
`expTripleSym = ![1, exp(-X), exp(X)]`. -/
noncomputable def expTripleSymTypeIIP : Fin 3 → Fin 3 → ℚ[X]
  | 0 => ![1 - Polynomial.C 2 * Polynomial.X ^ 2,
      Polynomial.C 2 - Polynomial.C 2 * Polynomial.X,
      Polynomial.C (-2) - Polynomial.C 2 * Polynomial.X]
  | 1 => ![Polynomial.C (-1 / 2) + Polynomial.X,
      1 - Polynomial.C (3 / 2) * Polynomial.X + Polynomial.X ^ 2,
      Polynomial.C (1 / 2) + Polynomial.X]
  | 2 => ![Polynomial.C (1 / 2) + Polynomial.X,
      Polynomial.C (-1 / 2) + Polynomial.X,
      1 + Polynomial.C (3 / 2) * Polynomial.X + Polynomial.X ^ 2]

private lemma neg_div_eq_C_neg (a b : ℚ) :
    Polynomial.C (-a / b) = -Polynomial.C (a / b) := by
  rw [neg_div, map_neg]

/-- Every row `k : Fin 3` of `expTripleSymTypeIQ` satisfies `IsSuetinTypeIRow expTripleSym 1 k`
and normalization `(expTripleSymTypeIQ k k).eval 0 = 1`. -/
theorem isSuetinTypeIRow_expTripleSymTypeIQ (k : Fin 3) :
    IsSuetinTypeIRow expTripleSym 1 k (expTripleSymTypeIQ k) ∧
      (expTripleSymTypeIQ k k).eval 0 = 1 := by
  fin_cases k
  · refine isSuetinTypeIRow_exp_m2_n1 expTripleSym_eq_exp 0 (expTripleSymTypeIQ 0)
      ![0, 1 / 2, -1 / 2] ![1, 0, 0] (fun j hj ↦ ?_) ?_
      (by norm_num [Fin.sum_univ_three]) (by norm_num [Fin.sum_univ_three])
      (by norm_num [Fin.sum_univ_three])
    · fin_cases j <;> [exact absurd rfl hj; simp [expTripleSymTypeIQ, neg_div_eq_C_neg];
        simp [expTripleSymTypeIQ, neg_div_eq_C_neg]]
    · simp [expTripleSymTypeIQ]
  · refine isSuetinTypeIRow_exp_m2_n1 expTripleSym_eq_exp 1 (expTripleSymTypeIQ 1)
      ![-2, 3 / 2, 1 / 2] ![0, 1, 0] (fun j hj ↦ ?_) ?_
      (by norm_num [Fin.sum_univ_three]) (by norm_num [Fin.sum_univ_three])
      (by norm_num [Fin.sum_univ_three])
    · fin_cases j <;> [simp [expTripleSymTypeIQ]; exact absurd rfl hj; simp [expTripleSymTypeIQ]]
    · simp [expTripleSymTypeIQ]
  · refine isSuetinTypeIRow_exp_m2_n1 expTripleSym_eq_exp 2 (expTripleSymTypeIQ 2)
      ![2, -1 / 2, -3 / 2] ![0, 0, 1] (fun j hj ↦ ?_) ?_
      (by norm_num [Fin.sum_univ_three]) (by norm_num [Fin.sum_univ_three])
      (by norm_num [Fin.sum_univ_three])
    · fin_cases j <;> [simp [expTripleSymTypeIQ]; simp [expTripleSymTypeIQ, neg_div_eq_C_neg];
        exact absurd rfl hj]
    · simp [expTripleSymTypeIQ, neg_div_eq_C_neg, sub_eq_add_neg]

/-- Every column `s : Fin 3` of `expTripleSymTypeIIP` satisfies
`IsSuetinTypeIICol expTripleSym 1 s`, normalization `(expTripleSymTypeIIP s s).eval 0 = 1`, and
exact diagonal degree `(expTripleSymTypeIIP s s).natDegree = 2`. -/
theorem isSuetinTypeIICol_expTripleSymTypeIIP (s : Fin 3) :
    IsSuetinTypeIICol expTripleSym 1 s (expTripleSymTypeIIP s) ∧
      (expTripleSymTypeIIP s s).eval 0 = 1 ∧
      (expTripleSymTypeIIP s s).natDegree = 2 := by
  fin_cases s
  · refine isSuetinTypeIICol_exp_m2_n1 expTripleSym_eq_exp 0 (expTripleSymTypeIIP 0)
      ![0, 2, -2] ![0, -2, -2] 0 (-2) (by norm_num)
      (fun j hj ↦ ?_) ?_ (fun j hj ↦ ?_) (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    · fin_cases j <;> [exact absurd rfl hj; simp [expTripleSymTypeIIP, sub_eq_add_neg];
        simp [expTripleSymTypeIIP, sub_eq_add_neg]]
    · simp [expTripleSymTypeIIP, sub_eq_add_neg]
    · fin_cases j <;> first | exact absurd rfl hj | norm_num
    · fin_cases j <;> first | exact absurd rfl hj | norm_num
    · fin_cases j <;> first | exact absurd rfl hj | norm_num
  · refine isSuetinTypeIICol_exp_m2_n1 expTripleSym_eq_exp 1 (expTripleSymTypeIIP 1)
      ![-1 / 2, 0, 1 / 2] ![1, 0, 1] (-3 / 2) 1 (by norm_num)
      (fun j hj ↦ ?_) ?_ (fun j hj ↦ ?_) (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    · fin_cases j <;> [simp [expTripleSymTypeIIP, neg_div_eq_C_neg]; exact absurd rfl hj;
        simp [expTripleSymTypeIIP]]
    · simp [expTripleSymTypeIIP, neg_div_eq_C_neg, sub_eq_add_neg]
    · fin_cases j <;> first | exact absurd rfl hj | norm_num
    · fin_cases j <;> first | exact absurd rfl hj | norm_num
    · fin_cases j <;> first | exact absurd rfl hj | norm_num
  · refine isSuetinTypeIICol_exp_m2_n1 expTripleSym_eq_exp 2 (expTripleSymTypeIIP 2)
      ![1 / 2, -1 / 2, 0] ![1, 1, 0] (3 / 2) 1 (by norm_num)
      (fun j hj ↦ ?_) ?_ (fun j hj ↦ ?_) (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    · fin_cases j <;> [simp [expTripleSymTypeIIP]; simp [expTripleSymTypeIIP, neg_div_eq_C_neg];
        exact absurd rfl hj]
    · simp [expTripleSymTypeIIP]
    · fin_cases j <;> first | exact absurd rfl hj | norm_num
    · fin_cases j <;> first | exact absurd rfl hj | norm_num
    · fin_cases j <;> first | exact absurd rfl hj | norm_num

/-- Matrix inversion identity `M₁(z) M₂(z) = 1` for the explicit `m = 2, n = 1` families
`expTripleSymTypeIQ` and `expTripleSymTypeIIP` on `expTripleSym`. -/
theorem suetinMatrix1_mul_suetinMatrix2_expTripleSym :
    suetinMatrix1 expTripleSymTypeIQ * suetinMatrix2 expTripleSymTypeIIP = 1 :=
  suetinMatrix1_mul_suetinMatrix2_eq_one (f := expTripleSym) (n := 1) le_rfl
    coeff_zero_expTripleSym_ne_zero isSuetinTypeIRow_expTripleSymTypeIQ
    (fun s ↦ ⟨(isSuetinTypeIICol_expTripleSymTypeIIP s).1,
      (isSuetinTypeIICol_expTripleSymTypeIIP s).2.1⟩)

end ConcreteWitnesses

/-! ### 4. Counterexample 1: degree drop of `Q^{(k)}_k` under general position -/

section Counterexample315

/-- Explicit normalized Type I row `![C (1/2), 1, C (-1/2)]` at `m = 2, n = 1, k = 1` for
`expTriple012 = ![1, exp(X), exp(2X)]`. -/
noncomputable def counterexample315Row : Fin 3 → ℚ[X] :=
  ![Polynomial.C (1 / 2), 1, Polynomial.C (-1 / 2)]

/-- Unfolding identity for `counterexample315Row`. -/
theorem counterexample315Row_def :
    counterexample315Row = ![Polynomial.C (1 / 2), 1, Polynomial.C (-1 / 2)] := by rfl

/-- `counterexample315Row` satisfies `IsSuetinTypeIRow expTriple012 1 1` and normalization
`(counterexample315Row 1).eval 0 = 1`. -/
theorem isSuetinTypeIRow_counterexample315Row :
    IsSuetinTypeIRow expTriple012 1 1 counterexample315Row ∧
      (counterexample315Row 1).eval 0 = 1 := by
  refine isSuetinTypeIRow_exp_m2_n1 expTriple012_eq_exp 1 counterexample315Row
    ![1 / 2, 0, -1 / 2] ![0, 1, 0] (fun j hj ↦ ?_) ?_
    (by norm_num [Fin.sum_univ_three]) (by norm_num [Fin.sum_univ_three])
    (by norm_num [Fin.sum_univ_three])
  · fin_cases j <;> [simp [counterexample315Row_def]; exact absurd rfl hj;
      simp [counterexample315Row_def, neg_div_eq_C_neg]]
  · simp [counterexample315Row_def]

/-- Every Type I row `Q` for `expTriple012` at `n = 1, k = 1` with `(Q 1).eval 0 = 1` equals
`counterexample315Row`. -/
theorem eq_counterexample315Row_of_isSuetinTypeIRow {Q : Fin 3 → ℚ[X]}
    (hQ : IsSuetinTypeIRow expTriple012 1 1 Q) (hev : (Q 1).eval 0 = 1) :
    Q = counterexample315Row :=
  eq_of_isSuetinTypeIRow_eval_zero_eq_one le_rfl
    ((isGeneralPosition_iff expTriple012).mp isGeneralPosition_expTriple012 (fun _ ↦ 1))
    hQ hev isSuetinTypeIRow_counterexample315Row.1 isSuetinTypeIRow_counterexample315Row.2

/-- Degree-drop counterexample for Type I diagonal polynomials under general position:
`expTriple012 = ![1, exp(X), exp(2X)]` satisfies `(f j).coeff 0 ≠ 0` and `IsGeneralPosition`,
yet at `m = 2, n = 1, k = 1` every normalized Type I row `Q` satisfies `(Q 1).natDegree = 0`,
so `(Q 1).natDegree` equals neither the row index `(1 : Fin 3).1` nor the degree parameter `1`. -/
theorem counterexample_main_tex_315 :
    (∀ j : Fin 3, (expTriple012 j).coeff 0 ≠ 0) ∧
      IsGeneralPosition expTriple012 ∧
      IsSuetinTypeIRow expTriple012 1 1 counterexample315Row ∧
      (counterexample315Row 1).eval 0 = 1 ∧
      ∀ Q : Fin 3 → ℚ[X],
        IsSuetinTypeIRow expTriple012 1 1 Q →
          (Q 1).eval 0 = 1 →
            Q = counterexample315Row ∧
              (Q 1).natDegree = 0 ∧
              (Q 1).natDegree ≠ (1 : Fin 3).1 ∧
              (Q 1).natDegree ≠ 1 := by
  refine ⟨coeff_zero_expTriple012_ne_zero, isGeneralPosition_expTriple012,
    isSuetinTypeIRow_counterexample315Row.1, isSuetinTypeIRow_counterexample315Row.2, ?_⟩
  intro Q hQ hev
  have hEq : Q = counterexample315Row := eq_counterexample315Row_of_isSuetinTypeIRow hQ hev
  have hdeg : (Q 1).natDegree = 0 := by
    rw [hEq, counterexample315Row_def]
    simp
  exact ⟨hEq, hdeg, by omega, by omega⟩

end Counterexample315

/-! ### 5. Counterexample 2: degree drop of `P^{(s)}_s` under uniform `(mn - 1)` normality -/

section Counterexample324

/-- First nonconstant component polynomial $1 + X^3 + X^{10}$ of `counterexample324Tuple`. -/
noncomputable def counterexample324Poly1 : ℚ[X] :=
  1 + Polynomial.X ^ 3 + Polynomial.X ^ 10

/-- Second nonconstant component polynomial
$1 + X^2 + X^3 + X^4 + X^6 + X^7 + X^{10} + X^{11}$ of `counterexample324Tuple`. -/
noncomputable def counterexample324Poly2 : ℚ[X] :=
  1 + Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 + Polynomial.X ^ 6 +
    Polynomial.X ^ 7 + Polynomial.X ^ 10 + Polynomial.X ^ 11

/-- Formal power-series triple
`![1, 1 + X^3 + X^10, 1 + X^2 + X^3 + X^4 + X^6 + X^7 + X^10 + X^11]` witnessing strict degree
drop `(P 0).natDegree < m * n` at `m = 2, n = 2, s = 0` under uniform Type I and Type II
normality at `m * n - 1 = 3`. -/
noncomputable def counterexample324Tuple : Fin 3 → ℚ⟦X⟧ :=
  ![1, (counterexample324Poly1 : ℚ⟦X⟧), (counterexample324Poly2 : ℚ⟦X⟧)]

/-- Unfolding identity for `counterexample324Tuple`. -/
theorem counterexample324Tuple_def :
    counterexample324Tuple =
      ![1, (counterexample324Poly1 : ℚ⟦X⟧), (counterexample324Poly2 : ℚ⟦X⟧)] := by rfl

/-- Every component of `counterexample324Tuple` has constant coefficient `1`. -/
theorem coeff_zero_counterexample324Tuple (j : Fin 3) :
    (counterexample324Tuple j).coeff 0 = 1 := by
  fin_cases j <;> simp [counterexample324Tuple_def, counterexample324Poly1, counterexample324Poly2]

/-- Every component of `counterexample324Tuple` has nonzero constant coefficient. -/
theorem coeff_zero_counterexample324Tuple_ne_zero (j : Fin 3) :
    (counterexample324Tuple j).coeff 0 ≠ 0 := by
  rw [coeff_zero_counterexample324Tuple]
  exact one_ne_zero

private lemma coeff_mul_counterexample324Poly1 (p : ℚ[X]) (k : ℕ) :
    (p * counterexample324Poly1).coeff k =
      p.coeff k + (if 3 ≤ k then p.coeff (k - 3) else 0) +
        (if 10 ≤ k then p.coeff (k - 10) else 0) := by
  simp [counterexample324Poly1, mul_add, Polynomial.coeff_mul_X_pow']

private lemma coeff_mul_counterexample324Poly2 (p : ℚ[X]) (k : ℕ) :
    (p * counterexample324Poly2).coeff k =
      p.coeff k + (if 2 ≤ k then p.coeff (k - 2) else 0) +
        (if 3 ≤ k then p.coeff (k - 3) else 0) +
        (if 4 ≤ k then p.coeff (k - 4) else 0) +
        (if 6 ≤ k then p.coeff (k - 6) else 0) +
        (if 7 ≤ k then p.coeff (k - 7) else 0) +
        (if 10 ≤ k then p.coeff (k - 10) else 0) +
        (if 11 ≤ k then p.coeff (k - 11) else 0) := by
  simp [counterexample324Poly2, mul_add, Polynomial.coeff_mul_X_pow']

private lemma coeff_eq_zero_of_mem_degreeLT_ge {K : Type*} [Semiring K] {d k : ℕ} {p : K[X]}
    (hp : p ∈ Polynomial.degreeLT K d) (hk : d ≤ k) : p.coeff k = 0 :=
  Polynomial.coeff_eq_zero_of_degree_lt
    (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp hp) (Nat.cast_le.mpr hk))

private lemma counterexample324_sum_coeff (A : Fin 3 → ℚ[X]) (k : ℕ) :
    (∑ j : Fin 3, (A j : ℚ⟦X⟧) * counterexample324Tuple j).coeff k =
      (A 0).coeff k + (A 1 * counterexample324Poly1).coeff k +
        (A 2 * counterexample324Poly2).coeff k := by
  rw [Fin.sum_univ_three]
  simp only [counterexample324Tuple_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_one, ← Polynomial.coe_mul, ← Polynomial.coe_add, Polynomial.coeff_coe,
    Polynomial.coeff_add]

/-- Uniform Type I normality of `counterexample324Tuple` at `(2, 2, 2)` (corresponding to degree
bound `< 2`, i.e., `(n - 1, n - 1, n - 1) = (1, 1, 1)` for `n = 2`). -/
theorem isTypeINormal_counterexample324Tuple_two :
    IsTypeINormal counterexample324Tuple (fun _ ↦ 2) := by
  rw [isTypeINormal_iff]
  intro A hAdeg hAvan
  have hge : ∀ (j : Fin 3) (m : ℕ), 2 ≤ m → (A j).coeff m = 0 := fun j _ hm ↦
    coeff_eq_zero_of_mem_degreeLT_ge (hAdeg j) hm
  have hc : ∀ k < 6,
      (A 0).coeff k + (A 1 * counterexample324Poly1).coeff k +
        (A 2 * counterexample324Poly2).coeff k = 0 := fun k hk ↦ by
    rw [← counterexample324_sum_coeff]
    exact hAvan k (by simpa using hk)
  have h2 := hc 2 (by omega)
  have h3 := hc 3 (by omega)
  have h4 := hc 4 (by omega)
  have h5 := hc 5 (by omega)
  simp only [coeff_mul_counterexample324Poly1, coeff_mul_counterexample324Poly2,
    Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub, hge _ 2 (by omega), hge _ 3 (by omega),
    hge _ 4 (by omega), hge _ 5 (by omega)] at h2 h3 h4 h5
  have ha10 : (A 1).coeff 0 = 0 := by linarith
  have ha11 : (A 1).coeff 1 = 0 := by linarith
  have ha20 : (A 2).coeff 0 = 0 := by linarith
  have ha21 : (A 2).coeff 1 = 0 := by linarith
  have h0 := hc 0 (by omega)
  have h1 := hc 1 (by omega)
  simp only [coeff_mul_counterexample324Poly1, coeff_mul_counterexample324Poly2,
    Nat.reduceLeDiff, ↓reduceIte, ha10, ha11, ha20, ha21] at h0 h1
  have ha00 : (A 0).coeff 0 = 0 := by linarith
  have ha01 : (A 0).coeff 1 = 0 := by linarith
  intro j
  ext m
  rw [Polynomial.coeff_zero]
  by_cases hm : m < 2
  · fin_cases j <;> interval_cases m <;> assumption
  · exact hge j m (by omega)

/-- Uniform Type I normality of `counterexample324Tuple` at `(4, 4, 4)` (corresponding to degree
bound `< 4`, i.e., `(mn - 1, mn - 1, mn - 1) = (3, 3, 3)` for `m = 2, n = 2`). -/
theorem isTypeINormal_counterexample324Tuple_four :
    IsTypeINormal counterexample324Tuple (fun _ ↦ 4) := by
  rw [isTypeINormal_iff]
  intro A hAdeg hAvan
  have hge : ∀ (j : Fin 3) (m : ℕ), 4 ≤ m → (A j).coeff m = 0 := fun j _ hm ↦
    coeff_eq_zero_of_mem_degreeLT_ge (hAdeg j) hm
  have hc : ∀ k < 12,
      (A 0).coeff k + (A 1 * counterexample324Poly1).coeff k +
        (A 2 * counterexample324Poly2).coeff k = 0 := fun k hk ↦ by
    rw [← counterexample324_sum_coeff]
    exact hAvan k (by simpa using hk)
  have h4 := hc 4 (by omega)
  have h5 := hc 5 (by omega)
  have h6 := hc 6 (by omega)
  have h7 := hc 7 (by omega)
  have h8 := hc 8 (by omega)
  have h9 := hc 9 (by omega)
  have h10 := hc 10 (by omega)
  have h11 := hc 11 (by omega)
  simp only [coeff_mul_counterexample324Poly1, coeff_mul_counterexample324Poly2,
    Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub, hge _ 4 (by omega), hge _ 5 (by omega),
    hge _ 6 (by omega), hge _ 7 (by omega), hge _ 8 (by omega), hge _ 9 (by omega),
    hge _ 10 (by omega), hge _ 11 (by omega)] at h4 h5 h6 h7 h8 h9 h10 h11
  have ha10 : (A 1).coeff 0 = 0 := by linarith
  have ha11 : (A 1).coeff 1 = 0 := by linarith
  have ha12 : (A 1).coeff 2 = 0 := by linarith
  have ha13 : (A 1).coeff 3 = 0 := by linarith
  have ha20 : (A 2).coeff 0 = 0 := by linarith
  have ha21 : (A 2).coeff 1 = 0 := by linarith
  have ha22 : (A 2).coeff 2 = 0 := by linarith
  have ha23 : (A 2).coeff 3 = 0 := by linarith
  have h0 := hc 0 (by omega)
  have h1 := hc 1 (by omega)
  have h2 := hc 2 (by omega)
  have h3 := hc 3 (by omega)
  simp only [coeff_mul_counterexample324Poly1, coeff_mul_counterexample324Poly2,
    Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub, ha10, ha11, ha12, ha13, ha20, ha21, ha22,
    ha23] at h0 h1 h2 h3
  have ha00 : (A 0).coeff 0 = 0 := by linarith
  have ha01 : (A 0).coeff 1 = 0 := by linarith
  have ha02 : (A 0).coeff 2 = 0 := by linarith
  have ha03 : (A 0).coeff 3 = 0 := by linarith
  intro j
  ext m
  rw [Polynomial.coeff_zero]
  by_cases hm : m < 4
  · fin_cases j <;> interval_cases m <;> assumption
  · exact hge j m (by omega)

/-- Type II normality of `counterexample324Tuple` at `s = 0` for degree bound `m * n - 1 = 3` and
vanishing order `(m + 1) * n = 6`. -/
theorem isTypeIINormal_counterexample324Tuple :
    IsTypeIINormal counterexample324Tuple 0 3 6 :=
  isTypeIINormal_of_isTypeINormal_const (m := 2) (n := 2) (by omega) (by omega) 0
    (coeff_zero_counterexample324Tuple_ne_zero 0) isTypeINormal_counterexample324Tuple_two

/-- Explicit normalized Type II column `![1 + X - X^3, 1 - X^2, -X^2]` for
`counterexample324Tuple` at `m = 2, n = 2, s = 0`. -/
noncomputable def counterexample324Col : Fin 3 → ℚ[X] :=
  ![1 + Polynomial.X - Polynomial.X ^ 3, 1 - Polynomial.X ^ 2, -Polynomial.X ^ 2]

/-- Unfolding identity for `counterexample324Col`. -/
theorem counterexample324Col_def :
    counterexample324Col =
      ![1 + Polynomial.X - Polynomial.X ^ 3, 1 - Polynomial.X ^ 2, -Polynomial.X ^ 2] := by rfl

private lemma natDegree_counterexample324Col_zero_eq :
    (counterexample324Col 0).natDegree = 3 := by
  rw [counterexample324Col_def]
  change (1 + Polynomial.X - Polynomial.X ^ 3 : ℚ[X]).natDegree = 3
  have h : (1 + Polynomial.X - Polynomial.X ^ 3 : ℚ[X]) =
      Polynomial.C 1 + Polynomial.C 1 * Polynomial.X + Polynomial.C 0 * Polynomial.X ^ 2 +
        Polynomial.C (-1) * Polynomial.X ^ 3 := by
    simp
    ring
  rw [h]
  compute_degree!

private lemma laurent_rev3_rat (c₀ c₁ c₂ c₃ : ℚ) :
    ((PowerSeries.X : ℚ⟦X⟧) : LaurentSeries ℚ) ^ 3 *
        polyAtInfty ℚ
          (Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X +
            Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₃ * Polynomial.X ^ 3) =
      (((Polynomial.C c₃ + Polynomial.C c₂ * Polynomial.X +
        Polynomial.C c₁ * Polynomial.X ^ 2 +
        Polynomial.C c₀ * Polynomial.X ^ 3 : ℚ[X]) : ℚ⟦X⟧) : LaurentSeries ℚ) := by
  set x : LaurentSeries ℚ := ((PowerSeries.X : ℚ⟦X⟧) : LaurentSeries ℚ)
  have hx : x * zInfty ℚ = 1 := powerSeries_X_mul_zInfty ℚ
  simp only [map_add, map_mul, map_pow, polyAtInfty_C, polyAtInfty_X, Polynomial.coe_add,
    Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, laurent_coe_C]
  calc
    x ^ 3 *
        (HahnSeries.C c₀ + HahnSeries.C c₁ * zInfty ℚ + HahnSeries.C c₂ * zInfty ℚ ^ 2 +
          HahnSeries.C c₃ * zInfty ℚ ^ 3)
      = HahnSeries.C c₃ * (x * zInfty ℚ) ^ 3 + HahnSeries.C c₂ * x * (x * zInfty ℚ) ^ 2 +
          HahnSeries.C c₁ * x ^ 2 * (x * zInfty ℚ) + HahnSeries.C c₀ * x ^ 3 := by ring
    _ = HahnSeries.C c₃ + HahnSeries.C c₂ * x + HahnSeries.C c₁ * x ^ 2 +
          HahnSeries.C c₀ * x ^ 3 := by
        rw [hx, one_pow, one_pow, mul_one, mul_one, mul_one]

private lemma laurent_rev4_rat (c₀ c₁ c₂ c₃ c₄ : ℚ) :
    ((PowerSeries.X : ℚ⟦X⟧) : LaurentSeries ℚ) ^ 4 *
        polyAtInfty ℚ
          (Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X +
            Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₃ * Polynomial.X ^ 3 +
            Polynomial.C c₄ * Polynomial.X ^ 4) =
      (((Polynomial.C c₄ + Polynomial.C c₃ * Polynomial.X +
        Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₁ * Polynomial.X ^ 3 +
        Polynomial.C c₀ * Polynomial.X ^ 4 : ℚ[X]) : ℚ⟦X⟧) : LaurentSeries ℚ) := by
  set x : LaurentSeries ℚ := ((PowerSeries.X : ℚ⟦X⟧) : LaurentSeries ℚ)
  have hx : x * zInfty ℚ = 1 := powerSeries_X_mul_zInfty ℚ
  simp only [map_add, map_mul, map_pow, polyAtInfty_C, polyAtInfty_X, Polynomial.coe_add,
    Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, laurent_coe_C]
  calc
    x ^ 4 *
        (HahnSeries.C c₀ + HahnSeries.C c₁ * zInfty ℚ + HahnSeries.C c₂ * zInfty ℚ ^ 2 +
          HahnSeries.C c₃ * zInfty ℚ ^ 3 + HahnSeries.C c₄ * zInfty ℚ ^ 4)
      = HahnSeries.C c₄ * (x * zInfty ℚ) ^ 4 + HahnSeries.C c₃ * x * (x * zInfty ℚ) ^ 3 +
          HahnSeries.C c₂ * x ^ 2 * (x * zInfty ℚ) ^ 2 +
          HahnSeries.C c₁ * x ^ 3 * (x * zInfty ℚ) + HahnSeries.C c₀ * x ^ 4 := by ring
    _ = HahnSeries.C c₄ + HahnSeries.C c₃ * x + HahnSeries.C c₂ * x ^ 2 +
          HahnSeries.C c₁ * x ^ 3 + HahnSeries.C c₀ * x ^ 4 := by
        rw [hx, one_pow, one_pow, one_pow, mul_one, mul_one, mul_one, mul_one]

/-- `counterexample324Col` satisfies `IsSuetinTypeIICol counterexample324Tuple 2 0` and
`(counterexample324Col 0).eval 0 = 1`. -/
theorem isSuetinTypeIICol_counterexample324Col :
    IsSuetinTypeIICol counterexample324Tuple 2 0 counterexample324Col ∧
      (counterexample324Col 0).eval 0 = 1 := by
  set x : LaurentSeries ℚ := ((PowerSeries.X : ℚ⟦X⟧) : LaurentSeries ℚ)
  have hxz : x * zInfty ℚ = 1 := powerSeries_X_mul_zInfty ℚ
  refine ⟨(isSuetinTypeIICol_iff counterexample324Tuple 2 0 _).mpr ⟨?_, ?_, ?_⟩,
    by simp [counterexample324Col_def]⟩
  · intro j hj
    fin_cases j
    · exact absurd rfl hj
    · rw [counterexample324Col_def]
      change (1 - Polynomial.X ^ 2 : ℚ[X]).natDegree ≤ 2 * 2 - 1
      have h : (1 - Polynomial.X ^ 2 : ℚ[X]) =
          Polynomial.C 1 + Polynomial.C 0 * Polynomial.X +
            Polynomial.C (-1) * Polynomial.X ^ 2 := by
        simp
        ring
      rw [h]
      compute_degree!
    · rw [counterexample324Col_def]
      change (-Polynomial.X ^ 2 : ℚ[X]).natDegree ≤ 2 * 2 - 1
      have h : (-Polynomial.X ^ 2 : ℚ[X]) =
          Polynomial.C 0 + Polynomial.C 0 * Polynomial.X +
            Polynomial.C (-1) * Polynomial.X ^ 2 := by
        simp
      rw [h]
      compute_degree!
  · rw [natDegree_counterexample324Col_zero_eq]
    omega
  · intro j hj
    have hR : x ^ 4 * polyAtInfty ℚ (1 + Polynomial.X - Polynomial.X ^ 3) =
        (((-Polynomial.X + Polynomial.X ^ 3 + Polynomial.X ^ 4 : ℚ[X]) : ℚ⟦X⟧) :
          LaurentSeries ℚ) := by
      have hrew : (1 + Polynomial.X - Polynomial.X ^ 3 : ℚ[X]) =
          Polynomial.C 1 + Polynomial.C 1 * Polynomial.X + Polynomial.C 0 * Polynomial.X ^ 2 +
            Polynomial.C (-1) * Polynomial.X ^ 3 + Polynomial.C 0 * Polynomial.X ^ 4 := by
        simp
        ring
      rw [hrew, laurent_rev4_rat]
      congr 2
      simp
    have hj_cases : j = 1 ∨ j = 2 := by fin_cases j <;> simp at hj ⊢
    rcases hj_cases with rfl | rfl
    · refine isBigOInfty_of_powerSeries_X_pow_mul_coeff (d := 4) (M := 2)
        (φ := ((-Polynomial.X + Polynomial.X ^ 3 -
          (-Polynomial.X + Polynomial.X ^ 3 + Polynomial.X ^ 4) *
            counterexample324Poly1 : ℚ[X]) : ℚ⟦X⟧)) ?_ ?_
      · rw [counterexample324Tuple_def, counterexample324Col_def]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hB1 : x ^ 4 * (zInfty ℚ * ((1 : ℚ⟦X⟧) : LaurentSeries ℚ) *
            polyAtInfty ℚ (1 - Polynomial.X ^ 2)) =
            (((-Polynomial.X + Polynomial.X ^ 3 : ℚ[X]) : ℚ⟦X⟧) : LaurentSeries ℚ) := by
          have hrew : (1 - Polynomial.X ^ 2 : ℚ[X]) =
              Polynomial.C 1 + Polynomial.C 0 * Polynomial.X +
                Polynomial.C (-1) * Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X ^ 3 := by
            simp
            ring
          calc
            x ^ 4 * (zInfty ℚ * ((1 : ℚ⟦X⟧) : LaurentSeries ℚ) *
                polyAtInfty ℚ (1 - Polynomial.X ^ 2))
              = (x * zInfty ℚ) * (x ^ 3 * polyAtInfty ℚ
                  (Polynomial.C 1 + Polynomial.C 0 * Polynomial.X +
                    Polynomial.C (-1) * Polynomial.X ^ 2 +
                    Polynomial.C 0 * Polynomial.X ^ 3)) := by rw [map_one, hrew]; ring
            _ = (((-Polynomial.X + Polynomial.X ^ 3 : ℚ[X]) : ℚ⟦X⟧) : LaurentSeries ℚ) := by
                rw [hxz, one_mul, laurent_rev3_rat]
                congr 2
                simp
        have hR1 : x ^ 4 * (((counterexample324Poly1 : ℚ⟦X⟧) : LaurentSeries ℚ) *
            polyAtInfty ℚ (1 + Polynomial.X - Polynomial.X ^ 3)) =
            (((-Polynomial.X + Polynomial.X ^ 3 + Polynomial.X ^ 4 : ℚ[X]) : ℚ⟦X⟧) :
              LaurentSeries ℚ) * ((counterexample324Poly1 : ℚ⟦X⟧) : LaurentSeries ℚ) := by
          calc
            x ^ 4 * (((counterexample324Poly1 : ℚ⟦X⟧) : LaurentSeries ℚ) *
                polyAtInfty ℚ (1 + Polynomial.X - Polynomial.X ^ 3))
              = (x ^ 4 * polyAtInfty ℚ (1 + Polynomial.X - Polynomial.X ^ 3)) *
                  ((counterexample324Poly1 : ℚ⟦X⟧) : LaurentSeries ℚ) := by ring
            _ = _ := by rw [hR]
        rw [mul_sub, hB1, hR1, Polynomial.coe_sub, Polynomial.coe_mul, map_sub, map_mul]
      · refine PowerSeries.X_pow_dvd_iff.mp ⟨((-1 - Polynomial.X + Polynomial.X ^ 5 -
            Polynomial.X ^ 7 - Polynomial.X ^ 8 : ℚ[X]) : ℚ⟦X⟧), ?_⟩
        rw [← Polynomial.coe_X, ← Polynomial.coe_pow, ← Polynomial.coe_mul]
        congr 1
        dsimp only [counterexample324Poly1]
        ring
    · refine isBigOInfty_of_powerSeries_X_pow_mul_coeff (d := 4) (M := 2)
        (φ := ((-Polynomial.X -
          (-Polynomial.X + Polynomial.X ^ 3 + Polynomial.X ^ 4) *
            counterexample324Poly2 : ℚ[X]) : ℚ⟦X⟧)) ?_ ?_
      · rw [counterexample324Tuple_def, counterexample324Col_def]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val]
        have hB2 : x ^ 4 * (zInfty ℚ * ((1 : ℚ⟦X⟧) : LaurentSeries ℚ) *
            polyAtInfty ℚ (-Polynomial.X ^ 2)) =
            (((-Polynomial.X : ℚ[X]) : ℚ⟦X⟧) : LaurentSeries ℚ) := by
          have hrew : (-Polynomial.X ^ 2 : ℚ[X]) =
              Polynomial.C 0 + Polynomial.C 0 * Polynomial.X +
                Polynomial.C (-1) * Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X ^ 3 := by
            simp
          calc
            x ^ 4 * (zInfty ℚ * ((1 : ℚ⟦X⟧) : LaurentSeries ℚ) *
                polyAtInfty ℚ (-Polynomial.X ^ 2))
              = (x * zInfty ℚ) * (x ^ 3 * polyAtInfty ℚ
                  (Polynomial.C 0 + Polynomial.C 0 * Polynomial.X +
                    Polynomial.C (-1) * Polynomial.X ^ 2 +
                    Polynomial.C 0 * Polynomial.X ^ 3)) := by rw [map_one, hrew]; ring
            _ = (((-Polynomial.X : ℚ[X]) : ℚ⟦X⟧) : LaurentSeries ℚ) := by
                rw [hxz, one_mul, laurent_rev3_rat]
                congr 2
                simp
        have hR2 : x ^ 4 * (((counterexample324Poly2 : ℚ⟦X⟧) : LaurentSeries ℚ) *
            polyAtInfty ℚ (1 + Polynomial.X - Polynomial.X ^ 3)) =
            (((-Polynomial.X + Polynomial.X ^ 3 + Polynomial.X ^ 4 : ℚ[X]) : ℚ⟦X⟧) :
              LaurentSeries ℚ) * ((counterexample324Poly2 : ℚ⟦X⟧) : LaurentSeries ℚ) := by
          calc
            x ^ 4 * (((counterexample324Poly2 : ℚ⟦X⟧) : LaurentSeries ℚ) *
                polyAtInfty ℚ (1 + Polynomial.X - Polynomial.X ^ 3))
              = (x ^ 4 * polyAtInfty ℚ (1 + Polynomial.X - Polynomial.X ^ 3)) *
                  ((counterexample324Poly2 : ℚ⟦X⟧) : LaurentSeries ℚ) := by ring
            _ = _ := by rw [hR]
        rw [mul_sub, hB2, hR2, Polynomial.coe_sub, Polynomial.coe_mul, map_sub, map_mul]
      · refine PowerSeries.X_pow_dvd_iff.mp ⟨((-2 - Polynomial.X - Polynomial.X ^ 3 -
            2 * Polynomial.X ^ 4 + Polynomial.X ^ 6 - Polynomial.X ^ 7 - 2 * Polynomial.X ^ 8 -
            Polynomial.X ^ 9 : ℚ[X]) : ℚ⟦X⟧), ?_⟩
        rw [← Polynomial.coe_X, ← Polynomial.coe_pow, ← Polynomial.coe_mul]
        congr 1
        dsimp only [counterexample324Poly2]
        ring

/-- Uniqueness of `counterexample324Col`: every Type II column `P'` for `counterexample324Tuple`
at `m = 2, n = 2, s = 0` normalized by `(P' 0).eval 0 = 1` equals `counterexample324Col`. -/
theorem eq_counterexample324Col_of_isSuetinTypeIICol {P' : Fin 3 → ℚ[X]}
    (hP' : IsSuetinTypeIICol counterexample324Tuple 2 0 P') (hev : (P' 0).eval 0 = 1) :
    P' = counterexample324Col :=
  eq_of_isSuetinTypeIICol_eval_zero_eq_one (m := 2) (n := 2) (by omega) (by omega)
    (coeff_zero_counterexample324Tuple_ne_zero 0) isTypeINormal_counterexample324Tuple_two
    hP' hev isSuetinTypeIICol_counterexample324Col.1 isSuetinTypeIICol_counterexample324Col.2

/-- Degree-drop counterexample for Type II diagonal polynomials under uniform `(mn - 1)` normality:
`counterexample324Tuple` (`m = 2, n = 2, s = 0`) has unit constant terms and is Type I normal at
both `(2, 2, 2)` and `(4, 4, 4)` as well as Type II normal at `(mn - 1, mn - 1, mn - 1) =
(3, 3, 3)`, yet every normalized Type II column `P'` has `(P' 0).natDegree = 3 < 4 = 2 * 2`,
showing that `deg P^{(s)}_s < mn` does not violate normality of `(mn - 1, ..., mn - 1)`. -/
theorem counterexample_main_tex_324 :
    (∀ j : Fin 3, (counterexample324Tuple j).coeff 0 = 1) ∧
      IsTypeINormal counterexample324Tuple (fun _ ↦ 2) ∧
      IsTypeINormal counterexample324Tuple (fun _ ↦ 4) ∧
      IsTypeIINormal counterexample324Tuple 0 3 6 ∧
      IsSuetinTypeIICol counterexample324Tuple 2 0 counterexample324Col ∧
      (counterexample324Col 0).eval 0 = 1 ∧
      ∀ P' : Fin 3 → ℚ[X],
        IsSuetinTypeIICol counterexample324Tuple 2 0 P' →
          (P' 0).eval 0 = 1 →
            P' = counterexample324Col ∧
              (P' 0).natDegree = 3 ∧
              (P' 0).natDegree < 2 * 2 ∧
              (P' 0).natDegree ≠ 2 * 2 := by
  refine ⟨coeff_zero_counterexample324Tuple, isTypeINormal_counterexample324Tuple_two,
    isTypeINormal_counterexample324Tuple_four, isTypeIINormal_counterexample324Tuple,
    isSuetinTypeIICol_counterexample324Col.1, isSuetinTypeIICol_counterexample324Col.2, ?_⟩
  intro P' hP' hev
  have hEq : P' = counterexample324Col := eq_counterexample324Col_of_isSuetinTypeIICol hP' hev
  have hdeg : (P' 0).natDegree = 3 := by
    rw [hEq]
    exact natDegree_counterexample324Col_zero_eq
  exact ⟨hEq, hdeg, by omega, by omega⟩

/-- Diagnostic corollary: the shifted Type I multi-index `(n - 1, n, n) = (1, 2, 2)` is *not*
Type I normal for `counterexample324Tuple`, confirming sharpness of the shifted-normality
hypothesis in `natDegree_self_eq_of_isSuetinTypeIICol`. -/
theorem not_isTypeINormal_counterexample324Tuple_shifted :
    ¬ IsTypeINormal counterexample324Tuple (fun j : Fin 3 ↦ if j = 0 then 1 else 2) := by
  intro hshift
  have hdeg4 : (counterexample324Col 0).natDegree = 2 * 2 :=
    natDegree_self_eq_of_isSuetinTypeIICol (m := 2) (n := 2) (by omega) (by omega)
      (coeff_zero_counterexample324Tuple_ne_zero 0) hshift
      (by rw [isSuetinTypeIICol_counterexample324Col.2]; exact one_ne_zero)
      isSuetinTypeIICol_counterexample324Col.1
  have hdeg3 : (counterexample324Col 0).natDegree = 3 := natDegree_counterexample324Col_zero_eq
  omega

end Counterexample324

end Papers.arxiv_2202_11809
