module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Lai, Cezar Lupu, Derek Orr, "Elementary
   proofs of Zagier’s formula for multiple zeta values and its odd variant", arXiv:2201.09262,
   https://arxiv.org/abs/2201.09262, DOI: https://doi.org/10.1090/proc/17128. Original paper
   copyright (c) 2022, 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CentralBinom
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Truncated Multiple Harmonic Sums and Arcsine Taylor Coefficient Bounds

This module defines the finite truncated multiple harmonic sums with even and odd squared
denominators appearing in the Taylor series expansions of even and odd integer powers of
$\arcsin x$ on $[-1, 1]$, proves their tuple equivalences, upper-endpoint step recurrences, and
uniform bounds, and establishes Wallis central-binomial bounds together with closed-interval
summability of the corresponding power series.

## Main declarations

* **Truncated harmonic sum helpers (`Papers.arxiv_2201_09262.evenArcsinHarmonic`,
  `Papers.arxiv_2201_09262.oddArcsinHarmonic`)**:
  - `Papers.arxiv_2201_09262.evenArcsinHarmonic`,
    `Papers.arxiv_2201_09262.evenArcsinHarmonic_def`,
    `Papers.arxiv_2201_09262.evenArcsinTupleEquiv`,
    `Papers.arxiv_2201_09262.evenArcsinTupleEquiv_apply`,
    `Papers.arxiv_2201_09262.evenArcsinTupleEquiv_symm_apply`,
    `Papers.arxiv_2201_09262.evenArcsinHarmonic_eq_tsum`,
    `Papers.arxiv_2201_09262.evenArcsinHarmonic_eq_sum_fin`,
    `Papers.arxiv_2201_09262.evenArcsinHarmonic_zero`,
    `Papers.arxiv_2201_09262.evenArcsinHarmonic_succ_zero`,
    `Papers.arxiv_2201_09262.evenArcsinHarmonic_succ_one`,
    `Papers.arxiv_2201_09262.evenArcsinHarmonic_of_le`,
    `Papers.arxiv_2201_09262.evenArcsinHarmonic_succ_succ`,
    `Papers.arxiv_2201_09262.evenArcsinHarmonic_nonneg`,
    `Papers.arxiv_2201_09262.evenArcsinHarmonic_mono`,
    `Papers.arxiv_2201_09262.evenArcsinHarmonic_le_two_pow`.
  - `Papers.arxiv_2201_09262.oddArcsinHarmonic`,
    `Papers.arxiv_2201_09262.oddArcsinHarmonic_def`,
    `Papers.arxiv_2201_09262.oddArcsinTupleEquiv`,
    `Papers.arxiv_2201_09262.oddArcsinTupleEquiv_apply`,
    `Papers.arxiv_2201_09262.oddArcsinTupleEquiv_symm_apply`,
    `Papers.arxiv_2201_09262.oddArcsinHarmonic_eq_tsum`,
    `Papers.arxiv_2201_09262.oddArcsinHarmonic_zero`,
    `Papers.arxiv_2201_09262.oddArcsinHarmonic_succ_zero`,
    `Papers.arxiv_2201_09262.oddArcsinHarmonic_of_lt`,
    `Papers.arxiv_2201_09262.oddArcsinHarmonic_succ_succ`,
    `Papers.arxiv_2201_09262.oddArcsinHarmonic_nonneg`,
    `Papers.arxiv_2201_09262.oddArcsinHarmonic_mono`,
    `Papers.arxiv_2201_09262.oddArcsinHarmonic_le_two_pow`.
* **Uniform bounds, Taylor coefficients, and closed-interval summability**:
  - `Papers.arxiv_2201_09262.choose_two_mul_div_four_pow_le_inv_sqrt`,
    `Papers.arxiv_2201_09262.inv_two_mul_sqrt_le_choose_two_mul_div_four_pow`,
    `Papers.arxiv_2201_09262.evenArcsinCoeff`,
    `Papers.arxiv_2201_09262.evenArcsinCoeff_def`,
    `Papers.arxiv_2201_09262.evenArcsinCoeff_eq_centralBinomHalf`,
    `Papers.arxiv_2201_09262.evenArcsinCoeff_nonneg`,
    `Papers.arxiv_2201_09262.evenArcsinCoeff_le_rpow`,
    `Papers.arxiv_2201_09262.oddArcsinCoeff`,
    `Papers.arxiv_2201_09262.oddArcsinCoeff_def`,
    `Papers.arxiv_2201_09262.oddArcsinCoeff_eq_centralBinomHalf`,
    `Papers.arxiv_2201_09262.oddArcsinCoeff_nonneg`,
    `Papers.arxiv_2201_09262.oddArcsinCoeff_le_rpow`,
    `Papers.arxiv_2201_09262.summable_evenArcsinHarmonic_coeff`,
    `Papers.arxiv_2201_09262.summable_evenArcsinHarmonic_series`,
    `Papers.arxiv_2201_09262.summable_oddArcsinHarmonic_coeff`,
    `Papers.arxiv_2201_09262.summable_oddArcsinHarmonic_series`.

## Source correspondence

Corresponds to `main.tex`:
* `\label{Equation_Taylor_arcsin_even_powers}` (lines 284–286):
  `Papers.arxiv_2201_09262.evenArcsinHarmonic`,
  `Papers.arxiv_2201_09262.summable_evenArcsinHarmonic_coeff`,
  `Papers.arxiv_2201_09262.summable_evenArcsinHarmonic_series`.
* `\label{Equation_Taylor_arcsin_odd_powers}` (lines 446–448):
  `Papers.arxiv_2201_09262.oddArcsinHarmonic`,
  `Papers.arxiv_2201_09262.summable_oddArcsinHarmonic_coeff`,
  `Papers.arxiv_2201_09262.summable_oddArcsinHarmonic_series`.
-/

public section

namespace Papers.arxiv_2201_09262

open Real

section TruncatedHarmonics

open Finset

private noncomputable def truncElemSymm (w : ℕ → ℝ) (r n : ℕ) : ℝ :=
  ∑ u : {u : Fin r → Fin n // StrictMono u}, ∏ i : Fin r, w (u.1 i)

@[instance_reducible]
private def strictMonoFinZeroUnique (α : Type*) [Preorder α] :
    Unique {u : Fin 0 → α // StrictMono u} where
  default := ⟨Fin.elim0, fun i ↦ i.elim0⟩
  uniq _ := Subtype.ext (funext fun i ↦ i.elim0)

private lemma truncElemSymm_zero (w : ℕ → ℝ) (n : ℕ) : truncElemSymm w 0 n = 1 := by
  let := strictMonoFinZeroUnique (Fin n)
  rw [truncElemSymm, Fintype.sum_unique]
  simp only [univ_eq_empty, prod_empty]

private lemma truncElemSymm_of_lt (w : ℕ → ℝ) {r n : ℕ} (h : n < r) :
    truncElemSymm w r n = 0 := by
  let : IsEmpty {u : Fin r → Fin n // StrictMono u} :=
    ⟨fun u ↦ by
      have hle := Fintype.card_le_of_injective u.1 u.2.injective
      rw [Fintype.card_fin, Fintype.card_fin] at hle
      omega⟩
  exact Fintype.sum_empty _

private lemma truncElemSymm_succ_zero (w : ℕ → ℝ) (r : ℕ) : truncElemSymm w (r + 1) 0 = 0 :=
  truncElemSymm_of_lt w (Nat.zero_lt_succ r)

private def snocLast {r n : ℕ} (u : Fin r → Fin n) : Fin (r + 1) → Fin (n + 1) :=
  Fin.lastCases (Fin.last n) (fun j ↦ (u j).castSucc)

@[simp]
private lemma snocLast_last {r n : ℕ} (u : Fin r → Fin n) :
    snocLast u (Fin.last r) = Fin.last n :=
  Fin.lastCases_last

@[simp]
private lemma snocLast_castSucc {r n : ℕ} (u : Fin r → Fin n) (j : Fin r) :
    snocLast u j.castSucc = (u j).castSucc :=
  Fin.lastCases_castSucc j

private lemma strictMono_snocLast {r n : ℕ} {u : Fin r → Fin n} (hu : StrictMono u) :
    StrictMono (snocLast u) := by
  intro i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;>
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> intro hij
  · exact (lt_irrefl _ hij).elim
  · exact (not_lt_of_gt (Fin.castSucc_lt_last j') hij).elim
  · rw [snocLast_castSucc, snocLast_last]
    exact Fin.castSucc_lt_last (u i')
  · rw [snocLast_castSucc, snocLast_castSucc]
    exact Fin.castSucc_lt_castSucc_iff.mpr (hu (Fin.castSucc_lt_castSucc_iff.mp hij))

private def truncElemSymmEquiv (r n : ℕ) :
    ({u : Fin (r + 1) → Fin n // StrictMono u} ⊕ {u : Fin r → Fin n // StrictMono u}) ≃
      {u : Fin (r + 1) → Fin (n + 1) // StrictMono u} where
  toFun
    | Sum.inl u =>
      ⟨fun i ↦ (u.1 i).castSucc, fun _ _ hij ↦ Fin.castSucc_lt_castSucc_iff.mpr (u.2 hij)⟩
    | Sum.inr u => ⟨snocLast u.1, strictMono_snocLast u.2⟩
  invFun u :=
    if h : (u.1 (Fin.last r) : ℕ) < n then
      Sum.inl ⟨fun i ↦ ⟨(u.1 i : ℕ), lt_of_le_of_lt (u.2.monotone (Fin.le_last i)) h⟩,
        fun _ _ hij ↦ u.2 hij⟩
    else
      Sum.inr ⟨fun i ↦ ⟨(u.1 i.castSucc : ℕ),
          lt_of_lt_of_le (u.2 (Fin.castSucc_lt_last i))
            (Nat.le_of_lt_succ (u.1 (Fin.last r)).2)⟩,
        fun _ _ hij ↦ u.2 (Fin.castSucc_lt_castSucc_iff.mpr hij)⟩
  left_inv x := by
    rcases x with u | u
    · have hlt : (u.1 (Fin.last r) : ℕ) < n := (u.1 (Fin.last r)).2
      simp only [Fin.val_castSucc, hlt, ↓reduceDIte]
    · simp only [snocLast_last, Fin.val_last, lt_irrefl, ↓reduceDIte, snocLast_castSucc,
        Fin.val_castSucc, Fin.eta]
  right_inv u := by
    dsimp only
    split_ifs with h
    · rfl
    · have hlast : u.1 (Fin.last r) = Fin.last n := Fin.ext (by
        rw [Fin.val_last]
        have hhi := (u.1 (Fin.last r)).2
        omega)
      refine Subtype.ext (funext fun i ↦ ?_)
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [snocLast_last, hlast]
      · simp only [snocLast_castSucc]
        rfl

private lemma truncElemSymm_succ_succ (w : ℕ → ℝ) (r n : ℕ) :
    truncElemSymm w (r + 1) (n + 1) =
      truncElemSymm w (r + 1) n + w n * truncElemSymm w r n := by
  rw [truncElemSymm, ← (truncElemSymmEquiv r n).sum_comp, Fintype.sum_sum_type]
  congr 1
  rw [truncElemSymm, mul_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  change (∏ i : Fin (r + 1), w ((snocLast u.1 i : ℕ))) = w n * ∏ i : Fin r, w (u.1 i)
  rw [Fin.prod_univ_castSucc]
  simp only [snocLast_castSucc, Fin.val_castSucc, snocLast_last, Fin.val_last, mul_comm]

private lemma truncElemSymm_nonneg {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k) (r n : ℕ) :
    0 ≤ truncElemSymm w r n :=
  sum_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ hw _

private lemma truncElemSymm_mono {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k) (r : ℕ) :
    Monotone (truncElemSymm w r) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  cases r with
  | zero => simp only [truncElemSymm_zero, le_refl]
  | succ r =>
    rw [truncElemSymm_succ_succ]
    linarith [mul_nonneg (hw n) (truncElemSymm_nonneg hw r n)]

private lemma truncElemSymm_eq_sum_range (w : ℕ → ℝ) (r n : ℕ) :
    truncElemSymm w (r + 1) n = ∑ k ∈ range n, w k * truncElemSymm w r k := by
  induction n with
  | zero => simp [truncElemSymm_succ_zero]
  | succ n ih => rw [truncElemSymm_succ_succ, ih, sum_range_succ]

private lemma truncElemSymm_le_pow {w : ℕ → ℝ} {B : ℝ} (hw : ∀ k, 0 ≤ w k) (hB : 0 ≤ B)
    (hsum : ∀ n, ∑ k ∈ range n, w k ≤ B) (r n : ℕ) :
    truncElemSymm w r n ≤ B ^ r := by
  induction r generalizing n with
  | zero => simp [truncElemSymm_zero]
  | succ r ih =>
    rw [truncElemSymm_eq_sum_range, pow_succ']
    calc
      ∑ k ∈ range n, w k * truncElemSymm w r k
        ≤ ∑ k ∈ range n, w k * B ^ r :=
          sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (ih k) (hw k)
      _ = (∑ k ∈ range n, w k) * B ^ r := (sum_mul _ _ _).symm
      _ ≤ B * B ^ r := mul_le_mul_of_nonneg_right (hsum n) (pow_nonneg hB r)

private lemma sum_range_one_div_add_one_sq_le_two (n : ℕ) :
    ∑ k ∈ range n, 1 / ((k : ℝ) + 1) ^ 2 ≤ 2 := by
  cases n with
  | zero => norm_num
  | succ m =>
    suffices h : ∑ k ∈ range (m + 1), 1 / ((k : ℝ) + 1) ^ 2 ≤ 2 - 1 / ((m : ℝ) + 1) by
      linarith [show (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) by positivity]
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [sum_range_succ]
      have hstep : 1 / (((m + 1 : ℕ) : ℝ) + 1) ^ 2 ≤
          1 / ((m : ℝ) + 1) - 1 / (((m + 1 : ℕ) : ℝ) + 1) := by
        have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hm2 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1 := by positivity
        rw [div_sub_div _ _ hm1.ne' hm2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        nlinarith
      linarith

private lemma sum_range_one_div_two_mul_add_one_sq_le_two (n : ℕ) :
    ∑ k ∈ range n, 1 / (2 * (k : ℝ) + 1) ^ 2 ≤ 2 := by
  refine (sum_le_sum fun k _ ↦ ?_).trans (sum_range_one_div_add_one_sq_le_two n)
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2 : (k : ℝ) + 1 ≤ 2 * (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hk1.le hk2 2)

/-- The finite positive-integer truncated multiple harmonic sum of weight $2$ and depth $a$:
$$\sum_{1 \le n_1 < n_2 < \dots < n_a < n} \prod_{i=1}^a \frac{1}{n_i^2},$$
indexed over strictly monotone tuples $u : \mathrm{Fin}\,a \to \mathrm{Finset.Ico}\,1\,n$. -/
noncomputable def evenArcsinHarmonic (a n : ℕ) : ℝ :=
  ∑ u : {u : Fin a → Finset.Ico 1 n // StrictMono u}, ∏ i : Fin a, 1 / ((u.1 i : ℕ) : ℝ) ^ 2

/-- Defining finite sum formula for `evenArcsinHarmonic`. -/
theorem evenArcsinHarmonic_def (a n : ℕ) :
    evenArcsinHarmonic a n =
      ∑ u : {u : Fin a → Finset.Ico 1 n // StrictMono u},
        ∏ i : Fin a, 1 / ((u.1 i : ℕ) : ℝ) ^ 2 :=
  (rfl)

/-- Canonical bijection between strictly monotone tuples in `Finset.Ico 1 n` and strictly monotone
`ℕ`-valued tuples satisfying $1 \le u(i) < n$. -/
def evenArcsinTupleEquiv (a n : ℕ) :
    {u : Fin a → Finset.Ico 1 n // StrictMono u} ≃
      {u : Fin a → ℕ // StrictMono u ∧ ∀ i, 1 ≤ u i ∧ u i < n} where
  toFun u := ⟨fun i ↦ (u.1 i : ℕ), fun _ _ hij ↦ u.2 hij, fun i ↦ Finset.mem_Ico.mp (u.1 i).2⟩
  invFun u := ⟨fun i ↦ ⟨u.1 i, Finset.mem_Ico.mpr (u.2.2 i)⟩, fun _ _ hij ↦ u.2.1 hij⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Coordinate evaluation of `evenArcsinTupleEquiv`. -/
@[simp, grind =]
theorem evenArcsinTupleEquiv_apply (a n : ℕ)
    (u : {u : Fin a → Finset.Ico 1 n // StrictMono u}) (i : Fin a) :
    (evenArcsinTupleEquiv a n u).1 i = (u.1 i : ℕ) :=
  (rfl)

/-- Coordinate evaluation of `(evenArcsinTupleEquiv a n).symm`. -/
@[simp, grind =]
theorem evenArcsinTupleEquiv_symm_apply (a n : ℕ)
    (u : {u : Fin a → ℕ // StrictMono u ∧ ∀ i, 1 ≤ u i ∧ u i < n}) (i : Fin a) :
    (((evenArcsinTupleEquiv a n).symm u).1 i : ℕ) = u.1 i :=
  (rfl)

/-- Representation of `evenArcsinHarmonic` as an unconditional `tsum` over the `ℕ`-subtype
$\{u : \mathrm{Fin}\,a \to \mathbb{N} \mid \mathrm{StrictMono}\,u \wedge \forall i,\,
1 \le u(i) < n\}$. -/
theorem evenArcsinHarmonic_eq_tsum (a n : ℕ) :
    evenArcsinHarmonic a n =
      ∑' u : {u : Fin a → ℕ // StrictMono u ∧ ∀ i, 1 ≤ u i ∧ u i < n},
        ∏ i : Fin a, 1 / (u.1 i : ℝ) ^ 2 := by
  rw [evenArcsinHarmonic_def, ← (evenArcsinTupleEquiv a n).tsum_eq, tsum_fintype]
  rfl

/-- Representation of `evenArcsinHarmonic` as a finite sum over strictly monotone tuples
$u : \mathrm{Fin}\,a \to \mathrm{Fin}\,(n - 1)$ shifted by $1$. -/
theorem evenArcsinHarmonic_eq_sum_fin (a n : ℕ) :
    evenArcsinHarmonic a n =
      ∑ u : {u : Fin a → Fin (n - 1) // StrictMono u},
        ∏ i : Fin a, 1 / (((u.1 i : ℕ) + 1 : ℝ) ^ 2) := by
  rw [evenArcsinHarmonic_def]
  let e : {u : Fin a → Fin (n - 1) // StrictMono u} ≃
      {u : Fin a → Finset.Ico 1 n // StrictMono u} :=
    { toFun := fun u ↦
        ⟨fun i ↦ ⟨(u.1 i : ℕ) + 1, Finset.mem_Ico.mpr ⟨by omega, by have := (u.1 i).2; omega⟩⟩,
          fun _ _ hij ↦ Subtype.mk_lt_mk.mpr (Nat.add_lt_add_right (u.2 hij) 1)⟩
      invFun := fun u ↦
        ⟨fun i ↦ ⟨(u.1 i : ℕ) - 1, by
            have hmem := Finset.mem_Ico.mp (u.1 i).2
            omega⟩,
          fun i j hij ↦ Fin.mk_lt_mk.mpr (by
            have hi := Finset.mem_Ico.mp (u.1 i).2
            have hj := Finset.mem_Ico.mp (u.1 j).2
            have hlt : (u.1 i : ℕ) < (u.1 j : ℕ) := u.2 hij
            omega)⟩
      left_inv := fun u ↦ Subtype.ext (funext fun i ↦ Fin.ext (Nat.add_sub_cancel _ 1))
      right_inv := fun u ↦ Subtype.ext (funext fun i ↦
        Subtype.ext (Nat.sub_add_cancel (Finset.mem_Ico.mp (u.1 i).2).1)) }
  rw [← e.sum_comp]
  refine sum_congr rfl fun u _ ↦ prod_congr rfl fun i _ ↦ ?_
  change 1 / (((u.1 i : ℕ) + 1 : ℕ) : ℝ) ^ 2 = 1 / (((u.1 i : ℕ) + 1 : ℝ) ^ 2)
  push_cast
  rfl

private lemma evenArcsinHarmonic_eq_truncElemSymm (a n : ℕ) :
    evenArcsinHarmonic a n = truncElemSymm (fun k ↦ 1 / ((k : ℝ) + 1) ^ 2) a (n - 1) :=
  evenArcsinHarmonic_eq_sum_fin a n

/-- At depth $0$, `evenArcsinHarmonic` evaluates to $1$ for every $n$. -/
@[simp, grind =]
theorem evenArcsinHarmonic_zero (n : ℕ) : evenArcsinHarmonic 0 n = 1 := by
  rw [evenArcsinHarmonic_eq_truncElemSymm, truncElemSymm_zero]

/-- For positive depth $a + 1$, `evenArcsinHarmonic` vanishes at $n = 0$. -/
@[simp, grind =]
theorem evenArcsinHarmonic_succ_zero (a : ℕ) : evenArcsinHarmonic (a + 1) 0 = 0 := by
  rw [evenArcsinHarmonic_eq_truncElemSymm, Nat.zero_sub, truncElemSymm_succ_zero]

/-- For positive depth $a + 1$, `evenArcsinHarmonic` vanishes at $n = 1$. -/
@[simp, grind =]
theorem evenArcsinHarmonic_succ_one (a : ℕ) : evenArcsinHarmonic (a + 1) 1 = 0 := by
  rw [evenArcsinHarmonic_eq_truncElemSymm, Nat.sub_self, truncElemSymm_succ_zero]

/-- For positive depth $a \ge 1$ and $n \le a$, `evenArcsinHarmonic a n` vanishes because no
strictly monotone tuple of length $a$ fits inside $\{1, \dots, n - 1\}$. -/
theorem evenArcsinHarmonic_of_le {a n : ℕ} (ha : 1 ≤ a) (h : n ≤ a) :
    evenArcsinHarmonic a n = 0 := by
  rw [evenArcsinHarmonic_eq_truncElemSymm]
  exact truncElemSymm_of_lt _ (by omega)

/-- Upper-endpoint step recurrence for `evenArcsinHarmonic` at $n \ge 1$:
splitting off tuples whose largest entry equals $n$. -/
theorem evenArcsinHarmonic_succ_succ (a : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    evenArcsinHarmonic (a + 1) (n + 1) =
      evenArcsinHarmonic (a + 1) n + (1 / (n : ℝ) ^ 2) * evenArcsinHarmonic a n := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  rw [evenArcsinHarmonic_eq_truncElemSymm, evenArcsinHarmonic_eq_truncElemSymm,
    evenArcsinHarmonic_eq_truncElemSymm, Nat.add_sub_cancel, Nat.add_sub_cancel,
    truncElemSymm_succ_succ]
  push_cast
  rfl

/-- Every truncated harmonic sum `evenArcsinHarmonic a n` is nonnegative. -/
theorem evenArcsinHarmonic_nonneg (a n : ℕ) : 0 ≤ evenArcsinHarmonic a n := by
  rw [evenArcsinHarmonic_eq_truncElemSymm]
  exact truncElemSymm_nonneg (fun _ ↦ by positivity) a (n - 1)

/-- For fixed depth $a$, `evenArcsinHarmonic a` is monotone in the upper bound $n$. -/
theorem evenArcsinHarmonic_mono (a : ℕ) : Monotone (evenArcsinHarmonic a) := by
  intro m n hmn
  rw [evenArcsinHarmonic_eq_truncElemSymm, evenArcsinHarmonic_eq_truncElemSymm]
  exact truncElemSymm_mono (fun _ ↦ by positivity) a (Nat.sub_le_sub_right hmn 1)

/-- Elementary uniform upper bound `evenArcsinHarmonic a n ≤ 2 ^ a`. -/
theorem evenArcsinHarmonic_le_two_pow (a n : ℕ) : evenArcsinHarmonic a n ≤ (2 : ℝ) ^ a := by
  rw [evenArcsinHarmonic_eq_truncElemSymm]
  exact truncElemSymm_le_pow (fun _ ↦ by positivity) zero_le_two
    sum_range_one_div_add_one_sq_le_two a (n - 1)

/-- The finite odd-denominator truncated multiple harmonic sum of weight $2$ and depth $r$:
$$\sum_{0 \le n_1 < n_2 < \dots < n_r < n} \prod_{i=1}^r \frac{1}{(2 n_i + 1)^2},$$
indexed over strictly monotone tuples $u : \mathrm{Fin}\,r \to \mathrm{Fin}\,n$. -/
noncomputable def oddArcsinHarmonic (r n : ℕ) : ℝ :=
  ∑ u : {u : Fin r → Fin n // StrictMono u}, ∏ i : Fin r, 1 / (2 * (u.1 i : ℝ) + 1) ^ 2

/-- Defining finite sum formula for `oddArcsinHarmonic`. -/
theorem oddArcsinHarmonic_def (r n : ℕ) :
    oddArcsinHarmonic r n =
      ∑ u : {u : Fin r → Fin n // StrictMono u}, ∏ i : Fin r, 1 / (2 * (u.1 i : ℝ) + 1) ^ 2 :=
  (rfl)

/-- Canonical bijection between strictly monotone tuples in `Fin n` and strictly monotone
`ℕ`-valued tuples satisfying $u(i) < n$. -/
def oddArcsinTupleEquiv (r n : ℕ) :
    {u : Fin r → Fin n // StrictMono u} ≃
      {u : Fin r → ℕ // StrictMono u ∧ ∀ i, u i < n} where
  toFun u := ⟨fun i ↦ (u.1 i : ℕ), fun _ _ hij ↦ u.2 hij, fun i ↦ (u.1 i).2⟩
  invFun u := ⟨fun i ↦ ⟨u.1 i, u.2.2 i⟩, fun _ _ hij ↦ u.2.1 hij⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Coordinate evaluation of `oddArcsinTupleEquiv`. -/
@[simp, grind =]
theorem oddArcsinTupleEquiv_apply (r n : ℕ)
    (u : {u : Fin r → Fin n // StrictMono u}) (i : Fin r) :
    (oddArcsinTupleEquiv r n u).1 i = (u.1 i : ℕ) :=
  (rfl)

/-- Coordinate evaluation of `(oddArcsinTupleEquiv r n).symm`. -/
@[simp, grind =]
theorem oddArcsinTupleEquiv_symm_apply (r n : ℕ)
    (u : {u : Fin r → ℕ // StrictMono u ∧ ∀ i, u i < n}) (i : Fin r) :
    (((oddArcsinTupleEquiv r n).symm u).1 i : ℕ) = u.1 i :=
  (rfl)

/-- Representation of `oddArcsinHarmonic` as an unconditional `tsum` over the `ℕ`-subtype
$\{u : \mathrm{Fin}\,r \to \mathbb{N} \mid
  \mathrm{StrictMono}\,u \wedge \forall i,\, u(i) < n\}$. -/
theorem oddArcsinHarmonic_eq_tsum (r n : ℕ) :
    oddArcsinHarmonic r n =
      ∑' u : {u : Fin r → ℕ // StrictMono u ∧ ∀ i, u i < n},
        ∏ i : Fin r, 1 / (2 * (u.1 i : ℝ) + 1) ^ 2 := by
  rw [oddArcsinHarmonic_def, ← (oddArcsinTupleEquiv r n).tsum_eq, tsum_fintype]
  rfl

private lemma oddArcsinHarmonic_eq_truncElemSymm (r n : ℕ) :
    oddArcsinHarmonic r n = truncElemSymm (fun k ↦ 1 / (2 * (k : ℝ) + 1) ^ 2) r n :=
  rfl

/-- At depth $0$, `oddArcsinHarmonic` evaluates to $1$ for every $n$. -/
@[simp, grind =]
theorem oddArcsinHarmonic_zero (n : ℕ) : oddArcsinHarmonic 0 n = 1 := by
  rw [oddArcsinHarmonic_eq_truncElemSymm, truncElemSymm_zero]

/-- For positive depth $r + 1$, `oddArcsinHarmonic` vanishes at $n = 0$. -/
@[simp, grind =]
theorem oddArcsinHarmonic_succ_zero (r : ℕ) : oddArcsinHarmonic (r + 1) 0 = 0 := by
  rw [oddArcsinHarmonic_eq_truncElemSymm, truncElemSymm_succ_zero]

/-- Whenever $n < r$, `oddArcsinHarmonic r n` vanishes because no strictly monotone tuple of
length $r$ fits inside $\mathrm{Fin}\,n$. -/
theorem oddArcsinHarmonic_of_lt {r n : ℕ} (h : n < r) : oddArcsinHarmonic r n = 0 := by
  rw [oddArcsinHarmonic_eq_truncElemSymm]
  exact truncElemSymm_of_lt _ h

/-- Upper-endpoint step recurrence for `oddArcsinHarmonic`:
splitting off tuples whose largest entry equals $n$. -/
theorem oddArcsinHarmonic_succ_succ (r n : ℕ) :
    oddArcsinHarmonic (r + 1) (n + 1) =
      oddArcsinHarmonic (r + 1) n + (1 / (2 * (n : ℝ) + 1) ^ 2) * oddArcsinHarmonic r n := by
  rw [oddArcsinHarmonic_eq_truncElemSymm, oddArcsinHarmonic_eq_truncElemSymm,
    oddArcsinHarmonic_eq_truncElemSymm]
  exact truncElemSymm_succ_succ _ r n

/-- Every odd-denominator truncated harmonic sum `oddArcsinHarmonic r n` is nonnegative. -/
theorem oddArcsinHarmonic_nonneg (r n : ℕ) : 0 ≤ oddArcsinHarmonic r n := by
  rw [oddArcsinHarmonic_eq_truncElemSymm]
  exact truncElemSymm_nonneg (fun _ ↦ by positivity) r n

/-- For fixed depth $r$, `oddArcsinHarmonic r` is monotone in the upper bound $n$. -/
theorem oddArcsinHarmonic_mono (r : ℕ) : Monotone (oddArcsinHarmonic r) := by
  intro m n hmn
  rw [oddArcsinHarmonic_eq_truncElemSymm, oddArcsinHarmonic_eq_truncElemSymm]
  exact truncElemSymm_mono (fun _ ↦ by positivity) r hmn

/-- Elementary uniform upper bound `oddArcsinHarmonic r n ≤ 2 ^ r`. -/
theorem oddArcsinHarmonic_le_two_pow (r n : ℕ) : oddArcsinHarmonic r n ≤ (2 : ℝ) ^ r := by
  rw [oddArcsinHarmonic_eq_truncElemSymm]
  exact truncElemSymm_le_pow (fun _ ↦ by positivity) zero_le_two
    sum_range_one_div_two_mul_add_one_sq_le_two r n

end TruncatedHarmonics

section BoundsAndSummability

private lemma centralBinomHalf_eq_choose_div_four_pow (n : ℕ) :
    centralBinomHalf n = ((2 * n).choose n : ℝ) / (4 : ℝ) ^ n := by
  rw [centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose]

/-- Upper Wallis bound $\binom{2n}{n} / 4^n \le 1 / \sqrt{2n + 1}$ for every $n \in \mathbb{N}$. -/
theorem choose_two_mul_div_four_pow_le_inv_sqrt (n : ℕ) :
    ((2 * n).choose n : ℝ) / (4 : ℝ) ^ n ≤ 1 / √(2 * (n : ℝ) + 1) := by
  rw [← centralBinomHalf_eq_choose_div_four_pow]
  exact centralBinomHalf_le_inv_sqrt n

/-- Lower Wallis bound $1 / (2 \sqrt{n}) \le \binom{2n}{n} / 4^n$ for every $n \ge 1$. -/
theorem inv_two_mul_sqrt_le_choose_two_mul_div_four_pow {n : ℕ} (hn : 1 ≤ n) :
    1 / (2 * √(n : ℝ)) ≤ ((2 * n).choose n : ℝ) / (4 : ℝ) ^ n := by
  rw [← centralBinomHalf_eq_choose_div_four_pow]
  exact inv_two_mul_sqrt_le_centralBinomHalf hn

/-- The $n$-th Taylor coefficient of $(2 \arcsin x)^{2a + 2} / (2a + 2)!$:
$$\frac{4^{n + 1}}{(n + 1)^2 \binom{2(n + 1)}{n + 1}}
  \sum_{1 \le n_1 < \dots < n_a < n + 1} \prod_{i=1}^a \frac{1}{n_i^2}.$$ -/
noncomputable def evenArcsinCoeff (a n : ℕ) : ℝ :=
  (4 : ℝ) ^ (n + 1) / (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ)) *
    evenArcsinHarmonic a (n + 1)

/-- Defining formula for `evenArcsinCoeff`. -/
theorem evenArcsinCoeff_def (a n : ℕ) :
    evenArcsinCoeff a n =
      (4 : ℝ) ^ (n + 1) / (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ)) *
        evenArcsinHarmonic a (n + 1) :=
  (rfl)

/-- The $n$-th Taylor coefficient of $(\arcsin x)^{2r + 1} / (2r + 1)!$:
$$\frac{\binom{2n}{n}}{(2n + 1) 4^n}
  \sum_{0 \le n_1 < \dots < n_r < n} \prod_{i=1}^r \frac{1}{(2 n_i + 1)^2}.$$ -/
noncomputable def oddArcsinCoeff (r n : ℕ) : ℝ :=
  (((2 * n).choose n : ℝ) / ((2 * (n : ℝ) + 1) * (4 : ℝ) ^ n)) * oddArcsinHarmonic r n

/-- Defining formula for `oddArcsinCoeff`. -/
theorem oddArcsinCoeff_def (r n : ℕ) :
    oddArcsinCoeff r n =
      (((2 * n).choose n : ℝ) / ((2 * (n : ℝ) + 1) * (4 : ℝ) ^ n)) * oddArcsinHarmonic r n :=
  (rfl)

/-- Express `evenArcsinCoeff a n` in terms of `Real.centralBinomHalf (n + 1)`. -/
theorem evenArcsinCoeff_eq_centralBinomHalf (a n : ℕ) :
    evenArcsinCoeff a n =
      evenArcsinHarmonic a (n + 1) / (((n + 1 : ℝ) ^ 2) * Real.centralBinomHalf (n + 1)) := by
  rw [evenArcsinCoeff_def, centralBinomHalf_eq_choose_div_four_pow]
  have hpow : (4 : ℝ) ^ (n + 1) ≠ 0 := by positivity
  field_simp [hpow]

/-- Express `oddArcsinCoeff r n` in terms of `Real.centralBinomHalf n`. -/
theorem oddArcsinCoeff_eq_centralBinomHalf (r n : ℕ) :
    oddArcsinCoeff r n =
      Real.centralBinomHalf n / (2 * (n : ℝ) + 1) * oddArcsinHarmonic r n := by
  rw [oddArcsinCoeff_def, centralBinomHalf_eq_choose_div_four_pow]
  have h1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h1, h4]

/-- Every even-power $\arcsin$ Taylor coefficient `evenArcsinCoeff a n` is nonnegative. -/
theorem evenArcsinCoeff_nonneg (a n : ℕ) : 0 ≤ evenArcsinCoeff a n := by
  rw [evenArcsinCoeff_eq_centralBinomHalf]
  exact div_nonneg (evenArcsinHarmonic_nonneg a (n + 1))
    (mul_nonneg (sq_nonneg _) (centralBinomHalf_pos (n + 1)).le)

/-- Every odd-power $\arcsin$ Taylor coefficient `oddArcsinCoeff r n` is nonnegative. -/
theorem oddArcsinCoeff_nonneg (r n : ℕ) : 0 ≤ oddArcsinCoeff r n := by
  rw [oddArcsinCoeff_eq_centralBinomHalf]
  exact mul_nonneg (div_nonneg (centralBinomHalf_pos n).le (by positivity))
    (oddArcsinHarmonic_nonneg r n)

private lemma summable_one_div_add_one_rpow_three_halves :
    Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ (3 / 2 : ℝ)) := by
  have h : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ (3 / 2 : ℝ)) :=
    summable_one_div_nat_rpow.mpr (by norm_num)
  exact ((summable_nat_add_iff 1).mpr h).congr fun n ↦ by push_cast; rfl

/-- Pointwise $O((n + 1)^{-3/2})$ upper bound on `evenArcsinCoeff a n`. -/
theorem evenArcsinCoeff_le_rpow (a n : ℕ) :
    evenArcsinCoeff a n ≤ (2 : ℝ) ^ (a + 1) * (1 / ((n : ℝ) + 1) ^ (3 / 2 : ℝ)) := by
  rw [evenArcsinCoeff_eq_centralBinomHalf]
  set t : ℝ := (n : ℝ) + 1
  have ht : 0 < t := by positivity
  have hc_pos : 0 < centralBinomHalf (n + 1) := centralBinomHalf_pos (n + 1)
  have hc_low : 1 / (2 * √t) ≤ centralBinomHalf (n + 1) := by
    simpa [t] using inv_two_mul_sqrt_le_centralBinomHalf (Nat.succ_le_succ (Nat.zero_le n))
  have hinv_le : 1 / centralBinomHalf (n + 1) ≤ 2 * √t := by
    have h1 := one_div_le_one_div_of_le (by positivity : 0 < 1 / (2 * √t)) hc_low
    simpa [one_div_one_div] using h1
  have h_rpow : √t / t ^ 2 = 1 / t ^ (3 / 2 : ℝ) := by
    have ht_sq : √t * t ^ (3 / 2 : ℝ) = t ^ 2 := by
      rw [sqrt_eq_rpow, ← rpow_add ht]
      norm_num [rpow_two]
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul]
    exact ht_sq
  calc
    evenArcsinHarmonic a (n + 1) / (t ^ 2 * centralBinomHalf (n + 1))
      = (evenArcsinHarmonic a (n + 1) / t ^ 2) * (1 / centralBinomHalf (n + 1)) :=
        div_mul_eq_div_mul_one_div _ _ _
    _ ≤ ((2 : ℝ) ^ a / t ^ 2) * (2 * √t) :=
        mul_le_mul (div_le_div_of_nonneg_right (evenArcsinHarmonic_le_two_pow a (n + 1))
          (by positivity)) hinv_le (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (a + 1) * (√t / t ^ 2) := by rw [pow_succ]; ring
    _ = (2 : ℝ) ^ (a + 1) * (1 / t ^ (3 / 2 : ℝ)) := by rw [h_rpow]

/-- Pointwise $O((n + 1)^{-3/2})$ upper bound on `oddArcsinCoeff r n`. -/
theorem oddArcsinCoeff_le_rpow (r n : ℕ) :
    oddArcsinCoeff r n ≤ (2 : ℝ) ^ r * (1 / ((n : ℝ) + 1) ^ (3 / 2 : ℝ)) := by
  rw [oddArcsinCoeff_eq_centralBinomHalf]
  set t : ℝ := (n : ℝ) + 1
  have ht : 0 < t := by positivity
  have ht_le : t ≤ 2 * (n : ℝ) + 1 := by
    dsimp [t]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsqrt_le : √t ≤ √(2 * (n : ℝ) + 1) := sqrt_le_sqrt ht_le
  have hprod_le : t * √t ≤ (2 * (n : ℝ) + 1) * √(2 * (n : ℝ) + 1) :=
    mul_le_mul ht_le hsqrt_le (by positivity) (by positivity)
  have hc_le : centralBinomHalf n / (2 * (n : ℝ) + 1) ≤ 1 / (t * √t) := by
    calc
      centralBinomHalf n / (2 * (n : ℝ) + 1)
        ≤ (1 / √(2 * (n : ℝ) + 1)) / (2 * (n : ℝ) + 1) :=
          div_le_div_of_nonneg_right (centralBinomHalf_le_inv_sqrt n) (by positivity)
      _ = 1 / ((2 * (n : ℝ) + 1) * √(2 * (n : ℝ) + 1)) := by
          rw [div_div, mul_comm]
      _ ≤ 1 / (t * √t) := one_div_le_one_div_of_le (by positivity) hprod_le
  have h_rpow : t * √t = t ^ (3 / 2 : ℝ) := by
    calc
      t * √t = t ^ (1 : ℝ) * t ^ (1 / 2 : ℝ) := by rw [rpow_one, sqrt_eq_rpow]
      _ = t ^ (3 / 2 : ℝ) := by rw [← rpow_add ht]; norm_num
  calc
    centralBinomHalf n / (2 * (n : ℝ) + 1) * oddArcsinHarmonic r n
      ≤ (1 / (t * √t)) * (2 : ℝ) ^ r :=
        mul_le_mul hc_le (oddArcsinHarmonic_le_two_pow r n)
          (oddArcsinHarmonic_nonneg r n) (by positivity)
    _ = (2 : ℝ) ^ r * (1 / t ^ (3 / 2 : ℝ)) := by rw [h_rpow, mul_comm]

/-- The nonnegative coefficient sequence of the even-power $\arcsin$ Taylor series is summable
for every depth $a \in \mathbb{N}$ (convergence at the endpoints $x = \pm 1$). -/
theorem summable_evenArcsinHarmonic_coeff (a : ℕ) :
    Summable fun n : ℕ ↦
      (4 : ℝ) ^ (n + 1) / (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ)) *
        evenArcsinHarmonic a (n + 1) :=
  Summable.of_nonneg_of_le (evenArcsinCoeff_nonneg a) (evenArcsinCoeff_le_rpow a)
    (summable_one_div_add_one_rpow_three_halves.mul_left ((2 : ℝ) ^ (a + 1)))

/-- For every $a \in \mathbb{N}$ and every $x \in [-1, 1]$, the even-power $\arcsin$ Taylor series
is absolutely summable. -/
theorem summable_evenArcsinHarmonic_series (a : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    Summable fun n : ℕ ↦
      (4 : ℝ) ^ (n + 1) / (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ)) *
        x ^ (2 * (n + 1)) * evenArcsinHarmonic a (n + 1) := by
  have hx_abs : |x| ≤ 1 := abs_le.mpr hx
  refine Summable.of_norm_bounded (summable_evenArcsinHarmonic_coeff a) fun n ↦ ?_
  have hxpow : |x ^ (2 * (n + 1))| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg x) hx_abs
  calc
    ‖(4 : ℝ) ^ (n + 1) / (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ)) *
        x ^ (2 * (n + 1)) * evenArcsinHarmonic a (n + 1)‖
      = evenArcsinCoeff a n * |x ^ (2 * (n + 1))| := by
        rw [Real.norm_eq_abs, show
          (4 : ℝ) ^ (n + 1) / (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ)) *
            x ^ (2 * (n + 1)) * evenArcsinHarmonic a (n + 1) =
            evenArcsinCoeff a n * x ^ (2 * (n + 1)) by rw [evenArcsinCoeff_def]; ring,
          abs_mul, abs_of_nonneg (evenArcsinCoeff_nonneg a n)]
    _ ≤ evenArcsinCoeff a n * 1 := mul_le_mul_of_nonneg_left hxpow (evenArcsinCoeff_nonneg a n)
    _ = evenArcsinCoeff a n := mul_one _

/-- The nonnegative coefficient sequence of the odd-power $\arcsin$ Taylor series is summable
for every depth $r \in \mathbb{N}$ (convergence at the endpoints $x = \pm 1$). -/
theorem summable_oddArcsinHarmonic_coeff (r : ℕ) :
    Summable fun n : ℕ ↦
      (((2 * n).choose n : ℝ) / ((2 * (n : ℝ) + 1) * (4 : ℝ) ^ n)) * oddArcsinHarmonic r n :=
  Summable.of_nonneg_of_le (oddArcsinCoeff_nonneg r) (oddArcsinCoeff_le_rpow r)
    (summable_one_div_add_one_rpow_three_halves.mul_left ((2 : ℝ) ^ r))

/-- For every $r \in \mathbb{N}$ and every $x \in [-1, 1]$, the odd-power $\arcsin$ Taylor series
is absolutely summable. -/
theorem summable_oddArcsinHarmonic_series (r : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    Summable fun n : ℕ ↦
      (((2 * n).choose n : ℝ) / ((2 * (n : ℝ) + 1) * (4 : ℝ) ^ n)) *
        x ^ (2 * n + 1) * oddArcsinHarmonic r n := by
  have hx_abs : |x| ≤ 1 := abs_le.mpr hx
  refine Summable.of_norm_bounded (summable_oddArcsinHarmonic_coeff r) fun n ↦ ?_
  have hxpow : |x ^ (2 * n + 1)| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg x) hx_abs
  calc
    ‖(((2 * n).choose n : ℝ) / ((2 * (n : ℝ) + 1) * (4 : ℝ) ^ n)) *
        x ^ (2 * n + 1) * oddArcsinHarmonic r n‖
      = oddArcsinCoeff r n * |x ^ (2 * n + 1)| := by
        rw [Real.norm_eq_abs, show
          (((2 * n).choose n : ℝ) / ((2 * (n : ℝ) + 1) * (4 : ℝ) ^ n)) *
            x ^ (2 * n + 1) * oddArcsinHarmonic r n =
            oddArcsinCoeff r n * x ^ (2 * n + 1) by rw [oddArcsinCoeff_def]; ring,
          abs_mul, abs_of_nonneg (oddArcsinCoeff_nonneg r n)]
    _ ≤ oddArcsinCoeff r n * 1 := mul_le_mul_of_nonneg_left hxpow (oddArcsinCoeff_nonneg r n)
    _ = oddArcsinCoeff r n := mul_one _

end BoundsAndSummability

end Papers.arxiv_2201_09262
