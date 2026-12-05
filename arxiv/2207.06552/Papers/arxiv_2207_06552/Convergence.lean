module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Akula, Ghaith Hiary, "New Formulas
   for the Riemann Zeta Function", arXiv:2207.06552, https://arxiv.org/abs/2207.06552v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2207_06552.BinomialTaylor
public import Papers.arxiv_2207_06552.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence, Analytic Continuation, and Pole Cancellation for `Z_m(s)`

This module formalizes the binomial Taylor decomposition of the inner block sums, the convergence
and analyticity of `Z_m(s)` on the half-plane `\mathrm{Re}(s) > 2 - d(m)`, the Dirichlet series
rearrangement for `\mathrm{Re}(s) > 1`, the analytic continuation identity
`ζ(s) * (∑ a_j d_j^{-s}) = Z_m(s)`, and pole cancellation at `s = 1` from Akula--Hiary
(`arXiv:2207.06552`, Sections 2.2--2.3).

## Main declarations

* `Papers.arxiv_2207_06552.taylorBlockTerm` and
  `Papers.arxiv_2207_06552.taylorRemainderTerm`: the grouped binomial Taylor terms before and
  after applying low-moment vanishing.
* `Papers.arxiv_2207_06552.innerBlockSum_eq_tsum_taylorBlockTerm`,
  `Papers.arxiv_2207_06552.innerBlockSum_eq_tsum_taylorRemainder`, and
  `Papers.arxiv_2207_06552.innerBlockSum_eq_first_nonzero_add`: exact Taylor expansion of each
  inner block sum for `n ≥ 3` and extraction of the leading `l = d(m)` term.
* `Papers.arxiv_2207_06552.summable_norm_innerBlockSum`,
  `Papers.arxiv_2207_06552.differentiableOn_akulaHiarySeries`, and
  `Papers.arxiv_2207_06552.analyticOnNhd_akulaHiarySeries`: absolute convergence and
  analyticity of `Z_m(s)` on `{s : ℂ | 2 - d(m) < s.re}` when `VanishesLowMoments m b`.
* `Papers.arxiv_2207_06552.riemannZeta_mul_divisorDirichletPoly_eq_of_one_lt_re`,
  `Papers.arxiv_2207_06552.akulaHiarySeries_eq_riemannZeta_mul_divisorDirichletPoly`, and
  `Papers.arxiv_2207_06552.riemannZeta_eq_akulaHiarySeries_div`: the Dirichlet series identity
  for `\mathrm{Re}(s) > 1`, its analytic continuation to `\mathrm{Re}(s) > 2 - d(m)` (`s ≠ 1`),
  and the division formula for `ζ(s)`.
* `Papers.arxiv_2207_06552.divisorDirichletPoly_one_eq_zero`,
  `Papers.arxiv_2207_06552.tendsto_riemannZeta_mul_divisorDirichletPoly_nhdsNE_one`, and
  `Papers.arxiv_2207_06552.akulaHiarySeries_one_eq`: pole cancellation and exact value of
  `Z_m(1)` when `d(m) ≥ 2` and `A *ᵥ a = 0`.

## Source correspondence

* `\label{convval}` and `\label{maintheorem}` (`arXiv:2207.06552`, Section 2.2):
  `summable_norm_innerBlockSum`, `differentiableOn_akulaHiarySeries`, and
  `analyticOnNhd_akulaHiarySeries`.
* `\eqref{taylorexpansion}`, `\eqref{taylorexpansion2}`, `\eqref{taylorexpansion3}`, and
  `\eqref{nonzeroterm}` (`arXiv:2207.06552`, Section 2.2): `taylorBlockTerm`,
  `taylorRemainderTerm`, `innerBlockSum_eq_tsum_taylorBlockTerm`,
  `innerBlockSum_eq_tsum_taylorRemainder`, and `innerBlockSum_eq_first_nonzero_add`.
* `\eqref{ajzeta}` (`arXiv:2207.06552`, Section 2.3):
  `riemannZeta_mul_divisorDirichletPoly_eq_of_one_lt_re`.
* `\eqref{zetaformula}` and `\eqref{mainformula}` (`arXiv:2207.06552`, Sections 1 and 2.3):
  `akulaHiarySeries_eq_riemannZeta_mul_divisorDirichletPoly` and
  `riemannZeta_eq_akulaHiarySeries_div`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_06552

open scoped BigOperators Matrix Topology
open Filter

/-! ### Binomial Taylor decomposition of `innerBlockSum` -/

/-- The `l`-th grouped binomial Taylor term in the expansion of `innerBlockSum m b s n`
around `m * n + m / 2`. -/
noncomputable def taylorBlockTerm (m : ℕ) (b : Fin m → ℂ) (s : ℂ) (n l : ℕ) : ℂ :=
  (taylorCoeff s l / (((m : ℝ) * n + (m : ℝ) / 2 : ℝ) : ℂ) ^ (s + l)) *
    ∑ r ∈ Finset.range (l + 1),
      (Nat.choose l r : ℂ) * (-(m : ℂ) / 2) ^ (l - r) *
        ∑ k : Fin m, b k * ((k.1 + 1 : ℕ) : ℂ) ^ r

/-- Definitional unfolding of `taylorBlockTerm`. -/
theorem taylorBlockTerm_def (m : ℕ) (b : Fin m → ℂ) (s : ℂ) (n l : ℕ) :
    taylorBlockTerm m b s n l =
      (taylorCoeff s l / (((m : ℝ) * n + (m : ℝ) / 2 : ℝ) : ℂ) ^ (s + l)) *
        ∑ r ∈ Finset.range (l + 1),
          (Nat.choose l r : ℂ) * (-(m : ℂ) / 2) ^ (l - r) *
            ∑ k : Fin m, b k * ((k.1 + 1 : ℕ) : ℂ) ^ r :=
  rfl

/-- The `l`-th binomial Taylor remainder term with low-degree moments `r < d(m)` removed. -/
noncomputable def taylorRemainderTerm (m : ℕ) (b : Fin m → ℂ) (s : ℂ) (n l : ℕ) : ℂ :=
  (taylorCoeff s l / (((m : ℝ) * n + (m : ℝ) / 2 : ℝ) : ℂ) ^ (s + l)) *
    ∑ r ∈ Finset.Icc (Nat.divisors m).card l,
      (Nat.choose l r : ℂ) * (-(m : ℂ) / 2) ^ (l - r) *
        ∑ k : Fin m, b k * ((k.1 + 1 : ℕ) : ℂ) ^ r

/-- Definitional unfolding of `taylorRemainderTerm`. -/
theorem taylorRemainderTerm_def (m : ℕ) (b : Fin m → ℂ) (s : ℂ) (n l : ℕ) :
    taylorRemainderTerm m b s n l =
      (taylorCoeff s l / (((m : ℝ) * n + (m : ℝ) / 2 : ℝ) : ℂ) ^ (s + l)) *
        ∑ r ∈ Finset.Icc (Nat.divisors m).card l,
          (Nat.choose l r : ℂ) * (-(m : ℂ) / 2) ^ (l - r) *
            ∑ k : Fin m, b k * ((k.1 + 1 : ℕ) : ℂ) ^ r :=
  rfl

private lemma add_half_pos {m n : ℕ} (hm : 1 ≤ m) :
    0 < (m : ℝ) * (n : ℝ) + (m : ℝ) / 2 := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  positivity

private lemma blockEntry_cpow_eq {m n : ℕ} (hm : 1 ≤ m) (s : ℂ) (k : Fin m) :
    (((m * n + (k.1 + 1) : ℕ) : ℂ) ^ s)⁻¹ =
      ((((m : ℝ) * n + (m : ℝ) / 2 : ℝ) : ℂ) ^ (s : ℂ))⁻¹ *
        (1 + (((k.1 + 1 : ℕ) : ℂ) - (m : ℂ) / 2) /
          (((m : ℝ) * n + (m : ℝ) / 2 : ℝ) : ℂ)) ^ (-s) := by
  have hA_pos : 0 < (m : ℝ) * (n : ℝ) + (m : ℝ) / 2 := add_half_pos hm
  have hA_ne : ((((m : ℝ) * n + (m : ℝ) / 2 : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hA_pos.ne'
  set A : ℝ := (m : ℝ) * (n : ℝ) + (m : ℝ) / 2
  set Q : ℝ := ((m * n + (k.1 + 1) : ℕ) : ℝ) / A
  have hQ_pos : 0 < Q := by
    apply div_pos _ hA_pos
    exact_mod_cast Nat.succ_pos (m * n + k.1)
  have h1z :
      1 + (((k.1 + 1 : ℕ) : ℂ) - (m : ℂ) / 2) / (A : ℂ) = (Q : ℂ) := by
    have hA_eq : (A : ℂ) = (m : ℂ) * (n : ℂ) + (m : ℂ) / 2 := by
      dsimp [A]
      push_cast
      rfl
    have hQ_eq : (Q : ℂ) = ((m * n + (k.1 + 1) : ℕ) : ℂ) / (A : ℂ) := by
      dsimp [Q]
      push_cast
      rfl
    rw [hQ_eq]
    field_simp [hA_ne]
    rw [hA_eq]
    push_cast
    ring
  have hmul : ((m * n + (k.1 + 1) : ℕ) : ℂ) = (A : ℂ) * (Q : ℂ) := by
    have hq : ((m * n + (k.1 + 1) : ℕ) : ℝ) = A * Q := by
      dsimp [Q]
      field_simp [hA_pos.ne']
    exact_mod_cast hq
  rw [h1z, ← Complex.cpow_neg, ← Complex.cpow_neg, hmul,
    Complex.mul_cpow_ofReal_nonneg hA_pos.le hQ_pos.le]

private lemma cpow_neg_mul_div_cpow {A : ℂ} (hA : A ≠ 0) (s z : ℂ) (l : ℕ) :
    A ^ (-s) * (taylorCoeff s l * (z / A) ^ l) =
      (taylorCoeff s l / A ^ (s + l)) * z ^ l := by
  have hpow : (z / A) ^ l = z ^ l / A ^ (l : ℂ) := by
    rw [div_pow, Complex.cpow_natCast]
  rw [hpow, div_eq_mul_inv (z ^ l), ← Complex.cpow_neg,
    show A ^ (-s) * (taylorCoeff s l * (z ^ l * A ^ (-(l : ℂ)))) =
      taylorCoeff s l * (A ^ (-s) * A ^ (-(l : ℂ))) * z ^ l by ring,
    ← Complex.cpow_add _ _ hA, show -s + -(l : ℂ) = -(s + l) by ring,
    Complex.cpow_neg, div_eq_mul_inv]

private lemma taylorBlockTerm_eq_sum_fin {m n l : ℕ} (b : Fin m → ℂ) (s : ℂ) :
    taylorBlockTerm m b s n l =
      ∑ k : Fin m, (taylorCoeff s l /
        (((m : ℝ) * n + (m : ℝ) / 2 : ℝ) : ℂ) ^ (s + l)) *
        (b k * (((k.1 + 1 : ℕ) : ℂ) - (m : ℂ) / 2) ^ l) := by
  have hsum :
      ∑ r ∈ Finset.range (l + 1),
        (Nat.choose l r : ℂ) * (-(m : ℂ) / 2) ^ (l - r) *
          ∑ k : Fin m, b k * ((k.1 + 1 : ℕ) : ℂ) ^ r =
      ∑ k : Fin m, b k * (((k.1 + 1 : ℕ) : ℂ) - (m : ℂ) / 2) ^ l := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sub_eq_add_neg, neg_div, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  rw [taylorBlockTerm_def, hsum, Finset.mul_sum]

private lemma block_hasSum_taylor {m n : ℕ} (b : Fin m → ℂ) (s : ℂ)
    (hm : 1 ≤ m) (hn : 3 ≤ n) (k : Fin m) :
    HasSum
      (fun l : ℕ ↦ (taylorCoeff s l /
        (((m : ℝ) * n + (m : ℝ) / 2 : ℝ) : ℂ) ^ (s + l)) *
        (b k * (((k.1 + 1 : ℕ) : ℂ) - (m : ℂ) / 2) ^ l))
      (b k / ((m * n + (k.1 + 1) : ℕ) : ℂ) ^ s) := by
  set A : ℂ := (((m : ℝ) * n + (m : ℝ) / 2 : ℝ) : ℂ)
  set z : ℂ := (((k.1 + 1 : ℕ) : ℂ) - (m : ℂ) / 2) / A
  have hA_pos : 0 < (m : ℝ) * (n : ℝ) + (m : ℝ) / 2 := add_half_pos hm
  have hA_ne : A ≠ 0 := Complex.ofReal_ne_zero.mpr hA_pos.ne'
  have hz : ‖z‖ < 1 := by
    have h := norm_sub_half_div_lt_one hm hn (by omega : k.1 + 1 ≤ m)
    have hz_eq :
        z = (((((k.1 + 1 : ℕ) : ℂ) - (m : ℂ) / 2)) /
          ((m : ℂ) * (n : ℂ) + (m : ℂ) / 2)) := by
      simp [z, A]
    simpa [hz_eq] using h
  have hseries := (hasSum_taylorCoeff_mul_pow s hz).mul_left (b k * A ^ (-s))
  have htarget : b k * A ^ (-s) * (1 + z) ^ (-s) =
      b k / ((m * n + (k.1 + 1) : ℕ) : ℂ) ^ s := by
    rw [div_eq_mul_inv, blockEntry_cpow_eq hm s k, Complex.cpow_neg]
    have hz_eq : z = (((k.1 + 1 : ℕ) : ℂ) - (m : ℂ) / 2) / A := rfl
    rw [← hz_eq]
    dsimp [A]
    ring
  rw [htarget] at hseries
  refine hseries.congr_fun fun l ↦ ?_
  have halg := cpow_neg_mul_div_cpow hA_ne s (((k.1 + 1 : ℕ) : ℂ) - (m : ℂ) / 2) l
  calc
    (taylorCoeff s l / A ^ (s + l)) *
        (b k * (((k.1 + 1 : ℕ) : ℂ) - (m : ℂ) / 2) ^ l)
        = b k * ((taylorCoeff s l / A ^ (s + l)) *
            (((k.1 + 1 : ℕ) : ℂ) - (m : ℂ) / 2) ^ l) := by ring
    _ = b k * (A ^ (-s) * (taylorCoeff s l * z ^ l)) := by rw [← halg]
    _ = b k * A ^ (-s) * (taylorCoeff s l * z ^ l) := by ring

/-- Exact `HasSum` expansion of `innerBlockSum m b s n` in terms of `taylorBlockTerm`
for `1 ≤ m` and `3 ≤ n`. -/
theorem hasSum_taylorBlockTerm {m n : ℕ} (b : Fin m → ℂ) (s : ℂ)
    (hm : 1 ≤ m) (hn : 3 ≤ n) :
    HasSum (taylorBlockTerm m b s n) (innerBlockSum m b s n) := by
  have hsum := hasSum_sum (s := (Finset.univ : Finset (Fin m)))
    fun k _ ↦ block_hasSum_taylor b s hm hn k
  rw [← innerBlockSum_def] at hsum
  refine hsum.congr_fun fun l ↦ ?_
  exact taylorBlockTerm_eq_sum_fin b s

/-- Series expansion `innerBlockSum m b s n = ∑' l, taylorBlockTerm m b s n l`
for `1 ≤ m` and `3 ≤ n`. -/
theorem innerBlockSum_eq_tsum_taylorBlockTerm {m n : ℕ} (b : Fin m → ℂ) (s : ℂ)
    (hm : 1 ≤ m) (hn : 3 ≤ n) :
    innerBlockSum m b s n = ∑' l : ℕ, taylorBlockTerm m b s n l :=
  (hasSum_taylorBlockTerm b s hm hn).tsum_eq.symm

/-- Absolute summability of `taylorBlockTerm m b s n` for `1 ≤ m` and `3 ≤ n`. -/
theorem summable_norm_taylorBlockTerm {m n : ℕ} (b : Fin m → ℂ) (s : ℂ)
    (hm : 1 ≤ m) (hn : 3 ≤ n) :
    Summable (fun l : ℕ ↦ ‖taylorBlockTerm m b s n l‖) := by
  set A : ℂ := (((m : ℝ) * n + (m : ℝ) / 2 : ℝ) : ℂ)
  have hA_pos : 0 < (m : ℝ) * (n : ℝ) + (m : ℝ) / 2 := add_half_pos hm
  have hA_ne : A ≠ 0 := Complex.ofReal_ne_zero.mpr hA_pos.ne'
  have hterm : ∀ k : Fin m, Summable fun l : ℕ ↦
      ‖(taylorCoeff s l / A ^ (s + l)) *
        (b k * (((k.1 + 1 : ℕ) : ℂ) - (m : ℂ) / 2) ^ l)‖ := by
    intro k
    set z : ℂ := (((k.1 + 1 : ℕ) : ℂ) - (m : ℂ) / 2) / A
    have hz : ‖z‖ < 1 := by
      have h := norm_sub_half_div_lt_one hm hn (by omega : k.1 + 1 ≤ m)
      have hz_eq :
          z = (((((k.1 + 1 : ℕ) : ℂ) - (m : ℂ) / 2)) /
            ((m : ℂ) * (n : ℂ) + (m : ℂ) / 2)) := by
        simp [z, A]
      simpa [hz_eq] using h
    have hs := (summable_norm_taylorCoeff_mul_cpow s hz).mul_left ‖b k * A ^ (-s)‖
    refine hs.congr fun l ↦ ?_
    have halg := cpow_neg_mul_div_cpow hA_ne s (((k.1 + 1 : ℕ) : ℂ) - (m : ℂ) / 2) l
    rw [← norm_mul]
    congr 1
    calc
      b k * A ^ (-s) * (taylorCoeff s l * z ^ l)
          = b k * (A ^ (-s) * (taylorCoeff s l * z ^ l)) := by ring
      _ = b k * ((taylorCoeff s l / A ^ (s + l)) *
            (((k.1 + 1 : ℕ) : ℂ) - (m : ℂ) / 2) ^ l) := by rw [halg]
      _ = (taylorCoeff s l / A ^ (s + l)) *
            (b k * (((k.1 + 1 : ℕ) : ℂ) - (m : ℂ) / 2) ^ l) := by ring
  have hmaj : Summable fun l : ℕ ↦ ∑ k : Fin m,
      ‖(taylorCoeff s l / A ^ (s + l)) *
        (b k * (((k.1 + 1 : ℕ) : ℂ) - (m : ℂ) / 2) ^ l)‖ :=
    summable_sum fun k _ ↦ hterm k
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ ?_) hmaj
  rw [taylorBlockTerm_eq_sum_fin b s]
  exact norm_sum_le _ _

/-- Under `VanishesLowMoments m b`, `taylorBlockTerm m b s n l` vanishes for `l < d(m)`. -/
theorem taylorBlockTerm_eq_zero_of_lt {m n l : ℕ} {b : Fin m → ℂ} (s : ℂ)
    (hb : VanishesLowMoments m b) (hl : l < (Nat.divisors m).card) :
    taylorBlockTerm m b s n l = 0 := by
  rw [taylorBlockTerm_def]
  have hsum :
      ∑ r ∈ Finset.range (l + 1),
        (Nat.choose l r : ℂ) * (-(m : ℂ) / 2) ^ (l - r) *
          ∑ k : Fin m, b k * ((k.1 + 1 : ℕ) : ℂ) ^ r = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hr_lt : r < (Nat.divisors m).card := by
      have := Finset.mem_range.mp hr
      omega
    rw [(vanishesLowMoments_def m b).mp hb r hr_lt, mul_zero]
  rw [hsum, mul_zero]

/-- Under `VanishesLowMoments m b`, `taylorBlockTerm m b s n l = taylorRemainderTerm m b s n l`
for `d(m) ≤ l`. -/
theorem taylorBlockTerm_eq_taylorRemainderTerm {m n l : ℕ} {b : Fin m → ℂ} (s : ℂ)
    (hb : VanishesLowMoments m b) (hl : (Nat.divisors m).card ≤ l) :
    taylorBlockTerm m b s n l = taylorRemainderTerm m b s n l := by
  rw [taylorBlockTerm_def, taylorRemainderTerm_def]
  congr 1
  set f : ℕ → ℂ := fun r ↦
    (Nat.choose l r : ℂ) * (-(m : ℂ) / 2) ^ (l - r) *
      ∑ k : Fin m, b k * ((k.1 + 1 : ℕ) : ℂ) ^ r
  have hsplit : ∑ r ∈ Finset.range (l + 1), f r =
      ∑ r ∈ Finset.range (Nat.divisors m).card, f r +
        ∑ r ∈ Finset.Ico (Nat.divisors m).card (l + 1), f r := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
      Finset.sum_Ico_consecutive f (Nat.zero_le _) (Nat.le_succ_of_le hl)]
  have hzero : ∑ r ∈ Finset.range (Nat.divisors m).card, f r = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    simp only [f, (vanishesLowMoments_def m b).mp hb r (Finset.mem_range.mp hr), mul_zero]
  have hIco : Finset.Ico (Nat.divisors m).card (l + 1) =
      Finset.Icc (Nat.divisors m).card l := by
    ext r
    simp only [Finset.mem_Ico, Finset.mem_Icc, Nat.lt_succ_iff]
  rw [hsplit, hzero, zero_add, hIco]

/-- Shifted `HasSum` expansion in terms of `taylorRemainderTerm` under `VanishesLowMoments`. -/
theorem hasSum_taylorRemainderTerm {m n : ℕ} {b : Fin m → ℂ} (s : ℂ)
    (hm : 1 ≤ m) (hn : 3 ≤ n) (hb : VanishesLowMoments m b) :
    HasSum (fun l : ℕ ↦ taylorRemainderTerm m b s n (l + (Nat.divisors m).card))
      (innerBlockSum m b s n) := by
  have h := (hasSum_nat_add_iff' (Nat.divisors m).card).mpr
    (hasSum_taylorBlockTerm b s hm hn)
  have hzero : ∑ i ∈ Finset.range (Nat.divisors m).card, taylorBlockTerm m b s n i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ taylorBlockTerm_eq_zero_of_lt s hb (Finset.mem_range.mp hi)
  rw [hzero, sub_zero] at h
  refine h.congr_fun fun l ↦ ?_
  exact (taylorBlockTerm_eq_taylorRemainderTerm s hb (Nat.le_add_left _ _)).symm

/-- Absolute summability of the shifted `taylorRemainderTerm` series under `VanishesLowMoments`. -/
theorem summable_norm_taylorRemainderTerm {m n : ℕ} {b : Fin m → ℂ} (s : ℂ)
    (hm : 1 ≤ m) (hn : 3 ≤ n) (hb : VanishesLowMoments m b) :
    Summable (fun l : ℕ ↦ ‖taylorRemainderTerm m b s n (l + (Nat.divisors m).card)‖) := by
  have h := (summable_nat_add_iff (Nat.divisors m).card).mpr
    (summable_norm_taylorBlockTerm b s hm hn)
  refine h.congr fun l ↦ ?_
  rw [taylorBlockTerm_eq_taylorRemainderTerm s hb (Nat.le_add_left _ _)]

/-- Series identity `innerBlockSum m b s n = ∑' l, taylorRemainderTerm m b s n (l + d(m))`
for `1 ≤ m`, `3 ≤ n`, and `VanishesLowMoments m b`. -/
theorem innerBlockSum_eq_tsum_taylorRemainder {m n : ℕ} {b : Fin m → ℂ} (s : ℂ)
    (hm : 1 ≤ m) (hn : 3 ≤ n) (hb : VanishesLowMoments m b) :
    innerBlockSum m b s n =
      ∑' l : ℕ, taylorRemainderTerm m b s n (l + (Nat.divisors m).card) :=
  (hasSum_taylorRemainderTerm s hm hn hb).tsum_eq.symm

/-- Explicit evaluation of `taylorRemainderTerm` at the first surviving index `l = d(m)`. -/
theorem taylorRemainderTerm_card_eq (m : ℕ) (b : Fin m → ℂ) (s : ℂ) (n : ℕ) :
    taylorRemainderTerm m b s n (Nat.divisors m).card =
      (taylorCoeff s (Nat.divisors m).card /
        (((m : ℝ) * n + (m : ℝ) / 2 : ℝ) : ℂ) ^ (s + (Nat.divisors m).card)) *
        ∑ k : Fin m, b k * ((k.1 + 1 : ℕ) : ℂ) ^ (Nat.divisors m).card := by
  rw [taylorRemainderTerm_def, Finset.Icc_self, Finset.sum_singleton, Nat.choose_self,
    Nat.sub_self, pow_zero, Nat.cast_one, mul_one, one_mul]

/-- Decomposition of `innerBlockSum m b s n` splitting off the `l = d(m)` leading term from the
higher-order Taylor remainder. -/
theorem innerBlockSum_eq_first_nonzero_add {m n : ℕ} {b : Fin m → ℂ} (s : ℂ)
    (hm : 1 ≤ m) (hn : 3 ≤ n) (hb : VanishesLowMoments m b) :
    innerBlockSum m b s n =
      (taylorCoeff s (Nat.divisors m).card /
        (((m : ℝ) * n + (m : ℝ) / 2 : ℝ) : ℂ) ^ (s + (Nat.divisors m).card)) *
        ∑ k : Fin m, b k * ((k.1 + 1 : ℕ) : ℂ) ^ (Nat.divisors m).card +
      ∑' l : ℕ, taylorRemainderTerm m b s n (l + 1 + (Nat.divisors m).card) := by
  rw [innerBlockSum_eq_tsum_taylorRemainder s hm hn hb]
  have hs := (hasSum_taylorRemainderTerm s hm hn hb).summable
  rw [hs.tsum_eq_zero_add, zero_add, taylorRemainderTerm_card_eq]

/-- Polynomial-in-`n` expansion of `innerBlockSum m b (-(r : ℂ)) n` for `r : ℕ`
(Section 2.1). -/
theorem innerBlockSum_neg_nat_eq_sum (m : ℕ) (b : Fin m → ℂ) (r n : ℕ) :
    innerBlockSum m b (-(r : ℂ)) n =
      ∑ j ∈ Finset.range (r + 1),
        (Nat.choose r j : ℂ) * (m : ℂ) ^ j *
          (∑ k : Fin m, b k * ((k.1 + 1 : ℕ) : ℂ) ^ (r - j)) * (n : ℂ) ^ j := by
  rw [innerBlockSum_def]
  have hterm : ∀ k : Fin m,
      b k / ((m * n + (k.1 + 1) : ℕ) : ℂ) ^ (-(r : ℂ)) =
        ∑ j ∈ Finset.range (r + 1),
          (Nat.choose r j : ℂ) * (m : ℂ) ^ j *
            (b k * ((k.1 + 1 : ℕ) : ℂ) ^ (r - j)) * (n : ℂ) ^ j := by
    intro k
    have hpow : ((m * n + (k.1 + 1) : ℕ) : ℂ) ^ (-(r : ℂ)) =
        (((m * n + (k.1 + 1) : ℕ) : ℂ) ^ r)⁻¹ := by
      rw [Complex.cpow_neg, Complex.cpow_natCast]
    rw [hpow, div_inv_eq_mul, Nat.cast_add, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.cast_mul, mul_pow]
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [Finset.mul_sum, Finset.sum_mul]

/-- For any nonpositive integer `s = -r` with `0 ≤ r < d(m)`, low-moment vanishing makes every
inner block sum `innerBlockSum m b (-(r : ℂ)) n` vanish identically for all `n : ℕ`. -/
theorem innerBlockSum_neg_nat_eq_zero {m : ℕ} {b : Fin m → ℂ} (hb : VanishesLowMoments m b)
    {r : ℕ} (hr : r < (Nat.divisors m).card) (n : ℕ) :
    innerBlockSum m b (-(r : ℂ)) n = 0 := by
  rw [innerBlockSum_neg_nat_eq_sum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hrj : r - j < (Nat.divisors m).card := by
    have := Finset.mem_range.mp hj
    omega
  rw [(vanishesLowMoments_def m b).mp hb (r - j) hrj, mul_zero, zero_mul]

/-! ### Convergence and analyticity on `\mathrm{Re}(s) > 2 - d(m)` -/

/-- Pointwise upper bound on `‖taylorRemainderTerm m b s n l‖` for `1 ≤ m`, `3 ≤ n`, `d(m) ≤ l`,
and `0 ≤ s.re + d(m)`. -/
theorem norm_taylorRemainderTerm_le {m n l : ℕ} (b : Fin m → ℂ) {s : ℂ}
    (hm : 1 ≤ m) (hn : 3 ≤ n) (hdl : (Nat.divisors m).card ≤ l)
    (hs : 0 ≤ s.re + ((Nat.divisors m).card : ℝ)) :
    ‖taylorRemainderTerm m b s n l‖ ≤
      ((n : ℝ) - 3 + 1) ^ (-((s.re + ((Nat.divisors m).card : ℝ)) / 2)) *
        (2 * (m : ℝ)) ^ (-s.re) * (∑ k : Fin m, ‖b k‖) *
        (‖taylorCoeff s l‖ * (3 / 4 : ℝ) ^ l) := by
  set d : ℕ := (Nat.divisors m).card
  set A : ℝ := (m : ℝ) * (n : ℝ) + (m : ℝ) / 2
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h2m : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have hA_pos : 0 < A := add_half_pos hm
  have hnorm_cpow : ‖(A : ℂ) ^ (s + l)‖ = A ^ (s.re + (l : ℝ)) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hA_pos]
    simp
  have hsum_le :
      ‖∑ r ∈ Finset.Icc d l,
        (Nat.choose l r : ℂ) * (-(m : ℂ) / 2) ^ (l - r) *
          ∑ k : Fin m, b k * ((k.1 + 1 : ℕ) : ℂ) ^ r‖ ≤
      (∑ k : Fin m, ‖b k‖) * (3 / 4 : ℝ) ^ l * (2 * (m : ℝ)) ^ l := by
    have h1 :
        ‖∑ r ∈ Finset.Icc d l,
          (Nat.choose l r : ℂ) * (-(m : ℂ) / 2) ^ (l - r) *
            ∑ k : Fin m, b k * ((k.1 + 1 : ℕ) : ℂ) ^ r‖ ≤
        ∑ r ∈ Finset.Icc d l,
          (Nat.choose l r : ℝ) * ((m : ℝ) / 2) ^ (l - r) *
            ∑ k : Fin m, ‖b k‖ * ((k.1 + 1 : ℕ) : ℝ) ^ r := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_div, norm_neg,
        Complex.norm_natCast, Complex.norm_ofNat]
      gcongr
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [norm_mul, norm_pow, Complex.norm_natCast]
    have h2 :
        ∑ r ∈ Finset.Icc d l,
          (Nat.choose l r : ℝ) * ((m : ℝ) / 2) ^ (l - r) *
            ∑ k : Fin m, ‖b k‖ * ((k.1 + 1 : ℕ) : ℝ) ^ r ≤
        ∑ r ∈ Finset.range (l + 1),
          (Nat.choose l r : ℝ) * ((m : ℝ) / 2) ^ (l - r) *
            ∑ k : Fin m, ‖b k‖ * ((k.1 + 1 : ℕ) : ℝ) ^ r := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun r _ _ ↦ by positivity)
      intro r hr
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hr).2)
    have h3 :
        ∑ r ∈ Finset.range (l + 1),
          (Nat.choose l r : ℝ) * ((m : ℝ) / 2) ^ (l - r) *
            ∑ k : Fin m, ‖b k‖ * ((k.1 + 1 : ℕ) : ℝ) ^ r =
        ∑ k : Fin m, ‖b k‖ * (((k.1 + 1 : ℕ) : ℝ) + (m : ℝ) / 2) ^ l := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    have h4 :
        ∑ k : Fin m, ‖b k‖ * (((k.1 + 1 : ℕ) : ℝ) + (m : ℝ) / 2) ^ l ≤
          ∑ k : Fin m, ‖b k‖ * ((3 / 4 : ℝ) * (2 * (m : ℝ))) ^ l := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine pow_le_pow_left₀ (by positivity) ?_ l
      have hk := add_half_div_two_mul_le hm (by omega : k.1 + 1 ≤ m)
      exact (div_le_iff₀ h2m).mp hk
    refine h1.trans (h2.trans (h3.trans_le (h4.trans_eq ?_)))
    rw [← Finset.sum_mul, mul_pow]
    ring
  have hinv : A ^ (-(s.re + (l : ℝ))) ≤
      ((n : ℝ) - 3 + 1) ^ (-((s.re + (d : ℝ)) / 2)) *
        (2 * (m : ℝ)) ^ (-(s.re + (l : ℝ))) := by
    have h := inv_add_half_rpow_le (m := m) (n₀ := 3) (n := n) (d := d) (l := l) (σ := s.re)
      hm le_rfl hn hdl hs
    dsimp [A]
    simpa [show ((3 : ℕ) : ℝ) = 3 by norm_num] using h
  have h2m_split : (2 * (m : ℝ)) ^ (-(s.re + (l : ℝ))) * (2 * (m : ℝ)) ^ l =
      (2 * (m : ℝ)) ^ (-s.re) := by
    rw [neg_add, Real.rpow_add h2m, mul_assoc, ← Real.rpow_natCast (2 * (m : ℝ)) l,
      ← Real.rpow_add h2m, neg_add_cancel, Real.rpow_zero, mul_one]
  rw [taylorRemainderTerm_def, norm_mul, norm_div, hnorm_cpow]
  calc
    ‖taylorCoeff s l‖ / A ^ (s.re + (l : ℝ)) *
        ‖∑ r ∈ Finset.Icc d l,
          (Nat.choose l r : ℂ) * (-(m : ℂ) / 2) ^ (l - r) *
            ∑ k : Fin m, b k * ((k.1 + 1 : ℕ) : ℂ) ^ r‖
        ≤ (‖taylorCoeff s l‖ * A ^ (-(s.re + (l : ℝ)))) *
            ((∑ k : Fin m, ‖b k‖) * (3 / 4 : ℝ) ^ l * (2 * (m : ℝ)) ^ l) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hA_pos.le]
          exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ ≤ (‖taylorCoeff s l‖ *
            (((n : ℝ) - 3 + 1) ^ (-((s.re + (d : ℝ)) / 2)) *
              (2 * (m : ℝ)) ^ (-(s.re + (l : ℝ))))) *
          ((∑ k : Fin m, ‖b k‖) * (3 / 4 : ℝ) ^ l * (2 * (m : ℝ)) ^ l) := by
        gcongr
    _ = ((n : ℝ) - 3 + 1) ^ (-((s.re + (d : ℝ)) / 2)) *
          ((2 * (m : ℝ)) ^ (-(s.re + (l : ℝ))) * (2 * (m : ℝ)) ^ l) *
          (∑ k : Fin m, ‖b k‖) * (‖taylorCoeff s l‖ * (3 / 4 : ℝ) ^ l) := by ring
    _ = ((n : ℝ) - 3 + 1) ^ (-((s.re + (d : ℝ)) / 2)) *
          (2 * (m : ℝ)) ^ (-s.re) * (∑ k : Fin m, ‖b k‖) *
          (‖taylorCoeff s l‖ * (3 / 4 : ℝ) ^ l) := by rw [h2m_split]

/-- Uniform bound on `‖innerBlockSum m b w n‖` over half-strip regions `σ₀ ≤ w.re`, `‖w‖ ≤ M`
when `2 - d(m) < σ₀` and `VanishesLowMoments m b`. -/
theorem norm_innerBlockSum_le_of_vanishes {m : ℕ} {b : Fin m → ℂ} {σ₀ M : ℝ}
    (hm : 1 ≤ m) (hb : VanishesLowMoments m b)
    (hσ₀ : 2 - ((Nat.divisors m).card : ℝ) < σ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {n : ℕ} {w : ℂ}, 3 ≤ n → σ₀ ≤ w.re → ‖w‖ ≤ M →
      ‖innerBlockSum m b w n‖ ≤
        K * ((n : ℝ) - 3 + 1) ^ (-((σ₀ + ((Nat.divisors m).card : ℝ)) / 2)) := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_const_norm_taylorCoeff_mul_three_fourths_pow_le (le_max_right M 0)
  set d : ℕ := (Nat.divisors m).card
  set S : ℝ := ∑ k : Fin m, ‖b k‖
  set K : ℝ := (2 * (m : ℝ)) ^ (-σ₀) * S * (C * 8)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1_2m : (1 : ℝ) ≤ 2 * (m : ℝ) := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K, hK0, fun {n} {w} hn hw_re hw_norm ↦ ?_⟩
  have hw_pos : 0 ≤ w.re + (d : ℝ) := by linarith
  have hw_max : ‖w‖ ≤ max M 0 := hw_norm.trans (le_max_left M 0)
  have h1n : (1 : ℝ) ≤ (n : ℝ) - 3 + 1 := one_le_sub_three_add_one hn
  have hterm_le : ∀ l : ℕ, ‖taylorRemainderTerm m b w n (l + d)‖ ≤
      ((n : ℝ) - 3 + 1) ^ (-((σ₀ + (d : ℝ)) / 2)) *
        (2 * (m : ℝ)) ^ (-σ₀) * S * (C * (7 / 8 : ℝ) ^ l) := by
    intro l
    have hpt := norm_taylorRemainderTerm_le b hm hn (Nat.le_add_left d l) hw_pos
    have hn_exp : ((n : ℝ) - 3 + 1) ^ (-((w.re + (d : ℝ)) / 2)) ≤
        ((n : ℝ) - 3 + 1) ^ (-((σ₀ + (d : ℝ)) / 2)) :=
      Real.rpow_le_rpow_of_exponent_le h1n (by linarith)
    have h2m_exp : (2 * (m : ℝ)) ^ (-w.re) ≤ (2 * (m : ℝ)) ^ (-σ₀) :=
      Real.rpow_le_rpow_of_exponent_le h1_2m (by linarith)
    have hcoeff : ‖taylorCoeff w (l + d)‖ * (3 / 4 : ℝ) ^ (l + d) ≤ C * (7 / 8 : ℝ) ^ l := by
      calc
        ‖taylorCoeff w (l + d)‖ * (3 / 4 : ℝ) ^ (l + d)
            ≤ C * (7 / 8 : ℝ) ^ (l + d) := hC w hw_max (l + d)
        _ ≤ C * (7 / 8 : ℝ) ^ l := by
          refine mul_le_mul_of_nonneg_left ?_ hC0
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right l d)
    calc
      ‖taylorRemainderTerm m b w n (l + d)‖
          ≤ ((n : ℝ) - 3 + 1) ^ (-((w.re + (d : ℝ)) / 2)) *
              (2 * (m : ℝ)) ^ (-w.re) * S * (‖taylorCoeff w (l + d)‖ * (3 / 4 : ℝ) ^ (l + d)) :=
            hpt
      _ ≤ ((n : ℝ) - 3 + 1) ^ (-((σ₀ + (d : ℝ)) / 2)) *
            (2 * (m : ℝ)) ^ (-σ₀) * S * (C * (7 / 8 : ℝ) ^ l) := by
          gcongr
  have hgeom : Summable (fun l : ℕ ↦ (7 / 8 : ℝ) ^ l) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hgeom_val : ∑' l : ℕ, (7 / 8 : ℝ) ^ l = 8 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hsum_maj : Summable fun l : ℕ ↦
      ((n : ℝ) - 3 + 1) ^ (-((σ₀ + (d : ℝ)) / 2)) *
        (2 * (m : ℝ)) ^ (-σ₀) * S * (C * (7 / 8 : ℝ) ^ l) :=
    (hgeom.mul_left C).mul_left _
  have hsum_norm := summable_norm_taylorRemainderTerm w hm hn hb
  have htsum_maj :
      ∑' l : ℕ, ((n : ℝ) - 3 + 1) ^ (-((σ₀ + (d : ℝ)) / 2)) *
        (2 * (m : ℝ)) ^ (-σ₀) * S * (C * (7 / 8 : ℝ) ^ l) =
      K * ((n : ℝ) - 3 + 1) ^ (-((σ₀ + (d : ℝ)) / 2)) := by
    rw [tsum_mul_left, tsum_mul_left, hgeom_val]
    ring
  calc
    ‖innerBlockSum m b w n‖
        = ‖∑' l : ℕ, taylorRemainderTerm m b w n (l + d)‖ := by
          rw [innerBlockSum_eq_tsum_taylorRemainder w hm hn hb]
    _ ≤ ∑' l : ℕ, ‖taylorRemainderTerm m b w n (l + d)‖ :=
          norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' l : ℕ, ((n : ℝ) - 3 + 1) ^ (-((σ₀ + (d : ℝ)) / 2)) *
          (2 * (m : ℝ)) ^ (-σ₀) * S * (C * (7 / 8 : ℝ) ^ l) :=
          hsum_norm.tsum_le_tsum hterm_le hsum_maj
    _ = K * ((n : ℝ) - 3 + 1) ^ (-((σ₀ + (d : ℝ)) / 2)) := htsum_maj

private lemma summable_sub_three_add_one_rpow {p : ℝ} (hp : 1 < p) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-p)) := by
  have h1 : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ p) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hp)
  refine h1.congr fun n ↦ ?_
  rw [one_div, ← Real.rpow_neg (Nat.cast_nonneg _), Nat.cast_add, Nat.cast_one]

/-- Absolute summability of `innerBlockSum m b s` on `{s : ℂ | 2 - d(m) < s.re}` when `1 ≤ m`
and `VanishesLowMoments m b`. -/
theorem summable_norm_innerBlockSum {m : ℕ} {b : Fin m → ℂ} {s : ℂ}
    (hm : 1 ≤ m) (hb : VanishesLowMoments m b)
    (hs : 2 - ((Nat.divisors m).card : ℝ) < s.re) :
    Summable (fun n : ℕ ↦ ‖innerBlockSum m b s n‖) := by
  obtain ⟨K, _, hK⟩ := norm_innerBlockSum_le_of_vanishes (M := ‖s‖) hm hb hs
  have hp : 1 < (s.re + ((Nat.divisors m).card : ℝ)) / 2 := by linarith
  have htail : Summable (fun k : ℕ ↦ ‖innerBlockSum m b s (k + 3)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_sub_three_add_one_rpow hp).mul_left K)
    have hk := hK (n := k + 3) (w := s) (by omega) le_rfl le_rfl
    simpa [Nat.cast_add] using hk
  exact (summable_nat_add_iff 3).mp htail

/-- Summability of `innerBlockSum m b s` on `{s : ℂ | 2 - d(m) < s.re}` when `1 ≤ m` and
`VanishesLowMoments m b`. -/
theorem summable_innerBlockSum {m : ℕ} {b : Fin m → ℂ} {s : ℂ}
    (hm : 1 ≤ m) (hb : VanishesLowMoments m b)
    (hs : 2 - ((Nat.divisors m).card : ℝ) < s.re) :
    Summable (fun n : ℕ ↦ innerBlockSum m b s n) :=
  (summable_norm_innerBlockSum hm hb hs).of_norm

/-- Each inner block sum `s ↦ innerBlockSum m b s n` is entire. -/
theorem differentiable_innerBlockSum (m : ℕ) (b : Fin m → ℂ) (n : ℕ) :
    Differentiable ℂ (fun s ↦ innerBlockSum m b s n) := by
  have hfun : (fun s ↦ innerBlockSum m b s n) =
      fun s ↦ ∑ k : Fin m, b k / ((m * n + (k.1 + 1) : ℕ) : ℂ) ^ s := by
    ext s
    exact innerBlockSum_def m b s n
  rw [hfun]
  refine Differentiable.fun_sum fun k _ ↦ ?_
  have hc_ne : ((m * n + (k.1 + 1) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (m * n + k.1))
  refine Differentiable.div (differentiable_const _) (differentiable_id.const_cpow (Or.inl hc_ne))
    fun s ↦ ?_
  exact (Complex.cpow_ne_zero_iff.mpr (Or.inl hc_ne))

/-- Holomorphicity (`DifferentiableOn`) of `akulaHiarySeries m b` on `{s : ℂ | 2 - d(m) < s.re}`
when `1 ≤ m` and `VanishesLowMoments m b`. -/
theorem differentiableOn_akulaHiarySeries {m : ℕ} {b : Fin m → ℂ}
    (hm : 1 ≤ m) (hb : VanishesLowMoments m b) :
    DifferentiableOn ℂ (akulaHiarySeries m b)
      {s : ℂ | 2 - ((Nat.divisors m).card : ℝ) < s.re} := by
  intro s₀ hs₀
  set d : ℕ := (Nat.divisors m).card
  set σ₀ : ℝ := (2 - (d : ℝ) + s₀.re) / 2
  set M : ℝ := ‖s₀‖ + 1
  have hσ₀ : 2 - (d : ℝ) < σ₀ := by
    change 2 - (d : ℝ) < (2 - (d : ℝ) + s₀.re) / 2
    linarith [show (2 : ℝ) - (d : ℝ) < s₀.re from hs₀]
  have hσ₀_s₀ : σ₀ < s₀.re := by
    change (2 - (d : ℝ) + s₀.re) / 2 < s₀.re
    linarith [show (2 : ℝ) - (d : ℝ) < s₀.re from hs₀]
  set U : Set ℂ := {w : ℂ | σ₀ < w.re ∧ ‖w‖ < M}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
  have hs₀_U : s₀ ∈ U := ⟨hσ₀_s₀, by change ‖s₀‖ < ‖s₀‖ + 1; linarith⟩
  obtain ⟨K, _, hK⟩ := norm_innerBlockSum_le_of_vanishes (M := M) hm hb hσ₀
  have hp : 1 < (σ₀ + (d : ℝ)) / 2 := by linarith
  let u : ℕ → ℝ := fun k ↦ K * ((k : ℝ) + 1) ^ (-((σ₀ + (d : ℝ)) / 2))
  have hu : Summable u := (summable_sub_three_add_one_rpow hp).mul_left K
  have htail_diff : DifferentiableOn ℂ (fun w : ℂ ↦ ∑' k : ℕ, innerBlockSum m b w (k + 3)) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm hu
      (fun k ↦ (differentiable_innerBlockSum m b (k + 3)).differentiableOn) hU_open
      fun k w hw ↦ ?_
    have hk := hK (n := k + 3) (w := w) (by omega) hw.1.le hw.2.le
    simpa [u, Nat.cast_add] using hk
  have hhead_diff : DifferentiableOn ℂ
      (fun w : ℂ ↦ ∑ n ∈ Finset.range 3, innerBlockSum m b w n) U :=
    (Differentiable.fun_sum fun n _ ↦ differentiable_innerBlockSum m b n).differentiableOn
  have hsum_diff := hhead_diff.add htail_diff
  have heq : Set.EqOn (fun w : ℂ ↦
      (∑ n ∈ Finset.range 3, innerBlockSum m b w n) +
        ∑' k : ℕ, innerBlockSum m b w (k + 3)) (akulaHiarySeries m b) U := by
    intro w hw
    have hw' : 2 - (d : ℝ) < w.re := hσ₀.trans hw.1
    change (∑ n ∈ Finset.range 3, innerBlockSum m b w n) +
      ∑' k : ℕ, innerBlockSum m b w (k + 3) = akulaHiarySeries m b w
    rw [akulaHiarySeries_def, (summable_innerBlockSum hm hb hw').sum_add_tsum_nat_add 3]
  exact ((hsum_diff.congr heq.symm).differentiableAt
    (hU_open.mem_nhds hs₀_U)).differentiableWithinAt

/-- Analyticity (`AnalyticOnNhd`) of `akulaHiarySeries m b` on `{s : ℂ | 2 - d(m) < s.re}`
when `1 ≤ m` and `VanishesLowMoments m b`. -/
theorem analyticOnNhd_akulaHiarySeries {m : ℕ} {b : Fin m → ℂ}
    (hm : 1 ≤ m) (hb : VanishesLowMoments m b) :
    AnalyticOnNhd ℂ (akulaHiarySeries m b)
      {s : ℂ | 2 - ((Nat.divisors m).card : ℝ) < s.re} :=
  (differentiableOn_akulaHiarySeries hm hb).analyticOnNhd
    (isOpen_lt continuous_const Complex.continuous_re)

/-- Any `m`-periodic sequence `bSeq : ℕ → ℂ` (`bSeq (k + m) = bSeq k` for all `k ≥ 1`) yields
the same block series as `akulaHiarySeries m (fun k : Fin m ↦ bSeq (k.1 + 1))`. -/
theorem akulaHiarySeries_of_periodic (m : ℕ) (bSeq : ℕ → ℂ)
    (hb : ∀ k : ℕ, 1 ≤ k → bSeq (k + m) = bSeq k) (s : ℂ) :
    (∑' n : ℕ, ∑ k : Fin m,
        bSeq (m * n + (k.1 + 1)) / ((m * n + (k.1 + 1) : ℕ) : ℂ) ^ s) =
      akulaHiarySeries m (fun k : Fin m ↦ bSeq (k.1 + 1)) s := by
  rw [akulaHiarySeries_def]
  refine tsum_congr fun n ↦ ?_
  rw [innerBlockSum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hper : ∀ t : ℕ, bSeq (m * t + (k.1 + 1)) = bSeq (k.1 + 1) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hidx : m * (t + 1) + (k.1 + 1) = (m * t + (k.1 + 1)) + m := by ring
      rw [hidx, hb (m * t + (k.1 + 1)) (by omega), ih]
  rw [hper n]

/-- Theorem 2.1: if `VanishesLowMoments m b`, then `akulaHiarySeries m b`
converges absolutely and is analytic on `{s : ℂ | 2 - (Nat.divisors m).card < s.re}`. -/
theorem akulaHiarySeries_converges_and_analyticOnNhd {m : ℕ} {b : Fin m → ℂ}
    (hm : 1 ≤ m) (hb : VanishesLowMoments m b) :
    (∀ s : ℂ, 2 - ((Nat.divisors m).card : ℝ) < s.re →
      Summable (fun n : ℕ ↦ ‖innerBlockSum m b s n‖)) ∧
    AnalyticOnNhd ℂ (akulaHiarySeries m b)
      {s : ℂ | 2 - ((Nat.divisors m).card : ℝ) < s.re} :=
  ⟨fun _ hs ↦ summable_norm_innerBlockSum hm hb hs, analyticOnNhd_akulaHiarySeries hm hb⟩

/-! ### Dirichlet series rearrangement, analytic continuation, and pole cancellation -/

/-- Absolute summability of `innerBlockSum m b s` for arbitrary weights `b` when `1 < s.re`. -/
theorem summable_norm_innerBlockSum_of_one_lt_re {m : ℕ} {b : Fin m → ℂ} {s : ℂ}
    (hs : 1 < s.re) :
    Summable (fun n : ℕ ↦ ‖innerBlockSum m b s n‖) := by
  have hmaj : Summable fun n : ℕ ↦ ∑ k : Fin m, ‖b k‖ * ((n : ℝ) + 1) ^ (-s.re) :=
    summable_sum fun k _ ↦ (summable_sub_three_add_one_rpow hs).mul_left ‖b k‖
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hmaj
  rw [innerBlockSum_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  have hpos : 0 < ((m * n + (k.1 + 1) : ℕ) : ℝ) := by positivity
  rw [norm_div, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos,
    div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hm1 : 1 ≤ m := Nat.one_le_of_lt k.2
  have hle : (n : ℝ) + 1 ≤ ((m * n + (k.1 + 1) : ℕ) : ℝ) := by
    have : n + 1 ≤ m * n + (k.1 + 1) := by nlinarith
    exact_mod_cast this
  rw [Real.rpow_neg (by positivity)]
  exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hle (by linarith))

/-- Summability of `innerBlockSum m b s` for arbitrary weights `b` when `1 < s.re`. -/
theorem summable_innerBlockSum_of_one_lt_re {m : ℕ} {b : Fin m → ℂ} {s : ℂ}
    (hs : 1 < s.re) :
    Summable (fun n : ℕ ↦ innerBlockSum m b s n) :=
  (summable_norm_innerBlockSum_of_one_lt_re hs).of_norm

private lemma summable_divisor_term {s : ℂ} (hs : 1 < s.re) (c : ℂ) (d : ℕ) :
    Summable (fun h : ℕ ↦ if d ∣ h + 1 then c / ((h + 1 : ℕ) : ℂ) ^ s else 0) := by
  have hmaj : Summable fun h : ℕ ↦ ‖c‖ * ((h : ℝ) + 1) ^ (-s.re) :=
    (summable_sub_three_add_one_rpow hs).mul_left ‖c‖
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun h ↦ ?_) hmaj |>.of_norm
  split_ifs
  · have hpos : (0 : ℝ) < ((h + 1 : ℕ) : ℝ) := by positivity
    rw [norm_div, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos,
      div_eq_mul_inv, ← Real.rpow_neg hpos.le, Nat.cast_add, Nat.cast_one]
  · rw [norm_zero]
    positivity

private lemma tsum_filter_dvd_eq {s : ℂ} (c : ℂ) {d : ℕ} (hd : 0 < d) :
    ∑' t : ℕ, c / (((t + 1) * d : ℕ) : ℂ) ^ s =
      ∑' h : ℕ, if d ∣ h + 1 then c / ((h + 1 : ℕ) : ℂ) ^ s else 0 := by
  let g : ℕ → ℕ := fun t ↦ (t + 1) * d - 1
  have hg_inj : Function.Injective g := by
    intro t₁ t₂ h
    have h1 : 1 ≤ (t₁ + 1) * d := Nat.mul_pos (Nat.succ_pos t₁) hd
    have h2 : 1 ≤ (t₂ + 1) * d := Nat.mul_pos (Nat.succ_pos t₂) hd
    have heq : (t₁ + 1) * d = (t₂ + 1) * d := by
      have h' : g t₁ + 1 = g t₂ + 1 := by rw [h]
      simpa [g, Nat.sub_add_cancel h1, Nat.sub_add_cancel h2] using h'
    exact Nat.succ.inj (Nat.mul_right_cancel hd heq)
  have hsupp : Function.support
      (fun h : ℕ ↦ if d ∣ h + 1 then c / ((h + 1 : ℕ) : ℂ) ^ s else 0) ⊆ Set.range g := by
    intro h hh
    rw [Function.mem_support] at hh
    have hdvd : d ∣ h + 1 := by
      by_contra hnot
      simp [hnot] at hh
    rcases hdvd with ⟨q, hq⟩
    have hq_pos : 1 ≤ q := by
      by_contra h0
      have hq0 : q = 0 := by omega
      rw [hq0, mul_zero] at hq
      omega
    refine ⟨q - 1, ?_⟩
    simp only [g]
    rw [Nat.sub_add_cancel hq_pos, mul_comm, ← hq, Nat.add_sub_cancel]
  rw [← hg_inj.tsum_eq hsupp]
  refine tsum_congr fun t ↦ ?_
  have h1 : 1 ≤ (t + 1) * d := Nat.mul_pos (Nat.succ_pos t) hd
  have hadd : g t + 1 = (t + 1) * d := Nat.sub_add_cancel h1
  rw [hadd]
  split_ifs with h
  · rfl
  · exact absurd (dvd_mul_left d (t + 1)) h

private def natEquivProdFin {m : ℕ} (hm : 1 ≤ m) : ℕ × Fin m ≃ ℕ where
  toFun p := m * p.1 + p.2.1
  invFun h := (h / m, ⟨h % m, Nat.mod_lt h hm⟩)
  left_inv p := by
    ext
    · simp only [Nat.mul_add_div hm, Nat.div_eq_of_lt p.2.2, add_zero]
    · simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]
  right_inv h := Nat.div_add_mod h m

/-- Dirichlet series rearrangement identity `ζ(s) * (∑ a_j d_j^{-s}) = Z_m(s)` on
`1 < s.re` for `1 ≤ m` and any `a`. -/
theorem riemannZeta_mul_divisorDirichletPoly_eq_of_one_lt_re {m : ℕ} {s : ℂ}
    (hm : 1 ≤ m) (a : Fin (Nat.divisors m).card → ℂ) (hs : 1 < s.re) :
    riemannZeta s * divisorDirichletPoly m a s =
      akulaHiarySeries m (divisorWeightsVec m a) s := by
  have hzeta : riemannZeta s = ∑' t : ℕ, 1 / ((t + 1 : ℕ) : ℂ) ^ s := by
    simpa only [Nat.cast_add, Nat.cast_one] using zeta_eq_tsum_one_div_nat_add_one_cpow hs
  have hterm_sum : ∀ j : Fin (Nat.divisors m).card,
      Summable fun h : ℕ ↦
        if divisorAt m j ∣ h + 1 then a j / ((h + 1 : ℕ) : ℂ) ^ s else 0 :=
    fun j ↦ summable_divisor_term hs (a j) (divisorAt m j)
  have hstep1 :
      riemannZeta s * divisorDirichletPoly m a s =
        ∑ j : Fin (Nat.divisors m).card, ∑' h : ℕ,
          if divisorAt m j ∣ h + 1 then a j / ((h + 1 : ℕ) : ℂ) ^ s else 0 := by
    rw [hzeta, divisorDirichletPoly_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← tsum_mul_right, ← tsum_filter_dvd_eq (a j) (divisorAt_pos m j)]
    refine tsum_congr fun t ↦ ?_
    rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    ring
  have hstep2 :
      ∑ j : Fin (Nat.divisors m).card, ∑' h : ℕ,
          (if divisorAt m j ∣ h + 1 then a j / ((h + 1 : ℕ) : ℂ) ^ s else 0) =
        ∑' h : ℕ, divisorSumWeights m a (h + 1) / ((h + 1 : ℕ) : ℂ) ^ s := by
    rw [← Summable.tsum_finsetSum fun j _ ↦ hterm_sum j]
    refine tsum_congr fun h ↦ ?_
    rw [divisorSumWeights_def, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  let f : ℕ → ℂ := fun h ↦ divisorSumWeights m a (h + 1) / ((h + 1 : ℕ) : ℂ) ^ s
  have hf_sum : Summable f := by
    have hsum : (fun h : ℕ ↦ ∑ j : Fin (Nat.divisors m).card,
        if divisorAt m j ∣ h + 1 then a j / ((h + 1 : ℕ) : ℂ) ^ s else 0) = f := by
      ext h
      simp only [f, divisorSumWeights_def, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    rw [← hsum]
    exact summable_sum fun j _ ↦ hterm_sum j
  have heq_prod : Summable (fun p : ℕ × Fin m ↦ f (natEquivProdFin hm p)) :=
    (natEquivProdFin hm).summable_iff.mpr hf_sum
  rw [hstep1, hstep2, ← (natEquivProdFin hm).tsum_eq f,
    heq_prod.tsum_prod' (fun n ↦ Summable.of_finite), akulaHiarySeries_def]
  refine tsum_congr fun n ↦ ?_
  rw [tsum_fintype, innerBlockSum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [f, natEquivProdFin, Equiv.coe_fn_mk, divisorWeightsVec_apply]
  rw [add_assoc, divisorSumWeights_mul_add]

/-- The finite divisor Dirichlet polynomial `divisorDirichletPoly m a` is entire. -/
theorem differentiable_divisorDirichletPoly (m : ℕ) (a : Fin (Nat.divisors m).card → ℂ) :
    Differentiable ℂ (divisorDirichletPoly m a) := by
  have hfun : divisorDirichletPoly m a =
      fun s ↦ ∑ j : Fin (Nat.divisors m).card, a j / ((divisorAt m j : ℕ) : ℂ) ^ s := by
    ext s
    exact divisorDirichletPoly_def m a s
  rw [hfun]
  refine Differentiable.fun_sum fun j _ ↦ ?_
  have hd_ne : ((divisorAt m j : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (divisorAt_ne_zero m j)
  refine Differentiable.div (differentiable_const _) (differentiable_id.const_cpow (Or.inl hd_ne))
    fun s ↦ ?_
  exact Complex.cpow_ne_zero_iff.mpr (Or.inl hd_ne)

/-- Derivative of `divisorDirichletPoly m a` at `s = 1`. -/
theorem deriv_divisorDirichletPoly_one (m : ℕ) (a : Fin (Nat.divisors m).card → ℂ) :
    deriv (divisorDirichletPoly m a) 1 =
      -∑ j : Fin (Nat.divisors m).card,
        a j * (Real.log (divisorAt m j) : ℂ) / (divisorAt m j : ℂ) := by
  have hterm : ∀ j : Fin (Nat.divisors m).card,
      HasDerivAt (fun s : ℂ ↦ a j / ((divisorAt m j : ℕ) : ℂ) ^ s)
        (-(a j * (Real.log (divisorAt m j) : ℂ) / (divisorAt m j : ℂ))) 1 := by
    intro j
    have hd_pos : (0 : ℝ) < (divisorAt m j : ℝ) := Nat.cast_pos.mpr (divisorAt_pos m j)
    have hd_ne : ((divisorAt m j : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (divisorAt_ne_zero m j)
    have hpow := (hasDerivAt_id (1 : ℂ)).const_cpow (c := ((divisorAt m j : ℕ) : ℂ)) (Or.inl hd_ne)
    have hlog : Complex.log ((divisorAt m j : ℕ) : ℂ) = (Real.log (divisorAt m j) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_log hd_pos.le]
    have hdiv := (hasDerivAt_const (1 : ℂ) (a j)).div hpow (by simpa using hd_ne)
    refine hdiv.congr_deriv ?_
    dsimp only [id_eq]
    rw [Complex.cpow_one, hlog]
    have hsq : ((divisorAt m j : ℕ) : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hd_ne
    field_simp [hsq, hd_ne]
    ring
  have hsum := HasDerivAt.fun_sum
    (u := (Finset.univ : Finset (Fin (Nat.divisors m).card))) fun j _ ↦ hterm j
  have hfun : divisorDirichletPoly m a =
      fun s ↦ ∑ j : Fin (Nat.divisors m).card, a j / ((divisorAt m j : ℕ) : ℂ) ^ s := by
    ext s
    exact divisorDirichletPoly_def m a s
  rw [hfun, hsum.deriv, Finset.sum_neg_distrib]

/-- Analytic continuation identity `ζ(s) * (∑ a_j d_j^{-s}) = Z_m(s)` on
`{s : ℂ | 2 - d(m) < s.re} \ {1}` when `1 ≤ m` and `akulaHiaryMatrix ℂ m *ᵥ a = 0`. -/
theorem akulaHiarySeries_eq_riemannZeta_mul_divisorDirichletPoly {m : ℕ}
    {a : Fin (Nat.divisors m).card → ℂ} {s : ℂ}
    (hm : 1 ≤ m) (ha : akulaHiaryMatrix ℂ m *ᵥ a = 0)
    (hs : 2 - ((Nat.divisors m).card : ℝ) < s.re) (hs1 : s ≠ 1) :
    riemannZeta s * divisorDirichletPoly m a s =
      akulaHiarySeries m (divisorWeightsVec m a) s := by
  set H : Set ℂ := {z : ℂ | 2 - ((Nat.divisors m).card : ℝ) < z.re}
  set f : ℂ → ℂ := fun z ↦ riemannZeta₁ z * divisorDirichletPoly m a z
  set g : ℂ → ℂ := fun z ↦ (z - 1) * akulaHiarySeries m (divisorWeightsVec m a) z
  have hb : VanishesLowMoments m (divisorWeightsVec m a) :=
    vanishesLowMoments_divisorWeightsVec_of_mulVec_eq_zero ha
  have hf_diff : Differentiable ℂ f :=
    differentiable_riemannZeta₁.mul (differentiable_divisorDirichletPoly m a)
  have hf_an : AnalyticOnNhd ℂ f H :=
    hf_diff.differentiableOn.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)
  have hg_an : AnalyticOnNhd ℂ g H :=
    ((analyticOnNhd_id.sub analyticOnNhd_const).mul (analyticOnNhd_akulaHiarySeries hm hb))
  have hH_conv : Convex ℝ H := by
    rw [convex_iff_segment_subset]
    rintro x hx y hy z ⟨u, v, hu, hv, huv, rfl⟩
    simp only [H, Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
    rcases eq_or_lt_of_le hu with rfl | hu'
    · have : v = 1 := by linarith
      subst this
      simpa using hy
    · nlinarith
  have h1_le_d : (1 : ℝ) ≤ (Nat.divisors m).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  have h2_mem : (2 : ℂ) ∈ H := by
    change 2 - ((Nat.divisors m).card : ℝ) < (2 : ℂ).re
    simp only [Complex.re_ofNat]
    linarith
  have hev : f =ᶠ[𝓝 (2 : ℂ)] g := by
    have hopen : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [hopen] with z hz
    have hz1 : z ≠ 1 := fun h ↦ by simp [h] at hz
    have hmul : (z - 1) * riemannZeta z = riemannZeta₁ z := by
      rw [riemannZeta_eq_inv_sub_mul hz1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hz1),
        one_mul]
    calc
      f z = ((z - 1) * riemannZeta z) * divisorDirichletPoly m a z := by simp only [f, hmul]
      _ = (z - 1) * (riemannZeta z * divisorDirichletPoly m a z) := by ring
      _ = g z := by
        simp only [g, riemannZeta_mul_divisorDirichletPoly_eq_of_one_lt_re hm a hz]
  have heq := hf_an.eqOn_of_preconnected_of_eventuallyEq hg_an hH_conv.isPreconnected h2_mem hev
  have hs_eq := heq hs
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hmul : (s - 1) * (riemannZeta s * divisorDirichletPoly m a s) =
      (s - 1) * akulaHiarySeries m (divisorWeightsVec m a) s := by
    calc
      (s - 1) * (riemannZeta s * divisorDirichletPoly m a s)
          = ((s - 1) * riemannZeta s) * divisorDirichletPoly m a s := by ring
      _ = riemannZeta₁ s * divisorDirichletPoly m a s := by
          rw [riemannZeta_eq_inv_sub_mul hs1, ← mul_assoc, mul_inv_cancel₀ hs1', one_mul]
      _ = (s - 1) * akulaHiarySeries m (divisorWeightsVec m a) s := hs_eq
  exact mul_left_cancel₀ hs1' hmul

/-- Division formula `ζ(s) = Z_m(s) / (∑ a_j d_j^{-s})` on `{s : ℂ | 2 - d(m) < s.re} \ {1}`
whenever the divisor Dirichlet polynomial does not vanish at `s`. -/
theorem riemannZeta_eq_akulaHiarySeries_div {m : ℕ}
    {a : Fin (Nat.divisors m).card → ℂ} {s : ℂ}
    (hm : 1 ≤ m) (ha : akulaHiaryMatrix ℂ m *ᵥ a = 0)
    (hs : 2 - ((Nat.divisors m).card : ℝ) < s.re) (hs1 : s ≠ 1)
    (hpoly : divisorDirichletPoly m a s ≠ 0) :
    riemannZeta s =
      akulaHiarySeries m (divisorWeightsVec m a) s / divisorDirichletPoly m a s :=
  eq_div_of_mul_eq hpoly (akulaHiarySeries_eq_riemannZeta_mul_divisorDirichletPoly hm ha hs hs1)

/-- Pole cancellation at `s = 1`: when `1 ≤ m` and `akulaHiaryMatrix ℂ m *ᵥ a = 0`, the divisor
Dirichlet polynomial vanishes at `s = 1`. -/
theorem divisorDirichletPoly_one_eq_zero {m : ℕ}
    {a : Fin (Nat.divisors m).card → ℂ}
    (hm : 1 ≤ m) (ha : akulaHiaryMatrix ℂ m *ᵥ a = 0) :
    divisorDirichletPoly m a 1 = 0 := by
  have hcard : 0 < (Nat.divisors m).card :=
    Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  have hrow0 : (akulaHiaryMatrix ℂ m *ᵥ a) ⟨0, hcard⟩ = 0 := by
    rw [ha, Pi.zero_apply]
  have hmul : (akulaHiaryMatrix ℂ m *ᵥ a) ⟨0, hcard⟩ =
      (m : ℂ) * divisorDirichletPoly m a 1 := by
    rw [Matrix.mulVec, dotProduct, divisorDirichletPoly_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [akulaHiaryMatrix_apply]
    have hsum :
        (∑ n ∈ Finset.Icc 1 (m / divisorAt m j), ((divisorAt m j * n : ℕ) : ℂ) ^ 0) =
          ((m / divisorAt m j : ℕ) : ℂ) := by
      simp [Nat.card_Icc]
    have hd_ne : ((divisorAt m j : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (divisorAt_ne_zero m j)
    have hdiv : ((m / divisorAt m j : ℕ) : ℂ) = (m : ℂ) / (divisorAt m j : ℂ) := by
      have hcast : (m / divisorAt m j : ℕ) * divisorAt m j = m :=
        Nat.div_mul_cancel (divisorAt_dvd m j)
      have hcastC : ((m / divisorAt m j : ℕ) : ℂ) * (divisorAt m j : ℂ) = (m : ℂ) := by
        exact_mod_cast hcast
      exact eq_div_of_mul_eq hd_ne hcastC
    rw [hsum, hdiv, Complex.cpow_one]
    ring
  rw [hmul] at hrow0
  exact (mul_eq_zero.mp hrow0).resolve_left (Nat.cast_ne_zero.mpr (by omega))

/-- Limit of `ζ(s) * divisorDirichletPoly m a s` as `s → 1` along `𝓝[≠] 1` equals
`Z_m(1)` when `1 ≤ m`, `2 ≤ d(m)`, and `akulaHiaryMatrix ℂ m *ᵥ a = 0`. -/
theorem tendsto_riemannZeta_mul_divisorDirichletPoly_nhdsNE_one {m : ℕ}
    {a : Fin (Nat.divisors m).card → ℂ}
    (hm : 1 ≤ m) (hd : 2 ≤ (Nat.divisors m).card)
    (ha : akulaHiaryMatrix ℂ m *ᵥ a = 0) :
    Tendsto (fun s ↦ riemannZeta s * divisorDirichletPoly m a s) (𝓝[≠] 1)
      (𝓝 (akulaHiarySeries m (divisorWeightsVec m a) 1)) := by
  have hb : VanishesLowMoments m (divisorWeightsVec m a) :=
    vanishesLowMoments_divisorWeightsVec_of_mulVec_eq_zero ha
  have h1_mem : (1 : ℂ) ∈ {s : ℂ | 2 - ((Nat.divisors m).card : ℝ) < s.re} := by
    change 2 - ((Nat.divisors m).card : ℝ) < (1 : ℂ).re
    have hd' : (2 : ℝ) ≤ ((Nat.divisors m).card : ℝ) := by exact_mod_cast hd
    simp only [Complex.one_re]
    linarith
  have hcont : ContinuousAt (akulaHiarySeries m (divisorWeightsVec m a)) 1 :=
    (analyticOnNhd_akulaHiarySeries hm hb (1 : ℂ) h1_mem).continuousAt
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  have hopen : {s : ℂ | 2 - ((Nat.divisors m).card : ℝ) < s.re} ∈ 𝓝 (1 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds h1_mem
  filter_upwards [inter_mem_nhdsWithin _ hopen] with s hs
  exact (akulaHiarySeries_eq_riemannZeta_mul_divisorDirichletPoly hm ha hs.2 hs.1).symm

/-- Exact value of `Z_m(1)` when `1 ≤ m`, `2 ≤ d(m)`, and `akulaHiaryMatrix ℂ m *ᵥ a = 0`:
`Z_m(1) = -∑ a_j (log d_j) / d_j`. -/
theorem akulaHiarySeries_one_eq {m : ℕ}
    {a : Fin (Nat.divisors m).card → ℂ}
    (hm : 1 ≤ m) (hd : 2 ≤ (Nat.divisors m).card)
    (ha : akulaHiaryMatrix ℂ m *ᵥ a = 0) :
    akulaHiarySeries m (divisorWeightsVec m a) 1 =
      -∑ j : Fin (Nat.divisors m).card,
        a j * (Real.log (divisorAt m j) : ℂ) / (divisorAt m j : ℂ) := by
  have h1 := tendsto_riemannZeta_mul_divisorDirichletPoly_nhdsNE_one hm hd ha
  have hslope : Tendsto
      (fun s : ℂ ↦ (divisorDirichletPoly m a s - divisorDirichletPoly m a 1) / (s - 1))
      (𝓝[≠] 1) (𝓝 (deriv (divisorDirichletPoly m a) 1)) := by
    have hderiv := ((differentiable_divisorDirichletPoly m a 1).hasDerivAt).tendsto_slope
    simpa [slope_fun_def_field] using hderiv
  have hzeta1 : Tendsto riemannZeta₁ (𝓝[≠] 1) (𝓝 1) := by
    simpa [riemannZeta₁_one] using
      (differentiable_riemannZeta₁.continuous.continuousAt (x := 1)).tendsto.mono_left
        nhdsWithin_le_nhds
  have h2 : Tendsto (fun s ↦ riemannZeta s * divisorDirichletPoly m a s) (𝓝[≠] 1)
      (𝓝 (deriv (divisorDirichletPoly m a) 1)) := by
    have hmul := hzeta1.mul hslope
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs1 : s ≠ 1 := hs
    rw [riemannZeta_eq_inv_sub_mul hs1, divisorDirichletPoly_one_eq_zero hm ha, sub_zero]
    ring
  rw [tendsto_nhds_unique h1 h2, deriv_divisorDirichletPoly_one]

/-- Removable-singularity analytic continuation identity across the entire half-plane
`{s : ℂ | 2 - d(m) < s.re}` (including `s = 1`) when `1 ≤ m`, `2 ≤ d(m)`, and `A *ᵥ a = 0`. -/
theorem akulaHiarySeries_eq_riemannZeta_mul_divisorDirichletPoly_update {m : ℕ}
    {a : Fin (Nat.divisors m).card → ℂ}
    (hm : 1 ≤ m) (hd : 2 ≤ (Nat.divisors m).card) (ha : akulaHiaryMatrix ℂ m *ᵥ a = 0)
    (s : ℂ) (hs : 2 - ((Nat.divisors m).card : ℝ) < s.re) :
    Function.update (fun z : ℂ ↦ riemannZeta z * divisorDirichletPoly m a z) 1
        (-∑ j : Fin (Nat.divisors m).card,
          a j * (Real.log (divisorAt m j) : ℂ) / (divisorAt m j : ℂ)) s =
      akulaHiarySeries m (divisorWeightsVec m a) s := by
  by_cases hs1 : s = 1
  · subst hs1
    rw [Function.update_self, akulaHiarySeries_one_eq hm hd ha]
  · rw [Function.update_of_ne hs1,
      akulaHiarySeries_eq_riemannZeta_mul_divisorDirichletPoly hm ha hs hs1]

/-- Analyticity of the removable-singularity extension of `ζ(s) * ∑ a_j d_j^{-s}` across
`{s : ℂ | 2 - d(m) < s.re}` (including `s = 1`) when `1 ≤ m`, `2 ≤ d(m)`, and `A *ᵥ a = 0`. -/
theorem analyticOnNhd_riemannZeta_mul_divisorDirichletPoly_update {m : ℕ}
    {a : Fin (Nat.divisors m).card → ℂ}
    (hm : 1 ≤ m) (hd : 2 ≤ (Nat.divisors m).card) (ha : akulaHiaryMatrix ℂ m *ᵥ a = 0) :
    AnalyticOnNhd ℂ
      (Function.update (fun z : ℂ ↦ riemannZeta z * divisorDirichletPoly m a z) 1
        (-∑ j : Fin (Nat.divisors m).card,
          a j * (Real.log (divisorAt m j) : ℂ) / (divisorAt m j : ℂ)))
      {s : ℂ | 2 - ((Nat.divisors m).card : ℝ) < s.re} := by
  have hb : VanishesLowMoments m (divisorWeightsVec m a) :=
    vanishesLowMoments_divisorWeightsVec_of_mulVec_eq_zero ha
  intro s hs
  have hopen : {z : ℂ | 2 - ((Nat.divisors m).card : ℝ) < z.re} ∈ 𝓝 s :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
  exact (analyticOnNhd_akulaHiarySeries hm hb s hs).congr
    (Filter.eventuallyEq_of_mem hopen fun z hz ↦
      (akulaHiarySeries_eq_riemannZeta_mul_divisorDirichletPoly_update hm hd ha z hz).symm)

private lemma tendsto_finset_sum_nhds {ι α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] (s : Finset ι) {f : ι → α → β} {l : Filter α} {b : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

/-- For `1 ≤ m` and `a ≠ 0`, normalizing `divisorDirichletPoly m a σ` by `d_{j₀}^σ` at the
smallest index `j₀` with `a j₀ ≠ 0` converges to `a j₀` as real `σ → +∞`. -/
theorem exists_tendsto_divisorDirichletPoly_atTop_of_ne_zero {m : ℕ} (hm : 1 ≤ m)
    {a : Fin (Nat.divisors m).card → ℂ} (ha : a ≠ 0) :
    ∃ j₀ : Fin (Nat.divisors m).card, a j₀ ≠ 0 ∧
      Tendsto (fun σ : ℝ ↦
          ((divisorAt m j₀ : ℕ) : ℂ) ^ (σ : ℂ) * divisorDirichletPoly m a (σ : ℂ))
        atTop (𝓝 (a j₀)) := by
  classical
  have hex : ∃ j, a j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact ha (funext hall)
  let S : Finset (Fin (Nat.divisors m).card) := Finset.univ.filter (fun j ↦ a j ≠ 0)
  have hS : S.Nonempty := by
    rcases hex with ⟨j, hj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let j₀ : Fin (Nat.divisors m).card := S.min' hS
  have hj₀_mem : j₀ ∈ S := Finset.min'_mem S hS
  have hj₀_ne : a j₀ ≠ 0 := (Finset.mem_filter.mp hj₀_mem).2
  have hj₀_min : ∀ j : Fin (Nat.divisors m).card, j < j₀ → a j = 0 := by
    intro j hj
    by_contra hne_j
    have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne_j⟩
    exact absurd (Finset.min'_le S j hj_mem) (not_le_of_gt hj)
  refine ⟨j₀, hj₀_ne, ?_⟩
  have hfun : (fun σ : ℝ ↦
      ((divisorAt m j₀ : ℕ) : ℂ) ^ (σ : ℂ) * divisorDirichletPoly m a (σ : ℂ)) =
      fun σ : ℝ ↦ ∑ j : Fin (Nat.divisors m).card,
        ((divisorAt m j₀ : ℕ) : ℂ) ^ (σ : ℂ) *
          (a j / ((divisorAt m j : ℕ) : ℂ) ^ (σ : ℂ)) := by
    ext σ
    rw [divisorDirichletPoly_def, Finset.mul_sum]
  rw [hfun]
  have hlim_sum :
      ∑ j : Fin (Nat.divisors m).card, (if j = j₀ then a j₀ else 0) = a j₀ := by
    simp
  rw [← hlim_sum]
  refine tendsto_finset_sum_nhds Finset.univ fun j _ ↦ ?_
  rcases lt_trichotomy j j₀ with hj_lt | rfl | hj_gt
  · have haj : a j = 0 := hj₀_min j hj_lt
    simp [hj_lt.ne, haj]
  · simp only [↓reduceIte]
    have hconst : (fun σ : ℝ ↦
        ((divisorAt m j₀ : ℕ) : ℂ) ^ (σ : ℂ) *
          (a j₀ / ((divisorAt m j₀ : ℕ) : ℂ) ^ (σ : ℂ))) =
        fun _ : ℝ ↦ a j₀ := by
      ext σ
      have hd_ne : ((divisorAt m j₀ : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (divisorAt_ne_zero m j₀)
      have hpow_ne : ((divisorAt m j₀ : ℕ) : ℂ) ^ (σ : ℂ) ≠ 0 :=
        Complex.cpow_ne_zero_iff.mpr (Or.inl hd_ne)
      exact mul_div_cancel₀ _ hpow_ne
    rw [hconst]
    exact tendsto_const_nhds
  · simp only [hj_gt.ne', ↓reduceIte]
    have hd₀_pos : (0 : ℝ) < (divisorAt m j₀ : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos (divisorAt_dvd m j₀) hm)
    have hd₁_pos : (0 : ℝ) < (divisorAt m j : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos (divisorAt_dvd m j) hm)
    have hd_lt : (divisorAt m j₀ : ℝ) < (divisorAt m j : ℝ) :=
      Nat.cast_lt.mpr (divisorAt_strictMono m hj_gt)
    have hq_gt : (-1 : ℝ) < (divisorAt m j₀ : ℝ) / (divisorAt m j : ℝ) := by
      have hpos : (0 : ℝ) < (divisorAt m j₀ : ℝ) / (divisorAt m j : ℝ) :=
        div_pos hd₀_pos hd₁_pos
      linarith
    have hq_lt : (divisorAt m j₀ : ℝ) / (divisorAt m j : ℝ) < 1 :=
      (div_lt_one hd₁_pos).mpr hd_lt
    have hrpow : Tendsto
        (fun σ : ℝ ↦ (((divisorAt m j₀ : ℝ) / (divisorAt m j : ℝ)) ^ σ : ℝ))
        atTop (𝓝 0) :=
      tendsto_rpow_atTop_of_base_lt_one _ hq_gt hq_lt
    have hcpow : Tendsto
        (fun σ : ℝ ↦ ((((divisorAt m j₀ : ℝ) / (divisorAt m j : ℝ)) ^ σ : ℝ) : ℂ))
        atTop (𝓝 (0 : ℂ)) :=
      (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp hrpow
    have hmul : Tendsto
        (fun σ : ℝ ↦ a j * ((((divisorAt m j₀ : ℝ) / (divisorAt m j : ℝ)) ^ σ : ℝ) : ℂ))
        atTop (𝓝 (a j * 0)) :=
      tendsto_const_nhds.mul hcpow
    rw [mul_zero] at hmul
    refine hmul.congr fun σ ↦ ?_
    rw [Real.div_rpow hd₀_pos.le hd₁_pos.le, Complex.ofReal_div,
      Complex.ofReal_cpow hd₀_pos.le, Complex.ofReal_cpow hd₁_pos.le,
      Complex.ofReal_natCast, Complex.ofReal_natCast]
    ring

/-- Whenever `1 ≤ m` and `a ≠ 0`, `divisorDirichletPoly m a σ` is nonzero for all sufficiently
large real `σ`. -/
theorem exists_forall_ge_divisorDirichletPoly_ne_zero {m : ℕ} (hm : 1 ≤ m)
    {a : Fin (Nat.divisors m).card → ℂ} (ha : a ≠ 0) :
    ∃ σ₀ : ℝ, ∀ σ : ℝ, σ₀ ≤ σ → divisorDirichletPoly m a (σ : ℂ) ≠ 0 := by
  obtain ⟨j₀, hj₀_ne, hlim⟩ := exists_tendsto_divisorDirichletPoly_atTop_of_ne_zero hm ha
  obtain ⟨σ₀, hσ₀⟩ := Filter.eventually_atTop.mp (hlim.eventually_ne hj₀_ne)
  exact ⟨σ₀, fun σ hσ ↦ right_ne_zero_of_mul (hσ₀ σ hσ)⟩

end Papers.arxiv_2207_06552
