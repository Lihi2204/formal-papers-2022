module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Duverney, Iekata Shiokawa,
   "Irrationality exponents of semi-regular continued fractions", arXiv:2202.10738,
   https://arxiv.org/abs/2202.10738. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10738.GeneralFormula
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Ratio
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Section 7 Examples 1 and 2: `₀F₁` Continued Fractions and `e^{1/b}`

Formalizes Examples 1 and 2 of Section 7 (, `main.tex:1597-1744`) of Daniel
Duverney and Iekata Shiokawa, *"Irrationality exponents of semi-regular continued fractions"*
(`arXiv:2202.10738`):

1. **Confluent hypergeometric limit `₀F₁(c; z)` and continued fraction (`Example 1`)**: defines
   `hyp0F1 c z = ∑' n, z^n / ((c)_n n!)`, proves
   `Complex.Gamma c * Complex.regularizedHGFun 0 {c} z = hyp0F1 c z`, proves general convergence
   of `(hypergeometric0F1GCF u₀ z).convs` to
   `Complex.regularizedHGFun 0 {u₀} z / Complex.regularizedHGFun 0 {u₀ + 1} z`, specializes to
   `hyp0F1 1 z / hyp0F1 2 z` (with unconditional nonvanishing at `z = ±1`), and computes `μ = 2`
   for `1 + a₁/2 + a₂/3 + a₃/4 + …` with arbitrary `a_n ∈ {-1, 1}`.
2. **Continued fraction and irrationality exponent of `e^{1/b}` (`Example 2`)**: identifies the
   regular continued fraction `[2b; 6b, 10b, …]` with `coth(1 / (2b))` via
   `Real.besselIRatio_neg_one_half`, proves convergence of `1 + 1/b - 1/2 + 1/(3b) - 1/2 + …` to
   `Real.exp (1 / b)` for every integer `b ≥ 1`, documents the Case-1 `IsSRCFBase` violation at
   `b = 1` (`n = 1`), and proves `μ(Real.exp (1 / b)) = 2` and `μ = 2` for arbitrary
   `a_n ∈ {-1, 1}`.

## Main declarations

- `Papers.arxiv_2202_10738.hyp0F1`,
  `Papers.arxiv_2202_10738.gamma_mul_regularizedHGFun_eq_hyp0F1`:
  series definition of `₀F₁(c; z)` and connection to `Complex.regularizedHGFun`.
- `Papers.arxiv_2202_10738.hypergeometric0F1GCF`, `Papers.arxiv_2202_10738.hyp0F1RealGCF`,
  `Papers.arxiv_2202_10738.tendsto_hypergeometric0F1GCF_convs`,
  `Papers.arxiv_2202_10738.tendsto_hyp0F1GCF_one_div_two`: generalized continued fraction for
  `₀F₁(1; z) / ₀F₁(2; z)`.
- `Papers.arxiv_2202_10738.example1_val_pos`, `Papers.arxiv_2202_10738.example1_val_neg`,
  `Papers.arxiv_2202_10738.irrationalityExponent_example1`: Section 7 Example 1 evaluations and
  `μ = 2` theorem for arbitrary `a_n ∈ {-1, 1}`.
- `Papers.arxiv_2202_10738.ex2A`, `Papers.arxiv_2202_10738.ex2B`,
  `Papers.arxiv_2202_10738.cothSeq`,
  `Papers.arxiv_2202_10738.ofContFract_cothSeq_eq_inv_tanh`,
  `Papers.arxiv_2202_10738.tendsto_ex2_convs_exp_one_div`,
  `Papers.arxiv_2202_10738.not_isSRCFBase_ex2_one`,
  `Papers.arxiv_2202_10738.irrationalityExponent_exp_one_div`,
  `Papers.arxiv_2202_10738.irrationalityExponent_ex2_general`: Section 7 Example 2 continued
  fraction for `e^{1/b}`, Case-1 `b = 1` boundary counterexample, and `μ = 2` theorems.

## Source correspondence

- `main.tex`, Section 7 Example 1 (`main.tex:1597-1663`) and
  Example 2 (`main.tex:1665-1744`).

## Formalization Notes

- In `Example 2` (`main.tex:1708-1744`), applying `Corollary \ref{Cor1.1}` `(A)` directly to
  `1 + 1/b - 1/2 + 1/(3b) - 1/2 + …` at `b = 1` (or `(B)` when `b = 1, a₂ = -1`) fails
  `(\ref{Int2})` (`IsSRCFBase`) at `n = 1` because `b₁ + a₂ = 1 - 1 = 0 < 1`
  (`not_isSRCFBase_ex2_one`). Shifting the expansion to start from `b₂ = 2` repairs this cleanly,
  yielding `μ(e^{1/b}) = 2` for all `b ≥ 1` (`irrationalityExponent_exp_one_div`) and `μ = 2`
  for all `a_n ∈ {-1, 1}` (`irrationalityExponent_ex2_general`).
-/

public section

namespace Papers.arxiv_2202_10738

open Filter Finset
open scoped ENNReal Nat Topology

/-! ### Confluent hypergeometric function `₀F₁` and continued fraction convergence -/

/-- The confluent hypergeometric limit series `₀F₁(c; z) = ∑' n, z ^ n / ((c)_n * n!)`. -/
noncomputable def hyp0F1 (c z : ℂ) : ℂ :=
  ∑' n : ℕ, z ^ n / ((ascPochhammer ℂ n).eval c * (n ! : ℂ))

/-- Definitional formula for `hyp0F1`. -/
theorem hyp0F1_def (c z : ℂ) :
    hyp0F1 c z = ∑' n : ℕ, z ^ n / ((ascPochhammer ℂ n).eval c * (n ! : ℂ)) := by rfl

/-- Relation `Complex.Gamma c * Complex.regularizedHGFun 0 {c} z = hyp0F1 c z` whenever
`c ∉ {0, -1, -2, …}`. -/
theorem gamma_mul_regularizedHGFun_eq_hyp0F1 {c : ℂ} (hc : ∀ k : ℕ, c ≠ -(k : ℂ)) (z : ℂ) :
    Complex.Gamma c * Complex.regularizedHGFun 0 {c} z = hyp0F1 c z := by
  have hs :=
    (Complex.hasSum_regularizedHGFun (a := (0 : Multiset ℂ)) (b := {c}) (by simp) z).mul_left
      (Complex.Gamma c)
  have hterm : ∀ n : ℕ,
      Complex.Gamma c * (Complex.regularizedHGFunCoeff 0 {c} n * z ^ n) =
        z ^ n / ((ascPochhammer ℂ n).eval c * (n ! : ℂ)) := fun n ↦ by
    have hc_ne : Complex.Gamma c ≠ 0 := Complex.Gamma_ne_zero hc
    have hcn_ne : Complex.Gamma (c + n) ≠ 0 := Complex.Gamma_ne_zero fun k hk ↦
      hc (k + n) (by push_cast; linear_combination hk)
    have hdiv := Complex.Gamma_add_nat_div_Gamma_eq c hc (n := n)
    have hpoch : (ascPochhammer ℂ n).eval c ≠ 0 := by
      rw [← hdiv]; exact div_ne_zero hcn_ne hc_ne
    have hfac : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [Complex.regularizedHGFunCoeff_zero_singleton, ← hdiv]
    field_simp [hc_ne, hcn_ne, hpoch, hfac]
  exact (hs.congr_fun fun n ↦ (hterm n).symm).tsum_eq.symm

/-- The generalized continued fraction `u₀ + z / (u₀ + 1 + z / (u₀ + 2 + …))` over `ℂ`. -/
def hypergeometric0F1GCF (u₀ z : ℂ) : GenContFract ℂ :=
  ⟨u₀, Stream'.Seq.ofStream fun k : ℕ ↦ ⟨z, u₀ + ((k + 1 : ℕ) : ℂ)⟩⟩

/-- Real generalized continued fraction `u₀ + z / (u₀ + 1 + z / (u₀ + 2 + …))` over `ℝ`. -/
def hyp0F1RealGCF (u₀ z : ℝ) : GenContFract ℝ :=
  ⟨u₀, Stream'.Seq.ofStream fun k : ℕ ↦ ⟨z, u₀ + ((k + 1 : ℕ) : ℝ)⟩⟩

private lemma hyp0F1RealGCF_s_get? (u₀ z : ℝ) (k : ℕ) :
    (hyp0F1RealGCF u₀ z).s.get? k = some ⟨z, u₀ + ((k + 1 : ℕ) : ℝ)⟩ := rfl

private lemma hyp0F1RealGCF_contsAux_recurrence (u₀ z : ℝ) (k : ℕ) :
    (hyp0F1RealGCF u₀ z).contsAux (k + 2) =
      ⟨(u₀ + ((k + 1 : ℕ) : ℝ)) * ((hyp0F1RealGCF u₀ z).contsAux (k + 1)).a +
          z * ((hyp0F1RealGCF u₀ z).contsAux k).a,
        (u₀ + ((k + 1 : ℕ) : ℝ)) * ((hyp0F1RealGCF u₀ z).contsAux (k + 1)).b +
          z * ((hyp0F1RealGCF u₀ z).contsAux k).b⟩ :=
  GenContFract.contsAux_recurrence (g := hyp0F1RealGCF u₀ z) (n := k) rfl rfl rfl

private lemma hypergeometric0F1GCF_contsAux_recurrence (u₀ z : ℂ) (k : ℕ) :
    (hypergeometric0F1GCF u₀ z).contsAux (k + 2) =
      ⟨(u₀ + ((k + 1 : ℕ) : ℂ)) * ((hypergeometric0F1GCF u₀ z).contsAux (k + 1)).a +
          z * ((hypergeometric0F1GCF u₀ z).contsAux k).a,
        (u₀ + ((k + 1 : ℕ) : ℂ)) * ((hypergeometric0F1GCF u₀ z).contsAux (k + 1)).b +
          z * ((hypergeometric0F1GCF u₀ z).contsAux k).b⟩ :=
  GenContFract.contsAux_recurrence (g := hypergeometric0F1GCF u₀ z) (n := k) rfl rfl rfl

private lemma regularizedHGFun_linear_contsAux (u₀ z : ℂ) (n : ℕ) :
    Complex.regularizedHGFun 0 {u₀} z =
        ((hypergeometric0F1GCF u₀ z).contsAux (n + 1)).a *
          Complex.regularizedHGFun 0 {u₀ + ((n + 1 : ℕ) : ℂ)} z +
        z * ((hypergeometric0F1GCF u₀ z).contsAux n).a *
          Complex.regularizedHGFun 0 {u₀ + ((n + 2 : ℕ) : ℂ)} z ∧
      Complex.regularizedHGFun 0 {u₀ + 1} z =
        ((hypergeometric0F1GCF u₀ z).contsAux (n + 1)).b *
          Complex.regularizedHGFun 0 {u₀ + ((n + 1 : ℕ) : ℂ)} z +
        z * ((hypergeometric0F1GCF u₀ z).contsAux n).b *
          Complex.regularizedHGFun 0 {u₀ + ((n + 2 : ℕ) : ℂ)} z := by
  induction n with
  | zero =>
    have h0 := Complex.regularizedHGFun_zero_singleton_eq_mul_add_mul u₀ z
    rw [GenContFract.first_contAux_eq_h_one, GenContFract.zeroth_contAux_eq_one_zero]
    dsimp only [hypergeometric0F1GCF]
    change Complex.regularizedHGFun 0 {u₀} z = _ ∧ Complex.regularizedHGFun 0 {u₀ + 1} z = _
    refine ⟨?_, by ring⟩
    simpa [mul_assoc] using h0
  | succ k ih =>
    have hrec := hypergeometric0F1GCF_contsAux_recurrence u₀ z k
    have hstep := Complex.regularizedHGFun_zero_singleton_eq_mul_add_mul
      (u₀ + ((k + 1 : ℕ) : ℂ)) z
    have h1 : u₀ + ((k + 1 : ℕ) : ℂ) + 1 = u₀ + ((k + 2 : ℕ) : ℂ) := by push_cast; ring
    have h2 : u₀ + ((k + 1 : ℕ) : ℂ) + 2 = u₀ + ((k + 3 : ℕ) : ℂ) := by push_cast; ring
    rw [h1, h2] at hstep
    rw [hrec]
    refine ⟨?_, ?_⟩
    · rw [ih.1, hstep]; ring
    · rw [ih.2, hstep]; ring

private lemma norm_ascPochhammer_ge_re_pow {v : ℂ} (hv : 0 < v.re) :
    ∀ k : ℕ, v.re ^ k ≤ ‖(ascPochhammer ℂ k).eval v‖
  | 0 => by simp
  | k + 1 => by
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast, norm_mul, pow_succ]
    have hre : v.re ≤ ‖v + (k : ℂ)‖ :=
      le_trans (by simp [Nat.cast_nonneg]) (Complex.re_le_norm (v + (k : ℂ)))
    exact mul_le_mul (norm_ascPochhammer_ge_re_pow hv k) hre (by positivity) (norm_nonneg _)

private lemma tendsto_gamma_mul_regularizedHGFun_one (u₀ z : ℂ) :
    Tendsto (fun n : ℕ ↦
      Complex.Gamma (u₀ + ((n + 1 : ℕ) : ℂ)) *
        Complex.regularizedHGFun 0 {u₀ + ((n + 1 : ℕ) : ℂ)} z) atTop (𝓝 1) := by
  let N : ℕ := Nat.ceil (max 0 (-u₀.re)) + 2
  have hbound : ∀ n ≥ N,
      ‖Complex.Gamma (u₀ + ((n + 1 : ℕ) : ℂ)) *
          Complex.regularizedHGFun 0 {u₀ + ((n + 1 : ℕ) : ℂ)} z - 1‖ ≤
        Real.exp (‖z‖ / (u₀.re + ((n + 1 : ℕ) : ℝ))) - 1 := by
    intro n hn
    set v : ℂ := u₀ + ((n + 1 : ℕ) : ℂ)
    have hv_re : 2 ≤ v.re := by
      have hceil : max 0 (-u₀.re) ≤ Nat.ceil (max 0 (-u₀.re)) := Nat.le_ceil _
      have hN : (Nat.ceil (max 0 (-u₀.re)) + 2 : ℝ) ≤ n := by exact_mod_cast hn
      have h0 : -u₀.re ≤ max 0 (-u₀.re) := le_max_right _ _
      simp only [v, Complex.add_re, Complex.natCast_re, Nat.cast_add, Nat.cast_one, Complex.one_re]
      linarith
    have hv_pos : 0 < v.re := by linarith
    have hvc : ∀ k : ℕ, v ≠ -(k : ℂ) := fun k hk ↦ by
      have := congrArg Complex.re hk
      simp only [Complex.neg_re, Complex.natCast_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [gamma_mul_regularizedHGFun_eq_hyp0F1 hvc z, hyp0F1_def]
    let t : ℕ → ℂ := fun k ↦ z ^ k / ((ascPochhammer ℂ k).eval v * (k ! : ℂ))
    have ht_norm : ∀ k : ℕ, ‖t k‖ ≤ (‖z‖ / v.re) ^ k / (k ! : ℝ) := fun k ↦ by
      dsimp only [t]
      rw [norm_div, norm_pow, norm_mul, Complex.norm_natCast, div_pow]
      have hp := norm_ascPochhammer_ge_re_pow hv_pos k
      have hre_k : 0 < v.re ^ k := pow_pos hv_pos k
      have hfac : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      rw [div_div]
      exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg z) k)
        (mul_pos hre_k hfac) (mul_le_mul_of_nonneg_right hp hfac.le)
    have hts : Summable t :=
      (Real.summable_pow_div_factorial (‖z‖ / v.re)).of_norm_bounded ht_norm
    have ht0 : t 0 = 1 := by simp [t]
    rw [hts.tsum_eq_zero_add, ht0, add_comm (1 : ℂ), add_sub_cancel_right]
    have hts_shift : Summable fun k : ℕ ↦ t (k + 1) := hts.comp_injective (add_left_injective 1)
    have hnorm_ts : Summable fun k : ℕ ↦ ‖t (k + 1)‖ := hts_shift.norm
    have hexp_sum : HasSum (fun k : ℕ ↦ (‖z‖ / v.re) ^ k / (k ! : ℝ))
        (Real.exp (‖z‖ / v.re)) := by
      simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (‖z‖ / v.re)
    have hexp_shift : HasSum (fun k : ℕ ↦ (‖z‖ / v.re) ^ (k + 1) / ((k + 1)! : ℝ))
        (Real.exp (‖z‖ / v.re) - 1) := by
      have h1 := hexp_sum.summable.tsum_eq_zero_add
      rw [hexp_sum.tsum_eq, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h1
      have hsum_shift : ∑' k : ℕ, (‖z‖ / v.re) ^ (k + 1) / ((k + 1)! : ℝ) =
          Real.exp (‖z‖ / v.re) - 1 := by linarith
      rw [← hsum_shift]
      exact (hexp_sum.summable.comp_injective (add_left_injective 1)).hasSum
    calc ‖∑' k : ℕ, t (k + 1)‖
        ≤ ∑' k : ℕ, ‖t (k + 1)‖ := norm_tsum_le_tsum_norm hnorm_ts
      _ ≤ ∑' k : ℕ, (‖z‖ / v.re) ^ (k + 1) / ((k + 1)! : ℝ) :=
          hnorm_ts.tsum_le_tsum (fun k ↦ ht_norm (k + 1)) hexp_shift.summable
      _ = Real.exp (‖z‖ / v.re) - 1 := hexp_shift.tsum_eq
      _ = Real.exp (‖z‖ / (u₀.re + ((n + 1 : ℕ) : ℝ))) - 1 := by
          simp only [v, Complex.add_re, Complex.natCast_re]
  have harg : Tendsto (fun n : ℕ ↦ ‖z‖ / (u₀.re + ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (‖z‖ / (u₀.re + ((n + 1 : ℕ) : ℝ))) - 1)
      atTop (𝓝 0) := by simpa using (Real.continuous_exp.tendsto 0 |>.comp harg).sub_const 1
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_atTop.mpr ⟨N, hbound⟩) hexp)

private lemma summable_one_div_succ_mul :
    Summable fun k : ℕ ↦ 1 / (((k : ℝ) + 2) * ((k : ℝ) + 1)) := by
  have hhas : HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hsum_eq : (fun n : ℕ ↦ ∑ k ∈ range n, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2))) =
          fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1) := by
        ext n
        simp_rw [show ∀ k : ℕ, ((k : ℝ) + 2) = (((k + 1 : ℕ) : ℝ) + 1) by
          intro k; push_cast; ring]
        rw [Finset.sum_range_sub' (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) n]
        simp
      rw [hsum_eq]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
    · intro k; rw [sub_nonneg]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
  exact hhas.summable.congr fun k ↦ by field_simp; ring

private lemma tendsto_div_gamma_of_recurrence {u₀ z : ℂ} (S : ℕ → ℂ)
    (hrec : ∀ n : ℕ, S (n + 2) = (u₀ + ((n + 2 : ℕ) : ℂ)) * S (n + 1) + z * S n) :
    ∃ L : ℂ, Tendsto (fun n : ℕ ↦ S n / Complex.Gamma (u₀ + ((n + 1 : ℕ) : ℂ))) atTop (𝓝 L) := by
  let N : ℕ := Nat.ceil (max 0 (-u₀.re)) + 2
  let G : ℕ → ℂ := fun n ↦ Complex.Gamma (u₀ + ((n + 1 : ℕ) : ℂ))
  let y : ℕ → ℂ := fun n ↦ S n / G n
  have hre : ∀ n ≥ N, ((n - N : ℕ) : ℝ) + 2 ≤ (u₀ + ((n + 1 : ℕ) : ℂ)).re := fun n hn ↦ by
    have h1 : -u₀.re ≤ Nat.ceil (max 0 (-u₀.re)) := (le_max_right _ _).trans (Nat.le_ceil _)
    have hN : (Nat.ceil (max 0 (-u₀.re)) + 2 : ℝ) ≤ n := by exact_mod_cast hn
    have hnm : ((n - N : ℕ) : ℝ) = (n : ℝ) - N := Nat.cast_sub hn
    have hN' : (N : ℝ) = (Nat.ceil (max 0 (-u₀.re)) : ℝ) + 2 := by simp [N]
    simp only [Complex.add_re, Complex.natCast_re, Nat.cast_add, Nat.cast_one, Complex.one_re, hnm]
    linarith
  have hG_ne : ∀ n ≥ N, G n ≠ 0 := fun n hn ↦
    Complex.Gamma_ne_zero_of_re_pos (by linarith [Nat.cast_nonneg (α := ℝ) (n - N), hre n hn])
  have hu_ne : ∀ n ≥ N, u₀ + ((n + 1 : ℕ) : ℂ) ≠ 0 := fun n hn h0 ↦ by
    have := congrArg Complex.re h0; simp only [Complex.zero_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) (n - N), hre n hn]
  have hy_step : ∀ n ≥ N, y (n + 2) - y (n + 1) =
      (z / ((u₀ + ((n + 2 : ℕ) : ℂ)) * (u₀ + ((n + 1 : ℕ) : ℂ)))) * y n := fun n hn ↦ by
    have hG0 := hG_ne n hn; have hG1_ne := hG_ne (n + 1) (by omega)
    have hG2_ne := hG_ne (n + 2) (by omega)
    have hu1 := hu_ne n hn; have hu2 := hu_ne (n + 1) (by omega)
    have hG1 : G (n + 1) = (u₀ + ((n + 1 : ℕ) : ℂ)) * G n := by
      dsimp only [G]
      rw [show u₀ + ((n + 1 + 1 : ℕ) : ℂ) = (u₀ + ((n + 1 : ℕ) : ℂ)) + 1 by push_cast; ring]
      exact Complex.Gamma_add_one _ hu1
    have hG2 : G (n + 2) = (u₀ + ((n + 2 : ℕ) : ℂ)) * G (n + 1) := by
      dsimp only [G]
      rw [show u₀ + ((n + 2 + 1 : ℕ) : ℂ) = (u₀ + ((n + 2 : ℕ) : ℂ)) + 1 by push_cast; ring]
      exact Complex.Gamma_add_one _ hu2
    dsimp only [y]; rw [hrec n, hG2, hG1]
    field_simp [hG0, hG1_ne, hG2_ne, hu1, hu2]; ring
  have hc_bound : ∀ k : ℕ,
      ‖z / ((u₀ + ((N + k + 2 : ℕ) : ℂ)) * (u₀ + ((N + k + 1 : ℕ) : ℂ)))‖ ≤
        ‖z‖ / (((k : ℝ) + 2) * ((k : ℝ) + 1)) := fun k ↦ by
    have h1 : (k : ℝ) + 2 ≤ ‖u₀ + ((N + k + 1 : ℕ) : ℂ)‖ := by
      have := hre (N + k) (by omega); rw [Nat.add_sub_cancel_left] at this
      exact this.trans (Complex.re_le_norm _)
    have h2 : (k : ℝ) + 3 ≤ ‖u₀ + ((N + k + 2 : ℕ) : ℂ)‖ := by
      have := hre (N + k + 1) (by omega)
      rw [show N + k + 1 - N = k + 1 by omega, Nat.cast_add, Nat.cast_one] at this
      have hre' : (k : ℝ) + 3 ≤ (u₀ + ((N + k + 2 : ℕ) : ℂ)).re := by
        rw [show N + k + 2 = N + k + 1 + 1 by omega]; linarith
      exact hre'.trans (Complex.re_le_norm _)
    have hk1 : 0 < (k : ℝ) + 1 := by positivity
    have hk2 : 0 < (k : ℝ) + 2 := by positivity
    rw [norm_div, norm_mul]
    exact div_le_div_of_nonneg_left (norm_nonneg z) (mul_pos hk2 hk1)
      (mul_le_mul (by linarith) (by linarith) hk1.le (by linarith))
  let M : ℝ := max ‖y N‖ ‖y (N + 1)‖
  let d : ℕ → ℝ := fun k ↦ if k = 0 then 0 else ‖z‖ / (((k : ℝ) + 1) * (k : ℝ))
  have hd_nn : ∀ t : ℕ, 0 ≤ d t := fun t ↦ by dsimp only [d]; split_ifs <;> positivity
  have hy_bound : ∀ k : ℕ, ‖y (N + k)‖ ≤ M * Real.exp (∑ t ∈ range k, d t) := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | j
      · simp [M]
      · rw [Finset.sum_range_one]
        have hd0 : d 0 = 0 := by simp [d]
        rw [hd0, Real.exp_zero, mul_one]; exact le_max_right _ _
      · have hM0 : 0 ≤ M := le_max_of_le_left (norm_nonneg _)
        have hS_mono : ∑ t ∈ range j, d t ≤ ∑ t ∈ range (j + 1), d t :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ j))
            fun _ _ _ ↦ hd_nn _
        have ih0' : ‖y (N + j)‖ ≤ M * Real.exp (∑ t ∈ range (j + 1), d t) :=
          (ih j (by omega)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hS_mono) hM0)
        have ih1 : ‖y (N + j + 1)‖ ≤ M * Real.exp (∑ t ∈ range (j + 1), d t) := by
          rw [show N + j + 1 = N + (j + 1) by omega]; exact ih (j + 1) (by omega)
        have hst := hy_step (N + j) (by omega)
        have hy_eq : y (N + (j + 2)) =
            y (N + j + 1) +
              (z / ((u₀ + ((N + j + 2 : ℕ) : ℂ)) * (u₀ + ((N + j + 1 : ℕ) : ℂ)))) *
                y (N + j) := by
          rw [show N + (j + 2) = N + j + 2 by omega]; exact eq_add_of_sub_eq' hst
        have hdj : d (j + 1) = ‖z‖ / (((j : ℝ) + 2) * ((j : ℝ) + 1)) := by
          simp only [d, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; push_cast; ring
        have htri : ‖y (N + (j + 2))‖ ≤
            (1 + d (j + 1)) * (M * Real.exp (∑ t ∈ range (j + 1), d t)) := by
          rw [hy_eq]
          calc ‖y (N + j + 1) + _‖
              ≤ ‖y (N + j + 1)‖ +
                  ‖z / ((u₀ + ((N + j + 2 : ℕ) : ℂ)) * (u₀ + ((N + j + 1 : ℕ) : ℂ)))‖ *
                    ‖y (N + j)‖ := (norm_add_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))
            _ ≤ M * Real.exp (∑ t ∈ range (j + 1), d t) +
                  d (j + 1) * (M * Real.exp (∑ t ∈ range (j + 1), d t)) := by
                have hcb := hdj ▸ hc_bound j; gcongr
            _ = (1 + d (j + 1)) * (M * Real.exp (∑ t ∈ range (j + 1), d t)) := by ring
        have hexp : (1 + d (j + 1)) * Real.exp (∑ t ∈ range (j + 1), d t) ≤
            Real.exp (∑ t ∈ range (j + 2), d t) := by
          conv_rhs => rw [Finset.sum_range_succ, Real.exp_add]
          calc (1 + d (j + 1)) * Real.exp (∑ t ∈ range (j + 1), d t)
              = Real.exp (∑ t ∈ range (j + 1), d t) * (1 + d (j + 1)) := mul_comm _ _
            _ ≤ Real.exp (∑ t ∈ range (j + 1), d t) * Real.exp (d (j + 1)) := by
                have := Real.add_one_le_exp (d (j + 1)); gcongr; linarith
        exact htri.trans (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hexp hM0)
  have hd_sum : ∀ m : ℕ, ∑ t ∈ range m, d t ≤ ‖z‖ := fun m ↦ by
    rcases m with _ | k
    · simp [norm_nonneg]
    · rw [Finset.sum_range_succ']
      simp only [d, ↓reduceIte, add_zero]
      have hsub : ∑ x ∈ range k, (1 / ((x : ℝ) + 1) - 1 / ((x : ℝ) + 2)) ≤ 1 := by
        simp_rw [show ∀ x : ℕ, ((x : ℝ) + 2) = (((x + 1 : ℕ) : ℝ) + 1) by
          intro x; push_cast; ring]
        rw [Finset.sum_range_sub' (fun x : ℕ ↦ 1 / ((x : ℝ) + 1)) k]
        simp only [Nat.cast_zero, zero_add, div_one]
        linarith [show (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) by positivity]
      have heq : ∑ x ∈ range k,
          (if x + 1 = 0 then (0 : ℝ)
            else ‖z‖ / ((((x + 1 : ℕ) : ℝ) + 1) * ((x + 1 : ℕ) : ℝ))) =
          ‖z‖ * ∑ x ∈ range k, (1 / ((x : ℝ) + 1) - 1 / ((x : ℝ) + 2)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        push_cast; field_simp; ring
      calc _ = ‖z‖ * ∑ x ∈ range k, (1 / ((x : ℝ) + 1) - 1 / ((x : ℝ) + 2)) := heq
        _ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left hsub (norm_nonneg z)
        _ = ‖z‖ := mul_one _
  have hy_unif : ∀ k : ℕ, ‖y (N + k)‖ ≤ M * Real.exp ‖z‖ := fun k ↦
    (hy_bound k).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hd_sum k))
      (le_max_of_le_left (norm_nonneg _)))
  have hdist_sum : Summable fun k : ℕ ↦ dist (y (N + 1 + k)) (y (N + 1 + (k + 1))) := by
    refine ((summable_one_div_succ_mul.mul_left (‖z‖ * (M * Real.exp ‖z‖)))).of_nonneg_of_le
      (fun _ ↦ dist_nonneg) fun k ↦ ?_
    rw [dist_comm, Complex.dist_eq, show N + 1 + (k + 1) = N + k + 2 by omega,
      show N + 1 + k = N + k + 1 by omega, hy_step (N + k) (by omega), norm_mul]
    calc ‖z / ((u₀ + ((N + k + 2 : ℕ) : ℂ)) * (u₀ + ((N + k + 1 : ℕ) : ℂ)))‖ * ‖y (N + k)‖
        ≤ (‖z‖ / (((k : ℝ) + 2) * ((k : ℝ) + 1))) * (M * Real.exp ‖z‖) :=
          mul_le_mul (hc_bound k) (hy_unif k) (norm_nonneg _) (by positivity)
      _ = ‖z‖ * (M * Real.exp ‖z‖) * (1 / (((k : ℝ) + 2) * ((k : ℝ) + 1))) := by ring
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hdist_sum)
  refine ⟨L, (tendsto_add_atTop_iff_nat (N + 1)).mp (hL.congr fun k ↦ ?_)⟩
  dsimp only [y, G]
  exact congrArg (fun m ↦ S m / Complex.Gamma (u₀ + ((m + 1 : ℕ) : ℂ))) (by omega)

private lemma hypergeometric0F1GCF_nums_rec (u₀ z : ℂ) (n : ℕ) :
    (hypergeometric0F1GCF u₀ z).nums (n + 2) =
      (u₀ + ((n + 2 : ℕ) : ℂ)) * (hypergeometric0F1GCF u₀ z).nums (n + 1) +
        z * (hypergeometric0F1GCF u₀ z).nums n := by
  simp only [GenContFract.num_eq_conts_a, GenContFract.nth_cont_eq_succ_nth_contAux]
  rw [hypergeometric0F1GCF_contsAux_recurrence u₀ z (n + 1)]

private lemma hypergeometric0F1GCF_dens_rec (u₀ z : ℂ) (n : ℕ) :
    (hypergeometric0F1GCF u₀ z).dens (n + 2) =
      (u₀ + ((n + 2 : ℕ) : ℂ)) * (hypergeometric0F1GCF u₀ z).dens (n + 1) +
        z * (hypergeometric0F1GCF u₀ z).dens n := by
  simp only [GenContFract.den_eq_conts_b, GenContFract.nth_cont_eq_succ_nth_contAux]
  rw [hypergeometric0F1GCF_contsAux_recurrence u₀ z (n + 1)]

/-- **General hypergeometric continued fraction theorem**: for all `u₀, z : ℂ` with
`Complex.regularizedHGFun 0 {u₀ + 1} z ≠ 0`, the generalized continued fraction
`u₀ + z / (u₀ + 1 + z / (u₀ + 2 + …))` converges to
`Complex.regularizedHGFun 0 {u₀} z / Complex.regularizedHGFun 0 {u₀ + 1} z`. -/
theorem tendsto_hypergeometric0F1GCF_convs {u₀ z : ℂ}
    (hne : Complex.regularizedHGFun 0 {u₀ + 1} z ≠ 0) :
    Tendsto (hypergeometric0F1GCF u₀ z).convs atTop
      (𝓝 (Complex.regularizedHGFun 0 {u₀} z / Complex.regularizedHGFun 0 {u₀ + 1} z)) := by
  obtain ⟨LP, hLP⟩ := tendsto_div_gamma_of_recurrence _ (hypergeometric0F1GCF_nums_rec u₀ z)
  obtain ⟨LQ, hLQ⟩ := tendsto_div_gamma_of_recurrence _ (hypergeometric0F1GCF_dens_rec u₀ z)
  have hgam := tendsto_gamma_mul_regularizedHGFun_one u₀ z
  have hgam2 : Tendsto (fun n : ℕ ↦
      Complex.Gamma (u₀ + ((n + 2 : ℕ) : ℂ)) *
        Complex.regularizedHGFun 0 {u₀ + ((n + 2 : ℕ) : ℂ)} z) atTop (𝓝 1) :=
    (hgam.comp (tendsto_add_atTop_nat 1)).congr fun _ ↦ rfl
  let N : ℕ := Nat.ceil (max 0 (-u₀.re)) + 2
  have hre_N : ∀ n ≥ N, (2 : ℝ) ≤ (u₀ + ((n + 1 : ℕ) : ℂ)).re := fun n hn ↦ by
    have h1 : -u₀.re ≤ Nat.ceil (max 0 (-u₀.re)) := (le_max_right _ _).trans (Nat.le_ceil _)
    have hN : (Nat.ceil (max 0 (-u₀.re)) + 2 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [Complex.add_re, Complex.natCast_re, Nat.cast_add, Nat.cast_one, Complex.one_re]
    linarith
  have hG_ne : ∀ n ≥ N, Complex.Gamma (u₀ + ((n + 1 : ℕ) : ℂ)) ≠ 0 := fun n hn ↦
    Complex.Gamma_ne_zero_of_re_pos (by have := hre_N n hn; linarith)
  have hz_div : Tendsto (fun n : ℕ ↦
      z / ((u₀ + ((n + 1 : ℕ) : ℂ)) * (u₀ + ((n : ℕ) : ℂ)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ z / (u₀ + ((n + 1 : ℕ) : ℂ))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hre_tend : Tendsto (fun n : ℕ ↦ u₀.re + ((n + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      have hnorm : Tendsto (fun n : ℕ ↦ ‖u₀ + ((n + 1 : ℕ) : ℂ)‖) atTop atTop :=
        tendsto_atTop_mono (fun n ↦ by
          have h := Complex.re_le_norm (u₀ + ((n + 1 : ℕ) : ℂ))
          simpa only [Complex.add_re, Complex.natCast_re] using h) hre_tend
      exact (tendsto_const_nhds.div_atTop hnorm).congr fun n ↦ (norm_div z _).symm
    have h2 : Tendsto (fun n : ℕ ↦ (1 : ℂ) / (u₀ + ((n : ℕ) : ℂ))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hre_tend : Tendsto (fun n : ℕ ↦ u₀.re + (n : ℝ)) atTop atTop :=
        tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
      have hnorm : Tendsto (fun n : ℕ ↦ ‖u₀ + ((n : ℕ) : ℂ)‖) atTop atTop :=
        tendsto_atTop_mono (fun n ↦ by
          have h := Complex.re_le_norm (u₀ + ((n : ℕ) : ℂ))
          simpa only [Complex.add_re, Complex.natCast_re] using h) hre_tend
      exact (tendsto_const_nhds.div_atTop hnorm).congr fun n ↦ (norm_div (1 : ℂ) _).symm
    simpa only [mul_zero] using (h1.mul h2).congr fun n ↦ by rw [div_mul_div_comm, mul_one]
  have hG_step : ∀ m ≥ N,
      Complex.Gamma (u₀ + ((m + 2 : ℕ) : ℂ)) =
        (u₀ + ((m + 1 : ℕ) : ℂ)) * Complex.Gamma (u₀ + ((m + 1 : ℕ) : ℂ)) ∧
      Complex.Gamma (u₀ + ((m + 3 : ℕ) : ℂ)) =
        (u₀ + ((m + 2 : ℕ) : ℂ)) * Complex.Gamma (u₀ + ((m + 2 : ℕ) : ℂ)) ∧
      u₀ + ((m + 1 : ℕ) : ℂ) ≠ 0 ∧ u₀ + ((m + 2 : ℕ) : ℂ) ≠ 0 := fun m hm ↦ by
    have hu1 : u₀ + ((m + 1 : ℕ) : ℂ) ≠ 0 := fun h0 ↦ by
      have h0re := congrArg Complex.re h0
      have hmn := hre_N m (by omega)
      simp only [Complex.zero_re] at h0re; linarith
    have hu2 : u₀ + ((m + 2 : ℕ) : ℂ) ≠ 0 := fun h0 ↦ by
      have h0re := congrArg Complex.re h0
      have hmn := hre_N (m + 1) (by omega)
      simp only [Complex.zero_re] at h0re; linarith
    refine ⟨?_, ?_, hu1, hu2⟩
    · rw [show u₀ + ((m + 2 : ℕ) : ℂ) = (u₀ + ((m + 1 : ℕ) : ℂ)) + 1 by push_cast; ring]
      exact Complex.Gamma_add_one _ hu1
    · rw [show u₀ + ((m + 3 : ℕ) : ℂ) = (u₀ + ((m + 2 : ℕ) : ℂ)) + 1 by push_cast; ring]
      exact Complex.Gamma_add_one _ hu2
  have hex_P : ∀ᶠ n in atTop,
      Complex.regularizedHGFun 0 {u₀} z =
        ((hypergeometric0F1GCF u₀ z).nums n / Complex.Gamma (u₀ + ((n + 1 : ℕ) : ℂ))) *
          (Complex.Gamma (u₀ + ((n + 1 : ℕ) : ℂ)) *
            Complex.regularizedHGFun 0 {u₀ + ((n + 1 : ℕ) : ℂ)} z) +
        (z / ((u₀ + ((n + 1 : ℕ) : ℂ)) * (u₀ + ((n : ℕ) : ℂ)))) *
          ((hypergeometric0F1GCF u₀ z).nums (n - 1) / Complex.Gamma (u₀ + ((n : ℕ) : ℂ))) *
          (Complex.Gamma (u₀ + ((n + 2 : ℕ) : ℂ)) *
            Complex.regularizedHGFun 0 {u₀ + ((n + 2 : ℕ) : ℂ)} z) := by
    filter_upwards [eventually_ge_atTop (N + 1)] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
    have hlin := (regularizedHGFun_linear_contsAux u₀ z (m + 1)).1
    have hG1 := hG_ne (m + 1) (by omega)
    have hG0 := hG_ne m (by omega)
    obtain ⟨hG1_rec, hG2, hu1, hu2⟩ := hG_step m (by omega)
    have hnum_curr : ((hypergeometric0F1GCF u₀ z).contsAux (m + 2)).a =
        (hypergeometric0F1GCF u₀ z).nums (m + 1) := by
      simp [GenContFract.num_eq_conts_a, GenContFract.nth_cont_eq_succ_nth_contAux]
    have hnum_prev : ((hypergeometric0F1GCF u₀ z).contsAux (m + 1)).a =
        (hypergeometric0F1GCF u₀ z).nums m := by
      simp [GenContFract.num_eq_conts_a, GenContFract.nth_cont_eq_succ_nth_contAux]
    rw [hnum_curr, hnum_prev] at hlin
    rw [Nat.add_sub_cancel, show m + 1 + 2 = m + 3 by omega,
      show m + 1 + 1 = m + 2 by omega, hG2, hG1_rec, hlin]
    field_simp [hG1, hG0, hu1, hu2]
  have hex_Q : ∀ᶠ n in atTop,
      Complex.regularizedHGFun 0 {u₀ + 1} z =
        ((hypergeometric0F1GCF u₀ z).dens n / Complex.Gamma (u₀ + ((n + 1 : ℕ) : ℂ))) *
          (Complex.Gamma (u₀ + ((n + 1 : ℕ) : ℂ)) *
            Complex.regularizedHGFun 0 {u₀ + ((n + 1 : ℕ) : ℂ)} z) +
        (z / ((u₀ + ((n + 1 : ℕ) : ℂ)) * (u₀ + ((n : ℕ) : ℂ)))) *
          ((hypergeometric0F1GCF u₀ z).dens (n - 1) / Complex.Gamma (u₀ + ((n : ℕ) : ℂ))) *
          (Complex.Gamma (u₀ + ((n + 2 : ℕ) : ℂ)) *
            Complex.regularizedHGFun 0 {u₀ + ((n + 2 : ℕ) : ℂ)} z) := by
    filter_upwards [eventually_ge_atTop (N + 1)] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
    have hlin := (regularizedHGFun_linear_contsAux u₀ z (m + 1)).2
    have hG1 := hG_ne (m + 1) (by omega)
    have hG0 := hG_ne m (by omega)
    obtain ⟨hG1_rec, hG2, hu1, hu2⟩ := hG_step m (by omega)
    have hden_curr : ((hypergeometric0F1GCF u₀ z).contsAux (m + 2)).b =
        (hypergeometric0F1GCF u₀ z).dens (m + 1) := by
      simp [GenContFract.den_eq_conts_b, GenContFract.nth_cont_eq_succ_nth_contAux]
    have hden_prev : ((hypergeometric0F1GCF u₀ z).contsAux (m + 1)).b =
        (hypergeometric0F1GCF u₀ z).dens m := by
      simp [GenContFract.den_eq_conts_b, GenContFract.nth_cont_eq_succ_nth_contAux]
    rw [hden_curr, hden_prev] at hlin
    rw [Nat.add_sub_cancel, show m + 1 + 2 = m + 3 by omega,
      show m + 1 + 1 = m + 2 by omega, hG2, hG1_rec, hlin]
    field_simp [hG1, hG0, hu1, hu2]
  have hLP_eq : LP = Complex.regularizedHGFun 0 {u₀} z := by
    have hLP_shift : Tendsto (fun n : ℕ ↦
        (hypergeometric0F1GCF u₀ z).nums (n - 1) / Complex.Gamma (u₀ + ((n : ℕ) : ℂ)))
        atTop (𝓝 LP) :=
      (tendsto_add_atTop_iff_nat 1).mp (by
        simpa only [Nat.add_sub_cancel, Nat.cast_add] using hLP)
    have hrhs := (hLP.mul hgam).add ((hz_div.mul hLP_shift).mul hgam2)
    rw [mul_one, zero_mul, zero_mul, add_zero] at hrhs
    exact tendsto_nhds_unique hrhs (tendsto_const_nhds.congr' hex_P)
  have hLQ_eq : LQ = Complex.regularizedHGFun 0 {u₀ + 1} z := by
    have hLQ_shift : Tendsto (fun n : ℕ ↦
        (hypergeometric0F1GCF u₀ z).dens (n - 1) / Complex.Gamma (u₀ + ((n : ℕ) : ℂ)))
        atTop (𝓝 LQ) :=
      (tendsto_add_atTop_iff_nat 1).mp (by
        simpa only [Nat.add_sub_cancel, Nat.cast_add] using hLQ)
    have hrhs := (hLQ.mul hgam).add ((hz_div.mul hLQ_shift).mul hgam2)
    rw [mul_one, zero_mul, zero_mul, add_zero] at hrhs
    exact tendsto_nhds_unique hrhs (tendsto_const_nhds.congr' hex_Q)
  rw [hLP_eq] at hLP; rw [hLQ_eq] at hLQ
  have hdiv := hLP.div hLQ hne
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop N, hLQ.eventually_ne hne] with n hn hQn
  have hGn := hG_ne n hn
  have hdens_ne : (hypergeometric0F1GCF u₀ z).dens n ≠ 0 := fun h0 ↦ by
    rw [h0, zero_div] at hQn; exact hQn rfl
  rw [GenContFract.conv_eq_num_div_den]
  dsimp only [Pi.div_apply]
  field_simp [hdens_ne, hGn]

private lemma hyp0F1RealGCF_convs_ofReal (u₀ z : ℝ) (n : ℕ) :
    (((hyp0F1RealGCF u₀ z).convs n : ℝ) : ℂ) =
      (hypergeometric0F1GCF (u₀ : ℂ) (z : ℂ)).convs n := by
  have haux : ∀ k : ℕ,
      ((((hyp0F1RealGCF u₀ z).contsAux k).a : ℂ),
        (((hyp0F1RealGCF u₀ z).contsAux k).b : ℂ)) =
        (((hypergeometric0F1GCF (u₀ : ℂ) (z : ℂ)).contsAux k).a,
          ((hypergeometric0F1GCF (u₀ : ℂ) (z : ℂ)).contsAux k).b) := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | m
      · simp
      · simp [hyp0F1RealGCF, hypergeometric0F1GCF]
      · have hr := hyp0F1RealGCF_contsAux_recurrence u₀ z m
        have hc := hypergeometric0F1GCF_contsAux_recurrence (u₀ : ℂ) (z : ℂ) m
        have ih1 := ih (m + 1) (by omega); have ih0 := ih m (by omega)
        simp only [Prod.mk.injEq] at ih1 ih0 ⊢
        rw [hr, hc]
        refine ⟨?_, ?_⟩
        · push_cast [ih1.1, ih0.1]; rfl
        · push_cast [ih1.2, ih0.2]; rfl
  have hnd := haux (n + 1)
  simp only [Prod.mk.injEq] at hnd
  rw [GenContFract.conv_eq_num_div_den, GenContFract.conv_eq_num_div_den,
    GenContFract.num_eq_conts_a, GenContFract.den_eq_conts_b,
    GenContFract.num_eq_conts_a, GenContFract.den_eq_conts_b,
    GenContFract.nth_cont_eq_succ_nth_contAux, GenContFract.nth_cont_eq_succ_nth_contAux,
    Complex.ofReal_div, hnd.1, hnd.2]

private lemma tendsto_hyp0F1RealGCF_convs {u₀ z : ℝ}
    (hne : (Complex.regularizedHGFun 0 {((u₀ + 1 : ℝ) : ℂ)} (z : ℝ)).re ≠ 0) :
    Tendsto (hyp0F1RealGCF u₀ z).convs atTop
      (𝓝 ((Complex.regularizedHGFun 0 {(u₀ : ℂ)} (z : ℝ)).re /
        (Complex.regularizedHGFun 0 {((u₀ + 1 : ℝ) : ℂ)} (z : ℝ)).re)) := by
  have hneC : Complex.regularizedHGFun 0 {(u₀ : ℂ) + 1} (z : ℂ) ≠ 0 := fun h0 ↦ by
    apply hne
    have hre := congrArg Complex.re h0
    simpa only [Complex.ofReal_add, Complex.ofReal_one, Complex.zero_re] using hre
  have ht : Tendsto (fun n : ℕ ↦ ((hypergeometric0F1GCF (u₀ : ℂ) (z : ℂ)).convs n).re) atTop
      (𝓝 (Complex.regularizedHGFun 0 {(u₀ : ℂ)} (z : ℂ) /
        Complex.regularizedHGFun 0 {(u₀ : ℂ) + 1} (z : ℂ)).re) :=
    (Complex.continuous_re.tendsto _).comp (tendsto_hypergeometric0F1GCF_convs hneC)
  have him : (Complex.regularizedHGFun 0 {((u₀ + 1 : ℝ) : ℂ)} (z : ℝ)).im = 0 :=
    Complex.regularizedHGFun_zero_singleton_ofReal_im (u₀ + 1) z
  have him0 : (Complex.regularizedHGFun 0 {(u₀ : ℂ)} (z : ℝ)).im = 0 :=
    Complex.regularizedHGFun_zero_singleton_ofReal_im u₀ z
  have hre_div :
      (Complex.regularizedHGFun 0 {(u₀ : ℂ)} (z : ℂ) /
          Complex.regularizedHGFun 0 {(u₀ : ℂ) + 1} (z : ℂ)).re =
        (Complex.regularizedHGFun 0 {(u₀ : ℂ)} (z : ℝ)).re /
          (Complex.regularizedHGFun 0 {((u₀ + 1 : ℝ) : ℂ)} (z : ℝ)).re := by
    have h1 := Complex.re_add_im (Complex.regularizedHGFun 0 {(u₀ : ℂ)} (z : ℝ))
    have h2 := Complex.re_add_im (Complex.regularizedHGFun 0 {((u₀ + 1 : ℝ) : ℂ)} (z : ℝ))
    rw [him0, Complex.ofReal_zero, zero_mul, add_zero] at h1
    rw [him, Complex.ofReal_zero, zero_mul, add_zero] at h2
    have hcast : ((u₀ + 1 : ℝ) : ℂ) = (u₀ : ℂ) + 1 := by push_cast; rfl
    have hdivC : Complex.regularizedHGFun 0 {(u₀ : ℂ)} (z : ℂ) /
          Complex.regularizedHGFun 0 {(u₀ : ℂ) + 1} (z : ℂ) =
        (((Complex.regularizedHGFun 0 {(u₀ : ℂ)} (z : ℝ)).re /
          (Complex.regularizedHGFun 0 {((u₀ + 1 : ℝ) : ℂ)} (z : ℝ)).re : ℝ) : ℂ) := by
      conv_lhs => rw [← hcast, ← h1, ← h2]
      rw [Complex.ofReal_div]
    rw [hdivC, Complex.ofReal_re]
  rw [hre_div] at ht
  exact ht.congr fun n ↦ by rw [← hyp0F1RealGCF_convs_ofReal u₀ z n, Complex.ofReal_re]

/-! ### Example 1 (`main.tex:1597-1663`) -/

private lemma hyp0F1_one_eq_regularizedHGFun (z : ℂ) :
    Complex.regularizedHGFun 0 {1} z = hyp0F1 1 z := by
  have hc1 : ∀ k : ℕ, (1 : ℂ) ≠ -(k : ℂ) := fun k hk ↦ by
    have := congrArg Complex.re hk
    simp only [Complex.one_re, Complex.neg_re, Complex.natCast_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) k]
  simpa only [Complex.Gamma_one, one_mul] using gamma_mul_regularizedHGFun_eq_hyp0F1 hc1 z

private lemma hyp0F1_two_eq_regularizedHGFun (z : ℂ) :
    Complex.regularizedHGFun 0 {2} z = hyp0F1 2 z := by
  have hc2 : ∀ k : ℕ, (2 : ℂ) ≠ -(k : ℂ) := fun k hk ↦ by
    have := congrArg Complex.re hk
    simp only [Complex.re_ofNat, Complex.neg_re, Complex.natCast_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hgam2 : Complex.Gamma (2 : ℂ) = 1 := by
    rw [show (2 : ℂ) = 1 + 1 by ring, Complex.Gamma_add_one 1 one_ne_zero, Complex.Gamma_one,
      mul_one]
  simpa only [hgam2, one_mul] using gamma_mul_regularizedHGFun_eq_hyp0F1 hc2 z

/-- For any `z : ℂ` with `hyp0F1 2 z ≠ 0`, `1 + z / (2 + z / (3 + …))` converges to
`hyp0F1 1 z / hyp0F1 2 z`. -/
theorem tendsto_hyp0F1GCF_one_div_two {z : ℂ} (hne : hyp0F1 2 z ≠ 0) :
    Tendsto (hypergeometric0F1GCF 1 z).convs atTop (𝓝 (hyp0F1 1 z / hyp0F1 2 z)) := by
  have h1 := hyp0F1_one_eq_regularizedHGFun z
  have h2 := hyp0F1_two_eq_regularizedHGFun z
  have hne' : Complex.regularizedHGFun 0 {(1 : ℂ) + 1} z ≠ 0 := by
    rw [show (1 : ℂ) + 1 = 2 by ring, h2]; exact hne
  simpa only [h1, h2, show (1 : ℂ) + 1 = 2 by ring] using
    tendsto_hypergeometric0F1GCF_convs (u₀ := 1) (z := z) hne'

private lemma regularizedHGFun_two_one_re_pos :
    0 < (Complex.regularizedHGFun 0 {(2 : ℂ)} (1 : ℝ)).re := by
  have hs := Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re 2 1
  refine hasSum_lt (i := 0) (fun n ↦ ?_) ?_ hasSum_zero hs
  · have hg : 0 < Real.Gamma (2 + (n : ℝ)) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  · simp

private lemma regularizedHGFun_two_neg_one_re_pos :
    0 < (Complex.regularizedHGFun 0 {(2 : ℂ)} ((-1 : ℝ) : ℝ)).re := by
  have hs := Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re 2 (-1)
  let f : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n / ((n ! : ℝ) * Real.Gamma (2 + (n : ℝ)))
  have hpair_nonneg : ∀ k : ℕ, 0 ≤ f (2 * k) + f (2 * k + 1) := fun k ↦ by
    dsimp only [f]
    have h1 : (-1 : ℝ) ^ (2 * k) = 1 := by simp [pow_mul]
    have h2 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by simp [pow_add, pow_mul]
    have hg1 : Real.Gamma (2 + ((2 * k : ℕ) : ℝ)) = ((2 * k + 1)! : ℝ) := by
      rw [show (2 : ℝ) + ((2 * k : ℕ) : ℝ) = ((2 * k + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
        Real.Gamma_nat_eq_factorial]
    have hg2 : Real.Gamma (2 + ((2 * k + 1 : ℕ) : ℝ)) = ((2 * k + 2)! : ℝ) := by
      rw [show (2 : ℝ) + ((2 * k + 1 : ℕ) : ℝ) = ((2 * k + 2 : ℕ) : ℝ) + 1 by push_cast; ring,
        Real.Gamma_nat_eq_factorial]
    rw [h1, h2, hg1, hg2, neg_div, ← sub_eq_add_neg, sub_nonneg]
    have hle : ((2 * k)! : ℝ) * ((2 * k + 1)! : ℝ) ≤ ((2 * k + 1)! : ℝ) * ((2 * k + 2)! : ℝ) := by
      exact_mod_cast Nat.mul_le_mul
        (Nat.factorial_le (by omega)) (Nat.factorial_le (by omega))
    exact one_div_le_one_div_of_le (by positivity) hle
  have hhalf_le : ∀ K : ℕ, (1 / 2 : ℝ) ≤ ∑ n ∈ range (2 * (K + 1)), f n := fun K ↦ by
    induction K with
    | zero =>
      have hg3 : Real.Gamma (2 + (1 : ℝ)) = 2 := by
        rw [show (2 : ℝ) + (1 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
        norm_num
      simp only [zero_add, mul_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        f, Nat.cast_zero, add_zero, pow_zero, pow_one, Nat.factorial_zero,
        Nat.factorial_one, Nat.cast_one, one_mul, Real.Gamma_two, div_one, hg3]
      norm_num
    | succ k ih =>
      rw [show 2 * (k + 1 + 1) = 2 * (k + 1) + 2 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, add_assoc]
      linarith [hpair_nonneg (k + 1)]
  have hlim : Tendsto (fun K : ℕ ↦ ∑ n ∈ range (2 * (K + 1)), f n) atTop
      (𝓝 (Complex.regularizedHGFun 0 {(2 : ℂ)} (-1 : ℝ)).re) :=
    hs.tendsto_sum_nat.comp (tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun K hK ↦ by omega⟩)
  have hge : (1 / 2 : ℝ) ≤ (Complex.regularizedHGFun 0 {(2 : ℂ)} (-1 : ℝ)).re :=
    ge_of_tendsto hlim (Eventually.of_forall hhalf_le)
  linarith

private lemma hyp0F1_one_div_two_re_eq_srcfVal {z : ℝ} {s : ℤ} (hs : s = -1 ∨ s = 1)
    (hsz : (s : ℝ) = z) (hne : (Complex.regularizedHGFun 0 {(2 : ℂ)} z).re ≠ 0) :
    (hyp0F1 1 (z : ℂ) / hyp0F1 2 (z : ℂ)).re = srcfVal 1 (fun _ ↦ s) (fun k ↦ k + 2) := by
  have hsrcf : IsSRCFBase (fun _ ↦ s) (fun k ↦ k + 2) :=
    (isSRCFBase_def _ _).mpr fun k ↦ ⟨hs, by omega, by rcases hs with rfl | rfl <;> omega⟩
  have hgcf : srcfGCF 1 (fun _ ↦ s) (fun k ↦ k + 2) = hyp0F1RealGCF 1 z :=
    GenContFract.ext (by simp [hyp0F1RealGCF]) (Stream'.Seq.ext fun k ↦ by
      rw [srcfGCF_s_get?, hyp0F1RealGCF_s_get?, hsz]
      congr 2; push_cast; ring)
  have h1 := tendsto_hyp0F1RealGCF_convs (u₀ := 1) (z := z) (by
    simpa only [show ((1 + 1 : ℝ) : ℂ) = 2 by norm_num] using hne)
  have h2 := tendsto_srcfGCF_convs 1 hsrcf
  rw [hgcf] at h2
  have heq := tendsto_nhds_unique h1 h2
  have hf1 := hyp0F1_one_eq_regularizedHGFun (z : ℂ)
  have hf2 := hyp0F1_two_eq_regularizedHGFun (z : ℂ)
  have him2 : (hyp0F1 2 (z : ℂ)).im = 0 := by
    rw [← hf2]; simpa using Complex.regularizedHGFun_zero_singleton_ofReal_im 2 z
  have him1 : (hyp0F1 1 (z : ℂ)).im = 0 := by
    rw [← hf1]; simpa using Complex.regularizedHGFun_zero_singleton_ofReal_im 1 z
  have hdiv : (hyp0F1 1 (z : ℂ) / hyp0F1 2 (z : ℂ)).re =
      (hyp0F1 1 (z : ℂ)).re / (hyp0F1 2 (z : ℂ)).re := by
    have ha := Complex.re_add_im (hyp0F1 1 (z : ℂ))
    have hb := Complex.re_add_im (hyp0F1 2 (z : ℂ))
    rw [him1, Complex.ofReal_zero, zero_mul, add_zero] at ha
    rw [him2, Complex.ofReal_zero, zero_mul, add_zero] at hb
    conv_lhs => rw [← ha, ← hb]
    rw [← Complex.ofReal_div, Complex.ofReal_re]
  rw [hdiv]
  conv_lhs => rw [← hf1, ← hf2]
  simpa only [Complex.ofReal_one, show ((1 + 1 : ℝ) : ℂ) = 2 by norm_num] using heq

/-- **Section 7 Example 1 (`z = 1`)**: `₀F₁(1; 1) / ₀F₁(2; 1) = 1 + 1/2 + 1/3 + 1/4 + …`. -/
theorem example1_val_pos :
    (hyp0F1 1 1 / hyp0F1 2 1).re = srcfVal 1 (fun _ ↦ 1) (fun k ↦ k + 2) := by
  simpa only [Complex.ofReal_one] using
    hyp0F1_one_div_two_re_eq_srcfVal (Or.inr rfl) Int.cast_one regularizedHGFun_two_one_re_pos.ne'

/-- **Section 7 Example 1 (`z = -1`)**: `₀F₁(1; -1) / ₀F₁(2; -1) = 1 - 1/2 - 1/3 - 1/4 - …`. -/
theorem example1_val_neg :
    (hyp0F1 1 (-1) / hyp0F1 2 (-1)).re = srcfVal 1 (fun _ ↦ -1) (fun k ↦ k + 2) := by
  simpa only [Complex.ofReal_neg, Complex.ofReal_one] using
    hyp0F1_one_div_two_re_eq_srcfVal (Or.inl rfl) (by norm_num)
      regularizedHGFun_two_neg_one_re_pos.ne'

private lemma tendsto_nat_div_log_prod_of_even_ge {f : ℕ → ℕ}
    (hf1 : ∀ k : ℕ, 1 ≤ f k) (hfe : ∀ k : ℕ, k + 2 ≤ f (2 * k)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (∏ k ∈ Finset.range n, (f k : ℝ))) atTop (𝓝 0) := by
  have hP_ge1 : ∀ n : ℕ, (1 : ℝ) ≤ ∏ k ∈ range n, (f k : ℝ) := fun n ↦ by
    exact_mod_cast (Finset.one_le_prod fun k _ ↦ hf1 k : 1 ≤ ∏ k ∈ range n, f k)
  have hlog_nn : ∀ n : ℕ, 0 ≤ (n : ℝ) / Real.log (∏ k ∈ range n, (f k : ℝ)) := fun n ↦
    div_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (hP_ge1 n))
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  let M : ℕ := max 2 (Nat.ceil (Real.exp (5 / ε)))
  have hM2 : 2 ≤ M := le_max_left 2 _
  have hM_exp : Real.exp (5 / ε) ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
  have hlogM : 5 / ε ≤ Real.log (M : ℝ) := by
    rw [← Real.log_exp (5 / ε)]
    exact Real.log_le_log (Real.exp_pos _) hM_exp
  have hlogM_pos : 0 < Real.log (M : ℝ) := by
    have : (0 : ℝ) < 5 / ε := by positivity
    linarith
  refine ⟨4 * M + 4, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hlog_nn n)]
  let m : ℕ := n / 2
  have hm_ge : 2 * M + 2 ≤ m := by omega
  have hprod_split : (M : ℝ) ^ (m - M) ≤ ∏ k ∈ range n, (f k : ℝ) := by
    have hIco : M ^ (m - M) ≤ ∏ j ∈ Ico M m, f (2 * j) := by
      have hcard : M ^ (m - M) = ∏ _j ∈ Ico M m, M := by
        rw [Finset.prod_const, Nat.card_Ico]
      rw [hcard]
      exact Finset.prod_le_prod fun j hj ↦ by
        have hjM := (Finset.mem_Ico.mp hj).1
        exact (by omega : M ≤ j + 2).trans (hfe j)
    have hinj : (Ico M m).image (2 * ·) ⊆ range n := fun k hk ↦ by
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
      have := (mem_Ico.mp hj).2
      exact mem_range.mpr (by omega)
    have hprod_img : ∏ j ∈ Ico M m, f (2 * j) =
        ∏ k ∈ (Ico M m).image (2 * ·), f k := by
      rw [Finset.prod_image (fun x _ y _ hxy ↦ by omega)]
    have hnat : M ^ (m - M) ≤ ∏ k ∈ range n, f k :=
      hIco.trans (hprod_img ▸ Finset.prod_le_prod_of_subset_of_one_le hinj fun k _ _ ↦ hf1 k)
    exact_mod_cast hnat
  have hlog_low : ((m - M : ℕ) : ℝ) * Real.log (M : ℝ) ≤ Real.log (∏ k ∈ range n, (f k : ℝ)) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hprod_split
  have hlogP_pos : 0 < Real.log (∏ k ∈ range n, (f k : ℝ)) := by
    have hm1 : (1 : ℝ) ≤ ((m - M : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - M)
    nlinarith
  have hn_le : (n : ℝ) ≤ 4 * ((m - M : ℕ) : ℝ) := by
    have hnat : n ≤ 4 * (m - M) := by omega
    exact_mod_cast hnat
  have h45 : 4 / Real.log (M : ℝ) < ε := by
    have h1 : 4 < 5 := by norm_num
    have h2 : 5 ≤ Real.log (M : ℝ) * ε := (div_le_iff₀ hε).mp hlogM
    exact (div_lt_iff₀ hlogM_pos).mpr (by linarith)
  calc (n : ℝ) / Real.log (∏ k ∈ range n, (f k : ℝ))
      ≤ (4 * ((m - M : ℕ) : ℝ)) / (((m - M : ℕ) : ℝ) * Real.log (M : ℝ)) :=
        div_le_div₀ (by positivity) hn_le
          (mul_pos (by exact_mod_cast (by omega : 0 < m - M)) hlogM_pos) hlog_low
    _ = 4 / Real.log (M : ℝ) := by
        have hm0 : ((m - M : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : m - M ≠ 0)
        field_simp [hm0, hlogM_pos.ne']
    _ < ε := h45

private lemma tendsto_log_div_log_prod_zero {f : ℕ → ℕ}
    (hf1 : ∀ k : ℕ, 1 ≤ f k) (hbound : ∃ C : ℝ, ∀ n : ℕ, (f n : ℝ) ≤ C * ((n : ℝ) + 3))
    (hlim : Tendsto (fun n : ℕ ↦
      (n : ℝ) / Real.log (∏ k ∈ Finset.range n, (f k : ℝ))) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ Real.log (f n : ℝ) / Real.log (∏ k ∈ Finset.range n, (f k : ℝ)))
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hbound
  have hC0 : 0 ≤ C := by
    have h0 := hC 0
    have h0' : (1 : ℝ) ≤ (f 0 : ℝ) := by exact_mod_cast hf1 0
    nlinarith
  have h1 : Tendsto (fun n : ℕ ↦ ((C * ((n : ℝ) + 3)) / max (n : ℝ) 1) *
      ((n : ℝ) / Real.log (∏ k ∈ range n, (f k : ℝ)))) atTop (𝓝 ((C * 1) * 0)) := by
    have hrat : Tendsto (fun n : ℕ ↦ (C * ((n : ℝ) + 3)) / max (n : ℝ) 1) atTop (𝓝 (C * 1)) := by
      have h3 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (3 : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (3 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
      refine (h3.const_mul C).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [max_eq_left hn1]; field_simp [show (n : ℝ) ≠ 0 by linarith]
    exact hrat.mul hlim
  rw [mul_zero] at h1
  refine squeeze_zero' ?_ ?_ h1
  · refine Eventually.of_forall fun n ↦ ?_
    have hP1 : (1 : ℝ) ≤ ∏ k ∈ range n, (f k : ℝ) := by
      exact_mod_cast (Finset.one_le_prod fun k _ ↦ hf1 k : 1 ≤ ∏ k ∈ range n, f k)
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hf1 n)) (Real.log_nonneg hP1)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hP1 : (1 : ℝ) ≤ ∏ k ∈ range n, (f k : ℝ) := by
      exact_mod_cast (Finset.one_le_prod fun k _ ↦ hf1 k : 1 ≤ ∏ k ∈ range n, f k)
    have hlogP : 0 ≤ Real.log (∏ k ∈ range n, (f k : ℝ)) := Real.log_nonneg hP1
    have hlogf : Real.log (f n : ℝ) ≤ C * ((n : ℝ) + 3) := by
      have hfpos : (0 : ℝ) < (f n : ℝ) := Nat.cast_pos.mpr (hf1 n)
      exact ((Real.log_le_sub_one_of_pos hfpos).trans (by linarith)).trans (hC n)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [max_eq_left hn1]
    have hprod_eq : (C * ((n : ℝ) + 3) / (n : ℝ)) *
        ((n : ℝ) / Real.log (∏ k ∈ range n, (f k : ℝ))) =
        (C * ((n : ℝ) + 3)) / Real.log (∏ k ∈ range n, (f k : ℝ)) := by
      field_simp [show (n : ℝ) ≠ 0 by linarith]
    rw [hprod_eq]
    exact div_le_div_of_nonneg_right hlogf hlogP

/-- **Section 7 Example 1 irrationality exponent**: for any sequence `a : ℕ → ℤ` with
`a k ∈ {-1, 1}`, `TauCeti.irrationalityExponent (srcfVal 1 a (fun k ↦ k + 2)) = 2`. -/
theorem irrationalityExponent_example1 {a : ℕ → ℤ} (ha : ∀ k : ℕ, a k = -1 ∨ a k = 1) :
    TauCeti.irrationalityExponent (srcfVal 1 a (fun k ↦ k + 2)) = 2 := by
  let b : ℕ → ℕ := fun k ↦ k + 2
  have hsrcf : IsSRCF a b := by
    rw [isSRCF_def, isSRCFBase_def]
    refine ⟨fun k ↦ ⟨ha k, by simp [b], ?_⟩, fun N ↦ ⟨N + 1, by omega, ?_⟩⟩
    · have ha1 : -1 ≤ a (k + 1) := by rcases ha (k + 1) with h | h <;> omega
      dsimp only [b]; omega
    · have ha1 : -1 ≤ a (N + 2) := by rcases ha (N + 2) with h | h <;> omega
      dsimp only [b]; rw [show N + 1 + 1 = N + 2 from rfl]; omega
  have htail : IsTailNICF a b := (isTailNICF_def a b).mpr ⟨1, fun n hn ↦ by
    have ha1 : -1 ≤ a (n + 1) := by rcases ha (n + 1) with h | h <;> omega
    dsimp only [b]; exact ⟨by omega, by omega⟩⟩
  have hlim := tendsto_nat_div_log_prod_of_even_ge (f := b) (fun k ↦ by dsimp only [b]; omega)
    fun k ↦ by dsimp only [b]; omega
  have hlog := tendsto_log_div_log_prod_zero (f := b) (fun k ↦ by dsimp only [b]; omega)
    ⟨1, fun n ↦ by dsimp only [b]; push_cast; linarith⟩ hlim
  rw [irrationalityExponent_srcfVal_eq_prod_of_cor1 1 hsrcf
    ((isTh1Hyp_def a b).mpr (Or.inr (Or.inr (Or.inr htail)))) hlim]
  have hzero : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal (Real.log (b n : ℝ) / Real.log (∏ k ∈ range n, (b k : ℝ))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hlog
  rw [hzero.limsup_eq, add_zero]

/-! ### Example 2 (`main.tex:1665-1744`) -/

/-- Partial numerator sign sequence for Example 2: `1, -1, 1, -1, …`. -/
def ex2A (k : ℕ) : ℤ := if k % 2 = 0 then 1 else -1

/-- Partial denominator sequence for Example 2: `b, 2, 3b, 2, 5b, 2, …`. -/
def ex2B (b k : ℕ) : ℕ := if k % 2 = 0 then (k + 1) * b else 2

/-- Regular continued fraction partial quotients `[2b; 6b, 10b, 14b, …]` of `coth(1 / (2b))`. -/
def cothSeq (b k : ℕ) : ℕ := (4 * k + 6) * b

/-- Definitional formula for `ex2A`. -/
theorem ex2A_def (k : ℕ) : ex2A k = if k % 2 = 0 then 1 else -1 := by rfl

/-- Definitional formula for `ex2B`. -/
theorem ex2B_def (b k : ℕ) : ex2B b k = if k % 2 = 0 then (k + 1) * b else 2 := by rfl

/-- Definitional formula for `cothSeq`. -/
theorem cothSeq_def (b k : ℕ) : cothSeq b k = (4 * k + 6) * b := by rfl

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

private lemma cothSeq_convs_eq_mul_hyp0F1 {b : ℕ} (hb : 1 ≤ b) (n : ℕ) :
    (GenContFract.ofSeq (2 * b : ℤ) (cothSeq b)).convs n =
      4 * (b : ℝ) * (hyp0F1RealGCF (1 / 2) ((1 / (4 * (b : ℝ))) ^ 2)).convs n := by
  let g := hyp0F1RealGCF (1 / 2) ((1 / (4 * (b : ℝ))) ^ 2)
  have hbR : (4 * (b : ℝ)) ≠ 0 := by positivity
  have haux : ∀ k : ℕ,
      (4 * (b : ℝ)) ^ (k + 1) * (g.contsAux (k + 1)).a =
        (Real.contNum (2 * b : ℤ) (cothSeq b) k : ℝ) ∧
      (4 * (b : ℝ)) ^ k * (g.contsAux (k + 1)).b =
        (Real.contDen (cothSeq b) k : ℝ) := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | m
      · simp [g, hyp0F1RealGCF]; ring
      · have hrec := hyp0F1RealGCF_contsAux_recurrence (1 / 2) ((1 / (4 * (b : ℝ))) ^ 2) 0
        dsimp only [g]
        rw [hrec, GenContFract.first_contAux_eq_h_one, GenContFract.zeroth_contAux_eq_one_zero]
        simp only [zero_add, Real.contNum_one, Real.contDen_one, cothSeq_def, mul_zero]
        dsimp only [hyp0F1RealGCF]
        refine ⟨?_, ?_⟩ <;> [push_cast; push_cast] <;> field_simp [hbR] <;> ring
      · have hrec := hyp0F1RealGCF_contsAux_recurrence (1 / 2) ((1 / (4 * (b : ℝ))) ^ 2) (m + 1)
        have ih1 := ih (m + 1) (by omega); have ih0 := ih m (by omega)
        have ha : (4 * (b : ℝ)) ^ (m + 1 + 1 + 1) * (g.contsAux (m + 1 + 1 + 1)).a =
            ((4 * ((m + 1 : ℕ) : ℝ) + 6) * (b : ℝ)) *
                ((4 * (b : ℝ)) ^ (m + 1 + 1) * (g.contsAux (m + 1 + 1)).a) +
              (4 * (b : ℝ)) ^ (m + 1) * (g.contsAux (m + 1)).a := by
          have hrec' : g.contsAux (m + 1 + 2) =
              { a := (1 / 2 + ((m + 1 + 1 : ℕ) : ℝ)) * (g.contsAux (m + 1 + 1)).a +
                  (1 / (4 * (b : ℝ))) ^ 2 * (g.contsAux (m + 1)).a
                b := (1 / 2 + ((m + 1 + 1 : ℕ) : ℝ)) * (g.contsAux (m + 1 + 1)).b +
                  (1 / (4 * (b : ℝ))) ^ 2 * (g.contsAux (m + 1)).b } := hrec
          rw [show m + 1 + 1 + 1 = m + 1 + 2 from rfl, hrec']
          field_simp [hbR]; push_cast; ring
        have hb' : (4 * (b : ℝ)) ^ (m + 1 + 1) * (g.contsAux (m + 1 + 1 + 1)).b =
            ((4 * ((m + 1 : ℕ) : ℝ) + 6) * (b : ℝ)) *
                ((4 * (b : ℝ)) ^ (m + 1) * (g.contsAux (m + 1 + 1)).b) +
              (4 * (b : ℝ)) ^ m * (g.contsAux (m + 1)).b := by
          have hrec' : g.contsAux (m + 1 + 2) =
              { a := (1 / 2 + ((m + 1 + 1 : ℕ) : ℝ)) * (g.contsAux (m + 1 + 1)).a +
                  (1 / (4 * (b : ℝ))) ^ 2 * (g.contsAux (m + 1)).a
                b := (1 / 2 + ((m + 1 + 1 : ℕ) : ℝ)) * (g.contsAux (m + 1 + 1)).b +
                  (1 / (4 * (b : ℝ))) ^ 2 * (g.contsAux (m + 1)).b } := hrec
          rw [show m + 1 + 1 + 1 = m + 1 + 2 from rfl, hrec']
          field_simp [hbR]; push_cast; ring
        refine ⟨?_, ?_⟩
        · rw [ha, ih1.1, ih0.1, Real.contNum_add_two]; simp only [cothSeq_def]; push_cast; ring
        · rw [hb', ih1.2, ih0.2, Real.contDen_add_two]; simp only [cothSeq_def]; push_cast; ring
  obtain ⟨hP, hQ⟩ := haux n
  have hQ_pos : (Real.contDen (cothSeq b) n : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Real.contDen_pos (fun k ↦ by dsimp only [cothSeq]; nlinarith) n)).ne'
  rw [GenContFract.ofSeq_convs, GenContFract.conv_eq_num_div_den,
    GenContFract.num_eq_conts_a, GenContFract.den_eq_conts_b,
    GenContFract.nth_cont_eq_succ_nth_contAux, ← hP, ← hQ]
  change ((4 * (b : ℝ)) ^ (n + 1) * (g.contsAux (n + 1)).a) /
      ((4 * (b : ℝ)) ^ n * (g.contsAux (n + 1)).b) =
    4 * (b : ℝ) * ((g.contsAux (n + 1)).a / (g.contsAux (n + 1)).b)
  have hp0 : (4 * (b : ℝ)) ^ n ≠ 0 := pow_ne_zero n hbR
  field_simp [hp0]; rw [pow_succ]; ring

/-- **Hyperbolic cotangent continued fraction**: for every integer `b ≥ 1`,
`Real.ofContFract (2 * b) (cothSeq b) = (Real.tanh (1 / (2 * b)))⁻¹`. -/
theorem ofContFract_cothSeq_eq_inv_tanh {b : ℕ} (hb : 1 ≤ b) :
    Real.ofContFract (2 * b : ℤ) (cothSeq b) = (Real.tanh (1 / (2 * (b : ℝ))))⁻¹ := by
  have hcoth : ∀ k : ℕ, 1 ≤ cothSeq b k := fun k ↦ by dsimp only [cothSeq]; nlinarith
  have h1 := Real.tendsto_ofContFract_convs (2 * b : ℤ) hcoth
  let z : ℝ := (1 / (4 * (b : ℝ))) ^ 2
  let κ : ℝ := 1 / (2 * (b : ℝ))
  have hκ_pos : 0 < κ := by positivity
  have hz_eq : z = (κ / 2) ^ 2 := by dsimp only [z, κ]; ring
  have hpos_re : 0 < (Complex.regularizedHGFun 0 {((3 / 2 : ℝ) : ℂ)} (z : ℝ)).re := by
    have hs := Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re (3 / 2) z
    refine hasSum_lt (i := 0) (fun n ↦ ?_) ?_ hasSum_zero hs
    · have hg : 0 < Real.Gamma (3 / 2 + (n : ℝ)) := Real.Gamma_pos_of_pos (by positivity)
      have hz0 : 0 ≤ z := sq_nonneg _
      positivity
    · simpa using inv_pos.mpr (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 2))
  have h2 := (tendsto_hyp0F1RealGCF_convs (u₀ := 1 / 2) (z := z) (by
    simpa only [show (1 / 2 + 1 : ℝ) = 3 / 2 by norm_num] using hpos_re.ne')).const_mul
    (4 * (b : ℝ))
  have h2' := h2.congr fun n ↦ (cothSeq_convs_eq_mul_hyp0F1 hb n).symm
  have heq := tendsto_nhds_unique h1 h2'
  have hbes := Real.besselIRatio_neg_one_half κ
  rw [Real.besselIRatio_def, Real.besselIRatioDiv_def, ← hz_eq,
    show (-1 / 2 + 2 : ℝ) = 3 / 2 by norm_num, show (-1 / 2 + 1 : ℝ) = 1 / 2 by norm_num] at hbes
  have htanh_ne : Real.tanh κ ≠ 0 := (tanh_pos_of_pos hκ_pos).ne'
  have hR12_ne : (Complex.regularizedHGFun 0 {((1 / 2 : ℝ) : ℂ)} (z : ℝ)).re ≠ 0 := by
    have hs := Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re (1 / 2) z
    refine (hasSum_lt (i := 0) (fun n ↦ ?_) ?_ hasSum_zero hs).ne'
    · have hg : 0 < Real.Gamma (1 / 2 + (n : ℝ)) := Real.Gamma_pos_of_pos (by positivity)
      have hz0 : 0 ≤ z := sq_nonneg _
      positivity
    · simpa using inv_pos.mpr (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2))
  have hcalc : (4 * (b : ℝ)) *
      ((Complex.regularizedHGFun 0 {((1 / 2 : ℝ) : ℂ)} (z : ℝ)).re /
        (Complex.regularizedHGFun 0 {((1 / 2 + 1 : ℝ) : ℂ)} (z : ℝ)).re) =
      (Real.tanh κ)⁻¹ := by
    rw [show (1 / 2 + 1 : ℝ) = 3 / 2 by norm_num, ← hbes]
    dsimp only [κ]
    field_simp [hpos_re.ne', hR12_ne, show (b : ℝ) ≠ 0 by positivity]
    norm_num
  exact heq.trans hcalc

private lemma exp_two_mul_eq_coth_mobius (κ : ℝ) (hκ : 0 < κ) :
    ((Real.tanh κ)⁻¹ + 1) / ((Real.tanh κ)⁻¹ - 1) = Real.exp (2 * κ) := by
  have ht_pos : 0 < Real.tanh κ := tanh_pos_of_pos hκ
  have ht_lt1 : Real.tanh κ < 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos κ)]
    exact Real.sinh_lt_cosh κ
  have ht_ne : Real.tanh κ ≠ 0 := ht_pos.ne'
  have h1mt : 1 - Real.tanh κ ≠ 0 := sub_ne_zero.mpr ht_lt1.ne'
  have hcoth_ne : (Real.tanh κ)⁻¹ - 1 ≠ 0 := fun h0 ↦ by
    have : Real.tanh κ = 1 := by
      have := congrArg (· + 1) h0; simp only [sub_add_cancel, zero_add] at this
      simpa using congrArg Inv.inv this
    linarith
  have hcos_ne : Real.cosh κ ≠ 0 := (Real.cosh_pos κ).ne'
  have hden_exp : Real.exp κ + Real.exp (-κ) ≠ 0 := by positivity
  calc ((Real.tanh κ)⁻¹ + 1) / ((Real.tanh κ)⁻¹ - 1)
      = (1 + Real.tanh κ) / (1 - Real.tanh κ) := by field_simp [ht_ne, h1mt, hcoth_ne]
    _ = ((Real.exp κ + Real.exp (-κ)) + (Real.exp κ - Real.exp (-κ))) /
          ((Real.exp κ + Real.exp (-κ)) - (Real.exp κ - Real.exp (-κ))) := by
        rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
        field_simp [hden_exp]
    _ = (2 * Real.exp κ) / (2 * Real.exp (-κ)) := by congr 1 <;> ring
    _ = Real.exp (2 * κ) := by
        rw [mul_div_mul_left _ _ two_ne_zero, Real.exp_neg, div_inv_eq_mul, ← Real.exp_add,
          two_mul]

private lemma ex2_continuants_eq_coth_sum_sub (b : ℕ) :
    (∀ k : ℕ,
      2 * srcfNum 1 ex2A (ex2B b) (2 * k + 1) =
        srcfNum 1 ex2A (ex2B b) (2 * k + 2) + srcfNum 1 ex2A (ex2B b) (2 * k) ∧
      2 * srcfDen ex2A (ex2B b) (2 * k + 1) =
        srcfDen ex2A (ex2B b) (2 * k + 2) + srcfDen ex2A (ex2B b) (2 * k)) ∧
    (∀ k : ℕ,
      srcfNum 1 ex2A (ex2B b) (2 * k + 2) =
        Real.contNum (2 * b : ℤ) (cothSeq b) k + (Real.contDen (cothSeq b) k : ℤ) ∧
      srcfDen ex2A (ex2B b) (2 * k + 2) =
        Real.contNum (2 * b : ℤ) (cothSeq b) k - (Real.contDen (cothSeq b) k : ℤ)) := by
  have heven_step : ∀ {S : ℕ → ℤ},
      S 2 = 2 * S 1 - S 0 →
      (∀ k : ℕ, S (2 * k + 4) = 2 * S (2 * k + 3) - S (2 * k + 2)) →
      (∀ k : ℕ, S (2 * k + 3) = ((2 * k + 3 : ℕ) : ℤ) * (b : ℤ) * S (2 * k + 2) + S (2 * k + 1)) →
      (∀ k : ℕ, 2 * S (2 * k + 1) = S (2 * k + 2) + S (2 * k)) ∧
        (∀ k : ℕ, S (2 * k + 4) = (cothSeq b k : ℤ) * S (2 * k + 2) + S (2 * k)) := by
    intro S hS2 hSev hSod
    have h2 : ∀ k : ℕ, 2 * S (2 * k + 1) = S (2 * k + 2) + S (2 * k) := fun k ↦ by
      cases k with
      | zero => simp only [Nat.mul_zero, Nat.zero_add]; linarith [hS2]
      | succ j =>
        rw [show 2 * (j + 1) + 1 = 2 * j + 3 by omega,
          show 2 * (j + 1) + 2 = 2 * j + 4 by omega, show 2 * (j + 1) = 2 * j + 2 by omega]
        linarith [hSev j]
    refine ⟨h2, fun k ↦ ?_⟩
    have h3 := hSod k
    have h4 := hSev k
    have h1 := h2 k
    have hc : (cothSeq b k : ℤ) = 2 * ((2 * k + 3 : ℕ) : ℤ) * (b : ℤ) := by
      dsimp only [cothSeq]; push_cast; ring
    rw [hc]; linear_combination h4 + 2 * h3 + h1
  have hp_rec := heven_step (S := srcfNum 1 ex2A (ex2B b))
    (by simp [srcfNum_add_two, ex2B_def, ex2A_def]; ring)
    (fun k ↦ by
      have h := srcfNum_add_two 1 ex2A (ex2B b) (2 * k + 2)
      rw [show 2 * k + 2 + 2 = 2 * k + 4 by omega,
        show 2 * k + 2 + 1 = 2 * k + 3 by omega] at h
      have hb_eq : ex2B b (2 * k + 3) = 2 := by simp [ex2B_def, Nat.add_mod]
      have ha_eq : ex2A (2 * k + 3) = -1 := by simp [ex2A_def, Nat.add_mod]
      rw [hb_eq, ha_eq] at h; push_cast at h; linarith)
    (fun k ↦ by
      have h := srcfNum_add_two 1 ex2A (ex2B b) (2 * k + 1)
      have hb_eq : ex2B b (2 * k + 2) = (2 * k + 3) * b := by
        simp [ex2B_def, show (2 * k + 2) % 2 = 0 by omega]
      have ha_eq : ex2A (2 * k + 2) = 1 := by
        simp [ex2A_def, show (2 * k + 2) % 2 = 0 by omega]
      rw [hb_eq, ha_eq] at h; exact h.trans (by push_cast; ring))
  have hq_rec := heven_step (S := srcfDen ex2A (ex2B b))
    (by simp [srcfDen_add_two, ex2B_def, ex2A_def]; ring)
    (fun k ↦ by
      have h := srcfDen_add_two ex2A (ex2B b) (2 * k + 2)
      rw [show 2 * k + 2 + 2 = 2 * k + 4 by omega,
        show 2 * k + 2 + 1 = 2 * k + 3 by omega] at h
      have hb_eq : ex2B b (2 * k + 3) = 2 := by simp [ex2B_def, Nat.add_mod]
      have ha_eq : ex2A (2 * k + 3) = -1 := by simp [ex2A_def, Nat.add_mod]
      rw [hb_eq, ha_eq] at h; push_cast at h; linarith)
    (fun k ↦ by
      have h := srcfDen_add_two ex2A (ex2B b) (2 * k + 1)
      have hb_eq : ex2B b (2 * k + 2) = (2 * k + 3) * b := by
        simp [ex2B_def, show (2 * k + 2) % 2 = 0 by omega]
      have ha_eq : ex2A (2 * k + 2) = 1 := by
        simp [ex2A_def, show (2 * k + 2) % 2 = 0 by omega]
      rw [hb_eq, ha_eq] at h; exact h.trans (by push_cast; ring))
  refine ⟨fun k ↦ ⟨hp_rec.1 k, hq_rec.1 k⟩, fun k ↦ ?_⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | j
    · refine ⟨?_, ?_⟩
      · simp [srcfNum_add_two, ex2A_def, ex2B_def]; ring
      · simp [srcfDen_add_two, ex2A_def, ex2B_def]; ring
    · refine ⟨?_, ?_⟩
      · have hp4 := hp_rec.2 0
        have hp2 : srcfNum 1 ex2A (ex2B b) 2 = 2 * (b : ℤ) + 1 := by
          simp [srcfNum_add_two, ex2A_def, ex2B_def]; ring
        rw [show 2 * 1 + 2 = 4 by norm_num, hp4, hp2]
        simp [Real.contNum_one, Real.contDen_one, cothSeq_def]; ring
      · have hq4 := hq_rec.2 0
        have hq2 : srcfDen ex2A (ex2B b) 2 = 2 * (b : ℤ) - 1 := by
          simp [srcfDen_add_two, ex2A_def, ex2B_def]; ring
        rw [show 2 * 1 + 2 = 4 by norm_num, hq4, hq2]
        simp [Real.contNum_one, Real.contDen_one, cothSeq_def]; ring
    · have ih1 := ih (j + 1) (by omega); have ih0 := ih j (by omega)
      have hp_step := hp_rec.2 (j + 1); have hq_step := hq_rec.2 (j + 1)
      rw [show 2 * (j + 1 + 1) + 2 = 2 * (j + 1) + 4 by omega, Real.contNum_add_two,
        Real.contDen_add_two]
      refine ⟨?_, ?_⟩
      · rw [hp_step, ih1.1, show 2 * (j + 1) = 2 * j + 2 by omega, ih0.1]; push_cast; ring
      · rw [hq_step, ih1.2, show 2 * (j + 1) = 2 * j + 2 by omega, ih0.2]; push_cast; ring

/-- **Section 7 Example 2 (`(\ref{ExpCF})`, `main.tex:1665-1707`)**: for every integer `b ≥ 1`,
the generalized continued fraction `1 + 1/b - 1/2 + 1/(3b) - 1/2 + 1/(5b) - 1/2 + …` converges
to `Real.exp (1 / b)`. -/
theorem tendsto_ex2_convs_exp_one_div {b : ℕ} (hb : 1 ≤ b) :
    Tendsto (srcfGCF 1 ex2A (ex2B b)).convs atTop (𝓝 (Real.exp (1 / (b : ℝ)))) := by
  have hbZ : (1 : ℤ) ≤ b := by exact_mod_cast hb
  obtain ⟨hodd, heven⟩ := ex2_continuants_eq_coth_sum_sub b
  have hcoth : ∀ k : ℕ, 1 ≤ cothSeq b k := fun k ↦ by dsimp only [cothSeq]; nlinarith
  have hQ_pos : ∀ k : ℕ, (0 : ℝ) < (Real.contDen (cothSeq b) k : ℝ) := fun k ↦
    Nat.cast_pos.mpr (Real.contDen_pos hcoth k)
  have hsub_pos : ∀ k : ℕ,
      1 ≤ Real.contNum (2 * b : ℤ) (cothSeq b) k - (Real.contDen (cothSeq b) k : ℤ) := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | j
      · simp; omega
      · simp [Real.contNum_one, Real.contDen_one, cothSeq_def]; nlinarith
      · rw [Real.contNum_add_two, Real.contDen_add_two]
        have ih1 := ih (j + 1) (by omega); have ih0 := ih j (by omega)
        have hc : (1 : ℤ) ≤ (cothSeq b (j + 1) : ℤ) := by exact_mod_cast hcoth (j + 1)
        push_cast; nlinarith
  have hq_pos : ∀ n : ℕ, 1 ≤ srcfDen ex2A (ex2B b) n := fun n ↦ by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rcases k with _ | j
      · simp
      · rw [show 2 * (j + 1) = 2 * j + 2 by omega, (heven j).2]; exact hsub_pos j
    · have ho := (hodd k).2
      have hge0 : 1 ≤ srcfDen ex2A (ex2B b) (2 * k) := by
        cases k with
        | zero => simp
        | succ j => rw [show 2 * (j + 1) = 2 * j + 2 by omega, (heven j).2]; exact hsub_pos j
      have hge2 : 1 ≤ srcfDen ex2A (ex2B b) (2 * k + 2) := by
        rw [(heven k).2]; exact hsub_pos k
      omega
  let u : ℝ := Real.ofContFract (2 * b : ℤ) (cothSeq b)
  have hu_eq : u = (Real.tanh (1 / (2 * (b : ℝ))))⁻¹ := ofContFract_cothSeq_eq_inv_tanh hb
  have hκ_pos : (0 : ℝ) < 1 / (2 * (b : ℝ)) := by positivity
  have ht_lt1 : Real.tanh (1 / (2 * (b : ℝ))) < 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos _)]
    exact Real.sinh_lt_cosh _
  have hu_gt1 : 1 < u := by
    rw [hu_eq]
    exact (one_lt_inv₀ (tanh_pos_of_pos hκ_pos)).mpr ht_lt1
  have hu_sub_ne : u - 1 ≠ 0 := by linarith
  have hL_eq : (u + 1) / (u - 1) = Real.exp (1 / (b : ℝ)) := by
    rw [hu_eq, exp_two_mul_eq_coth_mobius _ hκ_pos]
    congr 1; ring
  have ht_r := Real.tendsto_ofContFract_convs (2 * b : ℤ) hcoth
  have hev_tend : Tendsto (fun k : ℕ ↦ (srcfGCF 1 ex2A (ex2B b)).convs (2 * k + 2)) atTop
      (𝓝 (Real.exp (1 / (b : ℝ)))) := by
    rw [← hL_eq]
    have ht_quot : Tendsto (fun k : ℕ ↦
        ((GenContFract.ofSeq (2 * b : ℤ) (cothSeq b)).convs k + 1) /
          ((GenContFract.ofSeq (2 * b : ℤ) (cothSeq b)).convs k - 1))
        atTop (𝓝 ((u + 1) / (u - 1))) :=
      (ht_r.add_const 1).div (ht_r.sub_const 1) hu_sub_ne
    refine ht_quot.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with k _
    rw [GenContFract.ofSeq_convs, srcfGCF_convs, (heven k).1, (heven k).2]
    have hQk := (hQ_pos k).ne'
    have hsub_k : (Real.contNum (2 * b : ℤ) (cothSeq b) k : ℝ) -
        (Real.contDen (cothSeq b) k : ℝ) ≠ 0 := by
      have h1_le : (1 : ℝ) ≤ (Real.contNum (2 * b : ℤ) (cothSeq b) k : ℝ) -
          (Real.contDen (cothSeq b) k : ℝ) := by exact_mod_cast hsub_pos k
      linarith
    push_cast; field_simp [hQk, hsub_k]
  have hev_zero : Tendsto (fun k : ℕ ↦ (srcfGCF 1 ex2A (ex2B b)).convs (2 * k)) atTop
      (𝓝 (Real.exp (1 / (b : ℝ)))) :=
    (tendsto_add_atTop_iff_nat 1).mp (by
      simpa only [show ∀ k : ℕ, 2 * (k + 1) = 2 * k + 2 by intro; omega] using hev_tend)
  change Tendsto (fun n : ℕ ↦ (srcfGCF 1 ex2A (ex2B b)).convs n) atTop
    (𝓝 (Real.exp (1 / (b : ℝ))))
  rw [Metric.tendsto_atTop] at hev_zero ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := hev_zero ε hε
  refine ⟨2 * K + 1, fun n hn ↦ ?_⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact hK k (by omega)
  · have hq0 : (0 : ℝ) < (srcfDen ex2A (ex2B b) (2 * k) : ℝ) := by
      exact_mod_cast (by have := hq_pos (2 * k); omega : (0 : ℤ) < _)
    have hq2 : (0 : ℝ) < (srcfDen ex2A (ex2B b) (2 * k + 2) : ℝ) := by
      exact_mod_cast (by have := hq_pos (2 * k + 2); omega : (0 : ℤ) < _)
    have hq1_ne : (srcfDen ex2A (ex2B b) (2 * k + 1) : ℝ) ≠ 0 := by
      exact_mod_cast (by have := hq_pos (2 * k + 1); omega : _ ≠ (0 : ℤ))
    have hconv : (srcfGCF 1 ex2A (ex2B b)).convs (2 * k + 1) - Real.exp (1 / (b : ℝ)) =
        ((srcfDen ex2A (ex2B b) (2 * k + 2) : ℝ) *
            ((srcfGCF 1 ex2A (ex2B b)).convs (2 * k + 2) - Real.exp (1 / (b : ℝ))) +
          (srcfDen ex2A (ex2B b) (2 * k) : ℝ) *
            ((srcfGCF 1 ex2A (ex2B b)).convs (2 * k) - Real.exp (1 / (b : ℝ)))) /
          ((srcfDen ex2A (ex2B b) (2 * k + 2) : ℝ) +
            (srcfDen ex2A (ex2B b) (2 * k) : ℝ)) := by
      rw [srcfGCF_convs, srcfGCF_convs, srcfGCF_convs]
      have hp1 : (2 : ℝ) * (srcfNum 1 ex2A (ex2B b) (2 * k + 1) : ℝ) =
          (srcfNum 1 ex2A (ex2B b) (2 * k + 2) : ℝ) + (srcfNum 1 ex2A (ex2B b) (2 * k) : ℝ) := by
        exact_mod_cast (hodd k).1
      have hq1 : (2 : ℝ) * (srcfDen ex2A (ex2B b) (2 * k + 1) : ℝ) =
          (srcfDen ex2A (ex2B b) (2 * k + 2) : ℝ) + (srcfDen ex2A (ex2B b) (2 * k) : ℝ) := by
        exact_mod_cast (hodd k).2
      have hsum_ne : (srcfDen ex2A (ex2B b) (2 * k + 2) : ℝ) +
          (srcfDen ex2A (ex2B b) (2 * k) : ℝ) ≠ 0 := by linarith
      field_simp [hq0.ne', hq2.ne', hq1_ne, hsum_ne]
      linear_combination (srcfDen ex2A (ex2B b) (2 * k + 1) : ℝ) * hp1 -
        (srcfNum 1 ex2A (ex2B b) (2 * k + 1) : ℝ) * hq1
    have hk_ge : K ≤ k := by omega
    have d1 := hK (k + 1) (by omega)
    have d0 := hK k hk_ge
    rw [show 2 * (k + 1) = 2 * k + 2 by omega] at d1
    rw [Real.dist_eq] at d0 d1 ⊢
    rw [hconv, abs_div, abs_of_pos (add_pos hq2 hq0)]
    have hnum_lt : |(srcfDen ex2A (ex2B b) (2 * k + 2) : ℝ) *
          ((srcfGCF 1 ex2A (ex2B b)).convs (2 * k + 2) - Real.exp (1 / (b : ℝ))) +
        (srcfDen ex2A (ex2B b) (2 * k) : ℝ) *
          ((srcfGCF 1 ex2A (ex2B b)).convs (2 * k) - Real.exp (1 / (b : ℝ)))| <
        ((srcfDen ex2A (ex2B b) (2 * k + 2) : ℝ) +
          (srcfDen ex2A (ex2B b) (2 * k) : ℝ)) * ε := by
      calc _ ≤ |(srcfDen ex2A (ex2B b) (2 * k + 2) : ℝ) *
              ((srcfGCF 1 ex2A (ex2B b)).convs (2 * k + 2) - Real.exp (1 / (b : ℝ)))| +
            |(srcfDen ex2A (ex2B b) (2 * k) : ℝ) *
              ((srcfGCF 1 ex2A (ex2B b)).convs (2 * k) - Real.exp (1 / (b : ℝ)))| := abs_add_le _ _
        _ = (srcfDen ex2A (ex2B b) (2 * k + 2) : ℝ) *
              |(srcfGCF 1 ex2A (ex2B b)).convs (2 * k + 2) - Real.exp (1 / (b : ℝ))| +
            (srcfDen ex2A (ex2B b) (2 * k) : ℝ) *
              |(srcfGCF 1 ex2A (ex2B b)).convs (2 * k) - Real.exp (1 / (b : ℝ))| := by
              rw [abs_mul, abs_mul, abs_of_pos hq2, abs_of_pos hq0]
        _ < (srcfDen ex2A (ex2B b) (2 * k + 2) : ℝ) * ε +
              (srcfDen ex2A (ex2B b) (2 * k) : ℝ) * ε :=
              add_lt_add (mul_lt_mul_of_pos_left d1 hq2) (mul_lt_mul_of_pos_left d0 hq0)
        _ = ((srcfDen ex2A (ex2B b) (2 * k + 2) : ℝ) +
              (srcfDen ex2A (ex2B b) (2 * k) : ℝ)) * ε := by ring
    exact (div_lt_iff₀ (add_pos hq2 hq0)).mpr (by linarith)

/-- **Case-1 boundary counterexample for Example 2 (`main.tex:1708`)**: at `b = 1` (and
whenever `a 1 = -1` at `b = 1`), `b₁ + a₂ = 1 - 1 = 0 < 1` violates `(\ref{Int2})` (`IsSRCFBase`)
at `k = 0`. -/
theorem not_isSRCFBase_ex2_one : ¬ IsSRCFBase ex2A (ex2B 1) := by
  intro h
  have h0 := (h.one_le_add 0)
  simp [ex2B_def, ex2A_def] at h0

private lemma isSRCF_ex2B_shift_two {b : ℕ} (hb : 1 ≤ b) {a : ℕ → ℤ}
    (ha : ∀ k : ℕ, a k = -1 ∨ a k = 1) :
    IsSRCF (fun k ↦ a (k + 2)) (fun k ↦ ex2B b (k + 2)) ∧
      HasBoundedTwoRuns (fun k ↦ ex2B b (k + 2)) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (∏ k ∈ range n, ((ex2B b (k + 2) : ℕ) : ℝ)))
        atTop (𝓝 0) ∧
      TauCeti.irrationalityExponent
        (srcfVal 2 (fun k ↦ a (k + 2)) (fun k ↦ ex2B b (k + 2))) = 2 := by
  let a' := fun k ↦ a (k + 2)
  let b' := fun k ↦ ex2B b (k + 2)
  have hb'_2 : ∀ k : ℕ, 2 ≤ b' k := fun k ↦ by
    dsimp only [b', ex2B]; split_ifs with h
    · have : 3 ≤ k + 3 := by omega
      nlinarith
    · exact le_rfl
  have hb'_even : ∀ j : ℕ, (2 * j + 3) * b = b' (2 * j) ∧ 3 ≤ b' (2 * j) := fun j ↦ by
    have hmod : (2 * j + 2) % 2 = 0 := by omega
    have heq : b' (2 * j) = (2 * j + 3) * b := by simp only [b', ex2B_def, hmod, ↓reduceIte]
    exact ⟨heq.symm, by rw [heq]; nlinarith⟩
  have hsrcf' : IsSRCF a' b' := by
    rw [isSRCF_def, isSRCFBase_def]
    refine ⟨fun k ↦ ⟨ha (k + 2), by have := hb'_2 k; omega, ?_⟩, fun N ↦ ⟨2 * N, by omega, ?_⟩⟩
    · have ha1 : -1 ≤ a' (k + 1) := by
        dsimp only [a']; rcases ha (k + 1 + 2) with h | h <;> omega
      have hbk : (2 : ℤ) ≤ (b' k : ℤ) := by exact_mod_cast hb'_2 k
      omega
    · have ha1 : -1 ≤ a' (2 * N + 1) := by
        dsimp only [a']; rcases ha (2 * N + 1 + 2) with h | h <;> omega
      have hbN : (3 : ℤ) ≤ (b' (2 * N) : ℤ) := by exact_mod_cast (hb'_even N).2
      omega
  have hB' : HasBoundedTwoRuns b' :=
    (hasBoundedTwoRuns_def b').mpr ⟨⟨0, fun n _ ↦ hb'_2 n⟩, ⟨2, fun m ↦ by
      rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
      · exact ⟨0, by decide, by rw [Nat.add_zero]; have := (hb'_even j).2; omega⟩
      · exact ⟨1, by decide, by
          rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega]
          have := (hb'_even (j + 1)).2; omega⟩⟩⟩
  have hlim := tendsto_nat_div_log_prod_of_even_ge (f := b') (fun k ↦ by have := hb'_2 k; omega)
    fun k ↦ by have h := (hb'_even k).1; nlinarith
  have hlog := tendsto_log_div_log_prod_zero (f := b') (fun k ↦ by have := hb'_2 k; omega)
    ⟨(b : ℝ), fun n ↦ by
      dsimp only [b', ex2B]; split_ifs
      · push_cast; linarith
      · have : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
        push_cast; nlinarith⟩ hlim
  have hmu : TauCeti.irrationalityExponent (srcfVal 2 a' b') = 2 := by
    rw [irrationalityExponent_srcfVal_eq_prod_of_cor1 2 hsrcf'
      ((isTh1Hyp_def a' b').mpr (Or.inr (Or.inl hB'))) hlim]
    have hzero : Tendsto (fun n : ℕ ↦
        ENNReal.ofReal (Real.log (b' n : ℝ) / Real.log (∏ k ∈ range n, (b' k : ℝ))))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hlog
    rw [hzero.limsup_eq, add_zero]
  exact ⟨hsrcf', hB', hlim, hmu⟩

private lemma mobius_shift_two_srcfGCF {b : ℕ} (hb : 1 ≤ b) {a : ℕ → ℤ}
    (ha : ∀ k : ℕ, a k = -1 ∨ a k = 1) :
    let v := srcfVal 2 (fun k ↦ a (k + 2)) (fun k ↦ ex2B b (k + 2))
    (b : ℝ) * v + (a 1 : ℝ) ≠ 0 ∧
      Tendsto (srcfGCF 1 a (ex2B b)).convs atTop
        (𝓝 ((((b : ℝ) + (a 0 : ℝ)) * v + (a 1 : ℝ)) / ((b : ℝ) * v + (a 1 : ℝ)))) ∧
      TauCeti.irrationalityExponent
        ((((b : ℝ) + (a 0 : ℝ)) * v + (a 1 : ℝ)) / ((b : ℝ) * v + (a 1 : ℝ))) = 2 := by
  let a' := fun k ↦ a (k + 2)
  let b' := fun k ↦ ex2B b (k + 2)
  obtain ⟨hsrcf', _, _, hmu⟩ := isSRCF_ex2B_shift_two hb ha
  set v : ℝ := srcfVal 2 a' b'
  have hv_irr : Irrational v := irrational_srcfVal 2 hsrcf'
  have hden_ne : (b : ℝ) * v + (a 1 : ℝ) ≠ 0 := fun h0 ↦ by
    apply hv_irr
    refine ⟨-((a 1 : ℚ) / (b : ℚ)), ?_⟩
    have hb0 : (b : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hb0]; linarith
  have hw := tendsto_srcfGCF_convs 2 hsrcf'.base
  have hw_eq : ∀ n : ℕ,
      (srcfGCF 2 a' b').convs n =
        (srcfNum 2 a' b' n : ℝ) / (srcfDen a' b' n : ℝ) := fun n ↦ srcfGCF_convs 2 a' b' n
  have hdet_mat : ((b : ℚ) + (a 0 : ℚ)) * (a 1 : ℚ) - (a 1 : ℚ) * (b : ℚ) ≠ 0 := by
    have ha01 : (a 0 : ℚ) * (a 1 : ℚ) ≠ 0 := mul_ne_zero
      (by rcases ha 0 with h | h <;> simp [h]) (by rcases ha 1 with h | h <;> simp [h])
    ring_nf; exact ha01
  have hmu_mob := TauCeti.irrationalityExponent_mul_add_div_mul_add (ξ := v)
    (a := (b : ℚ) + (a 0 : ℚ)) (b := (a 1 : ℚ)) (c := (b : ℚ)) (d := (a 1 : ℚ)) hdet_mat
  have hmu_eq : TauCeti.irrationalityExponent
      ((((b : ℝ) + (a 0 : ℝ)) * v + (a 1 : ℝ)) / ((b : ℝ) * v + (a 1 : ℝ))) = 2 := by
    simpa [← hmu] using hmu_mob
  have hrel : ∀ n : ℕ,
      srcfNum 1 a (ex2B b) (n + 2) =
        ((b : ℤ) + a 0) * srcfNum 2 a' b' n + a 1 * srcfDen a' b' n ∧
      srcfDen a (ex2B b) (n + 2) =
        (b : ℤ) * srcfNum 2 a' b' n + a 1 * srcfDen a' b' n := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | k
      · have hb0 : ex2B b 0 = b := by simp [ex2B_def]
        have hb1 : ex2B b 1 = 2 := by simp [ex2B_def]
        rw [show (0 + 2 : ℕ) = 2 from rfl, srcfNum_add_two, srcfDen_add_two]
        simp only [Nat.zero_add, srcfNum_one, srcfNum_zero, srcfDen_one, srcfDen_zero, hb0, hb1]
        push_cast; refine ⟨by ring, by ring⟩
      · have hb0 : ex2B b 0 = b := by simp [ex2B_def]
        have hb1 : ex2B b 1 = 2 := by simp [ex2B_def]
        have hb2 : ex2B b 2 = b' 0 := rfl
        have ha2 : a 2 = a' 0 := rfl
        rw [show (1 + 2 : ℕ) = 3 from rfl, srcfNum_add_two, srcfDen_add_two,
          srcfNum_add_two, srcfDen_add_two]
        simp only [Nat.zero_add, srcfNum_one, srcfNum_zero, srcfDen_one, srcfDen_zero,
          hb0, hb1, hb2, ha2]
        push_cast; refine ⟨by ring, by ring⟩
      · have ih1 := ih (k + 1) (by omega); have ih0 := ih k (by omega)
        rw [show k + 2 + 2 = (k + 2) + 2 by omega]
        rw [srcfNum_add_two 1 a (ex2B b), srcfDen_add_two a (ex2B b),
          srcfNum_add_two 2 a' b', srcfDen_add_two a' b']
        have ha_eq : a (k + 3) = a' (k + 1) := by dsimp only [a']
        have hb_eq : ex2B b (k + 3) = b' (k + 1) := by dsimp only [b']
        rw [ha_eq, hb_eq, show k + 2 + 1 = k + 1 + 2 by omega, ih1.1, ih1.2, ih0.1, ih0.2]
        refine ⟨by ring, by ring⟩
  have hden_ev : ∀ᶠ n : ℕ in atTop,
      (b : ℝ) * (srcfGCF 2 a' b').convs n + (a 1 : ℝ) ≠ 0 :=
    ((hw.const_mul (b : ℝ)).add_const (a 1 : ℝ)).eventually_ne hden_ne
  have ht_mob : Tendsto (fun n : ℕ ↦
      ((((b : ℝ) + (a 0 : ℝ)) * (srcfGCF 2 a' b').convs n + (a 1 : ℝ)) /
        ((b : ℝ) * (srcfGCF 2 a' b').convs n + (a 1 : ℝ)))) atTop
      (𝓝 ((((b : ℝ) + (a 0 : ℝ)) * v + (a 1 : ℝ)) / ((b : ℝ) * v + (a 1 : ℝ)))) :=
    (((hw.const_mul ((b : ℝ) + (a 0 : ℝ))).add_const (a 1 : ℝ)).div
      ((hw.const_mul (b : ℝ)).add_const (a 1 : ℝ)) hden_ne)
  have ht_shift : Tendsto (fun n : ℕ ↦ (srcfGCF 1 a (ex2B b)).convs (n + 2)) atTop
      (𝓝 ((((b : ℝ) + (a 0 : ℝ)) * v + (a 1 : ℝ)) / ((b : ℝ) * v + (a 1 : ℝ)))) := by
    refine ht_mob.congr' ?_
    filter_upwards [hden_ev] with n hn
    have hq'_ne : (srcfDen a' b' n : ℝ) ≠ 0 :=
      Int.cast_ne_zero.mpr (srcfDen_ne_zero hsrcf'.base n)
    rw [hw_eq, srcfGCF_convs, (hrel n).1, (hrel n).2]
    push_cast; rw [hw_eq] at hn
    have hden2 : (b : ℝ) * (srcfNum 2 a' b' n : ℝ) + (a 1 : ℝ) * (srcfDen a' b' n : ℝ) ≠ 0 := by
      intro h0; apply hn; field_simp [hq'_ne]; linear_combination h0
    field_simp [hq'_ne, hden2]
  exact ⟨hden_ne, (tendsto_add_atTop_iff_nat 2).mp ht_shift, hmu_eq⟩

/-- **Section 7 Example 2 (`e^{1/b}` irrationality exponent)**: for every integer `b ≥ 1`,
`TauCeti.irrationalityExponent (Real.exp (1 / b)) = 2`. -/
theorem irrationalityExponent_exp_one_div {b : ℕ} (hb : 1 ≤ b) :
    TauCeti.irrationalityExponent (Real.exp (1 / (b : ℝ))) = 2 := by
  have ha : ∀ k : ℕ, ex2A k = -1 ∨ ex2A k = 1 := fun k ↦ by
    dsimp only [ex2A]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  obtain ⟨_, ht, hmu⟩ := mobius_shift_two_srcfGCF hb ha
  have heq := tendsto_nhds_unique (tendsto_ex2_convs_exp_one_div hb) ht
  rwa [heq]

/-- **Section 7 Example 2 (general `a_n = ±1`, `main.tex:1712-1744`)**: for every integer `b ≥ 1`
and every `a : ℕ → ℤ` with `a k ∈ {-1, 1}`, the continued fraction `1 + a₁/b + a₂/2 + a₃/(3b) + …`
converges to a limit `L` with `TauCeti.irrationalityExponent L = 2`; whenever `2 ≤ b` or `a 1 = 1`,
`IsSRCFBase a (ex2B b)` holds and `TauCeti.irrationalityExponent (srcfVal 1 a (ex2B b)) = 2`. -/
theorem irrationalityExponent_ex2_general {b : ℕ} (hb : 1 ≤ b) {a : ℕ → ℤ}
    (ha : ∀ k : ℕ, a k = -1 ∨ a k = 1) :
    (∃ L : ℝ, Tendsto (srcfGCF 1 a (ex2B b)).convs atTop (𝓝 L) ∧
      TauCeti.irrationalityExponent L = 2) ∧
      ((2 ≤ b ∨ a 1 = 1) →
        IsSRCFBase a (ex2B b) ∧ TauCeti.irrationalityExponent (srcfVal 1 a (ex2B b)) = 2) := by
  obtain ⟨_, ht, hmu⟩ := mobius_shift_two_srcfGCF hb ha
  refine ⟨⟨_, ht, hmu⟩, fun hcond ↦ ?_⟩
  have hbase : IsSRCFBase a (ex2B b) := (isSRCFBase_def a (ex2B b)).mpr fun k ↦ by
    refine ⟨ha k, ?_, ?_⟩
    · dsimp only [ex2B]; split_ifs <;> nlinarith
    · have ha1 : -1 ≤ a (k + 1) := by rcases ha (k + 1) with h | h <;> omega
      cases k with
      | zero =>
        simp only [ex2B_def, Nat.zero_mod, ↓reduceIte, zero_add, one_mul]
        have ha1' : -1 ≤ a 1 := by simpa only [Nat.zero_add] using ha1
        rcases hcond with hb2 | ha_eq
        · have : (2 : ℤ) ≤ (b : ℤ) := Int.ofNat_le.mpr hb2; omega
        · have : (1 : ℤ) ≤ (b : ℤ) := Int.ofNat_le.mpr hb; rw [ha_eq]; omega
      | succ m =>
        dsimp only [ex2B]; split_ifs
        · have : 2 ≤ (m + 1 + 1) * b := Nat.le_trans (by omega) (Nat.mul_le_mul_left _ hb); omega
        · omega
  have heq := tendsto_nhds_unique (tendsto_srcfGCF_convs 1 hbase) ht
  exact ⟨hbase, by rwa [← heq] at hmu⟩

end Papers.arxiv_2202_10738
