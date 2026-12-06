module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Henrik Metsch, Jonathan Neuhauser,
   Jerome Jouffroy, Taous-Meriem Laleg-Kirati, Johann Reger, "Accelerating Extremum Seeking
   Convergence by Richardson Extrapolation Methods", arXiv:2203.11696 (v1),
   https://arxiv.org/abs/2203.11696. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PeriodicFloquetDecomposition
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2203_11696.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ZetaValues

/-!
# Richardson Extrapolation, Floquet-Type Calculus Lemmas, and Integral Estimates

Foundational analytical results from Metsch, Neuhauser, Jouffroy, Laleg-Kirati, and Reger,
*Accelerating Extremum Seeking Convergence by Richardson Extrapolation Methods*
(`arXiv:2203.11696v1`), proved under standard Lean axioms.

## Main declarations

- **Section II.B, Eqs. (3)–(5)**: Basel convergence (`tendsto_harmonicSqSum`), improper tail
  integral (`hasIntegral_Ioi_inv_sq`), leading rate (`isEquivalent_zetaTwoLimit_sub_harmonicSqSum`),
  and second-order Richardson acceleration (`richardsonSeq_twoTerm_exact`,
  `zetaTwoLimit_sub_richardsonSeq_bounds`, `isBigO_richardsonSeq_harmonicSqSum`,
  `isBigO_harmonicSqSum_sub_expansion`, `basel_richardson_ten_witness`,
  `basel_richardson_tilde_ten_witness`).
- **Appendix A & Supplementary F**: Floquet-type periodic decompositions (`calclem`,
  `calclem_scaled`, `driftcalclem_homogeneous`, `driftcalclem`, `driftcalclem_zero_init_bounded`,
  `driftcalclem_resonant_counterexample`) recalled from `PaperLib.PeriodicFloquet`.
- **Appendix E & Supplementary H**: exponential integral bound (`le_exp_neg_of_le_half`,
  `estimateLem0`), variation-of-parameters solver (`contDiff_linearDitherSolution`,
  `deriv_linearDitherSolution`, `eq_linearDitherSolution_of_ode`), `estimateLem1`, and
  `estimateLem1_neg_omega_counterexample`.

## Formalization notes

- `driftcalclem` requires non-resonance $a + \eta \neq 0$ and $\omega > 0$; Lemma F.2 at
  `inputSupp.tex:46` omits the factor $y(t)$ on the LHS.
- In  (`PaperUndSupp.tex:527`, `inputSupp.tex:391,413`,
  `arXiv:2203.11696v1`), the statement writes $\omega \in \mathbb{R}$, whereas the proof step
  $-\frac{\epsilon\sin(2\omega t)}{2\omega} \le \frac{\epsilon}{2\omega}$ requires $\omega > 0$.
  Accordingly, `estimateLem1` assumes `0 < ω`, and `estimateLem1_neg_omega_counterexample`
  refutes the literal inequality for every `ε > 0` and `ω < 0`.
-/

public section

namespace Papers.arxiv_2203_11696

open PaperLib

/-! ### Part 1: Accelerated Convergence by Richardson Extrapolation -/

/-- Evaluation of the first Basel partial sum $S_1 = 1$. -/
theorem harmonicSqSum_one : harmonicSqSum 1 = 1 := by
  rw [harmonicSqSum_succ, harmonicSqSum_zero]; norm_num

private theorem harmonicSqSum_eq_sum_range (n : ℕ) :
    harmonicSqSum n = ∑ j ∈ Finset.range (n + 1), (1 : ℝ) / (j : ℝ) ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih => rw [harmonicSqSum_succ, ih, Finset.sum_range_succ _ (k + 1)]; push_cast; rfl

/-- The Basel partial sums $S_n = \sum_{j=1}^n \frac{1}{j^2}$ converge to $\frac{\pi^2}{6}$. -/
theorem tendsto_harmonicSqSum :
    Filter.Tendsto harmonicSqSum Filter.atTop (nhds zetaTwoLimit) := by
  have hsum : Filter.Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, (1 : ℝ) / (j : ℝ) ^ 2)
      Filter.atTop (nhds zetaTwoLimit) := by
    simpa [zetaTwoLimit_def] using hasSum_zeta_two.tendsto_sum_nat
  simpa [Function.comp_def, funext harmonicSqSum_eq_sum_range] using
    hsum.comp (Filter.tendsto_add_atTop_nat 1)

/-- The Richardson extrapolation operator is linear under pointwise subtraction. -/
theorem richardsonSeq_sub (S T : ℕ → ℝ) (n : ℕ) :
    richardsonSeq (fun k ↦ S k - T k) n = richardsonSeq S n - richardsonSeq T n := by
  rw [richardsonSeq_def, richardsonSeq_def, richardsonSeq_def]; ring

/-- The Richardson extrapolation operator fixes constant sequences. -/
@[simp]
theorem richardsonSeq_const (L : ℝ) (n : ℕ) :
    richardsonSeq (fun _ ↦ L) n = L := by
  rw [richardsonSeq_def]; ring

/-- Richardson extrapolation annihilates $L + \frac{a_1}{n} + \frac{a_2}{n^2}$ for $n \ge 1$. -/
theorem richardsonSeq_twoTerm_exact (L a₁ a₂ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    richardsonSeq (fun k ↦ L + a₁ / (k : ℝ) + a₂ / (k : ℝ) ^ 2) n = L := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [richardsonSeq_def]; push_cast; field_simp; ring

/-- Residual $\tilde{S}_n - L$ as Richardson extrapolation of the remainder ($n \ge 1$). -/
theorem richardsonSeq_sub_limit (S : ℕ → ℝ) (L a₁ a₂ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    richardsonSeq S n - L =
      richardsonSeq (fun k ↦ S k - (L + a₁ / (k : ℝ) + a₂ / (k : ℝ) ^ 2)) n := by
  rw [richardsonSeq_sub, richardsonSeq_twoTerm_exact L a₁ a₂ hn]

/-- Closed form $\tilde{S}_n = S_n + \frac{2n+3}{2(n+1)^2}$ for the Basel partial sums. -/
theorem richardsonSeq_harmonicSqSum_eq (n : ℕ) :
    richardsonSeq harmonicSqSum n =
      harmonicSqSum n + (2 * (n : ℝ) + 3) / (2 * ((n : ℝ) + 1) ^ 2) := by
  have h1 := harmonicSqSum_succ n
  have h2 : harmonicSqSum (n + 2) =
      harmonicSqSum n + 1 / ((n : ℝ) + 1) ^ 2 + 1 / ((n : ℝ) + 2) ^ 2 := by
    rw [harmonicSqSum_succ (n + 1), h1]; push_cast; ring
  rw [richardsonSeq_def, h2, h1]; field_simp; ring

/-- Forward difference identity $\tilde{S}_{n+1} - \tilde{S}_n = \frac{1}{2(n+1)^2(n+2)^2}$. -/
theorem richardsonSeq_harmonicSqSum_succ_sub (n : ℕ) :
    richardsonSeq harmonicSqSum (n + 1) - richardsonSeq harmonicSqSum n =
      1 / (2 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) ^ 2) := by
  rw [richardsonSeq_harmonicSqSum_eq (n + 1), richardsonSeq_harmonicSqSum_eq n,
    harmonicSqSum_succ n]
  push_cast; field_simp; ring

/-- The Richardson-extrapolated Basel sequence $\tilde{S}_n$ is strictly increasing. -/
theorem richardsonSeq_harmonicSqSum_strictMono :
    StrictMono (richardsonSeq harmonicSqSum) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have hpos : 0 < 1 / (2 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) ^ 2) := by positivity
  linarith [richardsonSeq_harmonicSqSum_succ_sub n]

/-- The Richardson-extrapolated Basel sequence $\tilde{S}_n$ converges to $\frac{\pi^2}{6}$. -/
theorem tendsto_richardsonSeq_harmonicSqSum :
    Filter.Tendsto (richardsonSeq harmonicSqSum) Filter.atTop (nhds zetaTwoLimit) := by
  have heq : richardsonSeq harmonicSqSum = fun n : ℕ ↦ harmonicSqSum n +
      ((1 : ℝ) / ((n : ℝ) + 1) + (1 / 2 : ℝ) * ((1 : ℝ) / ((n : ℝ) + 1)) ^ 2) := by
    ext n; rw [richardsonSeq_harmonicSqSum_eq]; field_simp; ring
  have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  rw [heq]
  simpa using tendsto_harmonicSqSum.add
    (h1.add ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (h1.pow 2)))

private theorem richardson_diff_le_telescope {x : ℝ} (hx : 0 < x) :
    1 / (2 * (x + 1) ^ 2 * (x + 2) ^ 2) ≤
      1 / (2 * x * (x + 1) * (x + 2)) - 1 / (2 * (x + 1) * (x + 2) * (x + 3)) := by
  have hdiff :
      1 / (2 * x * (x + 1) * (x + 2)) - 1 / (2 * (x + 1) * (x + 2) * (x + 3)) =
        3 / (2 * x * (x + 1) * (x + 2) * (x + 3)) := by field_simp; ring
  rw [hdiff, div_le_div_iff₀ (by positivity) (by positivity)]
  have hpos : 0 ≤ 4 * (x + 1) * (x + 2) * (x ^ 2 + 3 * x + 3) := by positivity
  linarith

private theorem richardsonSeq_harmonicSqSum_add_sub_le {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    richardsonSeq harmonicSqSum (n + m) - richardsonSeq harmonicSqSum n ≤
      1 / (2 * (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2)) -
        1 / (2 * ((n : ℝ) + (m : ℝ)) * ((n : ℝ) + (m : ℝ) + 1) * ((n : ℝ) + (m : ℝ) + 2)) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hstep : richardsonSeq harmonicSqSum (n + (k + 1)) - richardsonSeq harmonicSqSum n =
        (richardsonSeq harmonicSqSum (n + k) - richardsonSeq harmonicSqSum n) +
          (richardsonSeq harmonicSqSum (n + k + 1) - richardsonSeq harmonicSqSum (n + k)) := by
      rw [← Nat.add_assoc]; ring
    have htele := richardson_diff_le_telescope
      (Nat.cast_pos.mpr (by omega) : 0 < ((n + k : ℕ) : ℝ))
    rw [hstep, richardsonSeq_harmonicSqSum_succ_sub (n + k)]
    push_cast at htele ⊢
    have htail : 1 / (2 * ((n : ℝ) + ((k : ℝ) + 1)) * ((n : ℝ) + ((k : ℝ) + 1) + 1) *
        ((n : ℝ) + ((k : ℝ) + 1) + 2)) = 1 / (2 * ((n : ℝ) + (k : ℝ) + 1) *
        ((n : ℝ) + (k : ℝ) + 2) * ((n : ℝ) + (k : ℝ) + 3)) := by ring
    rw [htail]; linarith

/-- Quantitative bounds $0 \le \frac{\pi^2}{6} - \tilde{S}_n \le \frac{1}{2n^3}$ for $n \ge 1$. -/
theorem zetaTwoLimit_sub_richardsonSeq_bounds {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ zetaTwoLimit - richardsonSeq harmonicSqSum n ∧
      zetaTwoLimit - richardsonSeq harmonicSqSum n ≤ 1 / (2 * (n : ℝ) ^ 3) := by
  have hshift : Filter.Tendsto (fun m : ℕ ↦ richardsonSeq harmonicSqSum (n + m))
      Filter.atTop (nhds zetaTwoLimit) := by
    convert tendsto_richardsonSeq_harmonicSqSum.comp (Filter.tendsto_add_atTop_nat n) using 1
    ext m; exact congrArg (richardsonSeq harmonicSqSum) (Nat.add_comm n m)
  have hlim := hshift.sub (tendsto_const_nhds (x := richardsonSeq harmonicSqSum n))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcube : 1 / (2 * (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤ 1 / (2 * (n : ℝ) ^ 3) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg (n : ℝ)])
  refine ⟨ge_of_tendsto hlim (Filter.Eventually.of_forall fun m ↦
    sub_nonneg.mpr (richardsonSeq_harmonicSqSum_strictMono.monotone (Nat.le_add_right n m))),
    le_of_tendsto hlim (Filter.Eventually.of_forall fun m ↦ ?_)⟩
  have htele := richardsonSeq_harmonicSqSum_add_sub_le hn m
  have hpos_tail : 0 ≤ 1 / (2 * ((n : ℝ) + (m : ℝ)) * ((n : ℝ) + (m : ℝ) + 1) *
      ((n : ℝ) + (m : ℝ) + 2)) := by positivity
  linarith

/-- Richardson-extrapolated error bound $\tilde{S}_n - \frac{\pi^2}{6} = \mathcal{O}(1/n^3)$. -/
theorem isBigO_richardsonSeq_harmonicSqSum :
    (fun n : ℕ ↦ richardsonSeq harmonicSqSum n - zetaTwoLimit) =O[Filter.atTop]
      (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 3) := by
  refine Asymptotics.IsBigO.of_bound (1 / 2 : ℝ) ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  have ⟨h0, h1⟩ := zetaTwoLimit_sub_richardsonSeq_bounds hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (by linarith), abs_of_pos (by positivity)]
  linarith [show (1 / 2 : ℝ) * (1 / (n : ℝ) ^ 3) = 1 / (2 * (n : ℝ) ^ 3) by ring]

/-- Two-term asymptotic expansion (Eq. (4), ) for the Basel partial sums:
$S_n - \left(\frac{\pi^2}{6} - \frac{1}{n} + \frac{1}{2n^2}\right) = \mathcal{O}(1/n^3)$. -/
theorem isBigO_harmonicSqSum_sub_expansion :
    (fun n : ℕ ↦ harmonicSqSum n -
      (zetaTwoLimit - 1 / (n : ℝ) + 1 / (2 * (n : ℝ) ^ 2))) =O[Filter.atTop]
      (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 3) := by
  refine Asymptotics.IsBigO.of_bound (1 : ℝ) ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have ⟨h0, hup⟩ := zetaTwoLimit_sub_richardsonSeq_bounds hn
  have hdiff : harmonicSqSum n - (zetaTwoLimit - 1 / (n : ℝ) + 1 / (2 * (n : ℝ) ^ 2)) =
      (richardsonSeq harmonicSqSum n - zetaTwoLimit) -
        1 / (2 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2) := by
    rw [richardsonSeq_harmonicSqSum_eq n]; field_simp; ring
  have hterm_pos : 0 ≤ 1 / (2 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2) := by positivity
  have hterm_le : 1 / (2 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2) ≤ 1 / (2 * (n : ℝ) ^ 3) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith [sq_nonneg (n : ℝ)]
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (show 0 < (1 : ℝ) / (n : ℝ) ^ 3 by positivity), hdiff]
  have habs1 : |richardsonSeq harmonicSqSum n - zetaTwoLimit| ≤ 1 / (2 * (n : ℝ) ^ 3) := by
    rw [abs_of_nonpos (by linarith)]; linarith
  have habs2 : |1 / (2 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2)| ≤ 1 / (2 * (n : ℝ) ^ 3) := by
    rw [abs_of_nonneg hterm_pos]; exact hterm_le
  have htri := abs_sub (richardsonSeq harmonicSqSum n - zetaTwoLimit)
    (1 / (2 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2))
  linarith [show 1 / (2 * (n : ℝ) ^ 3) + 1 / (2 * (n : ℝ) ^ 3) =
    1 * (1 / (n : ℝ) ^ 3) by ring]

/-- Improper tail integral $\int_n^\infty \frac{dt}{t^2} = \frac{1}{n}$ for all $n \ge 1$
(Eq. (3), ). -/
theorem hasIntegral_Ioi_inv_sq :
    ∀ n : ℕ, 1 ≤ n → ∫ t in Set.Ioi (n : ℝ), (1 / t ^ 2) = 1 / (n : ℝ) := by
  intro n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hderiv : ∀ x ∈ Set.Ici (n : ℝ), HasDerivAt (fun t : ℝ ↦ -(1 / t)) (1 / x ^ 2) x := by
    intro x hx
    convert (hasDerivAt_inv (lt_of_lt_of_le hn_pos hx).ne').neg using 1
    · ext t; simp
    · simp
  have htend : Filter.Tendsto (fun t : ℝ ↦ -(1 / t)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ)).div_atTop Filter.tendsto_id).neg
  have hint := MeasureTheory.integrableOn_Ioi_deriv_of_nonneg'
    hderiv (fun _ _ ↦ by positivity) htend
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend, zero_sub, neg_neg]

/-- Leading convergence rate $\frac{\pi^2}{6} - S_n \sim \frac{1}{n}$ (Section II.B). -/
theorem isEquivalent_zetaTwoLimit_sub_harmonicSqSum :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ zetaTwoLimit - harmonicSqSum n)
      (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) := by
  rw [Asymptotics.isEquivalent_iff_exists_eq_mul]
  refine ⟨fun n : ℕ ↦ (n : ℝ) * (zetaTwoLimit - harmonicSqSum n), ?_, ?_⟩
  · have hbound : ∀ᶠ n : ℕ in Filter.atTop,
        |(n : ℝ) * (zetaTwoLimit - harmonicSqSum n) - 1| ≤ 3 / (n : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have ⟨h0, hup⟩ := zetaTwoLimit_sub_richardsonSeq_bounds hn
      have hid : (n : ℝ) * (zetaTwoLimit - harmonicSqSum n) - 1 =
          (n : ℝ) * (zetaTwoLimit - richardsonSeq harmonicSqSum n) +
            (-(n : ℝ) - 2) / (2 * ((n : ℝ) + 1) ^ 2) := by
        rw [richardsonSeq_harmonicSqSum_eq n]; field_simp; ring
      have h1 : |(n : ℝ) * (zetaTwoLimit - richardsonSeq harmonicSqSum n)| ≤
          1 / (2 * (n : ℝ) ^ 2) := by
        rw [abs_of_nonneg (mul_nonneg hn_pos.le h0)]
        have heq : (n : ℝ) * (1 / (2 * (n : ℝ) ^ 3)) = 1 / (2 * (n : ℝ) ^ 2) := by field_simp
        linarith [mul_le_mul_of_nonneg_left hup hn_pos.le]
      have h2 : |(-(n : ℝ) - 2) / (2 * ((n : ℝ) + 1) ^ 2)| ≤ 1 / (n : ℝ) := by
        rw [abs_div, abs_of_pos (show 0 < 2 * ((n : ℝ) + 1) ^ 2 by positivity),
          div_le_div_iff₀ (by positivity) hn_pos, abs_of_neg (by linarith)]
        nlinarith
      have h3 : 1 / (2 * (n : ℝ) ^ 2) ≤ 1 / (n : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith
      have htri := abs_add_le ((n : ℝ) * (zetaTwoLimit - richardsonSeq harmonicSqSum n))
        ((-(n : ℝ) - 2) / (2 * ((n : ℝ) + 1) ^ 2))
      have hinv_pos : 0 ≤ 1 / (n : ℝ) := by positivity
      rw [hid]
      linarith [show (3 : ℝ) / (n : ℝ) = 1 / (n : ℝ) + 1 / (n : ℝ) + 1 / (n : ℝ) by ring]
    have hzero : Filter.Tendsto (fun n : ℕ ↦ (3 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := (3 : ℝ))).mul tendsto_one_div_atTop_nhds_zero_nat
    have hrem : Filter.Tendsto
        (fun n : ℕ ↦ (n : ℝ) * (zetaTwoLimit - harmonicSqSum n) - 1) Filter.atTop (nhds 0) :=
      squeeze_zero_norm' (by filter_upwards [hbound] with n hn; simpa [Real.norm_eq_abs] using hn)
        hzero
    simpa using hrem.add (tendsto_const_nhds (x := (1 : ℝ)))
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [Pi.mul_apply]; field_simp

/-- Numerical witness at $n = 10$ (Section II.B): $S_{10} + \frac{1}{10}$ approximates
$\frac{\pi^2}{6}$ within $\frac{1}{2 \cdot 10^2}$. -/
theorem basel_richardson_ten_witness :
    |Real.pi ^ 2 / 6 - (∑ k ∈ Finset.Icc (1 : ℕ) 10, 1 / (k : ℝ) ^ 2 + 1 / (10 : ℝ))| ≤
      1 / (2 * 10 ^ 2) := by
  have hsum : (∑ k ∈ Finset.Icc (1 : ℕ) 10, 1 / (k : ℝ) ^ 2) = harmonicSqSum 10 := by
    rw [harmonicSqSum_def]
  rw [← zetaTwoLimit_def, hsum]
  have ⟨h0, hup⟩ := zetaTwoLimit_sub_richardsonSeq_bounds (by norm_num : 1 ≤ 10)
  have hdiff : zetaTwoLimit - (harmonicSqSum 10 + 1 / (10 : ℝ)) =
      (zetaTwoLimit - richardsonSeq harmonicSqSum 10) - 3 / 605 := by
    rw [richardsonSeq_harmonicSqSum_eq 10]; push_cast; ring
  rw [hdiff]; push_cast at hup
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Numerical witness for the second-order Richardson-extrapolated Basel partial sum
$\tilde{S}_{10}$ (Section II.B, Eq. (5)):
$0 \le \frac{\pi^2}{6} - \tilde{S}_{10} \le \frac{1}{2000}$. -/
theorem basel_richardson_tilde_ten_witness :
    0 ≤ Real.pi ^ 2 / 6 - richardsonSeq harmonicSqSum 10 ∧
      Real.pi ^ 2 / 6 - richardsonSeq harmonicSqSum 10 ≤ 1 / 2000 := by
  rw [← zetaTwoLimit_def]
  have ⟨h0, hup⟩ := zetaTwoLimit_sub_richardsonSeq_bounds (by norm_num : 1 ≤ 10)
  push_cast at hup
  exact ⟨h0, by linarith⟩

/-! ### Part 2: Periodic-Drift Calculus Lemmas -/

/-- Floquet decomposition $y(x) = \alpha + a^{x / L} P(x)$ for $y'(x + L) = a y'(x)$ with
$L > 0$ and $a \in (0, \infty) \setminus \{1\}$ (Lemma A.1 / Lemma F.1). -/
theorem calclem {L a : ℝ} (hL : 0 < L) (ha : 0 < a) (ha1 : a ≠ 1) {y : ℝ → ℝ}
    (hy : ContDiff ℝ 1 y) (hderiv : ∀ x : ℝ, deriv y (x + L) = a * deriv y x) :
    ∃ α : ℝ, ∃ P : ℝ → ℝ,
      Function.Periodic P L ∧ ContDiff ℝ 1 P ∧ ∀ x : ℝ, y x = α + a ^ (x / L) * P x :=
  PeriodicFloquet.eq_const_add_rpow_mul_periodic_of_deriv_shift hL ha ha1 hy hderiv

/-- Scaled-component formulation $y(x) = \alpha + X(x)$ with $X(x + L) = a X(x)$ of `calclem`. -/
theorem calclem_scaled {L a : ℝ} (hL : 0 < L) (ha : 0 < a) (ha1 : a ≠ 1) {y : ℝ → ℝ}
    (hy : ContDiff ℝ 1 y) (hderiv : ∀ x : ℝ, deriv y (x + L) = a * deriv y x) :
    ∃ α : ℝ, ∃ X : ℝ → ℝ,
      ContDiff ℝ 1 X ∧ (∀ x : ℝ, X (x + L) = a * X x) ∧ ∀ x : ℝ, y x = α + X x :=
  PeriodicFloquet.eq_const_add_scaled_of_deriv_shift hL ha ha1 hy hderiv

private theorem hasDerivAt_periodicDitherExponent (a : ℝ) {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a * s - a * Real.sin (2 * ω * s) / (2 * ω))
      (2 * a * Real.sin (ω * t) ^ 2) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ a * s) a t := by simpa using (hasDerivAt_id t).const_mul a
  have h2 : HasDerivAt (fun s : ℝ ↦ 2 * ω * s) (2 * ω) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * ω)
  have h5 := h1.sub ((((Real.hasDerivAt_sin (2 * ω * t)).comp t h2).const_mul a).div_const (2 * ω))
  have h2ω : 2 * ω ≠ 0 := mul_ne_zero two_ne_zero hω
  have hcos : Real.cos (2 * ω * t) = 1 - 2 * Real.sin (ω * t) ^ 2 := by
    rw [show 2 * ω * t = 2 * (ω * t) by ring, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (ω * t)]
  have htrig : a - a * (Real.cos (2 * ω * t) * (2 * ω)) / (2 * ω) =
      2 * a * Real.sin (ω * t) ^ 2 := by
    rw [mul_div_assoc, mul_div_cancel_right₀ _ h2ω, hcos]; ring
  rwa [htrig] at h5

/-- Integrating factor $e^{at - \frac{a\sin(2\omega t)}{2\omega}}$ for
$\frac{d}{dt} + 2a\sin^2(\omega t)$, recalled from `PaperLib.PeriodicFloquet.integratingFactor`. -/
noncomputable abbrev periodicDitherIntegratingFactor (a ω t : ℝ) : ℝ :=
  PeriodicFloquet.integratingFactor a ω t

theorem periodicDitherIntegratingFactor_def (a ω t : ℝ) :
    periodicDitherIntegratingFactor a ω t =
      Real.exp (a * t - a * Real.sin (2 * ω * t) / (2 * ω)) :=
  PeriodicFloquet.integratingFactor_def a ω t

theorem periodicDitherIntegratingFactor_zero (a ω : ℝ) :
    periodicDitherIntegratingFactor a ω 0 = 1 :=
  PeriodicFloquet.integratingFactor_zero a ω

theorem periodicDitherIntegratingFactor_pos (a ω t : ℝ) :
    0 < periodicDitherIntegratingFactor a ω t := by
  rw [periodicDitherIntegratingFactor_def]
  exact Real.exp_pos _

/-- Derivative $I'(t) = 2a\sin^2(\omega t) I(t)$ of `periodicDitherIntegratingFactor a ω`. -/
theorem hasDerivAt_periodicDitherIntegratingFactor (a : ℝ) {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) :
    HasDerivAt (periodicDitherIntegratingFactor a ω)
      (periodicDitherIntegratingFactor a ω t * (2 * a * Real.sin (ω * t) ^ 2)) t := by
  rw [show periodicDitherIntegratingFactor a ω =
      fun s ↦ Real.exp (a * s - a * Real.sin (2 * ω * s) / (2 * ω)) from
    funext (periodicDitherIntegratingFactor_def a ω)]
  exact (hasDerivAt_periodicDitherExponent a hω t).exp

/-- Product derivative identity for `periodicDitherIntegratingFactor a ω`. -/
theorem hasDerivAt_mul_periodicDitherIntegratingFactor (a : ℝ) {ω : ℝ} (hω : ω ≠ 0)
    {y : ℝ → ℝ} (hy : Differentiable ℝ y) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ y s * periodicDitherIntegratingFactor a ω s)
      (periodicDitherIntegratingFactor a ω t *
        (deriv y t + 2 * a * Real.sin (ω * t) ^ 2 * y t)) t := by
  have hmul := (hy t).hasDerivAt.mul (hasDerivAt_periodicDitherIntegratingFactor a hω t)
  convert hmul using 1; ring

/-- Homogeneous sinusoidal-dither decomposition $y(t) = e^{-at} p_1(t)$ ($\omega \neq 0$). -/
theorem driftcalclem_homogeneous {ω a : ℝ} (hω : ω ≠ 0) {y : ℝ → ℝ}
    (hy : Differentiable ℝ y)
    (hode : ∀ t : ℝ, deriv y t + 2 * a * Real.sin (ω * t) ^ 2 * y t = 0) :
    ∃ p₁ : ℝ → ℝ,
      Function.Periodic p₁ (2 * Real.pi / ω) ∧ ContDiff ℝ 1 p₁ ∧
        ∀ t : ℝ, y t = Real.exp (-a * t) * p₁ t :=
  PeriodicFloquet.exists_periodic_decomp_of_sin_sq_ode_homogeneous hω hy hode

/-- Non-resonant periodic-drift decomposition $y(t) = e^{-at} p_1(t) + e^{\eta t} p_2(t)$ for
$\dot{y}(t) + 2a\sin^2(\omega t) y(t) = e^{\eta t} q(t)$ ($a + \eta \neq 0$, Lemma A.2 / F.2). -/
theorem driftcalclem {η ω a : ℝ} (hω : 0 < ω) (haη : a + η ≠ 0) {q y : ℝ → ℝ}
    (hq : Continuous q) (hq_per : Function.Periodic q (2 * Real.pi / ω))
    (hy : ContDiff ℝ 1 y)
    (hode : ∀ t : ℝ, deriv y t + 2 * a * Real.sin (ω * t) ^ 2 * y t = Real.exp (η * t) * q t) :
    ∃ p₁ p₂ : ℝ → ℝ,
      Function.Periodic p₁ (2 * Real.pi / ω) ∧
      Function.Periodic p₂ (2 * Real.pi / ω) ∧
      ContDiff ℝ 1 p₁ ∧ ContDiff ℝ 1 p₂ ∧
      (∀ t : ℝ, y t = Real.exp (-a * t) * p₁ t + Real.exp (η * t) * p₂ t) ∧
      (q = 0 → p₂ = 0) :=
  PeriodicFloquet.exists_periodic_decomp_of_sin_sq_ode hω haη hq hq_per hy hode

/-- Uniformly bounded periodic-drift decomposition for the zero-initial-value linear dither
solution when $\omega > 0$ and $\epsilon - \eta > 0$. -/
theorem driftcalclem_zero_init_bounded {ε η ω M : ℝ} (hω : 0 < ω) (hμ : 0 < ε - η)
    (hM : 0 ≤ M) {q : ℝ → ℝ} (hq : Continuous q) (hq_per : Function.Periodic q (2 * Real.pi / ω))
    (hq_bound : ∀ t : ℝ, |q t| ≤ M) :
    ∃ p₁ p₂ : ℝ → ℝ,
      Function.Periodic p₁ (2 * Real.pi / ω) ∧
      Function.Periodic p₂ (2 * Real.pi / ω) ∧
      ContDiff ℝ 1 p₁ ∧ ContDiff ℝ 1 p₂ ∧
      (∀ t : ℝ, linearDitherSolution ε ω 0 (fun s ↦ Real.exp (η * s) * q s) t =
        Real.exp (ε * t) * p₁ t + Real.exp (η * t) * p₂ t) ∧
      (∀ t : ℝ, |p₁ t| ≤ Real.exp (|ε| / ω) / (ε - η) * M) ∧
      (∀ t : ℝ, |p₂ t| ≤ Real.exp (|ε| / ω) / (ε - η) * M) := by
  obtain ⟨p₁, p₂, hp₁_per, hp₂_per, hp₁_c1, hp₂_c1, hsol, hp₁_le, hp₂_le⟩ :=
    PeriodicFloquet.exists_periodic_decomp_of_sin_sq_ode_zero_init_bounded
      hω hμ hM hq hq_per hq_bound
  refine ⟨p₁, p₂, hp₁_per, hp₂_per, hp₁_c1, hp₂_c1, fun t ↦ ?_, hp₁_le, hp₂_le⟩
  rw [← hsol t, linearDitherSolution_def, zero_add]
  have hfac : ∀ u : ℝ, PeriodicFloquet.integratingFactor (-ε) ω u =
      (linearDitherFactor ε ω u)⁻¹ := fun u ↦ by
    rw [PeriodicFloquet.integratingFactor_def, linearDitherFactor_def, ← Real.exp_neg]
    congr 1; ring
  simp_rw [hfac, inv_inv]

/-- Resonant counterexample ($a + \eta = 0$) showing that no $\frac{2\pi}{\omega}$-periodic
decomposition $y(t) = e^{-at} p_1(t) + e^{\eta t} p_2(t)$ exists in general. -/
theorem driftcalclem_resonant_counterexample {a ω : ℝ} (hω : 0 < ω) :
    let T : ℝ := 2 * Real.pi / ω
    let η : ℝ := -a
    let q : ℝ → ℝ := fun t ↦ Real.exp (a * Real.sin (2 * ω * t) / (2 * ω))
    let y : ℝ → ℝ := fun t ↦ t * Real.exp (-a * t + a * Real.sin (2 * ω * t) / (2 * ω))
    Continuous q ∧
      Function.Periodic q T ∧
      ContDiff ℝ 1 y ∧
      (∀ t : ℝ, deriv y t + 2 * a * Real.sin (ω * t) ^ 2 * y t = Real.exp (η * t) * q t) ∧
      ¬ ∃ p₁ p₂ : ℝ → ℝ,
          Function.Periodic p₁ T ∧ Function.Periodic p₂ T ∧
            ∀ t : ℝ, y t = Real.exp (-a * t) * p₁ t + Real.exp (η * t) * p₂ t :=
  PeriodicFloquet.not_exists_periodic_decomp_of_sin_sq_ode_resonant hω

/-! ### Part 3: Exponential Integral and Linear Dither ODE Estimates -/

/-- For every $x \in [0, \frac{1}{2}]$, $x \le e^{-x}$. -/
theorem le_exp_neg_of_le_half {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    x ≤ Real.exp (-x) := by
  have he : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hmul : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 2 * 2 := by
      rw [← Real.exp_add, add_halves]; linarith [Real.exp_one_lt_d9]
    exact nonneg_le_nonneg_of_sq_le_sq (by norm_num) hmul
  have hexp_le : Real.exp x ≤ 2 := (Real.exp_le_exp.mpr hx.2).trans he
  have hprod : x * Real.exp x ≤ 1 := by
    calc
      x * Real.exp x ≤ (1 / 2 : ℝ) * 2 :=
        mul_le_mul hx.2 hexp_le (Real.exp_nonneg x) (by norm_num)
      _ = 1 := by norm_num
  have hmul := mul_le_mul_of_nonneg_right hprod (Real.exp_nonneg (-x))
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, one_mul] at hmul
  exact hmul

/-- For $\mu > 0$, non-negative continuous $f$, and $t \in [0, \frac{1}{2\mu}]$,
$\int_0^t e^{-\mu s} f(s)\,ds \le 2 e^{-\mu t} \int_0^t f(s)\,ds$. -/
theorem estimateLem0 {μ : ℝ} (hμ : 0 < μ) {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_pos : ∀ s : ℝ, 0 ≤ f s) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / (2 * μ)) :
    ∫ s in (0 : ℝ)..t, Real.exp (-μ * s) * f s ≤
      2 * Real.exp (-μ * t) * ∫ s in (0 : ℝ)..t, f s := by
  have hμt : μ * t ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left ht1 hμ.le
    have h2 : μ * (1 / (2 * μ)) = 1 / 2 := by have hμ0 := hμ.ne'; field_simp
    linarith
  have h1_le : (1 : ℝ) ≤ 2 * Real.exp (-μ * t) := by
    have hhalf := le_exp_neg_of_le_half ⟨by norm_num, le_rfl⟩
    have hmono : Real.exp (-(1 / 2 : ℝ)) ≤ Real.exp (-μ * t) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  have hint1 : Continuous (fun s : ℝ ↦ Real.exp (-μ * s) * f s) := by fun_prop
  have hint2 : Continuous (fun s : ℝ ↦ 2 * Real.exp (-μ * t) * f s) := by fun_prop
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on ht0
    (hint1.intervalIntegrable 0 t) (hint2.intervalIntegrable 0 t) ?_
  intro s hs
  have hs0 : 0 ≤ s := hs.1
  have hexp_s : Real.exp (-μ * s) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
  exact mul_le_mul_of_nonneg_right (hexp_s.trans h1_le) (hf_pos s)

/-- The linear dither factor is inverse to `periodicDitherIntegratingFactor (-ε) ω t`. -/
theorem linearDitherFactor_mul_inv (ε ω t : ℝ) :
    linearDitherFactor ε ω t * periodicDitherIntegratingFactor (-ε) ω t = 1 := by
  rw [linearDitherFactor_def, periodicDitherIntegratingFactor_def, ← Real.exp_add]
  have hzero : ε * t - ε * Real.sin (2 * ω * t) / (2 * ω) +
      (-ε * t - -ε * Real.sin (2 * ω * t) / (2 * ω)) = 0 := by ring
  rw [hzero, Real.exp_zero]

/-- For continuous forcing $R$ and $\omega \neq 0$, the variation-of-parameters solution
`linearDitherSolution ε ω ξ₀ R` has derivative
$2\epsilon\sin^2(\omega t)\,\xi(t) + R(t)$ at every $t \in \mathbb{R}$. -/
theorem hasDerivAt_linearDitherSolution (ε : ℝ) {ω : ℝ} (hω : ω ≠ 0) (ξ₀ : ℝ) {R : ℝ → ℝ}
    (hR : Continuous R) (t : ℝ) :
    HasDerivAt (linearDitherSolution ε ω ξ₀ R)
      (2 * ε * Real.sin (ω * t) ^ 2 * linearDitherSolution ε ω ξ₀ R t + R t) t := by
  have hFeq : linearDitherFactor ε ω = periodicDitherIntegratingFactor ε ω := by
    ext s; rw [linearDitherFactor_def, periodicDitherIntegratingFactor_def]
  have hF_deriv : HasDerivAt (linearDitherFactor ε ω)
      (linearDitherFactor ε ω t * (2 * ε * Real.sin (ω * t) ^ 2)) t := by
    rw [hFeq]; exact hasDerivAt_periodicDitherIntegratingFactor ε hω t
  have hint_cont : Continuous (fun s : ℝ ↦ (linearDitherFactor ε ω s)⁻¹ * R s) := by
    have hpos : ∀ s : ℝ, linearDitherFactor ε ω s ≠ 0 :=
      fun s ↦ (linearDitherFactor_pos ε ω s).ne'
    exact (Continuous.inv₀ (continuous_linearDitherFactor ε ω) hpos).mul hR
  have hI_deriv : HasDerivAt
      (fun u : ℝ ↦ ξ₀ + ∫ s in (0 : ℝ)..u, (linearDitherFactor ε ω s)⁻¹ * R s)
      ((linearDitherFactor ε ω t)⁻¹ * R t) t := by
    simpa using (intervalIntegral.integral_hasDerivAt_right
      (hint_cont.intervalIntegrable 0 t)
      (hint_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds t))
      hint_cont.continuousAt).const_add ξ₀
  have hsol_eq : linearDitherSolution ε ω ξ₀ R = fun u ↦
      linearDitherFactor ε ω u *
        (ξ₀ + ∫ s in (0 : ℝ)..u, (linearDitherFactor ε ω s)⁻¹ * R s) :=
    funext (linearDitherSolution_def ε ω ξ₀ R)
  have hsol_deriv : HasDerivAt (linearDitherSolution ε ω ξ₀ R)
      (linearDitherFactor ε ω t * (2 * ε * Real.sin (ω * t) ^ 2) *
        (ξ₀ + ∫ s in (0 : ℝ)..t, (linearDitherFactor ε ω s)⁻¹ * R s) +
        linearDitherFactor ε ω t * ((linearDitherFactor ε ω t)⁻¹ * R t)) t := by
    rw [hsol_eq]; exact hF_deriv.mul hI_deriv
  have hval :
      linearDitherFactor ε ω t * (2 * ε * Real.sin (ω * t) ^ 2) *
          (ξ₀ + ∫ s in (0 : ℝ)..t, (linearDitherFactor ε ω s)⁻¹ * R s) +
        linearDitherFactor ε ω t * ((linearDitherFactor ε ω t)⁻¹ * R t) =
      2 * ε * Real.sin (ω * t) ^ 2 * linearDitherSolution ε ω ξ₀ R t + R t := by
    have hne : linearDitherFactor ε ω t ≠ 0 := (linearDitherFactor_pos ε ω t).ne'
    rw [linearDitherSolution_def]
    calc
      linearDitherFactor ε ω t * (2 * ε * Real.sin (ω * t) ^ 2) *
          (ξ₀ + ∫ s in (0 : ℝ)..t, (linearDitherFactor ε ω s)⁻¹ * R s) +
        linearDitherFactor ε ω t * ((linearDitherFactor ε ω t)⁻¹ * R t)
          = 2 * ε * Real.sin (ω * t) ^ 2 *
              (linearDitherFactor ε ω t *
                (ξ₀ + ∫ s in (0 : ℝ)..t, (linearDitherFactor ε ω s)⁻¹ * R s)) +
            (linearDitherFactor ε ω t * (linearDitherFactor ε ω t)⁻¹) * R t := by ring
      _ = 2 * ε * Real.sin (ω * t) ^ 2 *
            (linearDitherFactor ε ω t *
              (ξ₀ + ∫ s in (0 : ℝ)..t, (linearDitherFactor ε ω s)⁻¹ * R s)) + R t := by
            rw [mul_inv_cancel₀ hne, one_mul]
  exact hval ▸ hsol_deriv

/-- For continuous forcing $R$ and $\omega \neq 0$, `linearDitherSolution ε ω ξ₀ R` is
differentiable on $\mathbb{R}$. -/
theorem differentiable_linearDitherSolution (ε : ℝ) {ω : ℝ} (hω : ω ≠ 0) (ξ₀ : ℝ) {R : ℝ → ℝ}
    (hR : Continuous R) :
    Differentiable ℝ (linearDitherSolution ε ω ξ₀ R) :=
  fun t ↦ (hasDerivAt_linearDitherSolution ε hω ξ₀ hR t).differentiableAt

/-- For continuous forcing $R$ and $\omega \neq 0$, the variation-of-parameters solution
`linearDitherSolution ε ω ξ₀ R` satisfies the ODE
$\dot{\xi}(t) - 2\epsilon\sin^2(\omega t)\xi(t) = R(t)$. -/
theorem deriv_linearDitherSolution (ε : ℝ) {ω : ℝ} (hω : ω ≠ 0) (ξ₀ : ℝ) {R : ℝ → ℝ}
    (hR : Continuous R) (t : ℝ) :
    deriv (linearDitherSolution ε ω ξ₀ R) t -
      2 * ε * Real.sin (ω * t) ^ 2 * linearDitherSolution ε ω ξ₀ R t = R t := by
  rw [(hasDerivAt_linearDitherSolution ε hω ξ₀ hR t).deriv]; ring

/-- For continuous forcing $R$ and $\omega \neq 0$, `linearDitherSolution ε ω ξ₀ R` belongs to
$C^1(\mathbb{R})$. -/
theorem contDiff_linearDitherSolution (ε : ℝ) {ω : ℝ} (hω : ω ≠ 0) (ξ₀ : ℝ) {R : ℝ → ℝ}
    (hR : Continuous R) :
    ContDiff ℝ 1 (linearDitherSolution ε ω ξ₀ R) := by
  rw [contDiff_one_iff_deriv]
  have hdiff := differentiable_linearDitherSolution ε hω ξ₀ hR
  refine ⟨hdiff, ?_⟩
  have hderiv_eq : deriv (linearDitherSolution ε ω ξ₀ R) =
      fun t : ℝ ↦ 2 * ε * Real.sin (ω * t) ^ 2 * linearDitherSolution ε ω ξ₀ R t + R t :=
    funext (fun t ↦ (hasDerivAt_linearDitherSolution ε hω ξ₀ hR t).deriv)
  rw [hderiv_eq]
  have hsin_cont : Continuous (fun t : ℝ ↦ 2 * ε * Real.sin (ω * t) ^ 2) := by fun_prop
  exact (hsin_cont.mul hdiff.continuous).add hR

/-- Any differentiable solution $\xi$ to $\dot{\xi}(t) - 2\epsilon\sin^2(\omega t)\xi(t) = R(t)$
with continuous forcing $R$ and $\omega \neq 0$ is uniquely given by the variation-of-parameters
formula `linearDitherSolution ε ω (ξ 0) R t`. -/
theorem eq_linearDitherSolution_of_ode (ε : ℝ) {ω : ℝ} (hω : ω ≠ 0) {R ξ : ℝ → ℝ}
    (hR : Continuous R) (hξ : Differentiable ℝ ξ)
    (hode : ∀ t : ℝ, deriv ξ t - 2 * ε * Real.sin (ω * t) ^ 2 * ξ t = R t) (t : ℝ) :
    ξ t = linearDitherSolution ε ω (ξ 0) R t := by
  let g : ℝ → ℝ := fun s ↦ ξ s * periodicDitherIntegratingFactor (-ε) ω s
  have hg_deriv : ∀ s : ℝ, HasDerivAt g ((linearDitherFactor ε ω s)⁻¹ * R s) s := by
    intro s
    have h := hasDerivAt_mul_periodicDitherIntegratingFactor (-ε) hω hξ s
    have heq : deriv ξ s + 2 * (-ε) * Real.sin (ω * s) ^ 2 * ξ s = R s := by linarith [hode s]
    have hinv : periodicDitherIntegratingFactor (-ε) ω s = (linearDitherFactor ε ω s)⁻¹ := by
      rw [periodicDitherIntegratingFactor_def, linearDitherFactor_def, ← Real.exp_neg]
      congr 1; ring
    rw [heq, hinv] at h; exact h
  have hint_cont : Continuous (fun s : ℝ ↦ (linearDitherFactor ε ω s)⁻¹ * R s) := by
    have hpos : ∀ s : ℝ, linearDitherFactor ε ω s ≠ 0 :=
      fun s ↦ (linearDitherFactor_pos ε ω s).ne'
    exact (Continuous.inv₀ (continuous_linearDitherFactor ε ω) hpos).mul hR
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hg_deriv s) (hint_cont.intervalIntegrable 0 t)
  have hg0 : g 0 = ξ 0 := by simp [g]
  have hgt : g t = ξ 0 + ∫ s in (0 : ℝ)..t, (linearDitherFactor ε ω s)⁻¹ * R s := by
    linarith [hftc, hg0]
  rw [linearDitherSolution_def, ← hgt]; dsimp [g]
  calc
    ξ t = ξ t * (linearDitherFactor ε ω t * periodicDitherIntegratingFactor (-ε) ω t) := by
      rw [linearDitherFactor_mul_inv, mul_one]
    _ = linearDitherFactor ε ω t * (ξ t * periodicDitherIntegratingFactor (-ε) ω t) := by ring

/-- Upper exponential bound on the linear dither factor for $\epsilon, \omega > 0$. -/
theorem linearDitherFactor_le {ε ω : ℝ} (hε : 0 < ε) (hω : 0 < ω) (t : ℝ) :
    linearDitherFactor ε ω t ≤ Real.exp (ε * t + ε / (2 * ω)) := by
  rw [linearDitherFactor_def]
  apply Real.exp_le_exp.mpr
  have hsin : -1 ≤ Real.sin (2 * ω * t) := Real.neg_one_le_sin (2 * ω * t)
  have h1 : -ε ≤ ε * Real.sin (2 * ω * t) := by nlinarith
  have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * ω)
  linarith [neg_div (2 * ω) ε]

/-- Bound on the reciprocal linear dither factor for $\epsilon, \omega > 0$. -/
theorem inv_linearDitherFactor_le {ε ω : ℝ} (hε : 0 < ε) (hω : 0 < ω) (s : ℝ) :
    (linearDitherFactor ε ω s)⁻¹ ≤ Real.exp (-ε * s + ε / (2 * ω)) := by
  rw [linearDitherFactor_def, ← Real.exp_neg]
  apply Real.exp_le_exp.mpr
  have hsin : Real.sin (2 * ω * s) ≤ 1 := Real.sin_le_one (2 * ω * s)
  have hdiv : ε * Real.sin (2 * ω * s) / (2 * ω) ≤ ε / (2 * ω) :=
    div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  linarith

/-- A priori estimate for solutions of $\dot{\xi}(t) - 2\epsilon\sin^2(\omega t)\xi(t) = R(t)$:
for $\epsilon, \omega > 0$, continuous forcing $R$, and $t \in [0, \frac{1}{2\epsilon}]$,
$|\xi(t)| \le |\xi(0)| e^{\frac{\epsilon}{2\omega}} e^{\epsilon t} +
2 e^{\frac{\epsilon}{\omega}} \int_0^t |R(s)|\,ds$. -/
theorem estimateLem1 {ε ω : ℝ} (hε : 0 < ε) (hω : 0 < ω) {R ξ : ℝ → ℝ}
    (hR : Continuous R) (hξ : Differentiable ℝ ξ)
    (hode : ∀ t : ℝ, deriv ξ t - 2 * ε * Real.sin (ω * t) ^ 2 * ξ t = R t)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / (2 * ε)) :
    |ξ t| ≤
      |ξ 0| * Real.exp (ε / (2 * ω)) * Real.exp (ε * t) +
        2 * Real.exp (ε / ω) * ∫ s in (0 : ℝ)..t, |R s| := by
  rw [eq_linearDitherSolution_of_ode ε hω.ne' hR hξ hode t, linearDitherSolution_def]
  have hF_pos : 0 < linearDitherFactor ε ω t := linearDitherFactor_pos ε ω t
  rw [abs_mul, abs_of_pos hF_pos]
  have htri : |ξ 0 + ∫ s in (0 : ℝ)..t, (linearDitherFactor ε ω s)⁻¹ * R s| ≤
      |ξ 0| + |∫ s in (0 : ℝ)..t, (linearDitherFactor ε ω s)⁻¹ * R s| := abs_add_le _ _
  have hint_cont1 : Continuous (fun s : ℝ ↦ (linearDitherFactor ε ω s)⁻¹ * R s) := by
    have hpos : ∀ s : ℝ, linearDitherFactor ε ω s ≠ 0 :=
      fun s ↦ (linearDitherFactor_pos ε ω s).ne'
    exact (Continuous.inv₀ (continuous_linearDitherFactor ε ω) hpos).mul hR
  have hint_cont2 :
      Continuous (fun s : ℝ ↦ Real.exp (ε / (2 * ω)) * (Real.exp (-ε * s) * |R s|)) := by fun_prop
  have hint_abs : |∫ s in (0 : ℝ)..t, (linearDitherFactor ε ω s)⁻¹ * R s| ≤
      ∫ s in (0 : ℝ)..t, |(linearDitherFactor ε ω s)⁻¹ * R s| :=
    intervalIntegral.abs_integral_le_integral_abs ht0
  have hint_mono : (∫ s in (0 : ℝ)..t, |(linearDitherFactor ε ω s)⁻¹ * R s|) ≤
      Real.exp (ε / (2 * ω)) * ∫ s in (0 : ℝ)..t, Real.exp (-ε * s) * |R s| := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht0
      (hint_cont1.abs.intervalIntegrable 0 t) (hint_cont2.intervalIntegrable 0 t) ?_
    intro s _
    have hinv_pos : 0 < (linearDitherFactor ε ω s)⁻¹ :=
      inv_pos.mpr (linearDitherFactor_pos ε ω s)
    rw [abs_mul, abs_of_pos hinv_pos]
    have hinv_le := inv_linearDitherFactor_le hε hω s
    have hexp_split : Real.exp (-ε * s + ε / (2 * ω)) * |R s| =
        Real.exp (ε / (2 * ω)) * (Real.exp (-ε * s) * |R s|) := by
      rw [← mul_assoc, ← Real.exp_add]; ring_nf
    rw [← hexp_split]
    exact mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)
  have hest0 := estimateLem0 hε hR.abs (fun s ↦ abs_nonneg (R s)) ht0 ht1
  have hF_le := linearDitherFactor_le hε hω t
  have hterm1 : linearDitherFactor ε ω t * |ξ 0| ≤
      |ξ 0| * Real.exp (ε / (2 * ω)) * Real.exp (ε * t) := by
    have hsplit : Real.exp (ε * t + ε / (2 * ω)) * |ξ 0| =
        |ξ 0| * Real.exp (ε / (2 * ω)) * Real.exp (ε * t) := by rw [Real.exp_add]; ring
    rw [← hsplit]
    exact mul_le_mul_of_nonneg_right hF_le (abs_nonneg _)
  have hterm2 : linearDitherFactor ε ω t *
      |∫ s in (0 : ℝ)..t, (linearDitherFactor ε ω s)⁻¹ * R s| ≤
      2 * Real.exp (ε / ω) * ∫ s in (0 : ℝ)..t, |R s| := by
    have h1 := (hint_abs.trans hint_mono).trans
      (mul_le_mul_of_nonneg_left hest0 (Real.exp_pos _).le)
    have h2 := mul_le_mul hF_le h1 (abs_nonneg _) (Real.exp_pos _).le
    have hexp_comb : Real.exp (ε * t + ε / (2 * ω)) * Real.exp (ε / (2 * ω)) *
        Real.exp (-ε * t) = Real.exp (ε / ω) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1
      have hω0 : ω ≠ 0 := hω.ne'; field_simp; ring
    have h3 : Real.exp (ε * t + ε / (2 * ω)) *
        (Real.exp (ε / (2 * ω)) * (2 * Real.exp (-ε * t) * ∫ s in (0 : ℝ)..t, |R s|)) =
        2 * Real.exp (ε / ω) * ∫ s in (0 : ℝ)..t, |R s| := by
      calc
        Real.exp (ε * t + ε / (2 * ω)) *
            (Real.exp (ε / (2 * ω)) * (2 * Real.exp (-ε * t) * ∫ s in (0 : ℝ)..t, |R s|))
            = 2 * (Real.exp (ε * t + ε / (2 * ω)) * Real.exp (ε / (2 * ω)) *
                Real.exp (-ε * t)) * ∫ s in (0 : ℝ)..t, |R s| := by ring
        _ = 2 * Real.exp (ε / ω) * ∫ s in (0 : ℝ)..t, |R s| := by rw [hexp_comb]
    linarith
  calc
    linearDitherFactor ε ω t * |ξ 0 + ∫ s in (0 : ℝ)..t, (linearDitherFactor ε ω s)⁻¹ * R s|
        ≤ linearDitherFactor ε ω t *
            (|ξ 0| + |∫ s in (0 : ℝ)..t, (linearDitherFactor ε ω s)⁻¹ * R s|) :=
          mul_le_mul_of_nonneg_left htri hF_pos.le
    _ = linearDitherFactor ε ω t * |ξ 0| +
          linearDitherFactor ε ω t * |∫ s in (0 : ℝ)..t, (linearDitherFactor ε ω s)⁻¹ * R s| := by
          ring
    _ ≤ |ξ 0| * Real.exp (ε / (2 * ω)) * Real.exp (ε * t) +
          2 * Real.exp (ε / ω) * ∫ s in (0 : ℝ)..t, |R s| := add_le_add hterm1 hterm2

/-- Counterexample showing that the literal inequality of `estimateLem1` fails for every
$\epsilon > 0$ and $\omega < 0$: with $R(t) = 0$ and
$\xi(t) = \exp(\epsilon t - \frac{\epsilon\sin(2\omega t)}{2\omega})$, the bound is violated at
$t = \min(\frac{1}{2\epsilon}, -\frac{1}{4\omega}) \in [0, \frac{1}{2\epsilon}]$. -/
theorem estimateLem1_neg_omega_counterexample {ε ω : ℝ} (hε : 0 < ε) (hω : ω < 0) :
    let R : ℝ → ℝ := fun _ ↦ 0
    let ξ : ℝ → ℝ := fun t ↦ Real.exp (ε * t - ε * Real.sin (2 * ω * t) / (2 * ω))
    let t : ℝ := min (1 / (2 * ε)) (-1 / (4 * ω))
    Continuous R ∧ Differentiable ℝ ξ ∧
      (∀ s : ℝ, deriv ξ s - 2 * ε * Real.sin (ω * s) ^ 2 * ξ s = R s) ∧
      0 ≤ t ∧ t ≤ 1 / (2 * ε) ∧
      |ξ 0| * Real.exp (ε / (2 * ω)) * Real.exp (ε * t) +
        2 * Real.exp (ε / ω) * ∫ s in (0 : ℝ)..t, |R s| < |ξ t| := by
  intro R ξ t
  have hR_cont : Continuous R := continuous_const
  have hξ_hasDeriv : ∀ s : ℝ, HasDerivAt ξ (ξ s * (2 * ε * Real.sin (ω * s) ^ 2)) s :=
    fun s ↦ (hasDerivAt_periodicDitherExponent ε hω.ne s).exp
  have hξ_diff : Differentiable ℝ ξ := fun s ↦ (hξ_hasDeriv s).differentiableAt
  have hξ_ode : ∀ s : ℝ, deriv ξ s - 2 * ε * Real.sin (ω * s) ^ 2 * ξ s = R s := fun s ↦ by
    rw [(hξ_hasDeriv s).deriv]
    change ξ s * (2 * ε * Real.sin (ω * s) ^ 2) - 2 * ε * Real.sin (ω * s) ^ 2 * ξ s = 0
    ring
  have ht1_pos : 0 < 1 / (2 * ε) := by positivity
  have ht2_pos : 0 < -1 / (4 * ω) := div_pos_of_neg_of_neg (by norm_num) (by linarith)
  have ht_pos : 0 < t := lt_min ht1_pos ht2_pos
  have ht0 : 0 ≤ t := ht_pos.le
  have ht1 : t ≤ 1 / (2 * ε) := min_le_left (1 / (2 * ε)) (-1 / (4 * ω))
  have ht2 : t ≤ -1 / (4 * ω) := min_le_right (1 / (2 * ε)) (-1 / (4 * ω))
  have h2ωt_neg : 2 * ω * t < 0 := mul_neg_of_neg_of_pos (by linarith) ht_pos
  have hmul_le : (-1 / (4 * ω)) * (-(2 * ω)) = 1 / 2 := by
    have h4ω_ne : 4 * ω ≠ 0 := by linarith
    calc
      (-1 / (4 * ω)) * (-(2 * ω)) = (1 / 2) * ((4 * ω) / (4 * ω)) := by ring
      _ = 1 / 2 := by rw [div_self h4ω_ne, mul_one]
  have hneg_2ωt_le : -(2 * ω * t) ≤ 1 / 2 := by
    have hmul : t * (-(2 * ω)) ≤ (-1 / (4 * ω)) * (-(2 * ω)) :=
      mul_le_mul_of_nonneg_right ht2 (by linarith)
    have hlhs : -(2 * ω * t) = t * (-(2 * ω)) := by ring
    linarith [hmul, hmul_le, hlhs]
  have hsin_abs : |Real.sin (2 * ω * t)| ≤ |2 * ω * t| := Real.abs_sin_le_abs
  rw [abs_of_neg h2ωt_neg] at hsin_abs
  have hsin_lower : -(1 / 2 : ℝ) ≤ Real.sin (2 * ω * t) :=
    (abs_le.mp (hsin_abs.trans hneg_2ωt_le)).1
  have hsin_add_pos : 0 < 1 + Real.sin (2 * ω * t) := by linarith
  have hpos_coeff : 0 < ε / (-(2 * ω)) := div_pos hε (by linarith)
  have hprod_pos : 0 < (ε / (-(2 * ω))) * (1 + Real.sin (2 * ω * t)) :=
    mul_pos hpos_coeff hsin_add_pos
  have hexp_gap :
      ε * t - ε * Real.sin (2 * ω * t) / (2 * ω) - (ε * t + ε / (2 * ω)) =
        (ε / (-(2 * ω))) * (1 + Real.sin (2 * ω * t)) := by
    rw [div_neg]; ring
  have hexp_lt : ε * t + ε / (2 * ω) < ε * t - ε * Real.sin (2 * ω * t) / (2 * ω) := by
    linarith [hprod_pos, hexp_gap]
  have hξ0 : ξ 0 = 1 := by
    have hexp0 : ε * 0 - ε * Real.sin (2 * ω * 0) / (2 * ω) = 0 := by
      simp only [mul_zero, Real.sin_zero, zero_div, sub_zero]
    dsimp only [ξ]
    rw [hexp0, Real.exp_zero]
  have hint_R : ∫ s in (0 : ℝ)..t, |R s| = 0 := by
    have hzero : (fun s : ℝ ↦ |R s|) = fun _ ↦ (0 : ℝ) := funext (fun _ ↦ abs_zero)
    rw [hzero, intervalIntegral.integral_zero]
  have hξt_pos : 0 < ξ t := Real.exp_pos (ε * t - ε * Real.sin (2 * ω * t) / (2 * ω))
  have hlt :
      |ξ 0| * Real.exp (ε / (2 * ω)) * Real.exp (ε * t) +
        2 * Real.exp (ε / ω) * ∫ s in (0 : ℝ)..t, |R s| < |ξ t| := by
    rw [hξ0, abs_one, hint_R, mul_zero, add_zero, one_mul, abs_of_pos hξt_pos]
    rw [← Real.exp_add, add_comm (ε / (2 * ω)) (ε * t)]
    exact Real.exp_lt_exp.mpr hexp_lt
  exact ⟨hR_cont, hξ_diff, hξ_ode, ht0, ht1, hlt⟩

end Papers.arxiv_2203_11696
