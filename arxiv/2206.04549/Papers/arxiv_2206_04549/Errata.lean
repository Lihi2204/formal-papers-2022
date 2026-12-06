module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishesh Jain, Ashwin Sah, Mehtaab Sawhney,
   "Spencer's theorem in nearly input-sparsity time", arXiv:2206.04549 (v1),
   https://arxiv.org/abs/2206.04549. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_04549.GaussianStability
public import Papers.arxiv_2206_04549.SumTree

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Errata Counterexamples for `arXiv:2206.04549v1`

This module formalizes compiling, genuine-carrier counterexamples to errata in
`arXiv:2206.04549v1` (`main.tex`), verified under standard Lean
axioms:

1. **Corollary 3.5 (`lem:submultiplicative`, `main.tex:379-382`) fails at $\delta = 0$**:
   Corollary 3.5 states that for all $0 \le \varepsilon \le c_{3.5}$, $\delta \in [0, 1]$, and
   $C \ge C_{3.5}(\delta)$,
   $\mathbb{P}_{C' \sim \mathrm{Unif}[C, 2C]}[\mathrm{Opt}_A(C' + C \varepsilon) -
   \mathrm{Opt}_A(C') \le \delta \varepsilon \sqrt{n}] \ge 5/6$, while line 393 of its proof
   divides by $\delta$. For $A = \mathbf{1}_{1 \times n}$ ($\lVert A \rVert_{1 \to \infty} \le 1$)
   and any $C > 0$, $\varepsilon > 0$, for all sufficiently large $n$ and every
   $C' \in [C, 2C]$, we prove $\mathrm{Opt}_A(C') < \mathrm{Opt}_A(C' + C \varepsilon)$ strictly,
   so the event at $\delta = 0$ is empty and has measure $0 < 5/6$.
2. **Lemma 5.2 (`lem:low-regret`, `main.tex:586-596`) regret sign and recurrence typo**:
   The display inequality at `main.tex:593` writes
   $\max_{x \in \mathcal{C}} \sum v_i^{\mathsf{T}} x - \sum v_i^{\mathsf{T}} x_i$ (reversed
   sign relative to minimization), which fails on $n = 1, T = 8, \eta = 1/2, v_i = (1),
   x_{\max} = (1)$ for both `intendedLraSeq` and `literalLraSeq`. Moreover, `main.tex:589`
   writes $x_{i+1} = \mathrm{LRA}(v_i, x_{i-1})$ for $i \ge 1$ leaving $x_1$ unspecified; even
   with the corrected minimization regret sign, `literalLraSeq` violates the $\sqrt{2/T}$ bound
   at $n = 1, T = 8$ for $v_i = (1), x_1 = (1)$ and for alternating $w_i = ((-1)^{i-1})$ even
   with $x_1 = (0)$.
3. **Proposition 2.4 (`prop:solve-program`, `main.tex:470`) proof rescaling failure**:
   Proposition 2.4's proof at `main.tex:470` sets $z := (1 - (\log n)^{-3}) x$ for an approximate
   MWU point $x$ satisfying $\|Ax\|_\infty \le C\sqrt{n\log(m/n + 2)} + \sqrt{n}/(\log n)^3$.
   For any $n \ge 100, 0 \le C \le 1/2$ ($m = n$), and already at $C = 1, m = 1, n = 100$, an
   $x$ saturating the MWU error bound has $z \notin \Gamma_{A, C}$. (Proposition 2.4 itself still
   holds for all $0 < C \le \sqrt{\log n}/3$, as formalized in `SolveProgram.lean`.)
4. **Theorem A.1 (`thm:sparse-coloring`, `main.tex:720-723`) missing $m, n \ge 2$ guard**:
   Theorem A.1 states $\|Av\|_\infty \le C_{\mathrm{A.1}} \|A\|_{1 \to 2} \sqrt{(\log m)(\log n)}$
   for arbitrary $A \in \mathbb{R}^{m \times n}$. Whenever $m = 1$ (including $m < n/(\log n)^2$ in
   `main.tex:727`), $\sqrt{(\log 1)(\log n)} = 0$, whereas on `allOnesRowMatrix n` ($1 \times n$
   all-ones) for any odd $n \ge 3$, every $v \in \{\pm 1\}^n$ satisfies $\|Av\|_\infty \ge 1 > 0$.
5. **Algorithm 1 (`algo:opt-actual`, `main.tex:652, 664, 686`) iteration count and weight sign**:
   `main.tex:652` sets $T \leftarrow (\log m)\varepsilon^{-2}$ (vanishing at $m = 1$ and smaller
   than $4\varepsilon^{-2}$ at $m = 2$), and `main.tex:664, 686` updates weights by
   $1 - \eta v + \eta^2 v^2$ (wrong linear sign for dual maximization over $\Delta_m$, shrinking
   high-value rows instead of increasing them as `quadFactor` $1 + \eta v + \eta^2 v^2$ does).

## Main declarations

- `Papers.arxiv_2206_04549.allOnesRowMatrix`: $1 \times n$ all-ones counterexample matrix.
- `Papers.arxiv_2206_04549.optProgram_allOnesRowMatrix_lt_add`,
  `Papers.arxiv_2206_04549.erratum_corollary_3_5_counterexample_at_delta_zero`: proof that
  Corollary 3.5 fails at $\delta = 0$ for every $C > 0$ and $\varepsilon > 0$.
- `Papers.arxiv_2206_04549.rescaledCube`, `Papers.arxiv_2206_04549.literalLraSeq`,
  `Papers.arxiv_2206_04549.intendedLraSeq`,
  `Papers.arxiv_2206_04549.erratum_lemma_5_2_recurrence_counterexample`: direct regret
  counterexamples for Lemma 5.2 (`main.tex:589, 593`).
- `Papers.arxiv_2206_04549.erratum_solve_program_rescaling_counterexample`,
  `Papers.arxiv_2206_04549.erratum_solve_program_rescaling_unit_C_counterexample`:
  counterexamples to the $(1 - (\log n)^{-3}) x$ feasibility rescaling in `main.tex:470`.
- `Papers.arxiv_2206_04549.erratum_sparse_coloring_unit_dim_counterexample`: counterexample to
  Theorem A.1 (`thm:sparse-coloring`) at $m = 1$ for all odd $n \ge 3$.
- `Papers.arxiv_2206_04549.erratum_algorithm_1_steps_and_weight_counterexample`: counterexample
  for Algorithm 1 (`main.tex:652, 664, 686`).

## Source correspondence

Corresponds to `arXiv:2206.04549v1` (`main.tex`), Equation (4)
(`eq:lin-prog`, line 322), Proposition 2.4 (`prop:solve-program`, lines 271--282 and 466--471),
Corollary 3.5 (`lem:submultiplicative`, lines 379--402), Lemma 5.2 (`lem:low-regret`,
lines 586--610), Algorithm 1 (`algo:opt-actual`, lines 652--691), and Theorem A.1
(`thm:sparse-coloring`, lines 720--727).
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace Papers.arxiv_2206_04549

/-! ### Section 1: Counterexample to Corollary 3.5 at $\delta = 0$ -/

section Corollary35Erratum


/-- The $1 \times n$ all-ones matrix $\mathbf{1}_{1 \times n}$ used to refute Corollary 3.5 at
$\delta = 0$. -/
def allOnesRowMatrix (n : ℕ) : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ _ ↦ 1

/-- Definitional formula for `allOnesRowMatrix`. -/
lemma allOnesRowMatrix_def (n : ℕ) : allOnesRowMatrix n = Matrix.of fun _ _ ↦ 1 := by rfl

/-- Entrywise evaluation of `allOnesRowMatrix`. -/
@[simp, grind =] lemma allOnesRowMatrix_apply (n : ℕ) (i : Fin 1) (j : Fin n) :
    allOnesRowMatrix n i j = 1 := by rfl

/-- The $1 \times n$ all-ones matrix satisfies $\lVert A \rVert_{1 \to \infty} \le 1$. -/
theorem maxEntryNorm_allOnesRowMatrix_le (n : ℕ) : maxEntryNorm (allOnesRowMatrix n) ≤ 1 := by
  rw [maxEntryNorm_le_iff (allOnesRowMatrix n) zero_le_one]
  intro i j; simp

/-- For any $C > 0$ and $\varepsilon > 0$, the Spencer threshold for $m = 1$ at scale
$2C + C\varepsilon$ is strictly less than $n$ for all sufficiently large $n$. -/
theorem exists_spencerThreshold_allOnesRowMatrix_lt {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      Discrepancy.spencerThreshold 1 n (2 * C + C * ε) < (n : ℝ) := by
  let K : ℝ := 2 * C + C * ε
  have hK : 0 < K := by positivity
  refine ⟨⌈2 * K ^ 2⌉₊ + 1, by omega, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn_gt : 2 * K ^ 2 < (n : ℝ) := by
    have hceil : 2 * K ^ 2 ≤ (⌈2 * K ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have hn_cast : (⌈2 * K ^ 2⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlog_le : Real.log ((1 : ℝ) / (n : ℝ) + 2) ≤ 2 := by
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
    have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [hsq]; nlinarith
    have harg : (1 : ℝ) / (n : ℝ) + 2 ≤ 3 := by
      have : (1 : ℝ) / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.mpr hn1) hn_pos.le
      linarith
    rw [← Real.exp_le_exp, Real.exp_log (by positivity)]; linarith
  have hsqrt_le : √((n : ℝ) * Real.log ((1 : ℝ) / (n : ℝ) + 2)) ≤ √(2 * (n : ℝ)) :=
    Real.sqrt_le_sqrt (by nlinarith)
  rw [Discrepancy.spencerThreshold_apply]; simp only [Nat.cast_one]
  calc
    K * √((n : ℝ) * Real.log ((1 : ℝ) / (n : ℝ) + 2))
      ≤ K * √(2 * (n : ℝ)) := mul_le_mul_of_nonneg_left hsqrt_le hK.le
    _ < (n : ℝ) := by
      conv_rhs => rw [← Real.sqrt_sq hn_pos.le]
      have hK_sq : K = √(K ^ 2) := (Real.sqrt_sq hK.le).symm
      rw [hK_sq, ← Real.sqrt_mul (sq_nonneg K)]
      exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)

private lemma gaussianReal_Icc_one_add_pos {η : ℝ} (hη : 0 < η) :
    0 < (gaussianReal 0 1).real (Set.Icc (1 : ℝ) (1 + η)) := by
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Icc 1 (1 + η)),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun x _ ↦
      gaussianPDFReal_nonneg 0 1 x)]
  have h_pos_on : ∀ x ∈ Set.Icc (1 : ℝ) (1 + η),
      gaussianPDFReal 0 1 (1 + η) ≤ gaussianPDFReal 0 1 x := by
    intro x hx
    rw [TauCeti.Probability.gaussianPDFReal_zero_one,
      TauCeti.Probability.gaussianPDFReal_zero_one]
    have hsq : x ^ 2 ≤ (1 + η) ^ 2 := by nlinarith [hx.1, hx.2]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have h_lb : gaussianPDFReal 0 1 (1 + η) * η ≤
      ∫ x in Set.Icc (1 : ℝ) (1 + η), gaussianPDFReal 0 1 x := by
    calc
      gaussianPDFReal 0 1 (1 + η) * η
        = ∫ _ in Set.Icc (1 : ℝ) (1 + η), gaussianPDFReal 0 1 (1 + η) := by
          rw [setIntegral_const, Measure.real, Real.volume_Icc]
          have hsub : 1 + η - 1 = η := by ring
          rw [hsub, ENNReal.toReal_ofReal hη.le, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in Set.Icc (1 : ℝ) (1 + η), gaussianPDFReal 0 1 x :=
          setIntegral_mono_on (integrableOn_const (by simp))
            (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Icc h_pos_on
  linarith [mul_pos (gaussianPDFReal_pos 0 1 (1 + η) one_ne_zero) hη]

/-- For $A = \mathbf{1}_{1 \times n}$, $C > 0$, $\varepsilon > 0$, and $n \ge 1$ with
$\mathrm{spencerThreshold}\,1\,n\,(2C + C\varepsilon) < n$, every $C' \in [C, 2C]$ satisfies
$\mathrm{Opt}_A(C') < \mathrm{Opt}_A(C' + C\varepsilon)$ strictly. -/
theorem optProgram_allOnesRowMatrix_lt_add {C ε C' : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (hC' : C' ∈ Set.Icc C (2 * C)) {n : ℕ} (hn : 1 ≤ n)
    (hthresh : Discrepancy.spencerThreshold 1 n (2 * C + C * ε) < (n : ℝ)) :
    optProgram (allOnesRowMatrix n) C' < optProgram (allOnesRowMatrix n) (C' + C * ε) := by
  let A := allOnesRowMatrix n
  let C'' := C' + C * ε
  let R₁ := Discrepancy.spencerThreshold 1 n C'
  let R₂ := Discrepancy.spencerThreshold 1 n C''
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hC'_pos : 0 < C' := hC.trans_le hC'.1
  have hC''_le : C'' ≤ 2 * C + C * ε := by linarith [hC'.2]
  have hlog_pos : 0 < Real.log ((1 : ℝ) / (n : ℝ) + 2) :=
    Real.log_pos (by linarith [show (0 : ℝ) < (1 : ℝ) / (n : ℝ) by positivity])
  have hR₁_pos : 0 < R₁ := by
    dsimp [R₁]; rw [Discrepancy.spencerThreshold_apply]; simp only [Nat.cast_one]
    exact mul_pos hC'_pos (Real.sqrt_pos.mpr (mul_pos hn_pos hlog_pos))
  have hR_gap : R₂ - R₁ = (C * ε) * √((n : ℝ) * Real.log ((1 : ℝ) / (n : ℝ) + 2)) := by
    dsimp [R₁, R₂, C'']
    rw [Discrepancy.spencerThreshold_apply, Discrepancy.spencerThreshold_apply]
    simp only [Nat.cast_one]; ring
  have hR_lt : R₁ < R₂ := by
    linarith [mul_pos (mul_pos hC hε) (Real.sqrt_pos.mpr (mul_pos hn_pos hlog_pos))]
  have hR₂_lt_n : R₂ < (n : ℝ) :=
    (Discrepancy.spencerThreshold_mono_C 1 n hC''_le).trans_lt hthresh
  let η : ℝ := (R₂ - R₁) / (2 * (n : ℝ))
  have hη_pos : 0 < η := div_pos (sub_pos.mpr hR_lt) (mul_pos two_pos hn_pos)
  let E : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n ↦ Set.Icc (1 : ℝ) (1 + η)
  have hE_meas : MeasurableSet E := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hE_pos : 0 < (Discrepancy.gaussianPiFin n).real E := by
    rw [Discrepancy.gaussianPi_real_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_pos (gaussianReal_Icc_one_add_pos hη_pos) n
  have h_gap_on_E : ∀ g ∈ E, lpMax A C' g + (R₂ - R₁) / 2 ≤ lpMax A C'' g := by
    intro g hg; rw [Set.mem_univ_pi] at hg
    have h_ub : lpMax A C' g ≤ R₁ + (R₂ - R₁) / 2 := by
      refine lpMax_le_of_forall ⟨0, Discrepancy.zero_mem_spencerBody A hC'_pos.le⟩ g ?_
      intro y hy
      have hsum_y : ∑ j : Fin n, y j ≤ R₁ := by
        have h0 := hy.2 0; simp only [A, allOnesRowMatrix_apply, one_mul] at h0
        exact (le_abs_self _).trans h0
      have hsum_diff : ∑ j : Fin n, (g j - 1) * y j ≤ (R₂ - R₁) / 2 := by
        calc
          ∑ j : Fin n, (g j - 1) * y j ≤ ∑ _ : Fin n, η := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hgj : 0 ≤ g j - 1 ∧ g j - 1 ≤ η :=
              ⟨by linarith [(hg j).1], by linarith [(hg j).2]⟩
            have hyj : y j ≤ 1 := (le_abs_self _).trans (hy.1 j)
            nlinarith
          _ = (n : ℝ) * η := by simp
          _ = (R₂ - R₁) / 2 := by dsimp [η]; field_simp
      have hsplit : dotProd g y = ∑ j : Fin n, (g j - 1) * y j + ∑ j : Fin n, y j := by
        simp only [dotProd_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    let yStar : Fin n → ℝ := fun _ ↦ R₂ / (n : ℝ)
    have hyStar_mem : yStar ∈ Discrepancy.spencerBody A C'' := by
      rw [Discrepancy.mem_spencerBody_iff]
      refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
      · dsimp [yStar]; rw [abs_of_pos (div_pos (hR₁_pos.trans hR_lt) hn_pos), div_le_one hn_pos]
        exact hR₂_lt_n.le
      · fin_cases i
        simp only [A, allOnesRowMatrix_apply, one_mul, yStar, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [mul_div_cancel₀ _ hn_pos.ne', abs_of_pos (hR₁_pos.trans hR_lt)]
    have h_lb : R₂ ≤ lpMax A C'' g := by
      refine le_trans ?_ (le_lpMax_of_mem hyStar_mem)
      calc
        R₂ = ∑ _ : Fin n, R₂ / (n : ℝ) := by simp [mul_div_cancel₀ _ hn_pos.ne']
        _ ≤ ∑ j : Fin n, g j * yStar j := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          dsimp [yStar]; nlinarith [(hg j).1, div_pos (hR₁_pos.trans hR_lt) hn_pos]
        _ = dotProd g yStar := by rfl
    linarith
  let μ := Discrepancy.gaussianPiFin n
  have hint1 : Integrable (lpMax A C') μ := integrable_lpMax A hC'_pos.le
  have hint2 : Integrable (lpMax A C'') μ := integrable_lpMax A (by positivity)
  have hint_ind : Integrable (E.indicator fun _ : Fin n → ℝ ↦ (R₂ - R₁) / 2) μ :=
    (integrable_const ((R₂ - R₁) / 2)).indicator hE_meas
  have hpoint : lpMax A C' + E.indicator (fun _ ↦ (R₂ - R₁) / 2) ≤ lpMax A C'' := by
    intro g; by_cases hg : g ∈ E
    · simpa [Pi.add_apply, Set.indicator_of_mem hg] using h_gap_on_E g hg
    · simpa [Pi.add_apply, Set.indicator_of_notMem hg] using
        lpMax_mono_C A hC'_pos.le (by linarith [mul_pos hC hε]) g
  have hint_mono :
      ∫ g, lpMax A C' g ∂μ + ((R₂ - R₁) / 2) * μ.real E ≤ ∫ g, lpMax A C'' g ∂μ := by
    calc
      ∫ g, lpMax A C' g ∂μ + ((R₂ - R₁) / 2) * μ.real E
        = ∫ g, lpMax A C' g ∂μ + ∫ g, E.indicator (fun _ ↦ (R₂ - R₁) / 2) g ∂μ := by
          rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_comm]
      _ = ∫ g, (lpMax A C' + E.indicator fun _ ↦ (R₂ - R₁) / 2) g ∂μ :=
          (integral_add hint1 hint_ind).symm
      _ ≤ ∫ g, lpMax A C'' g ∂μ := integral_mono (hint1.add hint_ind) hint2 hpoint
  have hstrict_int : ∫ g, lpMax A C' g ∂μ < ∫ g, lpMax A C'' g ∂μ := by
    linarith [mul_pos (half_pos (sub_pos.mpr hR_lt)) hE_pos]
  rw [optProgram_def, optProgram_def]
  exact div_lt_div_of_pos_right hstrict_int (Real.sqrt_pos.mpr hn_pos)

/-- **Counterexample to Corollary 3.5 (`lem:submultiplicative`, `main.tex:379-382`) at
$\delta = 0$**: for every $C > 0$ and $\varepsilon > 0$, there exists $N \ge 1$ such that for all
$n \ge N$, $A = \mathbf{1}_{1 \times n}$ satisfies $\lVert A \rVert_{1 \to \infty} \le 1$, yet
$\mathrm{Opt}_A(C' + C\varepsilon) - \mathrm{Opt}_A(C') > 0 = 0 \cdot \varepsilon \sqrt{n}$ for
every $C' \in [C, 2C]$, so the event $\{C' \in [C, 2C] \mid \mathrm{Opt}_A(C' + C\varepsilon) -
\mathrm{Opt}_A(C') \le 0 \cdot \varepsilon \sqrt{n}\}$ is empty and has measure $0 < 5/6$ under
every measure $\nu$ on $\mathbb{R}$ (in particular $\mathrm{Unif}[C, 2C]$). -/
theorem erratum_corollary_3_5_counterexample_at_delta_zero {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      maxEntryNorm (allOnesRowMatrix n) ≤ 1 ∧
      {C' ∈ Set.Icc C (2 * C) |
        optProgram (allOnesRowMatrix n) (C' + C * ε) - optProgram (allOnesRowMatrix n) C' ≤
          0 * ε * √(n : ℝ)} = ∅ ∧
      ∀ ν : Measure ℝ,
        ν.real {C' ∈ Set.Icc C (2 * C) |
          optProgram (allOnesRowMatrix n) (C' + C * ε) - optProgram (allOnesRowMatrix n) C' ≤
            0 * ε * √(n : ℝ)} = 0 := by
  obtain ⟨N, hN1, hN⟩ := exists_spencerThreshold_allOnesRowMatrix_lt hC hε
  refine ⟨N, hN1, fun n hn ↦ ?_⟩
  have hempty :
      {C' ∈ Set.Icc C (2 * C) |
        optProgram (allOnesRowMatrix n) (C' + C * ε) - optProgram (allOnesRowMatrix n) C' ≤
          0 * ε * √(n : ℝ)} = ∅ := by
    ext C'; simp only [Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and, not_le]
    intro hC'
    linarith [optProgram_allOnesRowMatrix_lt_add hC hε hC' (hN1.trans hn) (hN n hn)]
  refine ⟨maxEntryNorm_allOnesRowMatrix_le n, hempty, fun ν ↦ ?_⟩
  rw [hempty]; simp

end Corollary35Erratum

/-! ### Section 2: Counterexample to Lemma 5.2 Regret Sign and Recurrence Typo -/

section Lemma52Erratum

/-- Rescaled continuous cube $\mathcal{C} = [-1/\sqrt{n}, 1/\sqrt{n}]^n$ (`main.tex:587`). -/
def rescaledCube (n : ℕ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | ∀ j : Fin n, |x j| ≤ 1 / √(n : ℝ)}

/-- Definitional formula for `rescaledCube`. -/
lemma rescaledCube_def (n : ℕ) :
    rescaledCube n = {x : Fin n → ℝ | ∀ j : Fin n, |x j| ≤ 1 / √(n : ℝ)} := by rfl

/-- Membership characterization for `rescaledCube`. -/
@[simp, grind =] lemma mem_rescaledCube_iff (n : ℕ) (x : Fin n → ℝ) :
    x ∈ rescaledCube n ↔ ∀ j : Fin n, |x j| ≤ 1 / √(n : ℝ) := by exact Iff.rfl

/-- `lraStep` always lands inside `rescaledCube n`. -/
theorem lraStep_mem_rescaledCube (n : ℕ) (η : ℝ) (xPrev v : Fin n → ℝ) :
    lraStep n η xPrev v ∈ rescaledCube n := by
  intro j; have hb : 0 ≤ 1 / √(n : ℝ) := by positivity
  rw [lraStep_apply, abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- `lraStep` minimizes squared Euclidean distance to $x_{\mathrm{prev}} - \eta v$ over
$\mathcal{C} = [-1/\sqrt{n}, 1/\sqrt{n}]^n$. -/
theorem lraStep_is_minimizer (n : ℕ) (η : ℝ) (xPrev v : Fin n → ℝ) {x : Fin n → ℝ}
    (hx : x ∈ rescaledCube n) :
    vecL2NormSq (lraStep n η xPrev v - (xPrev - η • v)) ≤
      vecL2NormSq (x - (xPrev - η • v)) := by
  simp only [vecL2NormSq_apply]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  set b : ℝ := 1 / √(n : ℝ); set u : ℝ := xPrev j - η * v j
  have hxj : -b ≤ x j ∧ x j ≤ b := abs_le.mp (hx j)
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, lraStep_apply]
  change (max (-b) (min b u) - u) ^ 2 ≤ (x j - u) ^ 2
  rcases lt_or_ge u (-b) with hu_lt | hu_ge
  · rw [min_eq_right (by linarith [hxj.1, hxj.2]), max_eq_left hu_lt.le]; nlinarith [hxj.1]
  · rcases le_or_gt u b with hu_le | hu_gt
    · rw [min_eq_right hu_le, max_eq_right hu_ge, sub_self, zero_pow two_ne_zero]
      exact sq_nonneg _
    · rw [min_eq_left hu_gt.le, max_eq_right (by linarith [hxj.1, hxj.2])]; nlinarith [hxj.2]

/-- Literal recurrence stated in `main.tex:587-590`: $x_0 = 0$, $x_1 = x_{\mathrm{init}}$
(unspecified in the display), and $x_{i+1} = \mathrm{LRA}(v_i, x_{i-1})$ for $i \ge 1$. -/
noncomputable def literalLraSeq (n : ℕ) (η : ℝ) (v : ℕ → Fin n → ℝ) (xInit : Fin n → ℝ) :
    ℕ → Fin n → ℝ
  | 0 => 0
  | 1 => xInit
  | k + 2 => lraStep n η (literalLraSeq n η v xInit k) (v (k + 1))

@[simp] lemma literalLraSeq_zero (n : ℕ) (η : ℝ) (v : ℕ → Fin n → ℝ) (xInit : Fin n → ℝ) :
    literalLraSeq n η v xInit 0 = 0 := by rfl

@[simp] lemma literalLraSeq_one (n : ℕ) (η : ℝ) (v : ℕ → Fin n → ℝ) (xInit : Fin n → ℝ) :
    literalLraSeq n η v xInit 1 = xInit := by rfl

@[simp] lemma literalLraSeq_succ_succ (n : ℕ) (η : ℝ) (v : ℕ → Fin n → ℝ) (xInit : Fin n → ℝ)
    (k : ℕ) :
    literalLraSeq n η v xInit (k + 2) =
      lraStep n η (literalLraSeq n η v xInit k) (v (k + 1)) := by rfl

/-- Intended online mirror descent recurrence from `main.tex:601-602`: $x_0 = 0$ and
$x_{t+1} = \mathrm{LRA}(v_{t+1}, x_t)$ for $t \ge 0$. -/
noncomputable def intendedLraSeq (n : ℕ) (η : ℝ) (v : ℕ → Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => 0
  | t + 1 => lraStep n η (intendedLraSeq n η v t) (v (t + 1))

@[simp] lemma intendedLraSeq_zero (n : ℕ) (η : ℝ) (v : ℕ → Fin n → ℝ) :
    intendedLraSeq n η v 0 = 0 := by rfl

@[simp] lemma intendedLraSeq_succ (n : ℕ) (η : ℝ) (v : ℕ → Fin n → ℝ) (t : ℕ) :
    intendedLraSeq n η v (t + 1) = lraStep n η (intendedLraSeq n η v t) (v (t + 1)) := by rfl

private lemma eta_eight_eq_half : √(2 / (8 : ℝ)) = 1 / 2 := by
  have h : (2 / (8 : ℝ)) = (1 / 2 : ℝ) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

/-- **Counterexamples to Lemma 5.2 (`lem:low-regret`, `main.tex:586-610`) regret sign and
recurrence index typo** for $n = 1$, $T = 8$, $\eta = \sqrt{2/T} = 1/2$, and
$\mathcal{C} = [-1, 1]^1$:
1. **Literal reversed regret sign (`main.tex:593`)**: with constant $v_i = (1)$ and comparator
   $x_{\mathrm{max}} = (1) \in \mathcal{C}$ at $\ell = 8$, BOTH `intendedLraSeq` (regret $31/16 >
   1/2$) and `literalLraSeq 1 η v 0` (regret $7/4 > 1/2$) violate the stated $\max_{x \in
   \mathcal{C}} \sum_{i=1}^\ell v_i^{\mathsf{T}} x - \sum_{i=1}^\ell v_i^{\mathsf{T}} x_i$ bound;
2. **Recurrence typo (`main.tex:589`) under the corrected minimization regret sign**: even after
   flipping the sign in `main.tex:593` to $\frac{1}{T}(\sum_{i=1}^\ell v_i^{\mathsf{T}} x_i -
   \sum_{i=1}^\ell v_i^{\mathsf{T}} x) \le \sqrt{2/T}$, `literalLraSeq` still fails:
   - for constant $v_i = (1)$, initial iterate $x_1 = (1) \in \mathcal{C}$, comparator
     $x_{\mathrm{min}} = (-1) \in \mathcal{C}$, and $\ell = 8$, regret is $13/16 > 1/2$;
   - for alternating $w_i = ((-1)^{i-1})$ ($\|w_i\|_2 = 1$), even with $x_1 = (0)$ and comparator
     $(0) \in \mathcal{C}$ at $\ell = 8$ (or $x_{\mathrm{min}} = (-1)$ at $\ell = 7$), regret is
     $3/4 > 1/2$. -/
theorem erratum_lemma_5_2_recurrence_counterexample :
    let T : ℕ := 8
    let η : ℝ := √(2 / (T : ℝ))
    let v : ℕ → Fin 1 → ℝ := fun _ _ ↦ 1
    let w : ℕ → Fin 1 → ℝ := fun i _ ↦ (-1 : ℝ) ^ (i + 1)
    let xMax : Fin 1 → ℝ := fun _ ↦ 1
    let xMin : Fin 1 → ℝ := fun _ ↦ -1
    (∀ i : ℕ, vecL2Norm (v i) ≤ 1) ∧
    (∀ i : ℕ, vecL2Norm (w i) ≤ 1) ∧
    xMax ∈ rescaledCube 1 ∧ xMin ∈ rescaledCube 1 ∧
    η < (1 / (T : ℝ)) * (∑ i ∈ Finset.Icc 1 8, dotProd (v i) xMax -
      ∑ i ∈ Finset.Icc 1 8, dotProd (v i) (intendedLraSeq 1 η v i)) ∧
    η < (1 / (T : ℝ)) * (∑ i ∈ Finset.Icc 1 8, dotProd (v i) xMax -
      ∑ i ∈ Finset.Icc 1 8, dotProd (v i) (literalLraSeq 1 η v 0 i)) ∧
    η < (1 / (T : ℝ)) * (∑ i ∈ Finset.Icc 1 8, dotProd (v i) (literalLraSeq 1 η v xMax i) -
      ∑ i ∈ Finset.Icc 1 8, dotProd (v i) xMin) ∧
    η < (1 / (T : ℝ)) * (∑ i ∈ Finset.Icc 1 7, dotProd (w i) (literalLraSeq 1 η w 0 i) -
      ∑ i ∈ Finset.Icc 1 7, dotProd (w i) xMin) ∧
    η < (1 / (T : ℝ)) * (∑ i ∈ Finset.Icc 1 8, dotProd (w i) (literalLraSeq 1 η w 0 i) -
      ∑ i ∈ Finset.Icc 1 8, dotProd (w i) (0 : Fin 1 → ℝ)) := by
  intro T η v w xMax xMin
  have hη : η = 1 / 2 := eta_eight_eq_half
  have hv_norm : ∀ i : ℕ, vecL2Norm (v i) ≤ 1 := fun _ ↦ by
    simp [v, vecL2Norm_apply, vecL2NormSq_apply]
  have hw_norm : ∀ i : ℕ, vecL2Norm (w i) ≤ 1 := fun i ↦ by
    simp [w, vecL2Norm_apply, vecL2NormSq_apply]
  have hxMax : xMax ∈ rescaledCube 1 := fun j ↦ by fin_cases j; norm_num [xMax]
  have hxMin : xMin ∈ rescaledCube 1 := fun j ↦ by fin_cases j; norm_num [xMin]
  have hint1 : intendedLraSeq 1 η v 1 0 = -(1 / 2) := by
    simp [intendedLraSeq_succ, lraStep_apply, hη, v]; norm_num
  have hint2 : intendedLraSeq 1 η v 2 0 = -1 := by
    simp [intendedLraSeq_succ, lraStep_apply, hη, v]; norm_num
  have hint_ge2 : ∀ t : ℕ, 2 ≤ t → intendedLraSeq 1 η v t 0 = -1 := by
    intro t ht
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 2 := ⟨t - 2, by omega⟩
    induction k with
    | zero => exact hint2
    | succ k ih =>
      have hih := ih (by omega)
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, intendedLraSeq_succ, lraStep_apply, hih, hη]
      dsimp [v]; norm_num
  have hlit0_1 : literalLraSeq 1 η v 0 1 0 = 0 := by rfl
  have hlit0_2 : literalLraSeq 1 η v 0 2 0 = -(1 / 2) := by
    simp [literalLraSeq_succ_succ, lraStep_apply, hη, v]; norm_num
  have hlit0_3 : literalLraSeq 1 η v 0 3 0 = -(1 / 2) := by
    simp [literalLraSeq_succ_succ, lraStep_apply, hη, v]; norm_num
  have hlit0_4 : literalLraSeq 1 η v 0 4 0 = -1 := by
    simp [literalLraSeq_succ_succ, lraStep_apply, hη, v]; norm_num
  have hlit0_5 : literalLraSeq 1 η v 0 5 0 = -1 := by
    simp [literalLraSeq_succ_succ, lraStep_apply, hη, v]; norm_num
  have hlit0_6 : literalLraSeq 1 η v 0 6 0 = -1 := by
    simp [literalLraSeq_succ_succ, lraStep_apply, hη, v]; norm_num
  have hlit0_7 : literalLraSeq 1 η v 0 7 0 = -1 := by
    simp [literalLraSeq_succ_succ, lraStep_apply, hη, v]; norm_num
  have hlit0_8 : literalLraSeq 1 η v 0 8 0 = -1 := by
    simp [literalLraSeq_succ_succ, lraStep_apply, hη, v]; norm_num
  have hlit1_1 : literalLraSeq 1 η v xMax 1 0 = 1 := by rfl
  have hlit1_2 : literalLraSeq 1 η v xMax 2 0 = -(1 / 2) := by
    simp [literalLraSeq_succ_succ, lraStep_apply, hη, v]; norm_num
  have hlit1_3 : literalLraSeq 1 η v xMax 3 0 = 1 / 2 := by
    simp [literalLraSeq_succ_succ, lraStep_apply, hη, v]; norm_num
  have hlit1_4 : literalLraSeq 1 η v xMax 4 0 = -1 := by
    simp [literalLraSeq_succ_succ, lraStep_apply, hη, v]; norm_num
  have hlit1_5 : literalLraSeq 1 η v xMax 5 0 = 0 := by
    simp [literalLraSeq_succ_succ, lraStep_apply, hη, v]; norm_num
  have hlit1_6 : literalLraSeq 1 η v xMax 6 0 = -1 := by
    simp [literalLraSeq_succ_succ, lraStep_apply, hη, v]; norm_num
  have hlit1_7 : literalLraSeq 1 η v xMax 7 0 = -(1 / 2) := by
    simp [literalLraSeq_succ_succ, lraStep_apply, hη, v]; norm_num
  have hlit1_8 : literalLraSeq 1 η v xMax 8 0 = -1 := by
    simp [literalLraSeq_succ_succ, lraStep_apply, hη, v]; norm_num
  have hlitw_1 : literalLraSeq 1 η w 0 1 0 = 0 := by rfl
  have hlitw_2 : literalLraSeq 1 η w 0 2 0 = -(1 / 2) := by
    simp [literalLraSeq_succ_succ, lraStep_apply, hη, w]; norm_num
  have hlitw_3 : literalLraSeq 1 η w 0 3 0 = 1 / 2 := by
    simp [literalLraSeq_succ_succ, lraStep_apply, hη, w]; norm_num
  have hlitw_4 : literalLraSeq 1 η w 0 4 0 = -1 := by
    simp [literalLraSeq_succ_succ, lraStep_apply, hη, w]; norm_num
  have hlitw_5 : literalLraSeq 1 η w 0 5 0 = 1 := by
    simp [literalLraSeq_succ_succ, lraStep_apply, hη, w]; norm_num
  have hlitw_6 : literalLraSeq 1 η w 0 6 0 = -1 := by
    simp [literalLraSeq_succ_succ, lraStep_apply, hη, w]; norm_num
  have hlitw_7 : literalLraSeq 1 η w 0 7 0 = 1 := by
    simp [literalLraSeq_succ_succ, lraStep_apply, hη, w]; norm_num
  have hlitw_8 : literalLraSeq 1 η w 0 8 0 = -1 := by
    simp [literalLraSeq_succ_succ, lraStep_apply, hη, w]; norm_num
  have hsum_int :
      η < (1 / (T : ℝ)) * (∑ i ∈ Finset.Icc 1 8, dotProd (v i) xMax -
        ∑ i ∈ Finset.Icc 1 8, dotProd (v i) (intendedLraSeq 1 η v i)) := by
    have hIcc : Finset.Icc 1 8 = {1, 2, 3, 4, 5, 6, 7, 8} := by decide
    rw [hIcc]
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
      Finset.mem_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true, dotProd_apply,
      Fin.sum_univ_one]
    rw [hint1, hint_ge2 2 (by omega), hint_ge2 3 (by omega), hint_ge2 4 (by omega),
      hint_ge2 5 (by omega), hint_ge2 6 (by omega), hint_ge2 7 (by omega), hint_ge2 8 (by omega)]
    rw [hη]; norm_num [T, v, xMax]
  have hsum_lit0 :
      η < (1 / (T : ℝ)) * (∑ i ∈ Finset.Icc 1 8, dotProd (v i) xMax -
        ∑ i ∈ Finset.Icc 1 8, dotProd (v i) (literalLraSeq 1 η v 0 i)) := by
    have hIcc : Finset.Icc 1 8 = {1, 2, 3, 4, 5, 6, 7, 8} := by decide
    rw [hIcc]
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
      Finset.mem_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true, dotProd_apply,
      Fin.sum_univ_one]
    rw [hlit0_1, hlit0_2, hlit0_3, hlit0_4, hlit0_5, hlit0_6, hlit0_7, hlit0_8, hη]
    norm_num [T, v, xMax]
  have hsum_lit1 :
      η < (1 / (T : ℝ)) * (∑ i ∈ Finset.Icc 1 8, dotProd (v i) (literalLraSeq 1 η v xMax i) -
        ∑ i ∈ Finset.Icc 1 8, dotProd (v i) xMin) := by
    have hIcc : Finset.Icc 1 8 = {1, 2, 3, 4, 5, 6, 7, 8} := by decide
    rw [hIcc]
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
      Finset.mem_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true, dotProd_apply,
      Fin.sum_univ_one]
    rw [hlit1_1, hlit1_2, hlit1_3, hlit1_4, hlit1_5, hlit1_6, hlit1_7, hlit1_8, hη]
    norm_num [T, v, xMin]
  have hsum_litw7 :
      η < (1 / (T : ℝ)) * (∑ i ∈ Finset.Icc 1 7, dotProd (w i) (literalLraSeq 1 η w 0 i) -
        ∑ i ∈ Finset.Icc 1 7, dotProd (w i) xMin) := by
    have hIcc : Finset.Icc 1 7 = {1, 2, 3, 4, 5, 6, 7} := by decide
    rw [hIcc]
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
      Finset.mem_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true, dotProd_apply,
      Fin.sum_univ_one]
    rw [hlitw_1, hlitw_2, hlitw_3, hlitw_4, hlitw_5, hlitw_6, hlitw_7, hη]
    norm_num [T, w, xMin]
  have hsum_litw8 :
      η < (1 / (T : ℝ)) * (∑ i ∈ Finset.Icc 1 8, dotProd (w i) (literalLraSeq 1 η w 0 i) -
        ∑ i ∈ Finset.Icc 1 8, dotProd (w i) (0 : Fin 1 → ℝ)) := by
    have hIcc : Finset.Icc 1 8 = {1, 2, 3, 4, 5, 6, 7, 8} := by decide
    rw [hIcc]
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
      Finset.mem_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true, dotProd_apply,
      Fin.sum_univ_one]
    rw [hlitw_1, hlitw_2, hlitw_3, hlitw_4, hlitw_5, hlitw_6, hlitw_7, hlitw_8, hη]
    norm_num [T, w]
  exact ⟨hv_norm, hw_norm, hxMax, hxMin, hsum_int, hsum_lit0, hsum_lit1, hsum_litw7, hsum_litw8⟩

end Lemma52Erratum

/-! ### Section 3: Counterexample to Proposition 2.4 Rescaling Step (`main.tex:470`) -/

section Proposition24Erratum

/-- **Counterexample to the feasibility rescaling in the proof of Proposition 2.4
(`prop:solve-program`, `main.tex:470`)**:
1. For any $n \ge 100$ and $0 \le C \le 1/2$, taking $A \in \mathbb{R}^{n \times n}$ with first
   row all ones and remaining rows zero ($\lVert A \rVert_{1\to\infty} = 1$), there exists
   $x \in [-1, 1]^n$ satisfying $\lVert A x \rVert_\infty \le C\sqrt{n\log(n/n + 2)} +
   \sqrt{n}/(\log n)^3$ whose rescaling $z := (1 - (\log n)^{-3}) x$ violates $z \in \Gamma_{A, C}$.
2. Even at $C = 1$ with $m = 1, n = 100$ and $A = \mathbf{1}_{1 \times 100}$, the same proof
   rescaling $(1 - (\log n)^{-3}) x$ violates $z \in \Gamma_{A, 1}$. (By contrast, Proposition 2.4
   itself holds for all $0 < C \le \sqrt{\log n}/3$, as formalized in `SolveProgram.lean`.) -/
theorem erratum_solve_program_rescaling_counterexample {n : ℕ} (hn : 100 ≤ n) {C : ℝ}
    (hC0 : 0 ≤ C) (hC_hi : C ≤ 1 / 2) :
    let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i _ ↦ if i.1 = 0 then 1 else 0
    let L : ℝ := Real.log (n : ℝ)
    let R : ℝ := Discrepancy.spencerThreshold n n C
    let x : Fin n → ℝ := fun _ ↦ (R + √(n : ℝ) / L ^ 3) / (n : ℝ)
    let z : Fin n → ℝ := (1 - 1 / L ^ 3) • x
    C ≤ √L / 3 ∧ maxEntryNorm A ≤ 1 ∧
      (∀ j : Fin n, |x j| ≤ 1) ∧
      (∀ i : Fin n, |A.mulVec x i| ≤ R + √(n : ℝ) / L ^ 3) ∧
      z ∉ Discrepancy.spencerBody A C := by
  intro A L R x z
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h100_le : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hL_gt4 : (4 : ℝ) < L := by
    have hexp4 : Real.exp 4 < (100 : ℝ) := by
      have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      calc Real.exp 4 = Real.exp ((4 : ℕ) * 1) := by norm_num
        _ = (Real.exp 1) ^ 4 := by rw [Real.exp_nat_mul]
        _ < 3 ^ 4 := by gcongr
        _ = 81 := by norm_num
        _ < 100 := by norm_num
    exact (Real.lt_log_iff_exp_lt (by linarith)).mpr (lt_of_lt_of_le hexp4 h100_le)
  have hL_pos : 0 < L := by linarith
  have hL2_ge : (16 : ℝ) ≤ L ^ 2 := by nlinarith
  have hL3_ge : (64 : ℝ) ≤ L ^ 3 := by nlinarith
  have hsqrtL_ge2 : (2 : ℝ) ≤ √L := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hC_bound : C ≤ √L / 3 := by linarith
  have hA_norm : maxEntryNorm A ≤ 1 := by
    rw [maxEntryNorm_le_iff A zero_le_one]
    intro i j; dsimp [A]; split_ifs <;> norm_num
  have hlog3_lt : Real.log 3 < 4 / 3 := by
    have hexp : (27 : ℝ) < (Real.exp 1) ^ 4 := by
      have he : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (27 : ℝ) < (5 / 2 : ℝ) ^ 4 := by norm_num
        _ ≤ (Real.exp 1) ^ 4 := by gcongr
    have h3_lt : (3 : ℝ) < Real.exp (4 / 3 : ℝ) := by
      by_contra! hle
      have hcube : Real.exp (4 / 3 : ℝ) ^ 3 ≤ 3 ^ 3 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hle 3
      rw [← Real.exp_nat_mul, show (3 : ℕ) * (4 / 3 : ℝ) = (4 : ℕ) * 1 by norm_num,
        Real.exp_nat_mul] at hcube
      linarith [show (3 : ℝ) ^ 3 = 27 by norm_num]
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h3_lt
  have hsqrt_log3 : √(Real.log 3) < 5 / 4 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4)]
    exact Real.sqrt_lt_sqrt (Real.log_nonneg (by norm_num)) (by linarith)
  have hR_eq : R = C * √((n : ℝ) * Real.log 3) := by
    rw [show R = Discrepancy.spencerThreshold n n C from rfl, Discrepancy.spencerThreshold_apply,
      div_self hn_pos.ne']
    norm_num
  have hR_le : R ≤ C * (5 / 4) * √(n : ℝ) := by
    rw [hR_eq, Real.sqrt_mul hn_pos.le]
    have : C * (√(n : ℝ) * √(Real.log 3)) ≤ C * (√(n : ℝ) * (5 / 4)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_log3.le (Real.sqrt_nonneg _)) hC0
    linarith
  have hnum_pos : 0 ≤ R + √(n : ℝ) / L ^ 3 := by
    have hR_nn : 0 ≤ R := by rw [hR_eq]; positivity
    positivity
  have hnum_le_n : R + √(n : ℝ) / L ^ 3 ≤ (n : ℝ) := by
    have h1 : R + √(n : ℝ) / L ^ 3 ≤ √(n : ℝ) := by
      have hdiv : √(n : ℝ) / L ^ 3 ≤ √(n : ℝ) / 64 :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by norm_num) hL3_ge
      nlinarith [Real.sqrt_nonneg (n : ℝ)]
    have h2 : √(n : ℝ) ≤ (n : ℝ) :=
      (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq hn_pos.le)
    linarith
  have hx_box : ∀ j : Fin n, |x j| ≤ 1 := fun j ↦ by
    dsimp [x]; rw [abs_of_nonneg (div_nonneg hnum_pos hn_pos.le), div_le_one hn_pos]
    exact hnum_le_n
  have hAx_row0 : A.mulVec x ⟨0, by omega⟩ = R + √(n : ℝ) / L ^ 3 := by
    simp only [Matrix.mulVec, dotProduct, A, x, Matrix.of_apply, ↓reduceIte, one_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ _ hn_pos.ne'
  have hAx_bound : ∀ i : Fin n, |A.mulVec x i| ≤ R + √(n : ℝ) / L ^ 3 := fun i ↦ by
    by_cases hi : i.1 = 0
    · have hieq : i = ⟨0, by omega⟩ := Fin.ext hi
      rw [hieq, hAx_row0, abs_of_nonneg hnum_pos]
    · simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, hi, ↓reduceIte, zero_mul,
        Finset.sum_const_zero, abs_zero]
      exact hnum_pos
  have hz_notMem : z ∉ Discrepancy.spencerBody A C := by
    intro hz
    rw [Discrepancy.mem_spencerBody_iff] at hz
    have hz0 := hz.2 ⟨0, by omega⟩
    have hAz0 : A.mulVec z ⟨0, by omega⟩ = (1 - 1 / L ^ 3) * (R + √(n : ℝ) / L ^ 3) := by
      have hmul : A.mulVec z = (1 - 1 / L ^ 3) • (A.mulVec x) := by
        dsimp [z]; rw [Matrix.mulVec_smul]
      rw [hmul, Pi.smul_apply, smul_eq_mul, hAx_row0]
    change |A.mulVec z ⟨0, by omega⟩| ≤ R at hz0
    rw [hAz0] at hz0
    have hdiff :
        (1 - 1 / L ^ 3) * (R + √(n : ℝ) / L ^ 3) - R =
          (√(n : ℝ) * (1 - 1 / L ^ 3) - R) / L ^ 3 := by
      field_simp [hL_pos.ne']
      ring
    have hgap_pos : 0 < (√(n : ℝ) * (1 - 1 / L ^ 3) - R) / L ^ 3 := by
      have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hinv_lt : 1 / L ^ 3 ≤ 1 / 64 := one_div_le_one_div_of_le (by norm_num) hL3_ge
      have h1 : R ≤ (5 / 8 : ℝ) * √(n : ℝ) := by nlinarith
      have h2 : (1 - 1 / L ^ 3) * √(n : ℝ) ≥ (63 / 64 : ℝ) * √(n : ℝ) := by nlinarith
      exact div_pos (by linarith) (by positivity)
    linarith [(le_abs_self _).trans hz0]
  exact ⟨hC_bound, hA_norm, hx_box, hAx_bound, hz_notMem⟩

/-- Even at $C = 1$ with $m = 1, n = 100$ and $A = \mathbf{1}_{1 \times 100}$, the literal
proof rescaling $z := (1 - (\log n)^{-3}) x$ at `main.tex:470` fails to lie in
$\Gamma_{A, 1}$. -/
theorem erratum_solve_program_rescaling_unit_C_counterexample :
    let A := allOnesRowMatrix 100
    let L : ℝ := Real.log (100 : ℝ)
    let R : ℝ := Discrepancy.spencerThreshold 1 100 1
    let x : Fin 100 → ℝ := fun _ ↦ (R + √(100 : ℝ) / L ^ 3) / 100
    let z : Fin 100 → ℝ := (1 - 1 / L ^ 3) • x
    maxEntryNorm A ≤ 1 ∧
      (∀ j : Fin 100, |x j| ≤ 1) ∧
      (∀ i : Fin 1, |A.mulVec x i| ≤ R + √(100 : ℝ) / L ^ 3) ∧
      z ∉ Discrepancy.spencerBody A 1 := by
  intro A L R x z
  have hL_gt4 : (4 : ℝ) < L := by
    have hexp4 : Real.exp 4 < (100 : ℝ) := by
      have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      calc Real.exp 4 = Real.exp ((4 : ℕ) * 1) := by norm_num
        _ = (Real.exp 1) ^ 4 := by rw [Real.exp_nat_mul]
        _ < 3 ^ 4 := by gcongr
        _ < 100 := by norm_num
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp4
  have hL_pos : 0 < L := by linarith
  have hL2_ge : (16 : ℝ) ≤ L ^ 2 := by nlinarith
  have hL3_ge : (64 : ℝ) ≤ L ^ 3 := by nlinarith
  have hlog201 : Real.log ((1 : ℝ) / 100 + 2) < 4 / 5 := by
    have hexp : (201 / 100 : ℝ) < Real.exp (4 / 5 : ℝ) := by
      have he : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hp : (201 / 100 : ℝ) ^ 5 < (5 / 2 : ℝ) ^ 4 := by norm_num
      have hexp5 : (201 / 100 : ℝ) ^ 5 < Real.exp (4 / 5 : ℝ) ^ 5 := by
        calc (201 / 100 : ℝ) ^ 5 < (5 / 2 : ℝ) ^ 4 := hp
          _ ≤ (Real.exp 1) ^ 4 := by gcongr
          _ = Real.exp ((5 : ℕ) * (4 / 5 : ℝ)) := by
              rw [← Real.exp_nat_mul]; norm_num
          _ = Real.exp (4 / 5 : ℝ) ^ 5 := Real.exp_nat_mul _ _
      by_contra! hle
      exact absurd (pow_le_pow_left₀ (Real.exp_pos _).le hle 5) (not_le.mpr hexp5)
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith)
  have hR_eq : R = 10 * √(Real.log ((1 : ℝ) / 100 + 2)) := by
    rw [show R = Discrepancy.spencerThreshold 1 100 1 from rfl, Discrepancy.spencerThreshold_apply,
      one_mul, Real.sqrt_mul (by norm_num), show √((100 : ℕ) : ℝ) = 10 by
        rw [Nat.cast_ofNat, show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    norm_num
  have hR_lt9 : R < 9 := by
    have hsq : √(Real.log ((1 : ℝ) / 100 + 2)) < 9 / 10 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 10)]
      exact Real.sqrt_lt_sqrt (Real.log_nonneg (by norm_num)) (by linarith)
    linarith
  have hR_nn : 0 ≤ R := Discrepancy.spencerThreshold_nonneg 1 100 zero_le_one
  have hx_nn : 0 ≤ (R + √(100 : ℝ) / L ^ 3) / 100 := by positivity
  have hsq100 : √((100 : ℕ) : ℝ) = 10 := by
    rw [Nat.cast_ofNat, show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hx_box : ∀ j : Fin 100, |x j| ≤ 1 := fun j ↦ by
    dsimp [x]; rw [abs_of_nonneg hx_nn, div_le_one (by norm_num)]
    have hdiv : √(100 : ℝ) / L ^ 3 ≤ 10 / 64 := by
      rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) from rfl, hsq100]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL3_ge
    linarith
  have hAx0 : A.mulVec x 0 = R + √(100 : ℝ) / L ^ 3 := by
    simp only [Matrix.mulVec, dotProduct, A, allOnesRowMatrix_apply, one_mul, x,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hAx : ∀ i : Fin 1, |A.mulVec x i| ≤ R + √(100 : ℝ) / L ^ 3 := fun i ↦ by
    rw [Subsingleton.elim i 0, hAx0, abs_of_nonneg (by positivity)]
  have hz_not : z ∉ Discrepancy.spencerBody A 1 := by
    intro hz
    have hz0 := ((Discrepancy.mem_spencerBody_iff _ _ _).mp hz).2 0
    have hAz0 : A.mulVec z 0 = (1 - 1 / L ^ 3) * (R + √(100 : ℝ) / L ^ 3) := by
      have hmul : A.mulVec z = (1 - 1 / L ^ 3) • A.mulVec x := by
        dsimp [z]; rw [Matrix.mulVec_smul]
      rw [hmul, Pi.smul_apply, smul_eq_mul, hAx0]
    change |A.mulVec z 0| ≤ R at hz0
    rw [hAz0] at hz0
    have hinv_lt : 1 / L ^ 3 ≤ 1 / 64 := one_div_le_one_div_of_le (by norm_num) hL3_ge
    have hdiff :
        (1 - 1 / L ^ 3) * (R + √(100 : ℝ) / L ^ 3) - R =
          (√(100 : ℝ) * (1 - 1 / L ^ 3) - R) / L ^ 3 := by
      field_simp [hL_pos.ne']
      ring
    have hgap : 0 < (√(100 : ℝ) * (1 - 1 / L ^ 3) - R) / L ^ 3 := by
      have h1 : √(100 : ℝ) * (1 - 1 / L ^ 3) ≥ 10 * (63 / 64 : ℝ) := by
        rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) from rfl, hsq100]; nlinarith
      exact div_pos (by linarith) (by positivity)
    linarith [(le_abs_self _).trans hz0]
  exact ⟨maxEntryNorm_allOnesRowMatrix_le 100, hx_box, hAx, hz_not⟩

end Proposition24Erratum

/-! ### Section 4: Counterexample to Theorem A.1 at $m = 1$ for Arbitrarily Large $n$ -/

section TheoremA1Erratum

/-- **Counterexample to Theorem A.1 (`thm:sparse-coloring`, `main.tex:720-723`) at $m = 1$**:
for every constant $C \in \mathbb{R}$ and every odd $n \ge 3$ (matching the $m < n / (\log n)^2$
invocation in `main.tex:727` with $m = 1$), on the $1 \times n$ all-ones matrix
$A = \mathbf{1}_{1 \times n}$ ($\lVert A \rVert_{1 \to \infty} \le 1$), the bound
$C \lVert A \rVert_{1 \to 2} \sqrt{(\log 1)(\log n)}$ vanishes while every sign vector
$v \in \{\pm 1\}^n$ has $\lVert A v \rVert_\infty \ge 1 > 0$. -/
theorem erratum_sparse_coloring_unit_dim_counterexample (C : ℝ) {n : ℕ}
    (hn3 : 3 ≤ n) (hn_odd : Odd n) :
    let A := allOnesRowMatrix n
    0 < Real.log (n : ℝ) ∧ maxEntryNorm A ≤ 1 ∧
      ∀ v : Fin n → ℝ, Discrepancy.IsSignVector v →
        C * maxColL2Norm A * √(Real.log (1 : ℕ) * Real.log (n : ℕ)) <
          vecLinfNorm (matVec A v) := by
  intro A
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  refine ⟨hlog_pos, maxEntryNorm_allOnesRowMatrix_le n, fun v hv ↦ ?_⟩
  have hrhs : C * maxColL2Norm A * √(Real.log ((1 : ℕ) : ℝ) * Real.log ((n : ℕ) : ℝ)) = 0 := by
    simp
  let P : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ v j = 1
  let k : ℕ := P.card
  have hk_le : k ≤ n := (Finset.card_le_univ P).trans_eq (Fintype.card_fin n)
  have hsum_eq : matVec A v 0 = (2 * (k : ℤ) - (n : ℤ) : ℤ) := by
    rw [matVec_apply]
    have h1 : ∀ j : Fin n, A 0 j * v j = if v j = 1 then (1 : ℝ) else (-1 : ℝ) := fun j ↦ by
      dsimp [A]; rw [allOnesRowMatrix_apply, one_mul]
      rcases hv j with h | h
      · simp [h]
      · simp [h, show (-1 : ℝ) ≠ 1 by norm_num]
    simp_rw [h1, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg_one]
    have hnot : (Finset.univ.filter fun j : Fin n ↦ ¬ v j = 1).card = n - k := by
      have hcompl := Finset.card_filter_add_card_filter_not
        (s := Finset.univ) (p := fun j : Fin n ↦ v j = 1)
      rw [Finset.card_univ, Fintype.card_fin] at hcompl
      change k + (Finset.univ.filter fun j : Fin n ↦ ¬ v j = 1).card = n at hcompl
      omega
    change (k : ℝ) + -(((Finset.univ.filter fun j : Fin n ↦ ¬ v j = 1).card : ℕ) : ℝ) = _
    rw [hnot, Nat.cast_sub hk_le]
    push_cast
    ring
  have hne : (2 * (k : ℤ) - (n : ℤ)) ≠ 0 := by
    obtain ⟨t, ht⟩ := hn_odd
    omega
  have habs_int : (1 : ℤ) ≤ |2 * (k : ℤ) - (n : ℤ)| := Int.one_le_abs hne
  have habs_real : (1 : ℝ) ≤ |matVec A v 0| := by
    rw [hsum_eq, ← Int.cast_abs]
    exact_mod_cast habs_int
  have hlinf : (1 : ℝ) ≤ vecLinfNorm (matVec A v) :=
    habs_real.trans (abs_apply_le_vecLinfNorm (matVec A v) 0)
  linarith

end TheoremA1Erratum

/-! ### Section 5: Counterexamples to Algorithm 1 Iteration Count and Weight Sign -/

section Algorithm1Erratum

/-- **Counterexamples to Algorithm 1 (`algo:opt-actual`, `main.tex:652, 664, 686`)**:
1. At `main.tex:652`, $T \leftarrow (\log m)\varepsilon^{-2}$ vanishes when $m = 1$ (preventing
   $\eta = \sqrt{2/T}$ in Lemma 5.2 and failing $T \ge 4\varepsilon^{-2}$), and even at $m = 2$,
   $\varepsilon = 1/2$, $(\log 2)(1/2)^{-2} < 4 < 4(1/2)^{-2}$, failing `main.tex:691`.
2. At `main.tex:664, 686`, the weight multiplier $1 - \eta v + \eta^2 v^2$ uses the wrong linear
   sign for dual maximization over $\Delta_m$: at $\eta = 1/2$ and $v = 1$, it assigns
   multiplicative factor $3/4 < 1$ instead of increasing the weight of high-value rows (whereas
   `quadFactor` $1 + \eta v + \eta^2 v^2 = 7/4 > 1$). -/
theorem erratum_algorithm_1_steps_and_weight_counterexample :
    Real.log (1 : ℕ) * ((1 / 2 : ℝ)⁻¹) ^ 2 = 0 ∧
    Real.log (2 : ℕ) * ((1 / 2 : ℝ)⁻¹) ^ 2 < 4 / (1 / 2 : ℝ) ^ 2 ∧
    (1 : ℝ) - (1 / 2) * 1 + (1 / 2) ^ 2 * 1 ^ 2 < 1 ∧
    (1 : ℝ) < 1 + (1 / 2 : ℝ) * 1 + (1 / 2) ^ 2 * 1 ^ 2 := by
  refine ⟨by simp, ?_, by norm_num, by norm_num⟩
  have hlog2 : Real.log (2 : ℝ) < 1 := Real.log_two_lt_d9.trans (by norm_num)
  norm_num; linarith

end Algorithm1Erratum

attribute [nolint defsWithUnderscore] allOnesRowMatrix rescaledCube literalLraSeq intendedLraSeq

end Papers.arxiv_2206_04549
