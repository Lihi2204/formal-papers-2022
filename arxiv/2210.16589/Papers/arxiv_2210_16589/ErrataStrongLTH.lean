module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheyang Xiong, Fangshuo Liao, Anastasios
   Kyrillidis, "Strong Lottery Ticket Hypothesis with $\varepsilon$--perturbation",
   arXiv:2210.16589 (v1), https://arxiv.org/abs/2210.16589. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2210_16589.MLPSetup
public import Papers.arxiv_2210_16589.StrongLTHApprox
public import Papers.arxiv_2210_16589.StrongLTHDeepProb
public import Papers.arxiv_2210_16589.StrongLTHProb
public import Papers.arxiv_2210_16589.SubsetSumBounds
public import Papers.arxiv_2210_16589.SubsetSumConcentration
public import Papers.arxiv_2210_16589.SubsetSumExtension
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strong-LTH Errata Counterexamples (`arXiv:2210.16589v1`, Items 3–6)

Formalizes counterexamples on the canonical mathematical carriers (`matrixUnifMeasure`,
`evenLayerUnifMeasure`, `prunedTwoLayerLayer`, `targetMLP`, `prunedPerturbedMLP`,
`candInitFromEven`, `TargetAssump`, `PerturbFeasible`) for the four Section 5 / Appendix B
compiled-source discrepancies in Xiong, Liao, and Kyrillidis (`arXiv:2210.16589v1`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2210_16589.erratum_single_layer_prob_sign_gt_one`: universal counterexample
  for arbitrary $C_1, C_2 \in \mathbb{R}$ showing that the signed Appendix B single-layer
  probability lower bound strictly exceeds $1$ while satisfying both width lower bounds.
- `Papers.arxiv_2210_16589.erratum_single_layer_missing_dim_div`: universal counterexample for
  arbitrary $C_1, C_2 > 0$ showing that omitting the input-dimension divisor $d_1$ invalidates
  the literal ReLU block-intersection event probability bound $\mathbb{P}(F_{\eta/(d_1 d_2)})$
  while satisfying both width lower bounds.
- `Papers.arxiv_2210_16589.erratum_thm2_odd_layer_perturbation`: positive-probability
  counterexample under `matrixUnifMeasure` showing that odd-layer perturbation fails on a
  positive-measure box of weights while even-layer perturbation achieves exact zero error.
- `Papers.arxiv_2210_16589.erratum_thm2_prefactor_missing_layers`: universal counterexample
  for arbitrary $C_1, C_2 > 0$ on the canonical $3$-layer `targetMLP` / $6$-layer
  `prunedPerturbedMLP` satisfying all three layers' Theorem 2 width bounds, showing that leaving
  $(K_1, K_2)$ un-indexed with fixed prefactor $2 d_1 d_2 L$ invalidates the multi-layer bound.

## Source correspondence

- `sample_paper.tex`, Appendix B Lemma 9 (`\label{lem:single_layer}`,
  L989–1069) & Theorem 4 (L1135, L1142, L1152): `erratum_single_layer_prob_sign_gt_one`,
  `erratum_single_layer_missing_dim_div`.
- `sample_paper.tex`, Appendix B Theorem 4 proof Eqs. (7)–(8)
  (`\label{eq:cond1}`, L1145, L1150) & Assumption 1(c) (L224, L1117):
  `erratum_thm2_odd_layer_perturbation`.
- `sample_paper.tex`, Section 5 Theorem 2 (`\label{thm:pslth}`,
  L384–399) & Appendix B Theorem 4 (L1130–1152): `erratum_thm2_prefactor_missing_layers`.

## Formalization Notes

Documents Items 3–6 of `README.md#formalization-notes`, each paired with a proved repaired
theorem in `StrongLTHProb.lean` or `StrongLTHDeepProb.lean`.
-/

open Matrix MeasureTheory Set

public section

namespace Papers.arxiv_2210_16589

noncomputable section

/-! ### Uniform-measure helpers -/

section UniformHelpers

private theorem uniformMeasure_Icc_real {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (TauCeti.Probability.uniformMeasure (-1) 1).real (Set.Icc a b) = (b - a) / 2 := by
  have hinter : Set.Icc a b ∩ Set.Ioc (-1 : ℝ) 1 =
      if a = -1 then Set.Ioc (-1 : ℝ) b else Set.Icc a b := by
    split_ifs with h
    · subst h
      ext x
      simp only [mem_inter_iff, mem_Icc, mem_Ioc]
      constructor
      · rintro ⟨⟨_, hxb⟩, hx1, _⟩; exact ⟨hx1, hxb⟩
      · rintro ⟨hx1, hxb⟩; exact ⟨⟨hx1.le, hxb⟩, hx1, hxb.trans hb⟩
    · ext x
      simp only [mem_inter_iff, mem_Icc, mem_Ioc]
      constructor
      · exact fun hx ↦ hx.1
      · intro hx
        have hlt : -1 < a := lt_of_le_of_ne ha (Ne.symm h)
        exact ⟨hx, hlt.trans_le hx.1, hx.2.trans hb⟩
  rw [measureReal_def, TauCeti.Probability.uniformMeasure_apply, hinter]
  have hvol : volume (if a = -1 then Set.Ioc (-1 : ℝ) b else Set.Icc a b) =
      ENNReal.ofReal (b - a) := by
    split_ifs with h
    · subst h; rw [Real.volume_Ioc]
    · rw [Real.volume_Icc]
  rw [hvol, show (1 : ℝ) - (-1) = 2 by norm_num, ← ENNReal.ofReal_inv_of_pos (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ENNReal.toReal_ofReal (by linarith)]
  ring

private theorem uniformMeasure_Iic_zero :
    TauCeti.Probability.uniformMeasure (-1) 1 (Set.Iic (0 : ℝ)) = ENNReal.ofReal (1 / 2) := by
  rw [TauCeti.Probability.uniformMeasure_apply]
  have hinter : Set.Iic (0 : ℝ) ∩ Set.Ioc (-1 : ℝ) 1 = Set.Ioc (-1 : ℝ) 0 := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    constructor
    · rintro ⟨hx0, hx1, _⟩; exact ⟨hx1, hx0⟩
    · rintro ⟨hx1, hx0⟩; exact ⟨hx0, hx1, by linarith⟩
  rw [hinter, Real.volume_Ioc, show (1 : ℝ) - (-1) = 2 by norm_num,
    show (0 : ℝ) - (-1) = 1 by norm_num, ENNReal.ofReal_one, mul_one,
    ← ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

private theorem rsspMeasure_all_nonpos (N : ℕ) :
    (rsspMeasure N).real {x : Fin N → ℝ | ∀ k : Fin N, x k ≤ 0} = (1 / 2 : ℝ) ^ N := by
  have hset : {x : Fin N → ℝ | ∀ k : Fin N, x k ≤ 0} =
      Set.univ.pi (fun _ : Fin N ↦ Set.Iic (0 : ℝ)) := by
    ext x; simp [Pi.le_def]
  rw [measureReal_def, hset, rsspMeasure_def, Measure.pi_pi]
  simp only [uniformMeasure_Iic_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (1 / 2) ^ N)]

private theorem rsspMeasure_exists_pos (N : ℕ) :
    (rsspMeasure N).real {x : Fin N → ℝ | ∃ k : Fin N, 0 < x k} = 1 - (1 / 2 : ℝ) ^ N := by
  have hcompl : {x : Fin N → ℝ | ∃ k : Fin N, 0 < x k} =
      {x : Fin N → ℝ | ∀ k : Fin N, x k ≤ 0}ᶜ := by
    ext x; simp [not_le]
  have hmeas : MeasurableSet {x : Fin N → ℝ | ∀ k : Fin N, x k ≤ 0} := by
    have heq : {x : Fin N → ℝ | ∀ k : Fin N, x k ≤ 0} =
        Set.univ.pi (fun _ : Fin N ↦ Set.Iic (0 : ℝ)) := by
      ext x; simp [Pi.le_def]
    rw [heq]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic
  rw [hcompl, probReal_compl_eq_one_sub hmeas, rsspMeasure_all_nonpos]

private theorem matrixUnifMeasure_all_rows_have_pos (r c : ℕ) :
    (matrixUnifMeasure r c).real {V : Fin r → Fin c → ℝ | ∀ i : Fin r, ∃ k : Fin c, 0 < V i k} =
      (1 - (1 / 2 : ℝ) ^ c) ^ r := by
  let goodRow : Set (Fin c → ℝ) := {x | ∃ k : Fin c, 0 < x k}
  have hset : {V : Fin r → Fin c → ℝ | ∀ i : Fin r, ∃ k : Fin c, 0 < V i k} =
      Set.univ.pi (fun _ : Fin r ↦ goodRow) := by
    ext V; simp [Set.mem_pi, goodRow]
  have hrow_real : (rsspMeasure c).real goodRow = 1 - (1 / 2 : ℝ) ^ c := rsspMeasure_exists_pos c
  have hrow_nn : 0 ≤ 1 - (1 / 2 : ℝ) ^ c := by
    have hpow : (1 / 2 : ℝ) ^ c ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hrow_enn : rsspMeasure c goodRow = ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ c) := by
    rw [← hrow_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [measureReal_def, hset, matrixUnifMeasure_def, Measure.pi_pi]
  simp only [hrow_enn, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow hrow_nn, ENNReal.toReal_ofReal (pow_nonneg hrow_nn r)]

end UniformHelpers

/-! ### Errata 3 & 4: Single-layer probability bound counterexamples -/

section SingleLayerProbCounterexamples

/-- Universal counterexample for arbitrary constants $C_1, C_2 \in \mathbb{R}$: at
$d_1 = d_2 = 1$, $\varepsilon = 0$, $\eta = 1/2$, there exist $K_1, K_2 \ge 1$ satisfying both
width lower bounds $K_1 \ge C_1 d_1 \frac{\log(d_1 d_2 / \eta)}{\log(5/4 + \varepsilon/2)}$ and
$K_2 \ge C_2 d_1 \frac{\log(d_1 d_2 / \eta)}{1 + \varepsilon}$ for which the signed single-layer
probability lower bound strictly exceeds $1$, and hence exceeds the `matrixUnifMeasure` probability
of the canonical `prunedTwoLayerLayer` single-layer approximation event (and of every event). -/
theorem erratum_single_layer_prob_sign_gt_one (C₁ C₂ : ℝ) :
    ∃ (K₁ K₂ : ℕ), 1 ≤ K₁ ∧ 1 ≤ K₂ ∧
      C₁ * (1 : ℝ) * (Real.log ((1 : ℝ) * 1 / (1 / 2)) / Real.log (5 / 4 + 0 / 2)) ≤ (K₁ : ℝ) ∧
      C₂ * (1 : ℝ) * (Real.log ((1 : ℝ) * 1 / (1 / 2)) / (1 + 0)) ≤ (K₂ : ℝ) ∧
      (∀ E : Set (Fin 1 → Fin (2 * (K₁ + K₂)) → ℝ),
        (matrixUnifMeasure 1 (2 * (K₁ + K₂))).real E <
          1 - (1 : ℝ) * 1 *
            (Real.exp (-(K₂ : ℝ) * (1 + 0) ^ 2 / (8 * (3 - 0) ^ 2)) -
              Real.exp (-(K₁ : ℝ) / 18) - Real.exp (-max (0 : ℝ) (1 / 2) * (K₁ : ℝ)))) ∧
      ∀ (U : Matrix (Fin (2 * (K₁ + K₂))) (Fin 1) ℝ),
        (∀ h j, U h j = if h.1 < K₁ + K₂ then 1 else -1) →
        (matrixUnifMeasure 1 (2 * (K₁ + K₂))).real
            {V | ∀ W : Matrix (Fin 1) (Fin 1) ℝ, matMaxNorm W ≤ 1 / 2 →
              ∃ (S : Matrix (Fin 1) (Fin (2 * (K₁ + K₂))) Bool)
                (B : Matrix (Fin (2 * (K₁ + K₂))) (Fin 1) Bool)
                (Y : Matrix (Fin 1) (Fin (2 * (K₁ + K₂))) ℝ),
                matMaxNorm Y ≤ 0 ∧
                ∀ x : Fin 1 → ℝ, vecInfNorm x ≤ 1 →
                  ∑ i : Fin 1, |(W *ᵥ x) i - prunedTwoLayerLayer U (Matrix.of V) S B Y x i| <
                    1 / 2} <
          1 - (1 : ℝ) * 1 *
            (Real.exp (-(K₂ : ℝ) * (1 + 0) ^ 2 / (8 * (3 - 0) ^ 2)) -
              Real.exp (-(K₁ : ℝ) / 18) - Real.exp (-max (0 : ℝ) (1 / 2) * (K₁ : ℝ))) := by
  let K₁ : ℕ := max 1 ⌈C₁ * (1 : ℝ) * (Real.log ((1 : ℝ) * 1 / (1 / 2)) /
    Real.log (5 / 4 + 0 / 2))⌉₊
  let K₂ : ℕ := max (4 * K₁ + 1) ⌈C₂ * (1 : ℝ) * (Real.log ((1 : ℝ) * 1 / (1 / 2)) / (1 + 0))⌉₊
  have hK₁_ge1 : 1 ≤ K₁ := le_max_left _ _
  have hK₂_ge4 : 4 * K₁ + 1 ≤ K₂ := le_max_left _ _
  have hK₂_ge1 : 1 ≤ K₂ := by omega
  have hK₁_c : C₁ * (1 : ℝ) * (Real.log ((1 : ℝ) * 1 / (1 / 2)) / Real.log (5 / 4 + 0 / 2)) ≤
      (K₁ : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hK₂_c : C₂ * (1 : ℝ) * (Real.log ((1 : ℝ) * 1 / (1 / 2)) / (1 + 0)) ≤ (K₂ : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right (4 * K₁ + 1) _))
  have hrhs_gt1 : (1 : ℝ) <
      1 - (1 : ℝ) * 1 *
        (Real.exp (-(K₂ : ℝ) * (1 + 0) ^ 2 / (8 * (3 - 0) ^ 2)) -
          Real.exp (-(K₁ : ℝ) / 18) - Real.exp (-max (0 : ℝ) (1 / 2) * (K₁ : ℝ))) := by
    have hK2_cast : (4 * (K₁ : ℝ) + 1) ≤ (K₂ : ℝ) := by exact_mod_cast hK₂_ge4
    have hexp_lt : Real.exp (-(K₂ : ℝ) * (1 + 0) ^ 2 / (8 * (3 - 0) ^ 2)) <
        Real.exp (-(K₁ : ℝ) / 18) := by
      apply Real.exp_lt_exp.mpr
      linarith
    have hexp_pos : 0 < Real.exp (-max (0 : ℝ) (1 / 2) * (K₁ : ℝ)) := Real.exp_pos _
    linarith
  have hforall : ∀ E : Set (Fin 1 → Fin (2 * (K₁ + K₂)) → ℝ),
      (matrixUnifMeasure 1 (2 * (K₁ + K₂))).real E <
        1 - (1 : ℝ) * 1 *
          (Real.exp (-(K₂ : ℝ) * (1 + 0) ^ 2 / (8 * (3 - 0) ^ 2)) -
            Real.exp (-(K₁ : ℝ) / 18) - Real.exp (-max (0 : ℝ) (1 / 2) * (K₁ : ℝ))) := fun E ↦ by
    have hle1 : (matrixUnifMeasure 1 (2 * (K₁ + K₂))).real E ≤ 1 := by
      rw [measureReal_def]
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top
        (prob_le_one (μ := matrixUnifMeasure 1 (2 * (K₁ + K₂))) (s := E))
    exact hle1.trans_lt hrhs_gt1
  exact ⟨K₁, K₂, hK₁_ge1, hK₂_ge1, hK₁_c, hK₂_c, hforall, fun _ _ ↦ hforall _⟩

private theorem log_four_mul_div_bound {M : ℝ} (hM : 0 < M) {d : ℝ} (hd : 0 < d) :
    Real.log (4 * d) ≤ Real.log (4 * M) + d / M := by
  have heq : 4 * d = (4 * M) * (d / M) := by field_simp
  rw [heq, Real.log_mul (by positivity) (by positivity)]
  have hle := Real.log_le_sub_one_of_pos (div_pos hd hM)
  linarith

private theorem nat_log_lt_linear_coeff {A B : ℝ} (hA : 0 < A) :
    ∃ d : ℕ, 1 ≤ d ∧ A * Real.log (4 * (d : ℝ)) + B < (d : ℝ) / 72 := by
  let M : ℝ := 144 * A
  have hM : 0 < M := by dsimp only [M]; positivity
  let R : ℝ := 144 * (A * Real.log (4 * M) + B)
  let d : ℕ := max 1 (⌈R⌉₊ + 1)
  have hd1 : 1 ≤ d := le_max_left _ _
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hd_gt : R < (d : ℝ) := by
    have h1 : R < (⌈R⌉₊ : ℝ) + 1 := lt_of_le_of_lt (Nat.le_ceil R) (lt_add_one _)
    have h2 : (⌈R⌉₊ + 1 : ℕ) ≤ d := le_max_right _ _
    have h3 : ((⌈R⌉₊ : ℝ) + 1) ≤ (d : ℝ) := by exact_mod_cast h2
    linarith
  have hlog := log_four_mul_div_bound hM hd_pos
  have hAM : A * ((d : ℝ) / M) = (d : ℝ) / 144 := by dsimp only [M]; field_simp
  have hstep : A * Real.log (4 * (d : ℝ)) + B ≤ A * Real.log (4 * M) + B + (d : ℝ) / 144 := by
    have hmul : A * Real.log (4 * (d : ℝ)) ≤ A * (Real.log (4 * M) + (d : ℝ) / M) :=
      mul_le_mul_of_nonneg_left hlog hA.le
    linarith
  refine ⟨d, hd1, ?_⟩
  dsimp only [R] at hd_gt
  linarith

/-- Universal counterexample for arbitrary $C_1, C_2 > 0$: at $d_2 = 1$, $\varepsilon = 0$,
$\eta = 1/4$, there exist $d_1, k_1, k_2 \ge 1$ with $K_1 = d_1 k_1$ and $K_2 = d_1 k_2$ satisfying
both width lower bounds $K_1 \ge C_1 d_1 \frac{\log(d_1 d_2 / \eta)}{\log(5/4 + \varepsilon/2)}$
and $K_2 \ge C_2 d_1 \frac{\log(d_1 d_2 / \eta)}{1 + \varepsilon}$, such that the literal ReLU
block-intersection event $F_{\eta / (d_1 d_2)}$ from Appendix B Lemma 9 (`sample_paper.tex`,
lines 1064–1068) — as well as the subset-sum block-intersection event on `blockPos` / `blockNeg` —
has `matrixUnifMeasure 1 (2 * (d₁ * (k₁ + k₂)))` probability at most
$1 - (1/2)^{k_1 + k_2} < 1 - d_1 (\exp(-K_2 / 72) + \exp(-K_1 / 18) + \exp(-K_1 / 4))$. -/
theorem erratum_single_layer_missing_dim_div {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ (d₁ k₁ k₂ : ℕ), 1 ≤ d₁ ∧ 1 ≤ k₁ ∧ 1 ≤ k₂ ∧
      C₁ * (d₁ : ℝ) * (Real.log ((d₁ : ℝ) * 1 / (1 / 4)) / Real.log (5 / 4 + 0 / 2)) ≤
        ((d₁ * k₁ : ℕ) : ℝ) ∧
      C₂ * (d₁ : ℝ) * (Real.log ((d₁ : ℝ) * 1 / (1 / 4)) / (1 + 0)) ≤
        ((d₁ * k₂ : ℕ) : ℝ) ∧
      (matrixUnifMeasure 1 (2 * (d₁ * (k₁ + k₂)))).real
          {V | ∀ (i : Fin 1) (j : Fin d₁) (w : ℝ), |w| ≤ 1 / 2 →
            ∃ (s : Fin (2 * (k₁ + k₂)) → Bool) (y : Fin (2 * (k₁ + k₂)) → ℝ),
              (∀ r : Fin (2 * (k₁ + k₂)), y r ∈ Set.Icc (-(0 : ℝ)) 0) ∧
              ∀ x : ℝ, |x| ≤ 1 →
                |w * x - ∑ r : Fin (2 * (k₁ + k₂)),
                  (if s r then
                    appendVec (blockPos (Matrix.of V) i j) (blockNeg (Matrix.of V) i j) r + y r
                  else 0) * relu ((if r.1 < k₁ + k₂ then (1 : ℝ) else -1) * x)| <
                  (1 / 4 : ℝ) / ((d₁ : ℝ) * 1)} ≤
        1 - (1 / 2 : ℝ) ^ (k₁ + k₂) ∧
      (matrixUnifMeasure 1 (2 * (d₁ * (k₁ + k₂)))).real
          {V | ∀ (i : Fin 1) (j : Fin d₁) (z : ℝ), z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) →
            HasPerturbedSubsetApprox (blockPos (Matrix.of V) i j) 0 ((1 / 4 : ℝ) / (d₁ * 1)) z ∧
            HasPerturbedSubsetApprox (blockNeg (Matrix.of V) i j) 0 ((1 / 4 : ℝ) / (d₁ * 1)) z} ≤
        1 - (1 / 2 : ℝ) ^ (k₁ + k₂) ∧
      1 - (1 / 2 : ℝ) ^ (k₁ + k₂) <
        1 - (d₁ : ℝ) * 1 *
          (Real.exp (-((d₁ * k₂ : ℕ) : ℝ) * (1 + 0) ^ 2 / (8 * (3 - 0) ^ 2)) +
            Real.exp (-((d₁ * k₁ : ℕ) : ℝ) / 18) +
            Real.exp (-max (0 : ℝ) (1 / 4) * ((d₁ * k₁ : ℕ) : ℝ))) := by
  have hlog54_pos : 0 < Real.log (5 / 4 + 0 / 2 : ℝ) := by
    rw [← growthRate_def]; exact log_growthRate_pos le_rfl
  let A : ℝ := Real.log 2 * (C₁ / Real.log (5 / 4 + 0 / 2) + C₂) + 1
  let B : ℝ := 2 * Real.log 2 + Real.log 3
  have hA : 0 < A := by dsimp only [A]; positivity
  obtain ⟨d₁, hd₁, hlin⟩ := nat_log_lt_linear_coeff (B := B) hA
  have hd₁_pos : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast (show 0 < d₁ by omega)
  have h4d_ge : (4 : ℝ) ≤ 4 * (d₁ : ℝ) := by
    have : (1 : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hd₁
    linarith
  have hlog4d_pos : 0 < Real.log (4 * (d₁ : ℝ)) := Real.log_pos (by linarith)
  let r₁ : ℝ := C₁ * (Real.log (4 * (d₁ : ℝ)) / Real.log (5 / 4 + 0 / 2))
  let r₂ : ℝ := C₂ * Real.log (4 * (d₁ : ℝ))
  let k₁ : ℕ := max 1 ⌈r₁⌉₊
  let k₂ : ℕ := max 1 ⌈r₂⌉₊
  have hk₁_ge1 : 1 ≤ k₁ := le_max_left _ _
  have hk₂_ge1 : 1 ≤ k₂ := le_max_left _ _
  have hk₁_ge : r₁ ≤ (k₁ : ℝ) := (Nat.le_ceil r₁).trans (by exact_mod_cast le_max_right 1 _)
  have hk₂_ge : r₂ ≤ (k₂ : ℝ) := (Nat.le_ceil r₂).trans (by exact_mod_cast le_max_right 1 _)
  have hr₁_nn : 0 ≤ r₁ := by dsimp only [r₁]; positivity
  have hr₂_nn : 0 ≤ r₂ := by dsimp only [r₂]; positivity
  have hk₁_le : (k₁ : ℝ) ≤ r₁ + 1 := by
    dsimp only [k₁]
    rcases le_total 1 ⌈r₁⌉₊ with h | h
    · rw [max_eq_right h]; exact (Nat.ceil_lt_add_one hr₁_nn).le
    · rw [max_eq_left h]; push_cast; linarith
  have hk₂_le : (k₂ : ℝ) ≤ r₂ + 1 := by
    dsimp only [k₂]
    rcases le_total 1 ⌈r₂⌉₊ with h | h
    · rw [max_eq_right h]; exact (Nat.ceil_lt_add_one hr₂_nn).le
    · rw [max_eq_left h]; push_cast; linarith
  have hdiv_eq : (d₁ : ℝ) * 1 / (1 / 4 : ℝ) = 4 * (d₁ : ℝ) := by ring
  have hK₁_cond : C₁ * (d₁ : ℝ) * (Real.log ((d₁ : ℝ) * 1 / (1 / 4)) /
      Real.log (5 / 4 + 0 / 2)) ≤ ((d₁ * k₁ : ℕ) : ℝ) := by
    rw [hdiv_eq, Nat.cast_mul]
    have hmul : (d₁ : ℝ) * r₁ ≤ (d₁ : ℝ) * (k₁ : ℝ) :=
      mul_le_mul_of_nonneg_left hk₁_ge hd₁_pos.le
    dsimp only [r₁] at hmul
    linarith
  have hK₂_cond : C₂ * (d₁ : ℝ) * (Real.log ((d₁ : ℝ) * 1 / (1 / 4)) / (1 + 0)) ≤
      ((d₁ * k₂ : ℕ) : ℝ) := by
    rw [hdiv_eq, Nat.cast_mul, add_zero, div_one]
    have hmul : (d₁ : ℝ) * r₂ ≤ (d₁ : ℝ) * (k₂ : ℝ) :=
      mul_le_mul_of_nonneg_left hk₂_ge hd₁_pos.le
    dsimp only [r₂] at hmul
    linarith
  let m : ℕ := k₁ + k₂
  let j₀ : Fin d₁ := ⟨0, by omega⟩
  have hle_quarter : (1 / 4 : ℝ) / ((d₁ : ℝ) * 1) ≤ 1 / 4 := by
    rw [mul_one, div_le_iff₀ hd₁_pos]
    have : (1 : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hd₁
    linarith
  have hsub_relu :
      {V : Fin 1 → Fin (2 * (d₁ * m)) → ℝ |
        ∀ (i : Fin 1) (j : Fin d₁) (w : ℝ), |w| ≤ 1 / 2 →
          ∃ (s : Fin (2 * m) → Bool) (y : Fin (2 * m) → ℝ),
            (∀ r : Fin (2 * m), y r ∈ Set.Icc (-(0 : ℝ)) 0) ∧
            ∀ x : ℝ, |x| ≤ 1 →
              |w * x - ∑ r : Fin (2 * m),
                (if s r then
                  appendVec (blockPos (Matrix.of V) i j) (blockNeg (Matrix.of V) i j) r + y r
                else 0) * relu ((if r.1 < m then (1 : ℝ) else -1) * x)| <
                (1 / 4 : ℝ) / ((d₁ : ℝ) * 1)} ⊆
      (fun V ↦ blockPos (Matrix.of V) 0 j₀) ⁻¹' {x : Fin m → ℝ | ∃ r : Fin m, 0 < x r} := by
    intro V hV
    simp only [mem_preimage, mem_ofPred_eq]
    by_contra hall
    push Not at hall
    obtain ⟨s, y, hy, herr⟩ := hV 0 j₀ (1 / 2) (by norm_num)
    have herr1 := herr 1 (by norm_num)
    have hsum_le : (∑ r : Fin (2 * m),
        (if s r then
          appendVec (blockPos (Matrix.of V) 0 j₀) (blockNeg (Matrix.of V) 0 j₀) r + y r
        else 0) * relu ((if r.1 < m then (1 : ℝ) else -1) * 1)) ≤ 0 := by
      refine Finset.sum_nonpos fun r _ ↦ ?_
      by_cases hr : r.1 < m
      · have hrelu : relu ((if r.1 < m then (1 : ℝ) else -1) * 1) = 1 := by
          simp only [hr, ↓reduceIte, one_mul, relu_of_nonneg zero_le_one]
        rw [hrelu, mul_one]
        split_ifs
        · have hy0 : y r = 0 := by
            have := hy r; simp only [mem_Icc, neg_zero] at this; linarith
          rw [hy0, add_zero, appendVec_apply_lt _ _ r hr]
          exact hall ⟨r.1, hr⟩
        · exact le_rfl
      · have hrelu : relu ((if r.1 < m then (1 : ℝ) else -1) * 1) = 0 := by
          simp only [hr, ↓reduceIte, mul_one, relu_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)]
        rw [hrelu, mul_zero]
    have hge_half : (1 / 2 : ℝ) ≤
        |(1 / 2 : ℝ) * 1 - ∑ r : Fin (2 * m),
          (if s r then
            appendVec (blockPos (Matrix.of V) 0 j₀) (blockNeg (Matrix.of V) 0 j₀) r + y r
          else 0) * relu ((if r.1 < m then (1 : ℝ) else -1) * 1)| := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    linarith
  have hsub :
      {V : Fin 1 → Fin (2 * (d₁ * m)) → ℝ |
        ∀ (i : Fin 1) (j : Fin d₁) (z : ℝ), z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) →
          HasPerturbedSubsetApprox (blockPos (Matrix.of V) i j) 0 ((1 / 4 : ℝ) / (d₁ * 1)) z ∧
          HasPerturbedSubsetApprox (blockNeg (Matrix.of V) i j) 0 ((1 / 4 : ℝ) / (d₁ * 1)) z} ⊆
      (fun V ↦ blockPos (Matrix.of V) 0 j₀) ⁻¹' {x : Fin m → ℝ | ∃ r : Fin m, 0 < x r} := by
    intro V hV
    simp only [mem_preimage, mem_ofPred_eq]
    by_contra hall
    push Not at hall
    have hpos := (hV 0 j₀ (1 / 2) ⟨by norm_num, by norm_num⟩).1
    rw [hasPerturbedSubsetApprox_iff] at hpos
    obtain ⟨s, y, hy, herr⟩ := hpos
    have hsum_le : perturbedSubsetSum (blockPos (Matrix.of V) 0 j₀) y s ≤ 0 := by
      rw [perturbedSubsetSum_def]
      refine Finset.sum_nonpos fun r _ ↦ ?_
      split_ifs
      · have hy0 : y r = 0 := by
          have := hy r; simp only [mem_Icc, neg_zero] at this; linarith
        rw [hy0, add_zero]; exact hall r
      · exact le_rfl
    have hge_half : (1 / 2 : ℝ) ≤
        |perturbedSubsetSum (blockPos (Matrix.of V) 0 j₀) y s - 1 / 2| := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    linarith
  have hmeas_pos : MeasurableSet {x : Fin m → ℝ | ∃ r : Fin m, 0 < x r} := by
    have heq : {x : Fin m → ℝ | ∃ r : Fin m, 0 < x r} =
        ⋃ r : Fin m, {x : Fin m → ℝ | 0 < x r} := by
      ext x; simp
    rw [heq]
    exact MeasurableSet.iUnion fun r ↦ measurableSet_lt measurable_const (measurable_pi_apply r)
  have hpre_eq : (matrixUnifMeasure 1 (2 * (d₁ * m))).real
      ((fun V ↦ blockPos (Matrix.of V) 0 j₀) ⁻¹' {x : Fin m → ℝ | ∃ r : Fin m, 0 < x r}) =
      1 - (1 / 2 : ℝ) ^ m := by
    rw [(measurePreserving_blockPos 0 j₀).measureReal_preimage hmeas_pos.nullMeasurableSet,
      rsspMeasure_exists_pos m]
  have hprob_relu_le : (matrixUnifMeasure 1 (2 * (d₁ * m))).real
      {V | ∀ (i : Fin 1) (j : Fin d₁) (w : ℝ), |w| ≤ 1 / 2 →
        ∃ (s : Fin (2 * m) → Bool) (y : Fin (2 * m) → ℝ),
          (∀ r : Fin (2 * m), y r ∈ Set.Icc (-(0 : ℝ)) 0) ∧
          ∀ x : ℝ, |x| ≤ 1 →
            |w * x - ∑ r : Fin (2 * m),
              (if s r then
                appendVec (blockPos (Matrix.of V) i j) (blockNeg (Matrix.of V) i j) r + y r
              else 0) * relu ((if r.1 < m then (1 : ℝ) else -1) * x)| <
              (1 / 4 : ℝ) / ((d₁ : ℝ) * 1)} ≤
      1 - (1 / 2 : ℝ) ^ m :=
    (measureReal_mono hsub_relu).trans_eq hpre_eq
  have hprob_le : (matrixUnifMeasure 1 (2 * (d₁ * m))).real
      {V | ∀ (i : Fin 1) (j : Fin d₁) (z : ℝ), z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) →
        HasPerturbedSubsetApprox (blockPos (Matrix.of V) i j) 0 ((1 / 4 : ℝ) / (d₁ * 1)) z ∧
        HasPerturbedSubsetApprox (blockNeg (Matrix.of V) i j) 0 ((1 / 4 : ℝ) / (d₁ * 1)) z} ≤
      1 - (1 / 2 : ℝ) ^ m :=
    (measureReal_mono hsub).trans_eq hpre_eq
  have hexp_lt : (d₁ : ℝ) * 1 *
      (Real.exp (-((d₁ * k₂ : ℕ) : ℝ) * (1 + 0) ^ 2 / (8 * (3 - 0) ^ 2)) +
        Real.exp (-((d₁ * k₁ : ℕ) : ℝ) / 18) +
        Real.exp (-max (0 : ℝ) (1 / 4) * ((d₁ * k₁ : ℕ) : ℝ))) <
      (1 / 2 : ℝ) ^ m := by
    have hK₁_ge_d : (d₁ : ℝ) ≤ ((d₁ * k₁ : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      have hk : (1 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk₁_ge1
      nlinarith
    have hK₂_ge_d : (d₁ : ℝ) ≤ ((d₁ * k₂ : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      have hk : (1 : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hk₂_ge1
      nlinarith
    have he1 : Real.exp (-((d₁ * k₂ : ℕ) : ℝ) * (1 + 0) ^ 2 / (8 * (3 - 0) ^ 2)) ≤
        Real.exp (-(d₁ : ℝ) / 72) := Real.exp_le_exp.mpr (by linarith)
    have he2 : Real.exp (-((d₁ * k₁ : ℕ) : ℝ) / 18) ≤ Real.exp (-(d₁ : ℝ) / 72) :=
      Real.exp_le_exp.mpr (by linarith)
    have he3 : Real.exp (-max (0 : ℝ) (1 / 4) * ((d₁ * k₁ : ℕ) : ℝ)) ≤
        Real.exp (-(d₁ : ℝ) / 72) := by
      apply Real.exp_le_exp.mpr
      have hmax : max (0 : ℝ) (1 / 4) = 1 / 4 := max_eq_right (by norm_num)
      rw [hmax]; linarith
    have hlhs_le : (d₁ : ℝ) * 1 *
        (Real.exp (-((d₁ * k₂ : ℕ) : ℝ) * (1 + 0) ^ 2 / (8 * (3 - 0) ^ 2)) +
          Real.exp (-((d₁ * k₁ : ℕ) : ℝ) / 18) +
          Real.exp (-max (0 : ℝ) (1 / 4) * ((d₁ * k₁ : ℕ) : ℝ))) ≤
        3 * (d₁ : ℝ) * Real.exp (-(d₁ : ℝ) / 72) := by
      nlinarith
    have hm_le : (m : ℝ) ≤
        (C₁ / Real.log (5 / 4 + 0 / 2) + C₂) * Real.log (4 * (d₁ : ℝ)) + 2 := by
      have : (m : ℝ) = (k₁ : ℝ) + (k₂ : ℝ) := by dsimp only [m]; push_cast; rfl
      dsimp only [r₁, r₂] at hk₁_le hk₂_le
      have hring : C₁ * (Real.log (4 * (d₁ : ℝ)) / Real.log (5 / 4 + 0 / 2)) +
          C₂ * Real.log (4 * (d₁ : ℝ)) =
          (C₁ / Real.log (5 / 4 + 0 / 2) + C₂) * Real.log (4 * (d₁ : ℝ)) := by ring
      linarith
    have hlog_d_le : Real.log (d₁ : ℝ) ≤ Real.log (4 * (d₁ : ℝ)) :=
      Real.log_le_log hd₁_pos (by linarith)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_ineq : Real.log (3 * (d₁ : ℝ)) - (d₁ : ℝ) / 72 < -(m : ℝ) * Real.log 2 := by
      rw [Real.log_mul (by norm_num) hd₁_pos.ne']
      have hmul : (m : ℝ) * Real.log 2 ≤
          Real.log 2 * (C₁ / Real.log (5 / 4 + 0 / 2) + C₂) * Real.log (4 * (d₁ : ℝ)) +
            2 * Real.log 2 := by
        have := mul_le_mul_of_nonneg_right hm_le hlog2_pos.le
        linarith
      dsimp only [A, B] at hlin
      linarith
    have hstrict : 3 * (d₁ : ℝ) * Real.exp (-(d₁ : ℝ) / 72) < (1 / 2 : ℝ) ^ m := by
      have hlhs_eq : 3 * (d₁ : ℝ) * Real.exp (-(d₁ : ℝ) / 72) =
          Real.exp (Real.log (3 * (d₁ : ℝ)) - (d₁ : ℝ) / 72) := by
        rw [Real.exp_sub, Real.exp_log (by positivity),
          show -(d₁ : ℝ) / 72 = -((d₁ : ℝ) / 72) by ring, Real.exp_neg, ← div_eq_mul_inv]
      have hrhs_eq : (1 / 2 : ℝ) ^ m = Real.exp (-(m : ℝ) * Real.log 2) := by
        rw [one_div, inv_pow, ← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ m),
          ← Real.exp_neg, Real.log_pow]
        ring_nf
      rw [hlhs_eq, hrhs_eq]
      exact Real.exp_lt_exp.mpr hlog_ineq
    exact hlhs_le.trans_lt hstrict
  exact ⟨d₁, k₁, k₂, hd₁, hk₁_ge1, hk₂_ge1, hK₁_cond, hK₂_cond, hprob_relu_le, hprob_le,
    by linarith⟩

end SingleLayerProbCounterexamples

/-! ### Errata 5 & 6: Deep-network counterexamples -/

section DeepNetworkCounterexamples

/-- Positive-probability counterexample for odd-layer vs. even-layer perturbation placement:
for every $n \ge 1$, the small-weight box
$\{V \mid \forall h,\, |V_{0,h}| \le 1/(16 n) \wedge 0 \le V_{0,0} \wedge V_{0,n} \le 0\}$
has strictly positive probability under `matrixUnifMeasure 1 (2 * n)`. For every $V$ in this box,
perturbing only the odd layer $(S^2 \odot V)\sigma((S^1 \odot (U + Y^1))x)$ with $\|Y^1\|_{\max}
\le 1/2$ (and in particular $\|Y^1\|_{\max} = 0$) fails to $1/4$-approximate $w = 1/2$ at $x = 1$
(error $\ge 5/16 > 1/4$), whereas even-layer perturbation
`prunedTwoLayerLayer U (Matrix.of V) S B Y` with $\|Y\|_{\max} \le 1/2$ achieves exact $0$ error
for all $x$. -/
theorem erratum_thm2_odd_layer_perturbation {n : ℕ} (hn : 1 ≤ n) :
    let U : Matrix (Fin (2 * n)) (Fin 1) ℝ := Matrix.of fun h _ ↦ if h.1 < n then 1 else -1
    let W : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 / 2
    let PosBox : Set (Fin 1 → Fin (2 * n) → ℝ) :=
      {V | (∀ h : Fin (2 * n), V 0 h ∈ Set.Icc (-(1 / (16 * (n : ℝ)))) (1 / (16 * (n : ℝ)))) ∧
        0 ≤ V 0 ⟨0, by omega⟩ ∧ V 0 ⟨n, by omega⟩ ≤ 0}
    0 < (matrixUnifMeasure 1 (2 * n)).real PosBox ∧
      ∀ V ∈ PosBox,
        (∀ (S₁ : Matrix (Fin (2 * n)) (Fin 1) Bool) (S₂ : Matrix (Fin 1) (Fin (2 * n)) Bool)
          (Y₁ : Matrix (Fin (2 * n)) (Fin 1) ℝ), matMaxNorm Y₁ ≤ 1 / 2 →
            1 / 4 < vecInfNorm (W *ᵥ ![1] -
              applyMaskPerturb S₂ (Matrix.of V) 0 *ᵥ
                reluVec (applyMaskPerturb S₁ U Y₁ *ᵥ ![1]))) ∧
        ∃ (S : Matrix (Fin 1) (Fin (2 * n)) Bool) (B : Matrix (Fin (2 * n)) (Fin 1) Bool)
          (Y : Matrix (Fin 1) (Fin (2 * n)) ℝ), matMaxNorm Y ≤ 1 / 2 ∧
            ∀ x : Fin 1 → ℝ,
              vecInfNorm (W *ᵥ x - prunedTwoLayerLayer U (Matrix.of V) S B Y x) = 0 := by
  dsimp only
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h16n : (16 : ℝ) ≤ 16 * (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let r : ℝ := 1 / (16 * (n : ℝ))
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hr_le : r ≤ 1 := by dsimp only [r]; rw [div_le_one (by positivity)]; linarith
  have hr_le16 : r ≤ 1 / 16 := by
    dsimp only [r]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let h0 : Fin (2 * n) := ⟨0, by omega⟩
  let hn_idx : Fin (2 * n) := ⟨n, by omega⟩
  have hne_idx : h0 ≠ hn_idx := by
    intro h; have := congrArg Fin.val h; dsimp only [h0, hn_idx] at this; omega
  let box : Fin (2 * n) → Set ℝ := fun h ↦
    if h = h0 then Set.Icc 0 r else if h = hn_idx then Set.Icc (-r) 0 else Set.Icc (-r) r
  have hbox_eq :
      {V : Fin 1 → Fin (2 * n) → ℝ |
        (∀ h : Fin (2 * n), V 0 h ∈ Set.Icc (-r) r) ∧ 0 ≤ V 0 h0 ∧ V 0 hn_idx ≤ 0} =
      Set.univ.pi (fun _ : Fin 1 ↦ Set.univ.pi box) := by
    ext V
    simp only [mem_ofPred_eq, mem_univ_pi, Fin.forall_fin_one]
    constructor
    · rintro ⟨hV, h0_ge, hn_le⟩ h
      dsimp only [box]
      split_ifs with hh0 hhn
      · subst hh0; exact ⟨h0_ge, (hV h0).2⟩
      · subst hhn; exact ⟨(hV hn_idx).1, hn_le⟩
      · exact hV h
    · intro hV
      refine ⟨fun h ↦ ?_, ?_, ?_⟩
      · have := hV h; dsimp only [box] at this
        split_ifs at this with hh0 hhn
        · exact ⟨by linarith [this.1], this.2⟩
        · exact ⟨this.1, by linarith [this.2]⟩
        · exact this
      · have := hV h0; simp only [box, ↓reduceIte, mem_Icc] at this; exact this.1
      · have := hV hn_idx; simp only [box, hne_idx.symm, ↓reduceIte, mem_Icc] at this; exact this.2
  have hbox_pos : ∀ h : Fin (2 * n),
      0 < (TauCeti.Probability.uniformMeasure (-1) 1).real (box h) := fun h ↦ by
    dsimp only [box]
    split_ifs
    · rw [uniformMeasure_Icc_real (by norm_num) hr_pos.le hr_le]; linarith
    · rw [uniformMeasure_Icc_real (by linarith) (by linarith) (by norm_num)]; linarith
    · rw [uniformMeasure_Icc_real (by linarith) (by linarith) hr_le]; linarith
  have hbox_enn_pos : ∀ h : Fin (2 * n),
      0 < TauCeti.Probability.uniformMeasure (-1) 1 (box h) := fun h ↦ by
    have hlt := hbox_pos h
    by_contra h0_le
    have h0_eq : TauCeti.Probability.uniformMeasure (-1) 1 (box h) = 0 :=
      le_antisymm (not_lt.mp h0_le) bot_le
    rw [measureReal_def, h0_eq, ENNReal.toReal_zero] at hlt
    exact lt_irrefl 0 hlt
  have hpos_box : 0 < (matrixUnifMeasure 1 (2 * n)).real
      {V | (∀ h : Fin (2 * n), V 0 h ∈ Set.Icc (-r) r) ∧ 0 ≤ V 0 h0 ∧ V 0 hn_idx ≤ 0} := by
    rw [hbox_eq, measureReal_def, matrixUnifMeasure_def, Measure.pi_pi, Fin.prod_univ_one,
      rsspMeasure_def, Measure.pi_pi]
    have hprod_ne_zero :
        (∏ h : Fin (2 * n), TauCeti.Probability.uniformMeasure (-1) 1 (box h)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      exact fun h _ ↦ (hbox_enn_pos h).ne'
    have hprod_ne_top :
        (∏ h : Fin (2 * n), TauCeti.Probability.uniformMeasure (-1) 1 (box h)) ≠ ⊤ :=
      ENNReal.prod_ne_top fun h _ ↦ measure_ne_top _ _
    exact ENNReal.toReal_pos hprod_ne_zero hprod_ne_top
  refine ⟨hpos_box, fun V hV ↦ ⟨?_, ?_⟩⟩
  · intro S₁ S₂ Y₁ hY₁
    have hbound : |(applyMaskPerturb S₂ (Matrix.of V) 0 *ᵥ
        reluVec (applyMaskPerturb S₁ (Matrix.of fun h _ ↦ if h.1 < n then (1 : ℝ) else -1) Y₁ *ᵥ
          ![1])) 0| ≤ 3 / 16 := by
      have hexp : (applyMaskPerturb S₂ (Matrix.of V) 0 *ᵥ
          reluVec (applyMaskPerturb S₁ (Matrix.of fun h _ ↦ if h.1 < n then (1 : ℝ) else -1) Y₁ *ᵥ
            ![1])) 0 =
          ∑ h : Fin (2 * n),
            maskVal (S₂ 0 h) * V 0 h *
              relu (maskVal (S₁ h 0) * ((if h.1 < n then (1 : ℝ) else -1) + Y₁ h 0)) := by
        simp only [mulVec, dotProduct, applyMaskPerturb_apply, Matrix.of_apply,
          Matrix.zero_apply, add_zero, reluVec_apply, Fin.sum_univ_one, Matrix.cons_val_zero,
          mul_one]
      rw [hexp]
      calc |∑ h : Fin (2 * n),
              maskVal (S₂ 0 h) * V 0 h *
                relu (maskVal (S₁ h 0) * ((if h.1 < n then (1 : ℝ) else -1) + Y₁ h 0))|
          ≤ ∑ h : Fin (2 * n),
              |maskVal (S₂ 0 h) * V 0 h *
                relu (maskVal (S₁ h 0) * ((if h.1 < n then (1 : ℝ) else -1) + Y₁ h 0))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _h : Fin (2 * n), (r * (3 / 2 : ℝ)) := by
            refine Finset.sum_le_sum fun h _ ↦ ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (relu_nonneg _)]
            have hm2 : |maskVal (S₂ 0 h)| ≤ 1 := by
              cases S₂ 0 h <;> simp [maskVal_false, maskVal_true]
            have hVh : |V 0 h| ≤ r := abs_le.mpr (hV.1 h)
            have hY1h : |Y₁ h 0| ≤ 1 / 2 := (abs_entry_le_matMaxNorm Y₁ h 0).trans hY₁
            have hrelu_le : relu (maskVal (S₁ h 0) * ((if h.1 < n then (1 : ℝ) else -1) + Y₁ h 0)) ≤
                3 / 2 := by
              rw [relu_def]
              refine max_le (by norm_num) ?_
              have hm1_nn : 0 ≤ maskVal (S₁ h 0) := by
                cases S₁ h 0 <;> simp [maskVal_false, maskVal_true]
              have hm1_le : maskVal (S₁ h 0) ≤ 1 := by
                cases S₁ h 0 <;> simp [maskVal_false, maskVal_true]
              have hsum_le : (if h.1 < n then (1 : ℝ) else -1) + Y₁ h 0 ≤ 3 / 2 := by
                split_ifs <;> linarith [(abs_le.mp hY1h).2]
              nlinarith
            have h1 : |maskVal (S₂ 0 h)| * |V 0 h| ≤ r := by
              nlinarith [abs_nonneg (maskVal (S₂ 0 h)), abs_nonneg (V 0 h)]
            nlinarith [abs_nonneg (maskVal (S₂ 0 h)), abs_nonneg (V 0 h), relu_nonneg
              (maskVal (S₁ h 0) * ((if h.1 < n then (1 : ℝ) else -1) + Y₁ h 0))]
        _ = 3 / 16 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_mul, Nat.cast_ofNat, r]
            field_simp [hn_pos.ne']
    have hW1 : ((Matrix.of fun (_ _ : Fin 1) ↦ (1 / 2 : ℝ)) *ᵥ ![1]) 0 = 1 / 2 := by
      simp [mulVec, dotProduct]
    have h0_ge : 5 / 16 ≤ |((Matrix.of fun (_ _ : Fin 1) ↦ (1 / 2 : ℝ)) *ᵥ ![1] -
        applyMaskPerturb S₂ (Matrix.of V) 0 *ᵥ
          reluVec (applyMaskPerturb S₁ (Matrix.of fun h _ ↦ if h.1 < n then (1 : ℝ) else -1) Y₁ *ᵥ
            ![1])) 0| := by
      simp only [Pi.sub_apply, hW1]
      have hle := (abs_le.mp hbound).2
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hinf := abs_apply_le_vecInfNorm ((Matrix.of fun (_ _ : Fin 1) ↦ (1 / 2 : ℝ)) *ᵥ ![1] -
      applyMaskPerturb S₂ (Matrix.of V) 0 *ᵥ
        reluVec (applyMaskPerturb S₁ (Matrix.of fun h _ ↦ if h.1 < n then (1 : ℝ) else -1) Y₁ *ᵥ
          ![1])) 0
    linarith
  · let S : Matrix (Fin 1) (Fin (2 * n)) Bool :=
      Matrix.of fun _ h ↦ decide (h = h0 ∨ h = hn_idx)
    let B : Matrix (Fin (2 * n)) (Fin 1) Bool := Matrix.of fun _ _ ↦ true
    let Y : Matrix (Fin 1) (Fin (2 * n)) ℝ := Matrix.of fun _ h ↦
      if h = h0 then 1 / 2 - V 0 h0
      else if h = hn_idx then -(1 / 2) - V 0 hn_idx
      else 0
    have hY : matMaxNorm Y ≤ 1 / 2 := by
      refine (matMaxNorm_le_iff (by norm_num)).mpr fun i h ↦ ?_
      dsimp only [Y, Matrix.of_apply]
      split_ifs with hh0 hhn
      · have h0_le : V 0 h0 ≤ r := (hV.1 h0).2
        rw [abs_of_nonneg (by linarith)]; linarith [hV.2.1]
      · have hn_ge : -r ≤ V 0 hn_idx := (hV.1 hn_idx).1
        rw [abs_of_nonpos (by linarith)]; linarith [hV.2.2]
      · norm_num
    refine ⟨S, B, Y, hY, fun x ↦ ?_⟩
    have hzero : (Matrix.of fun (_ _ : Fin 1) ↦ (1 / 2 : ℝ)) *ᵥ x -
        prunedTwoLayerLayer (Matrix.of fun h _ ↦ if h.1 < n then (1 : ℝ) else -1)
          (Matrix.of V) S B Y x = 0 := by
      ext i
      fin_cases i
      simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero, prunedTwoLayerLayer_def, mulVec,
        dotProduct, applyMaskPerturb_apply, Matrix.of_apply, Matrix.zero_apply, add_zero,
        reluVec_apply, Fin.sum_univ_one]
      have hterm : ∀ h : Fin (2 * n),
          maskVal (S 0 h) * (V 0 h + Y 0 h) *
            relu (maskVal (B h 0) * (if h.1 < n then (1 : ℝ) else -1) * x 0) =
          if h = h0 then (1 / 2 : ℝ) * relu (x 0)
          else if h = hn_idx then -(1 / 2 : ℝ) * relu (-x 0)
          else 0 := fun h ↦ by
        have hS : S 0 h = decide (h = h0 ∨ h = hn_idx) := rfl
        have hB : B h 0 = true := rfl
        have hY_eq : Y 0 h =
            if h = h0 then 1 / 2 - V 0 h0
            else if h = hn_idx then -(1 / 2) - V 0 hn_idx
            else 0 := rfl
        rw [hS, hB, hY_eq]
        by_cases hh0 : h = h0
        · subst hh0
          have hlt : h0.1 < n := by dsimp only [h0]; omega
          simp only [true_or, decide_true, maskVal_true, ↓reduceIte, one_mul, hlt]
          ring
        · by_cases hhn : h = hn_idx
          · subst hhn
            have hnot : ¬(hn_idx.1 < n) := by dsimp only [hn_idx]; omega
            simp only [hh0, false_or, decide_true, maskVal_true, ↓reduceIte, one_mul, hnot,
              neg_mul]
            ring
          · simp only [hh0, hhn, or_self, decide_false, maskVal_false, zero_mul, ↓reduceIte]
      have hsum : (∑ h : Fin (2 * n),
          if h = h0 then (1 / 2 : ℝ) * relu (x 0)
          else if h = hn_idx then -(1 / 2 : ℝ) * relu (-x 0) else 0) =
          (1 / 2 : ℝ) * relu (x 0) + -(1 / 2 : ℝ) * relu (-x 0) := by
        rw [Fintype.sum_eq_add h0 hn_idx hne_idx]
        · simp [hne_idx.symm]
        · intro h ⟨h1, h2⟩; simp [h1, h2]
      have hrelu : (1 / 2 : ℝ) * x 0 =
          (1 / 2 : ℝ) * relu (x 0) + -(1 / 2 : ℝ) * relu (-x 0) := by
        rcases le_total 0 (x 0) with hx | hx
        · rw [relu_of_nonneg hx, relu_of_nonpos (neg_nonpos.mpr hx)]; ring
        · rw [relu_of_nonpos hx, relu_of_nonneg (neg_nonneg.mpr hx)]; ring
      exact hrelu.trans (hsum.symm.trans (Finset.sum_congr rfl fun h _ ↦ (hterm h).symm))
    rw [hzero, vecInfNorm_zero]

private theorem candMLPLayer_nonneg_of_lt {L : ℕ} {dHat : Fin (2 * L + 1) → ℕ}
    (U : ∀ p : Fin (2 * L), Matrix (Fin (dHat p.succ)) (Fin (dHat p.castSucc)) ℝ)
    (k : ℕ) (hk : k + 1 < 2 * L) (x : Fin (dHat ⟨0, Nat.zero_lt_succ (2 * L)⟩) → ℝ)
    (i : Fin (dHat ⟨k + 1, by omega⟩)) :
    0 ≤ candMLPLayer U (k + 1) (by omega) x i := by
  rw [candMLPLayer_succ]
  have hne : k + 1 ≠ 2 * L := by omega
  simp only [hne, ↓reduceIte, reluVec_apply]
  exact relu_nonneg _

private theorem candMLPLayer_eq_zero_of_eq_zero {L : ℕ} {dHat : Fin (2 * L + 1) → ℕ}
    (U : ∀ p : Fin (2 * L), Matrix (Fin (dHat p.succ)) (Fin (dHat p.castSucc)) ℝ)
    (k : ℕ) (hk : k + 1 ≤ 2 * L) (x : Fin (dHat ⟨0, Nat.zero_lt_succ (2 * L)⟩) → ℝ)
    (h0 : candMLPLayer U k (by omega) x = 0) :
    candMLPLayer U (k + 1) hk x = 0 := by
  rw [candMLPLayer_succ, h0, mulVec_zero]
  split_ifs
  · rfl
  · ext i; simp [reluVec_apply, relu_zero]

/-- Universal counterexample for arbitrary constants $C_1, C_2 > 0$ on the canonical $3$-layer
`targetMLP` / $6$-layer `prunedPerturbedMLP`: with $L = 3$, $\varepsilon = 0$, $\eta = 1/16$,
$d = ![1, 1, 1, d_3]$, all target weights $1/2$ (satisfying `TargetAssump W`), and per-layer width
parameters $(k_1(\ell), k_2(\ell))$ satisfying every layer's exact Theorem 2 bound from
`sample_paper.tex` lines 386–387 (with $d_{\ell-1} = 1$ at every layer), the layer-0 hidden width
$N_0 = 2(k_1(0) + k_2(0))$ is independent of $d_3$, so the exact `evenLayerUnifMeasure` probability
of $\eta$-approximating `targetMLP W` is at most $1 - 2^{-N_0}$, strictly below the un-indexed
bound $1 - 2 d_1 d_2 L \delta(k_1(2), k_2(2))$ evaluated at the dominating layer-$3$ counts
$(k_1(2), k_2(2)) = (\max_\ell k_1(\ell), \max_\ell k_2(\ell))$ for sufficiently large $d_3$. -/
theorem erratum_thm2_prefactor_missing_layers {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ (d₃ : ℕ), 1 ≤ d₃ ∧
      let d : Fin 4 → ℕ := ![1, 1, 1, d₃]
      let k₁ : Fin 3 → ℕ := fun ℓ ↦
        max 1 ⌈C₁ * (d ℓ.castSucc : ℝ) *
          (Real.log ((d ℓ.castSucc : ℝ) * (d ℓ.succ : ℝ) * 3 / (1 / 16 : ℝ)) /
            Real.log (5 / 4 + 0 / 2))⌉₊
      let k₂ : Fin 3 → ℕ := fun ℓ ↦
        max 1 ⌈C₂ * (d ℓ.castSucc : ℝ) *
          (Real.log ((d ℓ.castSucc : ℝ) * (d ℓ.succ : ℝ) * 3 / (1 / 16 : ℝ)) / (1 + 0))⌉₊
      let m : Fin 3 → ℕ := fun ℓ ↦ k₁ ℓ + k₂ ℓ
      let W : ∀ ℓ : Fin 3, Matrix (Fin (d ℓ.succ)) (Fin (d ℓ.castSucc)) ℝ :=
        fun _ ↦ Matrix.of fun _ _ ↦ 1 / 2
      TargetAssump W ∧
      (∀ ℓ : Fin 3,
        1 ≤ k₁ ℓ ∧ 1 ≤ k₂ ℓ ∧
        C₁ * (d ℓ.castSucc : ℝ) *
          (Real.log ((d ℓ.castSucc : ℝ) * (d ℓ.succ : ℝ) * 3 / (1 / 16 : ℝ)) /
            Real.log (5 / 4 + 0 / 2)) ≤ (k₁ ℓ : ℝ) ∧
        C₂ * (d ℓ.castSucc : ℝ) *
          (Real.log ((d ℓ.castSucc : ℝ) * (d ℓ.succ : ℝ) * 3 / (1 / 16 : ℝ)) / (1 + 0)) ≤
          (k₂ ℓ : ℝ) ∧
        k₁ ℓ ≤ k₁ ⟨2, by omega⟩ ∧ k₂ ℓ ≤ k₂ ⟨2, by omega⟩) ∧
      (evenLayerUnifMeasure d m).real
          {V | ∃ (S : ∀ p : Fin (2 * 3),
                Matrix (Fin (candWidths d m p.succ)) (Fin (candWidths d m p.castSucc)) Bool)
              (Y : ∀ p : Fin (2 * 3),
                Matrix (Fin (candWidths d m p.succ)) (Fin (candWidths d m p.castSucc)) ℝ),
              PerturbFeasible 0 Y ∧
              ∀ x : Fin (d ⟨0, Nat.zero_lt_succ 3⟩) → ℝ, vecInfNorm x ≤ 1 →
                vecInfNorm (targetMLP W x -
                  vecCast (candWidths_even d m ⟨3, Nat.lt_succ_self 3⟩)
                    (prunedPerturbedMLP (candInitFromEven d m V) S Y
                      (vecCast (candWidths_even d m ⟨0, Nat.zero_lt_succ 3⟩).symm x))) <
                  1 / 16} ≤
        1 - (1 / 2 : ℝ) ^ (2 * (k₁ ⟨0, by omega⟩ + k₂ ⟨0, by omega⟩)) ∧
      1 - (1 / 2 : ℝ) ^ (2 * (k₁ ⟨0, by omega⟩ + k₂ ⟨0, by omega⟩)) <
        1 - 2 * (d ⟨1, by omega⟩ : ℝ) * (d ⟨2, by omega⟩ : ℝ) * 3 *
          (Real.exp (-(k₂ ⟨2, by omega⟩ : ℝ) * (1 + 0) ^ 2 / (8 * (3 - 0) ^ 2)) +
            Real.exp (-(k₁ ⟨2, by omega⟩ : ℝ) / 18) +
            Real.exp (-max (0 : ℝ) (1 / 16) * (k₁ ⟨2, by omega⟩ : ℝ))) := by
  have hlog54_pos : 0 < Real.log (5 / 4 + 0 / 2 : ℝ) := by
    rw [← growthRate_def]; exact log_growthRate_pos le_rfl
  let k₁₀ : ℕ := max 1 ⌈C₁ * (1 : ℝ) * (Real.log ((1 : ℝ) * 1 * 3 / (1 / 16 : ℝ)) /
    Real.log (5 / 4 + 0 / 2))⌉₊
  let k₂₀ : ℕ := max 1 ⌈C₂ * (1 : ℝ) * (Real.log ((1 : ℝ) * 1 * 3 / (1 / 16 : ℝ)) / (1 + 0))⌉₊
  let N₀ : ℕ := 2 * (k₁₀ + k₂₀)
  let L₀ : ℝ := Real.log (18 * (2 : ℝ) ^ N₀)
  have hL₀_pos : 0 < L₀ := by
    dsimp only [L₀]
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ N₀ := one_le_pow₀ (by norm_num)
    exact Real.log_pos (by linarith)
  let T : ℝ := max (72 * L₀ / C₂) (18 * Real.log (5 / 4 + 0 / 2) * L₀ / C₁) + 1
  let d₃ : ℕ := max 1 (⌈Real.exp T⌉₊ + 1)
  have hd₃_ge1 : 1 ≤ d₃ := le_max_left _ _
  have hd₃_gt_exp : Real.exp T < (d₃ : ℝ) := by
    have h1 : Real.exp T < (⌈Real.exp T⌉₊ : ℝ) + 1 :=
      lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
    have h2 : ((⌈Real.exp T⌉₊ + 1 : ℕ) : ℝ) ≤ (d₃ : ℝ) := by exact_mod_cast le_max_right 1 _
    push_cast at h2
    linarith
  let d : Fin 4 → ℕ := ![1, 1, 1, d₃]
  let k₁ : Fin 3 → ℕ := fun ℓ ↦
    max 1 ⌈C₁ * (d ℓ.castSucc : ℝ) *
      (Real.log ((d ℓ.castSucc : ℝ) * (d ℓ.succ : ℝ) * 3 / (1 / 16 : ℝ)) /
        Real.log (5 / 4 + 0 / 2))⌉₊
  let k₂ : Fin 3 → ℕ := fun ℓ ↦
    max 1 ⌈C₂ * (d ℓ.castSucc : ℝ) *
      (Real.log ((d ℓ.castSucc : ℝ) * (d ℓ.succ : ℝ) * 3 / (1 / 16 : ℝ)) / (1 + 0))⌉₊
  let m : Fin 3 → ℕ := fun ℓ ↦ k₁ ℓ + k₂ ℓ
  let W : ∀ ℓ : Fin 3, Matrix (Fin (d ℓ.succ)) (Fin (d ℓ.castSucc)) ℝ :=
    fun _ ↦ Matrix.of fun _ _ ↦ 1 / 2
  have hk₁0_eq : k₁ ⟨0, by omega⟩ = k₁₀ := by
    dsimp only [k₁, k₁₀, d]; simp
  have hk₂0_eq : k₂ ⟨0, by omega⟩ = k₂₀ := by
    dsimp only [k₂, k₂₀, d]; simp
  have hW : TargetAssump W := by
    rw [targetAssump_iff]
    intro ℓ
    have hcard : Fintype.card (Fin (d ℓ.castSucc)) = 1 := by
      rw [Fintype.card_fin]
      fin_cases ℓ <;> rfl
    refine ⟨(matOpInfNorm_le_iff zero_le_one).mpr fun i ↦ ?_,
      (matMaxNorm_le_iff (by norm_num)).mpr fun i j ↦ ?_⟩
    · simp only [W, Matrix.of_apply, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        Finset.sum_const, Finset.card_univ, hcard, one_nsmul]
      norm_num
    · simp only [W, Matrix.of_apply]; norm_num
  have hbounds : ∀ ℓ : Fin 3,
      1 ≤ k₁ ℓ ∧ 1 ≤ k₂ ℓ ∧
      C₁ * (d ℓ.castSucc : ℝ) *
        (Real.log ((d ℓ.castSucc : ℝ) * (d ℓ.succ : ℝ) * 3 / (1 / 16 : ℝ)) /
          Real.log (5 / 4 + 0 / 2)) ≤ (k₁ ℓ : ℝ) ∧
      C₂ * (d ℓ.castSucc : ℝ) *
        (Real.log ((d ℓ.castSucc : ℝ) * (d ℓ.succ : ℝ) * 3 / (1 / 16 : ℝ)) / (1 + 0)) ≤
        (k₂ ℓ : ℝ) ∧
      k₁ ℓ ≤ k₁ ⟨2, by omega⟩ ∧ k₂ ℓ ≤ k₂ ⟨2, by omega⟩ := fun ℓ ↦ by
    have hd_succ_le : d ℓ.succ ≤ d (⟨2, by omega⟩ : Fin 3).succ := by
      fin_cases ℓ <;> simp [d, hd₃_ge1]
    have hd_cast : d ℓ.castSucc = 1 := by fin_cases ℓ <;> rfl
    have hd_cast2 : d (⟨2, by omega⟩ : Fin 3).castSucc = 1 := rfl
    have hlog_le : Real.log ((d ℓ.castSucc : ℝ) * (d ℓ.succ : ℝ) * 3 / (1 / 16 : ℝ)) ≤
        Real.log ((d (⟨2, by omega⟩ : Fin 3).castSucc : ℝ) *
          (d (⟨2, by omega⟩ : Fin 3).succ : ℝ) * 3 / (1 / 16 : ℝ)) := by
      have hd_succ_pos : 0 < (d ℓ.succ : ℝ) := by
        have hpos : 0 < d ℓ.succ := by
          fin_cases ℓ
          · change 0 < 1; omega
          · change 0 < 1; omega
          · change 0 < d₃; omega
        exact_mod_cast hpos
      have hd_le_r : (d ℓ.succ : ℝ) ≤ (d (⟨2, by omega⟩ : Fin 3).succ : ℝ) := by
        exact_mod_cast hd_succ_le
      rw [hd_cast, hd_cast2]
      refine Real.log_le_log (by positivity) ?_
      linarith
    refine ⟨le_max_left _ _, le_max_left _ _,
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _)),
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _)), ?_, ?_⟩
    · dsimp only [k₁]
      refine max_le_max le_rfl (Nat.ceil_mono ?_)
      rw [hd_cast, hd_cast2] at hlog_le ⊢
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hlog_le hlog54_pos.le) (by positivity)
    · dsimp only [k₂]
      refine max_le_max le_rfl (Nat.ceil_mono ?_)
      rw [hd_cast, hd_cast2] at hlog_le ⊢
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hlog_le (by norm_num)) (by positivity)
  have htarget_eval : ∀ i : Fin (d ⟨3, Nat.lt_succ_self 3⟩),
      targetMLP W (fun _ ↦ 1) i = 1 / 8 := fun i ↦ by
    have h0 : targetMLPLayer W 0 (by omega) (fun _ ↦ 1) = fun _ ↦ 1 := by
      ext j; rw [targetMLPLayer_zero]
    have h1 : targetMLPLayer W 1 (by omega) (fun _ ↦ 1) = fun _ ↦ 1 / 2 := by
      ext j
      rw [targetMLPLayer_succ]
      simp only [Nat.reduceEqDiff, ↓reduceIte, h0, reluVec_apply, mulVec, dotProduct, W,
        Matrix.of_apply, mul_one]
      have hc : Fintype.card (Fin (d (⟨0, by omega⟩ : Fin 3).castSucc)) = 1 := by
        rw [Fintype.card_fin]; rfl
      rw [Finset.sum_const, Finset.card_univ, hc, one_nsmul, relu_of_nonneg (by norm_num)]
    have h2 : targetMLPLayer W 2 (by omega) (fun _ ↦ 1) = fun _ ↦ 1 / 4 := by
      ext j
      rw [targetMLPLayer_succ]
      simp only [Nat.reduceEqDiff, ↓reduceIte, h1, reluVec_apply, mulVec, dotProduct, W,
        Matrix.of_apply]
      have hc : Fintype.card (Fin (d (⟨1, by omega⟩ : Fin 3).castSucc)) = 1 := by
        rw [Fintype.card_fin]; rfl
      rw [Finset.sum_const, Finset.card_univ, hc, one_nsmul, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by
        norm_num, relu_of_nonneg (by norm_num)]
    rw [targetMLP_def, targetMLPLayer_succ]
    simp only [↓reduceIte, h2, mulVec, dotProduct, W, Matrix.of_apply]
    have hc : Fintype.card (Fin (d (⟨2, by omega⟩ : Fin 3).castSucc)) = 1 := by
      rw [Fintype.card_fin]; rfl
    rw [Finset.sum_const, Finset.card_univ, hc, one_nsmul]
    norm_num
  let ℓ₀ : Fin 3 := ⟨0, by omega⟩
  have hwidth0 : 2 * (d ℓ₀.castSucc * m ℓ₀) = N₀ := by
    have hd0 : d ℓ₀.castSucc = 1 := rfl
    dsimp only [m, N₀]
    rw [hd0, one_mul, hk₁0_eq, hk₂0_eq]
  have hsub :
      {V : ∀ ℓ : Fin 3, Fin (d ℓ.succ) → Fin (2 * (d ℓ.castSucc * m ℓ)) → ℝ |
        ∃ (S : ∀ p : Fin (2 * 3),
            Matrix (Fin (candWidths d m p.succ)) (Fin (candWidths d m p.castSucc)) Bool)
          (Y : ∀ p : Fin (2 * 3),
            Matrix (Fin (candWidths d m p.succ)) (Fin (candWidths d m p.castSucc)) ℝ),
          PerturbFeasible 0 Y ∧
          ∀ x : Fin (d ⟨0, Nat.zero_lt_succ 3⟩) → ℝ, vecInfNorm x ≤ 1 →
            vecInfNorm (targetMLP W x -
              vecCast (candWidths_even d m ⟨3, Nat.lt_succ_self 3⟩)
                (prunedPerturbedMLP (candInitFromEven d m V) S Y
                  (vecCast (candWidths_even d m ⟨0, Nat.zero_lt_succ 3⟩).symm x))) <
              1 / 16} ⊆
      Function.eval ℓ₀ ⁻¹'
        {M : Fin (d ℓ₀.succ) → Fin (2 * (d ℓ₀.castSucc * m ℓ₀)) → ℝ |
          ∀ i : Fin (d ℓ₀.succ), ∃ k : Fin (2 * (d ℓ₀.castSucc * m ℓ₀)), 0 < M i k} := by
    rintro V ⟨S, Y, hY, herr⟩
    simp only [mem_preimage, mem_ofPred_eq]
    intro i₀
    by_contra hall
    push Not at hall
    have hx1 : vecInfNorm (fun _ : Fin (d ⟨0, Nat.zero_lt_succ 3⟩) ↦ (1 : ℝ)) ≤ 1 := by
      refine (vecInfNorm_le_iff zero_le_one).mpr fun _ ↦ by norm_num
    have hlt := herr (fun _ ↦ 1) hx1
    let U' : ∀ p : Fin (2 * 3),
        Matrix (Fin (candWidths d m p.succ)) (Fin (candWidths d m p.castSucc)) ℝ :=
      fun p ↦ applyMaskPerturb (S p) (candInitFromEven d m V p) (Y p)
    let x₀ : Fin (candWidths d m ⟨0, Nat.zero_lt_succ (2 * 3)⟩) → ℝ :=
      vecCast (candWidths_even d m ⟨0, Nat.zero_lt_succ 3⟩).symm (fun _ ↦ 1)
    have hY1 : Y ⟨1, by omega⟩ = 0 := by
      have hmax0 : matMaxNorm (Y ⟨1, by omega⟩) ≤ 0 := ((perturbFeasible_iff 0 Y).mp hY ℓ₀).2
      ext r c
      have habs : |Y ⟨1, by omega⟩ r c| ≤ 0 := (abs_entry_le_matMaxNorm _ r c).trans hmax0
      exact abs_eq_zero.mp (le_antisymm habs (abs_nonneg _))
    have hlayer2_zero : candMLPLayer U' 2 (by omega) x₀ = 0 := by
      ext r
      rw [candMLPLayer_succ]
      have hne26 : (1 + 1 : ℕ) ≠ 2 * 3 := by omega
      simp only [hne26, ↓reduceIte, reluVec_apply, Pi.zero_apply]
      refine relu_of_nonpos ?_
      simp only [mulVec, dotProduct]
      refine Finset.sum_nonpos fun c _ ↦ ?_
      have hact_nn : 0 ≤ candMLPLayer U' 1 (by omega) x₀ c :=
        candMLPLayer_nonneg_of_lt U' 0 (by omega) x₀ c
      have hwt_np : U' ⟨1, by omega⟩ r c ≤ 0 := by
        dsimp only [U']
        rw [hY1, applyMaskPerturb_apply]
        simp only [Matrix.zero_apply, add_zero]
        have hm_nn : 0 ≤ maskVal (S ⟨1, by omega⟩ r c) := by
          cases S ⟨1, by omega⟩ r c <;> simp [maskVal_false, maskVal_true]
        have hV_np : candInitFromEven d m V ⟨1, by omega⟩ r c ≤ 0 := by
          have heq := candInitFromEven_even_apply d m V ℓ₀ r c
          refine Eq.trans_le heq ?_
          have hr_eq : r.cast (candWidths_even d m ℓ₀.succ) = i₀ := by
            have hd1 : d ℓ₀.succ = 1 := rfl
            ext
            have h1 := (r.cast (candWidths_even d m ℓ₀.succ)).isLt
            have h2 := i₀.isLt
            omega
          rw [hr_eq]
          exact hall _
        exact mul_nonpos_of_nonneg_of_nonpos hm_nn hV_np
      exact mul_nonpos_of_nonpos_of_nonneg hwt_np hact_nn
    have hlayer3_zero : candMLPLayer U' 3 (by omega) x₀ = 0 :=
      candMLPLayer_eq_zero_of_eq_zero U' 2 (by omega) x₀ hlayer2_zero
    have hlayer4_zero : candMLPLayer U' 4 (by omega) x₀ = 0 :=
      candMLPLayer_eq_zero_of_eq_zero U' 3 (by omega) x₀ hlayer3_zero
    have hlayer5_zero : candMLPLayer U' 5 (by omega) x₀ = 0 :=
      candMLPLayer_eq_zero_of_eq_zero U' 4 (by omega) x₀ hlayer4_zero
    have hlayer6_zero : candMLPLayer U' 6 le_rfl x₀ = 0 :=
      candMLPLayer_eq_zero_of_eq_zero U' 5 le_rfl x₀ hlayer5_zero
    let out₀ : Fin (d ⟨3, Nat.lt_succ_self 3⟩) := ⟨0, by change 0 < d₃; omega⟩
    have hcand_zero :
        vecCast (candWidths_even d m ⟨3, Nat.lt_succ_self 3⟩)
          (prunedPerturbedMLP (candInitFromEven d m V) S Y x₀) out₀ = 0 := by
      rw [vecCast_apply, prunedPerturbedMLP_def, prunedPerturbedMLPLayer_def]
      change candMLPLayer U' 6 le_rfl x₀ _ = 0
      rw [hlayer6_zero]; rfl
    have hcoord := abs_apply_le_vecInfNorm (targetMLP W (fun _ ↦ 1) -
      vecCast (candWidths_even d m ⟨3, Nat.lt_succ_self 3⟩)
        (prunedPerturbedMLP (candInitFromEven d m V) S Y x₀)) out₀
    simp only [Pi.sub_apply, htarget_eval out₀, hcand_zero, sub_zero] at hcoord
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)] at hcoord
    linarith
  have hmeas_good : MeasurableSet
      {M : Fin (d ℓ₀.succ) → Fin (2 * (d ℓ₀.castSucc * m ℓ₀)) → ℝ |
        ∀ i : Fin (d ℓ₀.succ), ∃ k : Fin (2 * (d ℓ₀.castSucc * m ℓ₀)), 0 < M i k} := by
    have heq : {M : Fin (d ℓ₀.succ) → Fin (2 * (d ℓ₀.castSucc * m ℓ₀)) → ℝ |
        ∀ i : Fin (d ℓ₀.succ), ∃ k : Fin (2 * (d ℓ₀.castSucc * m ℓ₀)), 0 < M i k} =
        ⋂ i : Fin (d ℓ₀.succ), ⋃ k : Fin (2 * (d ℓ₀.castSucc * m ℓ₀)), {M | 0 < M i k} := by
      ext M; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iUnion fun k ↦
      measurableSet_lt measurable_const ((measurable_pi_apply k).comp (measurable_pi_apply i))
  have hmp : MeasurePreserving
      (Function.eval ℓ₀ :
        (∀ ℓ : Fin 3, Fin (d ℓ.succ) → Fin (2 * (d ℓ.castSucc * m ℓ)) → ℝ) →
          Fin (d ℓ₀.succ) → Fin (2 * (d ℓ₀.castSucc * m ℓ₀)) → ℝ)
      (evenLayerUnifMeasure d m)
      (matrixUnifMeasure (d ℓ₀.succ) (2 * (d ℓ₀.castSucc * m ℓ₀))) := by
    rw [evenLayerUnifMeasure_def]
    exact MeasureTheory.measurePreserving_eval _ ℓ₀
  have hprob_le : (evenLayerUnifMeasure d m).real
      {V | ∃ (S : ∀ p : Fin (2 * 3),
            Matrix (Fin (candWidths d m p.succ)) (Fin (candWidths d m p.castSucc)) Bool)
          (Y : ∀ p : Fin (2 * 3),
            Matrix (Fin (candWidths d m p.succ)) (Fin (candWidths d m p.castSucc)) ℝ),
          PerturbFeasible 0 Y ∧
          ∀ x : Fin (d ⟨0, Nat.zero_lt_succ 3⟩) → ℝ, vecInfNorm x ≤ 1 →
            vecInfNorm (targetMLP W x -
              vecCast (candWidths_even d m ⟨3, Nat.lt_succ_self 3⟩)
                (prunedPerturbedMLP (candInitFromEven d m V) S Y
                  (vecCast (candWidths_even d m ⟨0, Nat.zero_lt_succ 3⟩).symm x))) <
              1 / 16} ≤
      1 - (1 / 2 : ℝ) ^ (2 * (k₁ ⟨0, by omega⟩ + k₂ ⟨0, by omega⟩)) := by
    calc (evenLayerUnifMeasure d m).real _
        ≤ (evenLayerUnifMeasure d m).real (Function.eval ℓ₀ ⁻¹'
            {M | ∀ i : Fin (d ℓ₀.succ), ∃ k : Fin (2 * (d ℓ₀.castSucc * m ℓ₀)), 0 < M i k}) :=
          measureReal_mono hsub
      _ = (matrixUnifMeasure (d ℓ₀.succ) (2 * (d ℓ₀.castSucc * m ℓ₀))).real
            {M | ∀ i : Fin (d ℓ₀.succ), ∃ k : Fin (2 * (d ℓ₀.castSucc * m ℓ₀)), 0 < M i k} :=
          hmp.measureReal_preimage hmeas_good.nullMeasurableSet
      _ = (1 - (1 / 2 : ℝ) ^ (2 * (d ℓ₀.castSucc * m ℓ₀))) ^ (d ℓ₀.succ) :=
          matrixUnifMeasure_all_rows_have_pos _ _
      _ = 1 - (1 / 2 : ℝ) ^ (2 * (k₁ ⟨0, by omega⟩ + k₂ ⟨0, by omega⟩)) := by
          have hd_succ : d ℓ₀.succ = 1 := rfl
          rw [hd_succ, pow_one, hwidth0]
          dsimp only [N₀]
          rw [hk₁0_eq, hk₂0_eq]
  have hlog_48d3 : T < Real.log ((1 : ℝ) * (d₃ : ℝ) * 3 / (1 / 16 : ℝ)) := by
    have hd3_lt : Real.exp T < (1 : ℝ) * (d₃ : ℝ) * 3 / (1 / 16 : ℝ) := by
      have hd3_pos : (0 : ℝ) < (d₃ : ℝ) := by exact_mod_cast (show 0 < d₃ by omega)
      linarith
    have hlog := Real.log_lt_log (Real.exp_pos T) hd3_lt
    rwa [Real.log_exp] at hlog
  have hk₁2_gt : 18 * L₀ < (k₁ ⟨2, by omega⟩ : ℝ) := by
    have hb := (hbounds ⟨2, by omega⟩).2.2.1
    have hd_c : (d (⟨2, by omega⟩ : Fin 3).castSucc : ℝ) = 1 := by simp [d]
    have hd_s : (d (⟨2, by omega⟩ : Fin 3).succ : ℝ) = (d₃ : ℝ) := rfl
    rw [hd_c, hd_s] at hb
    have hT_ge : 18 * Real.log (5 / 4 + 0 / 2) * L₀ / C₁ < T :=
      lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
    have h1 : 18 * Real.log (5 / 4 + 0 / 2) * L₀ / C₁ <
        Real.log ((1 : ℝ) * (d₃ : ℝ) * 3 / (1 / 16 : ℝ)) := hT_ge.trans hlog_48d3
    have h2 : 18 * L₀ < C₁ * (1 : ℝ) *
        (Real.log ((1 : ℝ) * (d₃ : ℝ) * 3 / (1 / 16 : ℝ)) / Real.log (5 / 4 + 0 / 2)) := by
      rw [mul_one, mul_div_assoc', lt_div_iff₀ hlog54_pos]
      have hmul := mul_lt_mul_of_pos_left h1 hC₁
      rw [mul_div_cancel₀ _ hC₁.ne'] at hmul
      linarith
    exact h2.trans_le hb
  have hk₂2_gt : 72 * L₀ < (k₂ ⟨2, by omega⟩ : ℝ) := by
    have hb := (hbounds ⟨2, by omega⟩).2.2.2.1
    have hd_c : (d (⟨2, by omega⟩ : Fin 3).castSucc : ℝ) = 1 := by simp [d]
    have hd_s : (d (⟨2, by omega⟩ : Fin 3).succ : ℝ) = (d₃ : ℝ) := rfl
    rw [hd_c, hd_s, add_zero, div_one] at hb
    have hT_ge : 72 * L₀ / C₂ < T := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
    have h1 : 72 * L₀ / C₂ < Real.log ((1 : ℝ) * (d₃ : ℝ) * 3 / (1 / 16 : ℝ)) :=
      hT_ge.trans hlog_48d3
    have h2 : 72 * L₀ < C₂ * (1 : ℝ) * Real.log ((1 : ℝ) * (d₃ : ℝ) * 3 / (1 / 16 : ℝ)) := by
      have hmul := mul_lt_mul_of_pos_left h1 hC₂
      rw [mul_div_cancel₀ _ hC₂.ne'] at hmul
      linarith
    exact h2.trans_le hb
  have hexp_neg_L₀ : Real.exp (-L₀) = (1 / 18 : ℝ) * (1 / 2 : ℝ) ^ N₀ := by
    dsimp only [L₀]
    rw [Real.exp_neg, Real.exp_log (by positivity), one_div, one_div, inv_pow, mul_inv]
  have hterm1 : Real.exp (-(k₂ ⟨2, by omega⟩ : ℝ) * (1 + 0) ^ 2 / (8 * (3 - 0) ^ 2)) <
      (1 / 18 : ℝ) * (1 / 2 : ℝ) ^ N₀ := by
    rw [← hexp_neg_L₀]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hterm2 : Real.exp (-(k₁ ⟨2, by omega⟩ : ℝ) / 18) < (1 / 18 : ℝ) * (1 / 2 : ℝ) ^ N₀ := by
    rw [← hexp_neg_L₀]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hterm3 : Real.exp (-max (0 : ℝ) (1 / 16) * (k₁ ⟨2, by omega⟩ : ℝ)) <
      (1 / 18 : ℝ) * (1 / 2 : ℝ) ^ N₀ := by
    have hmax : max (0 : ℝ) (1 / 16) = 1 / 16 := max_eq_right (by norm_num)
    rw [hmax, ← hexp_neg_L₀]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hstrict :
      1 - (1 / 2 : ℝ) ^ (2 * (k₁ ⟨0, by omega⟩ + k₂ ⟨0, by omega⟩)) <
      1 - 2 * (d ⟨1, by omega⟩ : ℝ) * (d ⟨2, by omega⟩ : ℝ) * 3 *
        (Real.exp (-(k₂ ⟨2, by omega⟩ : ℝ) * (1 + 0) ^ 2 / (8 * (3 - 0) ^ 2)) +
          Real.exp (-(k₁ ⟨2, by omega⟩ : ℝ) / 18) +
          Real.exp (-max (0 : ℝ) (1 / 16) * (k₁ ⟨2, by omega⟩ : ℝ))) := by
    have hd1 : (d ⟨1, by omega⟩ : ℝ) = 1 := by simp [d]
    have hd2 : (d ⟨2, by omega⟩ : ℝ) = 1 := by simp [d]
    rw [hd1, hd2, hk₁0_eq, hk₂0_eq]
    change 1 - (1 / 2 : ℝ) ^ N₀ < _
    linarith
  exact ⟨d₃, hd₃_ge1, hW, hbounds, hprob_le, hstrict⟩

end DeepNetworkCounterexamples

end

end Papers.arxiv_2210_16589

end
