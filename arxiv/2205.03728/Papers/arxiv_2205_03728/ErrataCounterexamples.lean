module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Changlong Wu, Mohsen Heidari, Ananth Grama, and Wojciech Szpankowski,
"Precise Regret Bounds for Log-loss via a Truncated Bayesian Algorithm",
arXiv:2205.03728 (v1, 2022), https://arxiv.org/abs/2205.03728.
Original paper copyright (c) 2022 Changlong Wu, Mohsen Heidari, Ananth Grama, and
Wojciech Szpankowski, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2205_03728.LargeDimLowerBound
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Errata Counterexamples and Sharp Repairs (`arXiv:2205.03728v1`)

Formalizes the small-horizon counterexample at $T = 1, s = 1$ to the literal non-asymptotic
inequality $r_T^*(\mathcal{D}_s) \ge \frac{s + 1}{s e} T^{s / (s + 1)}$ written at the end of
Appendix G (`nips22.tex`, line 1675, proof of Theorem 6
`\label{th7}`), together with the sharp non-asymptotic repair
$r_T^*(\mathcal{D}_s) \ge \frac{s + 1}{s e} T^{s / (s + 1)} - \frac{s + 1}{s}$.

## Main declarations

- `Papers.«arxiv-2205.03728».shtarkovSum_l_sSimplex_one_one`: exact Shtarkov sum
  $S_1(\mathcal{D}_1 \mid \mathrm{id}) = 2$.
- `Papers.«arxiv-2205.03728».fixedDesignRegret_l_sSimplex_one_one`: exact fixed-design minimax
  regret $r_1^*(\mathcal{D}_1) = \log 2$.
- `Papers.«arxiv-2205.03728».erratum_th7_nonasymptotic_counterexample`: strict counterexample
  $r_1^*(\mathcal{D}_1) < \frac{1 + 1}{1 \cdot e} \cdot 1^{1 / (1 + 1)}$ at $T = 1, s = 1$.
- `Papers.«arxiv-2205.03728».erratum_th7_sharp_repair`: verified non-asymptotic lower bound
  $r_T^a(\mathcal{D}_s) \ge r_T^*(\mathcal{D}_s) \ge \frac{s + 1}{s e} T^{s / (s + 1)} -
  \frac{s + 1}{s}$ for all $T \in \mathbb{N}$ and $s > 0$.

## Source correspondence

- `nips22.tex` (`arXiv:2205.03728v1`):
  - Theorem 6 (`\label{th7}`, Equation (13) `\label{eq-th7}`, lines 1042–1052) and Appendix G
    (lines 1645–1678, specifically line 1675).

## Formalization notes

- See `README.md#formalization-notes`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2205_03728

/-- At horizon $T = 1$ and exponent $s = 1$, the Shtarkov sum of $\mathcal{D}_1 = [0, 1]$ on the
identity index sequence equals $2$. -/
theorem shtarkovSum_l_sSimplex_one_one :
    shtarkovSum 1 (l_sSimplex 1 1) id = 2 := by
  change (∑ y : Fin 1 → Bool, ⨆ h : l_sSimplex 1 1, expertProb h.1 id y) = 2
  have hElem : ∀ y : Fin 1 → Bool,
      (⨆ h : l_sSimplex 1 1, expertProb h.1 id y) = 1 := by
    intro y
    have hEq := shtarkov_l_sSimplex_iSup_eq (T := 1) (s := 1) zero_lt_one y
    have hExpert : ∀ h : l_sSimplex 1 1, expertProb h.1 id y = seqProb h.1 y := by
      intro h
      rw [expertProb_def]
      rfl
    simp_rw [hExpert]
    rw [hEq]
    split_ifs with hk
    · rfl
    · have hCardLe : (Finset.univ.filter (fun t : Fin 1 ↦ y t = true)).card ≤ 1 := by
        simpa using Finset.card_filter_le Finset.univ (fun t : Fin 1 ↦ y t = true)
      have hk1 : (Finset.univ.filter (fun t : Fin 1 ↦ y t = true)).card = 1 := by omega
      rw [hk1]
      norm_num
  simp_rw [hElem, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, pow_one, nsmul_eq_mul, mul_one]
  norm_num

/-- At $T = 1, s = 1$, the exact fixed-design minimax regret of $\mathcal{D}_1$ equals
$\log 2$. -/
theorem fixedDesignRegret_l_sSimplex_one_one :
    fixedDesignRegret 1 (l_sSimplex 1 1) = Real.log 2 := by
  have hBound : ∀ h ∈ l_sSimplex 1 1, ∀ t : Fin 1, h t ∈ Set.Icc (0 : ℝ) 1 :=
    fun _ hp t ↦ (l_sSimplex_def 1 1 ▸ hp).1 t
  rw [fixedDesignRegret_eq_iSup_log_shtarkovSum hBound, ciSup_unique]
  have hx : (default : Fin 1 → Fin 1) = id := by
    ext t
    fin_cases t
    rfl
  rw [hx, shtarkovSum_l_sSimplex_one_one]

/-- Counterexample at $T = 1, s = 1$ to the unrounded non-asymptotic inequality
$r_T^*(\mathcal{D}_s) \ge \frac{s + 1}{s e} T^{s / (s + 1)}$ written on line 1675 of
Appendix G in `arXiv:2205.03728v1`: at $T = 1, s = 1$, the left-hand side is $\log 2 \approx
0.6931$ while the right-hand side is $2 / e \approx 0.7358$. -/
theorem erratum_th7_nonasymptotic_counterexample :
    fixedDesignRegret 1 (l_sSimplex 1 1) <
      ((1 + 1) / (1 * Real.exp 1)) * (1 : ℝ) ^ ((1 : ℝ) / (1 + 1)) := by
  rw [fixedDesignRegret_l_sSimplex_one_one, Real.one_rpow, mul_one, one_mul]
  have hLog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hExp1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hExpPos : 0 < Real.exp 1 := Real.exp_pos 1
  have hTwoDiv : (0.7 : ℝ) < (1 + 1) / Real.exp 1 := by
    rw [lt_div_iff₀ hExpPos]
    linarith
  linarith

/-- Sharp non-asymptotic repair of Appendix G line 1675 accounting for integer floor rounding
$k = \lfloor e^{-1} T^{s / (s + 1)} \rfloor$: for all $T \in \mathbb{N}$ and $s > 0$,
$$r_T^a(\mathcal{D}_s) \ge r_T^*(\mathcal{D}_s) \ge
\frac{s + 1}{s e} T^{s / (s + 1)} - \frac{s + 1}{s}.$$ -/
theorem erratum_th7_sharp_repair (T : ℕ) {s : ℝ} (hs : 0 < s) :
    ((s + 1) / (s * Real.exp 1)) * (T : ℝ) ^ (s / (s + 1)) - (s + 1) / s ≤
      fixedDesignRegret T (l_sSimplex T s) ∧
    fixedDesignRegret T (l_sSimplex T s) ≤ seqRegret T (l_sSimplex T s) :=
  th7_l_sSimplex_seqRegret_ge T hs

end Papers.arxiv_2205_03728
