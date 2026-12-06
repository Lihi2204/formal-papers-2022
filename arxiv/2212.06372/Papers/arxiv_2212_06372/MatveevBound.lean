module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kisan Bhoi and Prasanta Kumar Ray,
"On the Diophantine equation $B_{n_{1}}+B_{n_{2}}=2^{a_{1}}+2^{a_{2}}+2^{a_{3}}$",
arXiv:2212.06372 (v1), https://arxiv.org/abs/2212.06372 (DOI: 10.46298/cm.10476).
Original paper copyright (c) 2022-2023 Kisan Bhoi and Prasanta Kumar Ray, arXiv source licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2212_06372.Balancing
public import Papers.arxiv_2212_06372.MatveevSetup

import Papers.arxiv_2212_06372.LogBounds
import Papers.arxiv_2212_06372.Preliminaries

/-!
# Matveev Upper Bound for $B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2} + 2^{a_3}$

This module formalizes the seven-step Matveev cascade and absolute index bound from Section 3.1
("An upper bound on $n_1$") of Kisan Bhoi and Prasanta Kumar Ray,
*On the Diophantine equation $B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2} + 2^{a_3}$*
(`arXiv:2212.06372v1`, Communications in Mathematics 31 (2023), no. 1, 375--389).

Building on the Binet rearrangements, Galois-conjugation nonvanishing results, multiplicative
linear-form upper bounds, and exponent bound $a_1 < 2.56 n_1$ in
`Papers.arxiv_2212_06372.MatveevSetup`, this module establishes:

1. **Seven-step Matveev logarithmic cascade**: applying Matveev's lower bound for linear forms in
   three logarithms over $\mathbb{Q}(\sqrt{2})$ with valid exponent bound $D = 2.56 n_1$ across
   Cases 1A, 1B, and 2 to obtain $n_1 \log \alpha < 4.73 \cdot 10^{50} (1 + \log(2.56 n_1))^4$
   and $n_1 \log \alpha < 8.2 \cdot 10^{50} (1 + \log n_1)^4$ for $n_1 > 100$.
2. **Absolute upper bound $n_1 < 7.9 \cdot 10^{59}$**: applying the Gúzman Sánchez--Luca
   logarithmic-power inequality (`Papers.arxiv_2212_06372.lt_two_rpow_mul_log_rpow`) and
   refining via Step 7 to establish $(n_1 : \mathbb{R}) < 7.9 \cdot 10^{59}$ and
   $n_1 < 79 \cdot 10^{58}$ for every solution.

All declarations are isolated inside `Papers.arxiv_2212_06372`.

## Axioms

* All declarations in this module use standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`) together with the registered `PaperLib` megatheorem
  `PaperLib.NumberField.matveev_reducedDegree_linearForm_log`
  (`PaperLib.NumberTheory.DiophantineApproximation.Matveev`, via
  `PaperLib.Real.matveev_linearForm_log` in
  `PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent`).

## Main declarations

* `Papers.arxiv_2212_06372.IsBalancingThreePowTwoSol.matveev_step1_min_lt`,
  `Papers.arxiv_2212_06372.IsBalancingThreePowTwoSol.matveev_step2_min_lt`,
  `Papers.arxiv_2212_06372.IsBalancingThreePowTwoSol.matveev_step3_lt`,
  `Papers.arxiv_2212_06372.IsBalancingThreePowTwoSol.matveev_step4_lt`,
  `Papers.arxiv_2212_06372.IsBalancingThreePowTwoSol.matveev_step5_lt`,
  `Papers.arxiv_2212_06372.IsBalancingThreePowTwoSol.matveev_step6_lt`,
  `Papers.arxiv_2212_06372.IsBalancingThreePowTwoSol.matveev_step7_lt`: logarithmic gap
  bounds across Steps 1--7 for $n_1 > 100$.
* `Papers.arxiv_2212_06372.IsBalancingThreePowTwoSol.mul_log_balancingAlpha_lt_log_pow_four`:
  fourth-power bound $n_1 \log \alpha < 8.2 \cdot 10^{50} (1 + \log n_1)^4$ for $n_1 > 100$.
* `Papers.arxiv_2212_06372.IsBalancingThreePowTwoSol.first_lt_matveev_bound`,
  `Papers.arxiv_2212_06372.IsBalancingThreePowTwoSol.first_lt_matveev_bound_nat`:
  unconditional absolute upper bounds $(n_1 : \mathbb{R}) < 7.9 \cdot 10^{59}$ and
  $n_1 < 79 \cdot 10^{58}$.

## Source correspondence

* Step 1 (`\eqref{eq:3}`, `\eqref{eq:4}`, lines 251--297):
  `IsBalancingThreePowTwoSol.matveev_step1_min_lt`.
* Step 2 (`\eqref{in:4}`, `\eqref{in:3}`, lines 298--357):
  `IsBalancingThreePowTwoSol.matveev_step2_min_lt`.
* Step 3 (`\eqref{en:Z}`, `\eqref{en:B}`, lines 358--406):
  `IsBalancingThreePowTwoSol.matveev_step3_lt`.
* Step 4 (`\eqref{en:A1}`, `\eqref{en:B1}`, lines 407--447):
  `IsBalancingThreePowTwoSol.matveev_step4_lt`.
* Step 5 (`\eqref{in:MM}`, `\eqref{en:B2}`, `\eqref{in:a3}`, lines 448--492):
  `IsBalancingThreePowTwoSol.matveev_step5_lt`.
* Step 6 (`\eqref{en:B12}`, lines 493--533):
  `IsBalancingThreePowTwoSol.matveev_step6_lt`.
* Step 7 (`\eqref{en:B21}`, lines 534--584):
  `IsBalancingThreePowTwoSol.matveev_step7_lt`,
  `IsBalancingThreePowTwoSol.mul_log_balancingAlpha_lt_log_pow_four`,
  `IsBalancingThreePowTwoSol.first_lt_matveev_bound`,
  `IsBalancingThreePowTwoSol.first_lt_matveev_bound_nat`.

## Formalization notes

* **Formalization notes on Section 3.1**:
  1. On lines 276, 328, 424, 469, and 555, the text states $a_1 < n_1$ (or $a_2 < n_1$) and sets
     $D = n_1$. Since $\alpha > 2$, large solutions satisfy $a_1 > n_1$; for $n_1 > 100$ we have
     $a_1 < 2.56 n_1$ (`IsBalancingThreePowTwoSol.first_exp_lt_mul_first`). Taking $D = 2.56 n_1$
     preserves all step constants in powers of $1 + \log(2.56 n_1)$, yields
     $n_1 \log \alpha < 8.2 \cdot 10^{50} (1 + \log n_1)^4$, and recovers $n_1 < 7.9 \cdot 10^{59}$.
  2. In Steps 4 and 7, using the unrestricted linear-form bounds
     `IsBalancingThreePowTwoSol.abs_mulForm_step4_lt` (constant $1.18$) and
     `IsBalancingThreePowTwoSol.abs_mulForm_step7_lt` (constant $1.01$) covers both $n_2 \ge 1$
     and $n_2 = 0$ uniformly while preserving the published step constants.
  3. On lines 579--582, applying Lemma 2.3 (`Papers.arxiv_2212_06372.lt_two_rpow_mul_log_rpow`)
     to $n_1 \log \alpha < C (1 + \log(2.56 n_1))^4$ with $H = 1.1 \cdot 10^{51}$ yields
     $n_1 < 3.5 \cdot 10^{60}$, and one substitution into Step 7 gives $n_1 < 7.9 \cdot 10^{59}$.
-/

public section

namespace Papers.arxiv_2212_06372

open scoped Papers.arxiv_2212_06372

/-! ### $\mathbb{Q}(\sqrt{2})$ specialization of Matveev's bound -/

private noncomputable def alphaElem : sqrtTwoField := ⟨balancingAlpha, by
  rw [balancingAlpha_def]; exact three_add_sqrt_eight_mem_sqrtTwoField⟩
private noncomputable def twoElem : sqrtTwoField := ⟨2, two_mem_sqrtTwoField⟩
private noncomputable def fourSqrtTwoElem : sqrtTwoField :=
  ⟨4 * Real.sqrt 2, four_mul_sqrt_two_mem_sqrtTwoField⟩

private lemma coe_zpow_sqrtTwo (x : sqrtTwoField) (k : ℤ) :
    ((x ^ k : sqrtTwoField) : ℝ) = (x : ℝ) ^ k := map_zpow₀ sqrtTwoField.val x k

private lemma height_one_sqrtTwoField :
    NumberField.absLogHeight₁ ((1 : sqrtTwoField) : ℝ) = 0 := by
  simpa using absLogHeight₁_coe_zpow twoElem 0

private lemma height_alphaElem :
    NumberField.absLogHeight₁ (alphaElem : ℝ) = Real.log balancingAlpha / 2 := by
  change NumberField.absLogHeight₁ balancingAlpha = _
  rw [balancingAlpha_def, absLogHeight₁_three_add_sqrt_eight]

private lemma matveev_three_sqrtTwoField
    (γ : sqrtTwoField) (b₀ b₁ b₂ : ℤ) (D A₂ : ℝ) (hγ_pos : 0 < (γ : ℝ))
    (hΓ : balancingAlpha ^ b₀ * (2 : ℝ) ^ b₁ * (γ : ℝ) ^ b₂ - 1 ≠ 0)
    (hb₀ : |(b₀ : ℝ)| ≤ D) (hb₁ : |(b₁ : ℝ)| ≤ D) (hb₂ : |(b₂ : ℝ)| ≤ D) (hD1 : 1 ≤ D)
    (hA₂_ht : 2 * NumberField.absLogHeight₁ (γ : ℝ) ≤ A₂)
    (hA₂_log : |Real.log (γ : ℝ)| ≤ A₂) (hA₂_min : 0.16 ≤ A₂) :
    -(2.37 * 10 ^ 12) * (1 + Real.log D) * A₂ <
      Real.log |balancingAlpha ^ b₀ * (2 : ℝ) ^ b₁ * (γ : ℝ) ^ b₂ - 1| := by
  let η : Fin 3 → sqrtTwoField := ![alphaElem, twoElem, γ]
  let b : Fin 3 → ℤ := ![b₀, b₁, b₂]
  let A : Fin 3 → ℝ := ![Real.log balancingAlpha, 2 * Real.log 2, A₂]
  have hprod_η : (∏ i : Fin 3, (η i : ℝ) ^ b i) =
      balancingAlpha ^ b₀ * (2 : ℝ) ^ b₁ * (γ : ℝ) ^ b₂ := by rw [Fin.prod_univ_three]; rfl
  have hprod_A : (∏ i : Fin 3, A i) = Real.log balancingAlpha * (2 * Real.log 2) * A₂ := by
    rw [Fin.prod_univ_three]; rfl
  have hη_pos : ∀ i : Fin 3, 0 < (η i : ℝ) := fun i ↦ by
    fin_cases i
    · exact balancingAlpha_pos
    · exact zero_lt_two
    · exact hγ_pos
  have hD : ∀ i : Fin 3, |(b i : ℝ)| ≤ D := fun i ↦ by
    fin_cases i
    · exact hb₀
    · exact hb₁
    · exact hb₂
  have hlogα_gt : 1.762747 < Real.log balancingAlpha := by
    rw [balancingAlpha_def]; linarith [log_three_add_sqrt_eight_gt]
  have hlogα_lt : Real.log balancingAlpha < 1.762748 := by
    rw [balancingAlpha_def]; linarith [log_three_add_sqrt_eight_lt]
  have hlog2_gt : 0.693147 < Real.log 2 := by linarith [log_two_gt_693147]
  have hlog2_lt : Real.log 2 < 0.693148 := by linarith [log_two_lt_693148]
  have hA : ∀ i : Fin 3,
      max ((Module.finrank ℚ sqrtTwoField : ℝ) * NumberField.absLogHeight₁ (η i : ℝ))
        (max |Real.log (η i : ℝ)| 0.16) ≤ A i := by
    rw [finrank_sqrtTwoField]; push_cast
    intro i; fin_cases i
    · change max (2 * NumberField.absLogHeight₁ (alphaElem : ℝ))
          (max |Real.log balancingAlpha| 0.16) ≤ Real.log balancingAlpha
      rw [height_alphaElem, abs_of_pos log_balancingAlpha_pos, max_le_iff, max_le_iff]
      exact ⟨by linarith, le_refl _, by linarith⟩
    · change max (2 * NumberField.absLogHeight₁ (2 : ℝ)) (max |Real.log 2| 0.16) ≤ 2 * Real.log 2
      rw [absLogHeight₁_two_real, abs_of_pos (Real.log_pos one_lt_two),
        max_le_iff, max_le_iff]
      exact ⟨le_refl _, by linarith, by linarith⟩
    · change max (2 * NumberField.absLogHeight₁ (γ : ℝ)) (max |Real.log (γ : ℝ)| 0.16) ≤ A₂
      rw [max_le_iff, max_le_iff]; exact ⟨hA₂_ht, hA₂_log, hA₂_min⟩
  have hmat := matveev_theorem_of_ne_zero sqrtTwoField η b D A hη_pos
    (by rwa [hprod_η]) hD hA
  rw [hprod_η, hprod_A, finrank_sqrtTwoField] at hmat; push_cast at hmat
  have h3_rpow : ((3 : ℝ) ^ (4.5 : ℝ)) < 140.2962 := by
    have hnn : 0 ≤ (3 : ℝ) ^ (4.5 : ℝ) := Real.rpow_nonneg (by norm_num) _
    have hsq : ((3 : ℝ) ^ (4.5 : ℝ)) ^ 2 = (19683 : ℝ) := by
      rw [sq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
        show (4.5 : ℝ) + 4.5 = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    have hlt_sq : ((3 : ℝ) ^ (4.5 : ℝ)) ^ 2 < (140.2962 : ℝ) ^ 2 := by rw [hsq]; norm_num
    nlinarith
  have hbase_lt :
      1.4 * (30 : ℝ) ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * (2 : ℝ) ^ 2 * (1 + Real.log 2) *
        Real.log balancingAlpha * (2 * Real.log 2) < 2.37 * 10 ^ 12 := by
    have h1 : 1.4 * (30 : ℝ) ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * (2 : ℝ) ^ 2 <
        1.4 * (30 : ℝ) ^ 6 * 140.2962 * 4 := by nlinarith
    have ha : Real.log balancingAlpha * (2 * Real.log 2) < 1.762748 * (2 * 0.693148) := by
      nlinarith
    have h2 : (1 + Real.log 2) * (Real.log balancingAlpha * (2 * Real.log 2)) <
        (1 + 0.693148) * (1.762748 * (2 * 0.693148)) := by nlinarith
    have hp2 := mul_pos (by linarith : 0 < 1 + Real.log 2)
      (mul_pos log_balancingAlpha_pos (by linarith : 0 < 2 * Real.log 2))
    have hprod := (mul_lt_mul_of_pos_right h1 hp2).trans (mul_lt_mul_of_pos_left h2 (by norm_num))
    have hnum : (1.4 * (30 : ℝ) ^ 6 * 140.2962 * 4) *
        ((1 + 0.693148) * (1.762748 * (2 * 0.693148))) < 2.37 * 10 ^ 12 := by norm_num
    linarith
  have hprod_pos : 0 < (1 + Real.log D) * A₂ :=
    mul_pos (by linarith [Real.log_nonneg hD1]) (by linarith)
  have hmul_lt := mul_lt_mul_of_pos_right hbase_lt hprod_pos
  linarith

private lemma log_scaled_first_gt {n₁ : ℕ} (hn₁ : 100 < n₁) :
    6.52 < 1 + Real.log (2.56 * (n₁ : ℝ)) := by
  have h250 : (2 * 5 ^ 3 : ℝ) < 2.56 * (n₁ : ℝ) := by
    have : (101 : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hn₁
    linarith
  have hlog250 := Real.log_lt_log (by positivity) h250
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog250
  push_cast at hlog250; linarith [log_two_gt_693147, log_five_gt_1609437]

private lemma scaled_log_pows_gt {n₁ : ℕ} (hn₁ : 100 < n₁) :
    6.52 < 1 + Real.log (2.56 * (n₁ : ℝ)) ∧ 42 < (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 2 ∧
      270 < (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 3 ∧
      1700 < (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 4 := by
  have h1 := log_scaled_first_gt hn₁
  have h2 : 42 < (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 2 := by nlinarith
  have h3 : 270 < (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 3 :=
    (by norm_num : (270 : ℝ) < 42 * 6.52).trans
      ((mul_lt_mul_of_pos_right h2 (by norm_num)).trans
        ((mul_lt_mul_of_pos_left h1 (by positivity)).trans_eq (by ring)))
  have h4 : 1700 < (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 4 :=
    (by norm_num : (1700 : ℝ) < 270 * 6.52).trans
      ((mul_lt_mul_of_pos_right h3 (by norm_num)).trans
        ((mul_lt_mul_of_pos_left h1 (by linarith)).trans_eq (by ring)))
  exact ⟨h1, h2, h3, h4⟩

private lemma exponent_abs_le_scaled {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) (hn₁ : 100 < n₁) :
    1 ≤ 2.56 * (n₁ : ℝ) ∧ |(((n₁ : ℤ) : ℝ))| ≤ 2.56 * (n₁ : ℝ) ∧
      |(((-(n₁ : ℤ) : ℤ) : ℝ))| ≤ 2.56 * (n₁ : ℝ) ∧ |(((n₂ : ℤ) : ℝ))| ≤ 2.56 * (n₁ : ℝ) ∧
      |(((-(a₁ : ℤ) : ℤ) : ℝ))| ≤ 2.56 * (n₁ : ℝ) ∧ |(((a₁ : ℤ) : ℝ))| ≤ 2.56 * (n₁ : ℝ) ∧
      |(((-(a₂ : ℤ) : ℤ) : ℝ))| ≤ 2.56 * (n₁ : ℝ) ∧ |(((a₂ : ℤ) : ℝ))| ≤ 2.56 * (n₁ : ℝ) ∧
      |(((1 : ℤ) : ℝ))| ≤ 2.56 * (n₁ : ℝ) ∧ |(((-1 : ℤ) : ℝ))| ≤ 2.56 * (n₁ : ℝ) := by
  obtain ⟨hn21, _, ha21, _⟩ := isBalancingThreePowTwoSol_iff.mp h
  have ha1_lt := h.first_exp_lt_mul_first hn₁
  have hn1_ge : (101 : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hn₁
  have hn2_le : (n₂ : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hn21
  have ha2_le : (a₂ : ℝ) ≤ (a₁ : ℝ) := by exact_mod_cast ha21
  push_cast; rw [abs_neg, abs_neg, abs_neg, abs_of_nonneg (Nat.cast_nonneg n₁),
    abs_of_nonneg (Nat.cast_nonneg n₂), abs_of_nonneg (Nat.cast_nonneg a₁),
    abs_of_nonneg (Nat.cast_nonneg a₂), abs_of_nonneg zero_le_one]
  refine ⟨by linarith, by linarith, by linarith, by linarith, ha1_lt.le, ha1_lt.le,
    by linarith, by linarith, by linarith, by linarith⟩

private lemma log_max_zpow_neg_eq {a b n₁ n₂ : ℕ} :
    Real.log (max ((2 : ℝ) ^ ((b : ℤ) - (a : ℤ)))
        (balancingAlpha ^ ((n₂ : ℤ) - (n₁ : ℤ)))) =
      -min (((a : ℝ) - (b : ℝ)) * Real.log 2)
        (((n₁ : ℝ) - (n₂ : ℝ)) * Real.log balancingAlpha) := by
  have h1 : Real.log ((2 : ℝ) ^ ((b : ℤ) - (a : ℤ))) = -(((a : ℝ) - (b : ℝ)) * Real.log 2) := by
    rw [Real.log_zpow]; push_cast; ring
  have h2 : Real.log (balancingAlpha ^ ((n₂ : ℤ) - (n₁ : ℤ))) =
      -(((n₁ : ℝ) - (n₂ : ℝ)) * Real.log balancingAlpha) := by
    rw [Real.log_zpow]; push_cast; ring
  rcases le_total ((2 : ℝ) ^ ((b : ℤ) - (a : ℤ)))
      (balancingAlpha ^ ((n₂ : ℤ) - (n₁ : ℤ))) with hle | hle
  · have hlog_le := Real.log_le_log (zpow_pos zero_lt_two _) hle
    rw [h1, h2] at hlog_le; rw [max_eq_right hle, h2, min_eq_right (by linarith)]
  · have hlog_le := Real.log_le_log (zpow_pos balancingAlpha_pos _) hle
    rw [h1, h2] at hlog_le; rw [max_eq_left hle, h1, min_eq_left (by linarith)]

/-! ### Seven-step Matveev logarithmic cascade -/

/-- **Matveev Step 1**: for any solution with $n_1 > 100$,
$\min\{(a_1 - a_2) \log 2, (n_1 - n_2) \log \alpha\} < 8.22 \cdot 10^{12} (1 + \log(2.56 n_1))$. -/
theorem IsBalancingThreePowTwoSol.matveev_step1_min_lt {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) (hn₁ : 100 < n₁) :
    min (((a₁ : ℝ) - (a₂ : ℝ)) * Real.log 2)
        (((n₁ : ℝ) - (n₂ : ℝ)) * Real.log balancingAlpha) <
      8.22 * 10 ^ 12 * (1 + Real.log (2.56 * (n₁ : ℝ))) := by
  obtain ⟨hD1, hb_n1, _, _, hb_na1, _, _, _, _, hb_m1⟩ := exponent_abs_le_scaled h hn₁
  have hU_gt := log_scaled_first_gt hn₁
  have hfs2_pos : 0 < (fourSqrtTwoElem : ℝ) := by change 0 < 4 * Real.sqrt 2; positivity
  have hlog_fs2_gt : 1.732867 < Real.log (4 * Real.sqrt 2) := by
    linarith [log_four_mul_sqrt_two_gt]
  have hlog_fs2_lt : Real.log (4 * Real.sqrt 2) < 1.732868 := by
    linarith [log_four_mul_sqrt_two_lt]
  have hΓ_eq : balancingAlpha ^ (n₁ : ℤ) * (2 : ℝ) ^ (-(a₁ : ℤ)) *
        (fourSqrtTwoElem : ℝ) ^ (-1 : ℤ) - 1 =
      (balancingAlpha ^ n₁ / (4 * Real.sqrt 2)) * (2 : ℝ) ^ (-(a₁ : ℤ)) - 1 := by
    change balancingAlpha ^ (n₁ : ℤ) * (2 : ℝ) ^ (-(a₁ : ℤ)) *
        (4 * Real.sqrt 2) ^ (-1 : ℤ) - 1 = _
    rw [zpow_natCast, zpow_neg_one]; ring
  have hΓ_ne : balancingAlpha ^ (n₁ : ℤ) * (2 : ℝ) ^ (-(a₁ : ℤ)) *
      (fourSqrtTwoElem : ℝ) ^ (-1 : ℤ) - 1 ≠ 0 := by
    rw [hΓ_eq]; exact balancingGamma_step1_ne_zero n₁ (a₁ : ℤ)
  have hlow := matveev_three_sqrtTwoField fourSqrtTwoElem (n₁ : ℤ) (-(a₁ : ℤ)) (-1)
    (2.56 * (n₁ : ℝ)) (2 * Real.log (4 * Real.sqrt 2)) hfs2_pos hΓ_ne hb_n1 hb_na1 hb_m1 hD1
    (by change 2 * NumberField.absLogHeight₁ (4 * Real.sqrt 2) ≤ _;
        rw [absLogHeight₁_four_mul_sqrt_two])
    (by change |Real.log (4 * Real.sqrt 2)| ≤ _; rw [abs_of_pos (by linarith)]; linarith)
    (by linarith)
  rw [hΓ_eq] at hlow
  have hup_log := Real.log_lt_log
    (abs_pos.mpr (balancingGamma_step1_ne_zero n₁ (a₁ : ℤ))) (h.abs_mulForm_step1_lt hn₁)
  rw [Real.log_mul (by norm_num) (lt_max_of_lt_left (zpow_pos zero_lt_two _)).ne',
    log_max_zpow_neg_eq] at hup_log
  have hlog43 : Real.log 43.72 ≤ 42.72 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 43.72)]
  nlinarith

private lemma fourSqrtTwo_two_add_one_bounds {d : ℕ} :
    1 < 4 * Real.sqrt 2 * ((2 : ℝ) ^ (d : ℤ) + 1) ∧
      NumberField.absLogHeight₁
          (((fourSqrtTwoElem * (twoElem ^ (d : ℤ) + 1) : sqrtTwoField) : ℝ)) ≤
        Real.log (4 * Real.sqrt 2) + (d : ℝ) * Real.log 2 + Real.log 2 ∧
      Real.log (4 * Real.sqrt 2 * ((2 : ℝ) ^ (d : ℤ) + 1)) ≤
        Real.log (4 * Real.sqrt 2) + (d : ℝ) * Real.log 2 + Real.log 2 := by
  have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (d : ℤ) := one_le_zpow₀ (by norm_num) (Int.natCast_nonneg d)
  have hfs2_gt : 5.65 < 4 * Real.sqrt 2 := by linarith [sqrt_two_gt_1414213]
  have hgt1 : 1 < 4 * Real.sqrt 2 * ((2 : ℝ) ^ (d : ℤ) + 1) := by nlinarith
  have hht : NumberField.absLogHeight₁
      (((fourSqrtTwoElem * (twoElem ^ (d : ℤ) + 1) : sqrtTwoField) : ℝ)) ≤
      Real.log (4 * Real.sqrt 2) + (d : ℝ) * Real.log 2 + Real.log 2 := by
    have h1 := absLogHeight₁_coe_mul_le fourSqrtTwoElem (twoElem ^ (d : ℤ) + 1)
    have h2 := absLogHeight₁_coe_add_le (twoElem ^ (d : ℤ)) 1
    have h3 := absLogHeight₁_coe_zpow twoElem (d : ℤ)
    rw [show (fourSqrtTwoElem : ℝ) = 4 * Real.sqrt 2 from rfl,
      absLogHeight₁_four_mul_sqrt_two] at h1
    rw [height_one_sqrtTwoField, h3, show (twoElem : ℝ) = 2 from rfl,
      absLogHeight₁_two_real, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg d)] at h2
    linarith
  have hlog : Real.log (4 * Real.sqrt 2 * ((2 : ℝ) ^ (d : ℤ) + 1)) ≤
      Real.log (4 * Real.sqrt 2) + (d : ℝ) * Real.log 2 + Real.log 2 := by
    rw [Real.log_mul (by positivity) (by positivity)]
    have hl := Real.log_le_log (by positivity)
      (by linarith : (2 : ℝ) ^ (d : ℤ) + 1 ≤ 2 * (2 : ℝ) ^ (d : ℤ))
    rw [Real.log_mul two_ne_zero (zpow_pos zero_lt_two _).ne', Real.log_zpow,
      Int.cast_natCast] at hl
    linarith
  exact ⟨hgt1, hht, hlog⟩

private lemma matveev_step2_min_lt_sharp {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) (hn₁ : 100 < n₁)
    (hcase1 : ((a₁ : ℝ) - (a₂ : ℝ)) * Real.log 2 <
      8.22 * 10 ^ 12 * (1 + Real.log (2.56 * (n₁ : ℝ)))) :
    min (((a₁ : ℝ) - (a₃ : ℝ)) * Real.log 2)
        (((n₁ : ℝ) - (n₂ : ℝ)) * Real.log balancingAlpha) <
      3.90 * 10 ^ 25 * (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 2 := by
  obtain ⟨_, _, ha21, _⟩ := isBalancingThreePowTwoSol_iff.mp h
  obtain ⟨hD1, _, hb_nn1, _, _, _, _, hb_a2, hb_1, _⟩ := exponent_abs_le_scaled h hn₁
  obtain ⟨hU_gt, hU2_gt, _, _⟩ := scaled_log_pows_gt hn₁
  set γ : sqrtTwoField := fourSqrtTwoElem * (twoElem ^ ((a₁ : ℤ) - (a₂ : ℤ)) + 1)
  have hcoe : (γ : ℝ) = 4 * Real.sqrt 2 * ((2 : ℝ) ^ ((a₁ : ℤ) - (a₂ : ℤ)) + 1) := by
    simp only [γ, IntermediateField.coe_mul, IntermediateField.coe_add, IntermediateField.coe_one,
      coe_zpow_sqrtTwo]; rfl
  have hd2_int : ((a₁ - a₂ : ℕ) : ℤ) = (a₁ : ℤ) - (a₂ : ℤ) := by omega
  have hd2_real : ((a₁ - a₂ : ℕ) : ℝ) = (a₁ : ℝ) - (a₂ : ℝ) := by rw [Nat.cast_sub ha21]
  obtain ⟨hγ_gt1, hht, hlog⟩ := fourSqrtTwo_two_add_one_bounds (d := a₁ - a₂)
  rw [hd2_int] at hγ_gt1 hht hlog
  rw [hd2_real] at hht hlog
  have hnum_lt : Real.log (4 * Real.sqrt 2) + Real.log 2 < 2.5 := by
    linarith [log_four_mul_sqrt_two_lt, log_two_lt_693148]
  have hΓ_ne : balancingAlpha ^ (-(n₁ : ℤ)) * (2 : ℝ) ^ (a₂ : ℤ) * (γ : ℝ) ^ (1 : ℤ) - 1 ≠
      0 := by
    rw [zpow_one, hcoe]; intro h0; exact balancingGamma_step2_ne_zero n₁ a₁ a₂ (by linarith)
  have hlow := matveev_three_sqrtTwoField γ (-(n₁ : ℤ)) (a₂ : ℤ) 1 (2.56 * (n₁ : ℝ))
    (16.45 * 10 ^ 12 * (1 + Real.log (2.56 * (n₁ : ℝ)))) (zero_lt_one.trans hγ_gt1) hΓ_ne
    hb_nn1 hb_a2 hb_1 hD1 (by linarith) (by rw [hcoe, abs_of_pos (Real.log_pos hγ_gt1)]; linarith)
    (by linarith)
  rw [zpow_one, hcoe, abs_sub_comm] at hlow
  have hup_log := Real.log_lt_log
    (abs_pos.mpr (balancingGamma_step2_ne_zero n₁ a₁ a₂)) (h.abs_mulForm_step2_lt hn₁)
  rw [Real.log_mul (by norm_num) (lt_max_of_lt_left (zpow_pos zero_lt_two _)).ne',
    log_max_zpow_neg_eq] at hup_log
  have hlog13 : Real.log 13.57 ≤ 12.57 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 13.57)]
  have hprod_eq : -(2.37 * 10 ^ 12) * (1 + Real.log (2.56 * (n₁ : ℝ))) *
      (16.45 * 10 ^ 12 * (1 + Real.log (2.56 * (n₁ : ℝ)))) =
      -(3.89865 * 10 ^ 25 * (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 2) := by ring
  rw [hprod_eq] at hlow; linarith

/-- **Matveev Step 2 (Case 1)**: for any solution with $n_1 > 100$ satisfying
$(a_1 - a_2) \log 2 < 8.22 \cdot 10^{12} (1 + \log(2.56 n_1))$,
$\min\{(a_1 - a_3) \log 2, (n_1 - n_2) \log \alpha\} < 4 \cdot 10^{25} (1 + \log(2.56 n_1))^2$. -/
theorem IsBalancingThreePowTwoSol.matveev_step2_min_lt {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) (hn₁ : 100 < n₁)
    (hcase1 : ((a₁ : ℝ) - (a₂ : ℝ)) * Real.log 2 <
      8.22 * 10 ^ 12 * (1 + Real.log (2.56 * (n₁ : ℝ)))) :
    min (((a₁ : ℝ) - (a₃ : ℝ)) * Real.log 2)
        (((n₁ : ℝ) - (n₂ : ℝ)) * Real.log balancingAlpha) <
      4 * 10 ^ 25 * (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 2 := by
  have hsharp := matveev_step2_min_lt_sharp h hn₁ hcase1
  obtain ⟨_, hU2_gt, _, _⟩ := scaled_log_pows_gt hn₁
  linarith

private lemma height_three_pow_elem {a₁ a₂ a₃ : ℕ} (ha32 : a₃ ≤ a₂) (ha21 : a₂ ≤ a₁) :
    let γ : sqrtTwoField := fourSqrtTwoElem *
      ((1 + twoElem ^ ((a₂ : ℤ) - (a₁ : ℤ))) + twoElem ^ ((a₃ : ℤ) - (a₁ : ℤ)))
    0 < (γ : ℝ) ∧ 1 < (γ : ℝ) ∧ (γ : ℝ) ≤ 12 * Real.sqrt 2 ∧
      (γ : ℝ) = 4 * Real.sqrt 2 *
        (1 + (2 : ℝ) ^ ((a₂ : ℤ) - (a₁ : ℤ)) + (2 : ℝ) ^ ((a₃ : ℤ) - (a₁ : ℤ))) ∧
      NumberField.absLogHeight₁ (γ : ℝ) ≤
        Real.log (4 * Real.sqrt 2) + ((a₁ : ℝ) - (a₂ : ℝ)) * Real.log 2 +
          ((a₁ : ℝ) - (a₃ : ℝ)) * Real.log 2 + 2 * Real.log 2 := by
  intro γ
  have hcoe : (γ : ℝ) = 4 * Real.sqrt 2 *
      (1 + (2 : ℝ) ^ ((a₂ : ℤ) - (a₁ : ℤ)) + (2 : ℝ) ^ ((a₃ : ℤ) - (a₁ : ℤ))) := by
    simp only [γ, IntermediateField.coe_mul, IntermediateField.coe_add, IntermediateField.coe_one,
      coe_zpow_sqrtTwo]; rfl
  have hp2_pos : 0 < (2 : ℝ) ^ ((a₂ : ℤ) - (a₁ : ℤ)) := zpow_pos zero_lt_two _
  have hp3_pos : 0 < (2 : ℝ) ^ ((a₃ : ℤ) - (a₁ : ℤ)) := zpow_pos zero_lt_two _
  have hp2_le1 : (2 : ℝ) ^ ((a₂ : ℤ) - (a₁ : ℤ)) ≤ 1 :=
    zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have hp3_le1 : (2 : ℝ) ^ ((a₃ : ℤ) - (a₁ : ℤ)) ≤ 1 :=
    zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have hfs2_gt : 5.65 < 4 * Real.sqrt 2 := by linarith [sqrt_two_gt_1414213]
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hγ_gt1 : 1 < (γ : ℝ) := by rw [hcoe]; nlinarith
  have hγ_le : (γ : ℝ) ≤ 12 * Real.sqrt 2 := by rw [hcoe]; nlinarith
  have hht : NumberField.absLogHeight₁ (γ : ℝ) ≤
      Real.log (4 * Real.sqrt 2) + ((a₁ : ℝ) - (a₂ : ℝ)) * Real.log 2 +
        ((a₁ : ℝ) - (a₃ : ℝ)) * Real.log 2 + 2 * Real.log 2 := by
    have h1 := absLogHeight₁_coe_mul_le fourSqrtTwoElem
      ((1 + twoElem ^ ((a₂ : ℤ) - (a₁ : ℤ))) + twoElem ^ ((a₃ : ℤ) - (a₁ : ℤ)))
    have h2 := absLogHeight₁_coe_add_le
      (1 + twoElem ^ ((a₂ : ℤ) - (a₁ : ℤ))) (twoElem ^ ((a₃ : ℤ) - (a₁ : ℤ)))
    have h3 := absLogHeight₁_coe_add_le 1 (twoElem ^ ((a₂ : ℤ) - (a₁ : ℤ)))
    have h4 := absLogHeight₁_coe_zpow twoElem ((a₂ : ℤ) - (a₁ : ℤ))
    have h5 := absLogHeight₁_coe_zpow twoElem ((a₃ : ℤ) - (a₁ : ℤ))
    rw [show (fourSqrtTwoElem : ℝ) = 4 * Real.sqrt 2 from rfl,
      absLogHeight₁_four_mul_sqrt_two] at h1
    rw [h5, show (twoElem : ℝ) = 2 from rfl, absLogHeight₁_two_real] at h2
    rw [height_one_sqrtTwoField, h4, show (twoElem : ℝ) = 2 from rfl,
      absLogHeight₁_two_real] at h3
    have habs2 : |(((a₂ : ℤ) - (a₁ : ℤ) : ℤ) : ℝ)| = (a₁ : ℝ) - (a₂ : ℝ) := by
      push_cast; rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast ha21))]; ring
    have habs3 : |(((a₃ : ℤ) - (a₁ : ℤ) : ℤ) : ℝ)| = (a₁ : ℝ) - (a₃ : ℝ) := by
      push_cast; rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast ha32.trans ha21))]; ring
    rw [habs3] at h2; rw [habs2] at h3; linarith
  exact ⟨zero_lt_one.trans hγ_gt1, hγ_gt1, hγ_le, hcoe, hht⟩

private lemma matveev_step3_lt_sharp {n₁ n₂ a₁ a₂ a₃ : ℕ} {C₂ : ℝ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) (hn₁ : 100 < n₁)
    (hcase1 : ((a₁ : ℝ) - (a₂ : ℝ)) * Real.log 2 <
      8.22 * 10 ^ 12 * (1 + Real.log (2.56 * (n₁ : ℝ))))
    (hcase1A : ((a₁ : ℝ) - (a₃ : ℝ)) * Real.log 2 <
      C₂ * 10 ^ 25 * (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 2) (hC₂ : 3.90 ≤ C₂) :
    ((n₁ : ℝ) - (n₂ : ℝ)) * Real.log balancingAlpha <
      (4.74 * C₂ + 0.03) * 10 ^ 37 * (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 3 := by
  obtain ⟨_, ha32, ha21, _⟩ := isBalancingThreePowTwoSol_iff.mp h
  obtain ⟨hD1, _, hb_nn1, _, _, hb_a1, _, _, hb_1, _⟩ := exponent_abs_le_scaled h hn₁
  obtain ⟨hU_gt, hU2_gt, hU3_gt, _⟩ := scaled_log_pows_gt hn₁
  obtain ⟨hγ_pos, hγ_gt1, hγ_le, hcoe, hht⟩ := height_three_pow_elem ha32 ha21
  set γ : sqrtTwoField := fourSqrtTwoElem *
    ((1 + twoElem ^ ((a₂ : ℤ) - (a₁ : ℤ))) + twoElem ^ ((a₃ : ℤ) - (a₁ : ℤ)))
  have hnum_lt : Real.log (4 * Real.sqrt 2) + 2 * Real.log 2 < 3.2 := by
    linarith [log_four_mul_sqrt_two_lt, log_two_lt_693148]
  set A₂ : ℝ := (2 * C₂ * 10 ^ 25 + 10 ^ 23) * (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 2
  have hU_le_U2 : 1 + Real.log (2.56 * (n₁ : ℝ)) ≤ (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 2 := by
    nlinarith
  have hA₂_ht : 2 * NumberField.absLogHeight₁ (γ : ℝ) ≤ A₂ := by
    have : 2 * (3.2 + 8.22 * 10 ^ 12 * (1 + Real.log (2.56 * (n₁ : ℝ)))) ≤
        10 ^ 23 * (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 2 := by linarith
    dsimp only [A₂]; linarith
  have hA₂_log : |Real.log (γ : ℝ)| ≤ A₂ := by
    rw [abs_of_pos (Real.log_pos hγ_gt1)]
    have h12 : 12 * Real.sqrt 2 < 18 := by linarith [sqrt_two_lt_1414214]
    have hlog_lt : Real.log (γ : ℝ) < 17 := by linarith [Real.log_le_sub_one_of_pos hγ_pos]
    have hC2_pos : 0 ≤ C₂ * 10 ^ 25 * (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 2 := by positivity
    dsimp only [A₂]; linarith
  have hA₂_min : 0.16 ≤ A₂ := by
    have hC2_pos : 0 ≤ C₂ * 10 ^ 25 * (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 2 := by positivity
    dsimp only [A₂]; linarith
  have hΓ_ne : balancingAlpha ^ (-(n₁ : ℤ)) * (2 : ℝ) ^ (a₁ : ℤ) * (γ : ℝ) ^ (1 : ℤ) - 1 ≠
      0 := by
    rw [zpow_one, hcoe]; intro h0; exact balancingGamma_step3_ne_zero n₁ a₁ a₂ a₃ (by linarith)
  have hlow := matveev_three_sqrtTwoField γ (-(n₁ : ℤ)) (a₁ : ℤ) 1 (2.56 * (n₁ : ℝ)) A₂
    hγ_pos hΓ_ne hb_nn1 hb_a1 hb_1 hD1 hA₂_ht hA₂_log hA₂_min
  rw [zpow_one, hcoe, abs_sub_comm] at hlow
  have hup_log := Real.log_lt_log
    (abs_pos.mpr (balancingGamma_step3_ne_zero n₁ a₁ a₂ a₃)) (h.abs_mulForm_step3_lt hn₁)
  rw [Real.log_mul (by norm_num) (zpow_pos balancingAlpha_pos _).ne',
    Real.log_zpow] at hup_log
  push_cast at hup_log
  have hlog17 : Real.log 1.7 ≤ 0.7 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.7)]
  have hprod_eq : -(2.37 * 10 ^ 12) * (1 + Real.log (2.56 * (n₁ : ℝ))) * A₂ =
      -((4.74 * C₂ + 0.0237) * 10 ^ 37 * (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 3) := by
    dsimp only [A₂]; ring
  rw [hprod_eq] at hlow; linarith

/-- **Matveev Step 3 (Case 1A)**: for any solution with $n_1 > 100$ satisfying
$(a_1 - a_2) \log 2 < 8.22 \cdot 10^{12} (1 + \log(2.56 n_1))$ and
$(a_1 - a_3) \log 2 < 4 \cdot 10^{25} (1 + \log(2.56 n_1))^2$,
$(n_1 - n_2) \log \alpha < 2 \cdot 10^{38} (1 + \log(2.56 n_1))^3$. -/
theorem IsBalancingThreePowTwoSol.matveev_step3_lt {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) (hn₁ : 100 < n₁)
    (hcase1 : ((a₁ : ℝ) - (a₂ : ℝ)) * Real.log 2 <
      8.22 * 10 ^ 12 * (1 + Real.log (2.56 * (n₁ : ℝ))))
    (hcase1A : ((a₁ : ℝ) - (a₃ : ℝ)) * Real.log 2 <
      4 * 10 ^ 25 * (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 2) :
    ((n₁ : ℝ) - (n₂ : ℝ)) * Real.log balancingAlpha <
      2 * 10 ^ 38 * (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 3 := by
  have hsharp := matveev_step3_lt_sharp (C₂ := 4) h hn₁ hcase1 hcase1A (by norm_num)
  obtain ⟨_, _, hU3_gt, _⟩ := scaled_log_pows_gt hn₁
  linarith

private lemma one_add_alpha_zpow_bounds {d : ℕ} :
    1 < 1 + balancingAlpha ^ (d : ℤ) ∧
      NumberField.absLogHeight₁ (((1 + alphaElem ^ (d : ℤ) : sqrtTwoField) : ℝ)) ≤
        (d : ℝ) * (Real.log balancingAlpha / 2) + Real.log 2 ∧
      Real.log (1 + balancingAlpha ^ (d : ℤ)) ≤
        Real.log 2 + (d : ℝ) * Real.log balancingAlpha := by
  have hge1 : 1 ≤ balancingAlpha ^ (d : ℤ) :=
    one_le_zpow₀ one_lt_balancingAlpha.le (Int.natCast_nonneg d)
  have hgt1 : 1 < 1 + balancingAlpha ^ (d : ℤ) := by linarith
  have hht : NumberField.absLogHeight₁ (((1 + alphaElem ^ (d : ℤ) : sqrtTwoField) : ℝ)) ≤
      (d : ℝ) * (Real.log balancingAlpha / 2) + Real.log 2 := by
    have h2 := absLogHeight₁_coe_add_le 1 (alphaElem ^ (d : ℤ))
    have h3 := absLogHeight₁_coe_zpow alphaElem (d : ℤ)
    rw [height_one_sqrtTwoField, h3, height_alphaElem, Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg d)] at h2
    linarith
  have hlog : Real.log (1 + balancingAlpha ^ (d : ℤ)) ≤
      Real.log 2 + (d : ℝ) * Real.log balancingAlpha := by
    have hl := Real.log_le_log (zero_lt_one.trans hgt1)
      (by linarith : 1 + balancingAlpha ^ (d : ℤ) ≤ 2 * balancingAlpha ^ (d : ℤ))
    rw [Real.log_mul two_ne_zero (zpow_pos balancingAlpha_pos _).ne', Real.log_zpow,
      Int.cast_natCast] at hl
    linarith
  exact ⟨hgt1, hht, hlog⟩

private lemma matveev_step4_scaled {n₁ n₂ a₁ a₂ a₃ : ℕ} {K M : ℝ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) (hn₁ : 100 < n₁)
    (hK : 1 ≤ K) (hKM : 2.37 * K + 0.001 ≤ M)
    (hht_bound : ((n₁ : ℝ) - (n₂ : ℝ)) * Real.log balancingAlpha +
        2 * (((a₁ : ℝ) - (a₂ : ℝ)) * Real.log 2) +
        2 * Real.log (4 * Real.sqrt 2) + 4 * Real.log 2 ≤
      K * 10 ^ 25 * (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 2) :
    ((a₁ : ℝ) - (a₃ : ℝ)) * Real.log 2 <
      M * 10 ^ 37 * (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 3 := by
  obtain ⟨hn21, _, ha21, _⟩ := isBalancingThreePowTwoSol_iff.mp h
  obtain ⟨hD1, _, _, hb_n2, _, _, hb_na2, _, hb_1, _⟩ := exponent_abs_le_scaled h hn₁
  obtain ⟨_, hU2_gt, hU3_gt, _⟩ := scaled_log_pows_gt hn₁
  set γ : sqrtTwoField := (1 + alphaElem ^ ((n₁ : ℤ) - (n₂ : ℤ))) /
    (fourSqrtTwoElem * (twoElem ^ ((a₁ : ℤ) - (a₂ : ℤ)) + 1))
  have hcoe : (γ : ℝ) = (1 + balancingAlpha ^ ((n₁ : ℤ) - (n₂ : ℤ))) /
      (4 * Real.sqrt 2 * ((2 : ℝ) ^ ((a₁ : ℤ) - (a₂ : ℤ)) + 1)) := by
    simp only [γ, IntermediateField.coe_div, IntermediateField.coe_add, IntermediateField.coe_one,
      IntermediateField.coe_mul, coe_zpow_sqrtTwo]; rfl
  have hd_int : ((n₁ - n₂ : ℕ) : ℤ) = (n₁ : ℤ) - (n₂ : ℤ) := by omega
  have hd_real : ((n₁ - n₂ : ℕ) : ℝ) = (n₁ : ℝ) - (n₂ : ℝ) := by rw [Nat.cast_sub hn21]
  obtain ⟨hnum_gt1, hnum_ht, hnum_log⟩ := one_add_alpha_zpow_bounds (d := n₁ - n₂)
  rw [hd_int] at hnum_gt1 hnum_ht hnum_log
  rw [hd_real] at hnum_ht hnum_log
  obtain ⟨hden_gt1, hden_ht, hden_log⟩ := fourSqrtTwo_two_add_one_bounds (d := a₁ - a₂)
  rw [show ((a₁ - a₂ : ℕ) : ℤ) = (a₁ : ℤ) - (a₂ : ℤ) by omega] at hden_gt1 hden_ht hden_log
  rw [show ((a₁ - a₂ : ℕ) : ℝ) = (a₁ : ℝ) - (a₂ : ℝ) by rw [Nat.cast_sub ha21]] at hden_ht hden_log
  have hnum_pos : 0 < 1 + balancingAlpha ^ ((n₁ : ℤ) - (n₂ : ℤ)) := zero_lt_one.trans hnum_gt1
  have hden_pos : 0 < 4 * Real.sqrt 2 * ((2 : ℝ) ^ ((a₁ : ℤ) - (a₂ : ℤ)) + 1) :=
    zero_lt_one.trans hden_gt1
  have hγ_pos : 0 < (γ : ℝ) := by rw [hcoe]; exact div_pos hnum_pos hden_pos
  have hht : NumberField.absLogHeight₁ (γ : ℝ) ≤
      ((n₁ : ℝ) - (n₂ : ℝ)) * (Real.log balancingAlpha / 2) +
        Real.log (4 * Real.sqrt 2) + ((a₁ : ℝ) - (a₂ : ℝ)) * Real.log 2 + 2 * Real.log 2 := by
    have h1 := absLogHeight₁_coe_div_le (1 + alphaElem ^ ((n₁ : ℤ) - (n₂ : ℤ)))
      (fourSqrtTwoElem * (twoElem ^ ((a₁ : ℤ) - (a₂ : ℤ)) + 1))
    linarith
  have hlog_abs : |Real.log (γ : ℝ)| ≤ ((n₁ : ℝ) - (n₂ : ℝ)) * Real.log balancingAlpha +
      ((a₁ : ℝ) - (a₂ : ℝ)) * Real.log 2 + Real.log (4 * Real.sqrt 2) + 2 * Real.log 2 := by
    rw [hcoe, Real.log_div hnum_pos.ne' hden_pos.ne']
    have hx0 := Real.log_pos hnum_gt1; have hy0 := Real.log_pos hden_gt1
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have h2a_nn : 0 ≤ ((a₁ : ℝ) - (a₂ : ℝ)) * Real.log 2 :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast ha21)) (Real.log_pos one_lt_two).le
  have hlog_pos : 0 < Real.log (4 * Real.sqrt 2) + 2 * Real.log 2 := by
    linarith [log_four_mul_sqrt_two_gt, log_two_gt_693147]
  have hΓ_ne : balancingAlpha ^ (n₂ : ℤ) * (2 : ℝ) ^ (-(a₂ : ℤ)) * (γ : ℝ) ^ (1 : ℤ) - 1 ≠
      0 := by rw [zpow_one, hcoe]; exact balancingGamma_step4_ne_zero n₁ n₂ a₁ a₂
  have hA2_min : 0.16 ≤ K * 10 ^ 25 * (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 2 := by
    have : 42 ≤ K * (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 2 := by nlinarith
    linarith
  have hlow := matveev_three_sqrtTwoField γ (n₂ : ℤ) (-(a₂ : ℤ)) 1 (2.56 * (n₁ : ℝ))
    (K * 10 ^ 25 * (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 2) hγ_pos hΓ_ne hb_n2 hb_na2 hb_1 hD1
    (by linarith) (by linarith) hA2_min
  rw [zpow_one, hcoe] at hlow
  have hup_log := Real.log_lt_log
    (abs_pos.mpr (balancingGamma_step4_ne_zero n₁ n₂ a₁ a₂)) (h.abs_mulForm_step4_lt hn₁)
  rw [Real.log_mul (by norm_num) (zpow_pos zero_lt_two _).ne', Real.log_zpow] at hup_log
  push_cast at hup_log
  have hlog118 : Real.log 1.18 ≤ 0.18 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.18)]
  have hprod_eq : -(2.37 * 10 ^ 12) * (1 + Real.log (2.56 * (n₁ : ℝ))) *
      (K * 10 ^ 25 * (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 2) =
      -(2.37 * K * 10 ^ 37 * (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 3) := by ring
  rw [hprod_eq] at hlow
  have h018 : (0.18 : ℝ) < 0.001 * 10 ^ 37 * (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 3 := by linarith
  have hM_le : (2.37 * K + 0.001) * (10 ^ 37 * (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 3) ≤
      M * (10 ^ 37 * (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 3) :=
    mul_le_mul_of_nonneg_right hKM (by positivity)
  linarith

/-- **Matveev Step 4 (Case 1B)**: for any solution with $n_1 > 100$ satisfying
$(a_1 - a_2) \log 2 < 8.22 \cdot 10^{12} (1 + \log(2.56 n_1))$ and
$(n_1 - n_2) \log \alpha < 4 \cdot 10^{25} (1 + \log(2.56 n_1))^2$,
$(a_1 - a_3) \log 2 < 9.96 \cdot 10^{37} (1 + \log(2.56 n_1))^3$. -/
theorem IsBalancingThreePowTwoSol.matveev_step4_lt {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) (hn₁ : 100 < n₁)
    (hcase1 : ((a₁ : ℝ) - (a₂ : ℝ)) * Real.log 2 <
      8.22 * 10 ^ 12 * (1 + Real.log (2.56 * (n₁ : ℝ))))
    (hcase1B : ((n₁ : ℝ) - (n₂ : ℝ)) * Real.log balancingAlpha <
      4 * 10 ^ 25 * (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 2) :
    ((a₁ : ℝ) - (a₃ : ℝ)) * Real.log 2 <
      9.96 * 10 ^ 37 * (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 3 := by
  obtain ⟨hU_gt, hU2_gt, _, _⟩ := scaled_log_pows_gt hn₁
  have hnum_lt : 2 * Real.log (4 * Real.sqrt 2) + 4 * Real.log 2 < 6.3 := by
    linarith [log_four_mul_sqrt_two_lt, log_two_lt_693148]
  exact matveev_step4_scaled (K := 4.2) (M := 9.96) h hn₁ (by norm_num) (by norm_num) (by nlinarith)

private lemma matveev_step5_lt_sharp {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) (hn₁ : 100 < n₁)
    (hcase2 : ((n₁ : ℝ) - (n₂ : ℝ)) * Real.log balancingAlpha <
      8.22 * 10 ^ 12 * (1 + Real.log (2.56 * (n₁ : ℝ)))) :
    ((a₁ : ℝ) - (a₂ : ℝ)) * Real.log 2 <
      1.952 * 10 ^ 25 * (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 2 := by
  obtain ⟨hn21, _, _, _⟩ := isBalancingThreePowTwoSol_iff.mp h
  obtain ⟨hD1, _, _, hb_n2, hb_na1, _, _, _, hb_1, _⟩ := exponent_abs_le_scaled h hn₁
  obtain ⟨hU_gt, hU2_gt, _, _⟩ := scaled_log_pows_gt hn₁
  set γ : sqrtTwoField := (1 + alphaElem ^ ((n₁ : ℤ) - (n₂ : ℤ))) / fourSqrtTwoElem
  have hcoe : (γ : ℝ) = (1 + balancingAlpha ^ ((n₁ : ℤ) - (n₂ : ℤ))) / (4 * Real.sqrt 2) := by
    simp only [γ, IntermediateField.coe_div, IntermediateField.coe_add, IntermediateField.coe_one,
      coe_zpow_sqrtTwo]; rfl
  obtain ⟨hnum_gt1, hnum_ht, hnum_log⟩ := one_add_alpha_zpow_bounds (d := n₁ - n₂)
  rw [show ((n₁ - n₂ : ℕ) : ℤ) = (n₁ : ℤ) - (n₂ : ℤ) by omega] at hnum_gt1 hnum_ht hnum_log
  rw [show ((n₁ - n₂ : ℕ) : ℝ) = (n₁ : ℝ) - (n₂ : ℝ) by rw [Nat.cast_sub hn21]]
    at hnum_ht hnum_log
  have hfs2_gt : 5.65 < 4 * Real.sqrt 2 := by linarith [sqrt_two_gt_1414213]
  have hnum_pos : 0 < 1 + balancingAlpha ^ ((n₁ : ℤ) - (n₂ : ℤ)) := zero_lt_one.trans hnum_gt1
  have hγ_pos : 0 < (γ : ℝ) := by rw [hcoe]; exact div_pos hnum_pos (by positivity)
  have hht : NumberField.absLogHeight₁ (γ : ℝ) ≤
      ((n₁ : ℝ) - (n₂ : ℝ)) * (Real.log balancingAlpha / 2) +
        Real.log (4 * Real.sqrt 2) + Real.log 2 := by
    have h1 := absLogHeight₁_coe_div_le
      (1 + alphaElem ^ ((n₁ : ℤ) - (n₂ : ℤ))) fourSqrtTwoElem
    rw [show (fourSqrtTwoElem : ℝ) = 4 * Real.sqrt 2 from rfl,
      absLogHeight₁_four_mul_sqrt_two] at h1
    linarith
  have hlog_abs : |Real.log (γ : ℝ)| ≤ ((n₁ : ℝ) - (n₂ : ℝ)) * Real.log balancingAlpha +
        Real.log (4 * Real.sqrt 2) + Real.log 2 := by
    rw [hcoe, Real.log_div hnum_pos.ne' (by positivity)]
    have hx0 := Real.log_pos hnum_gt1
    have hy0 : 0 < Real.log (4 * Real.sqrt 2) := Real.log_pos (by linarith)
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hnum_lt : 2 * Real.log (4 * Real.sqrt 2) + 2 * Real.log 2 < 5 := by
    linarith [log_four_mul_sqrt_two_lt, log_two_lt_693148]
  have hnum_pos' : 0 < Real.log (4 * Real.sqrt 2) + Real.log 2 := by
    linarith [log_four_mul_sqrt_two_gt, log_two_gt_693147]
  have hΓ_ne : balancingAlpha ^ (n₂ : ℤ) * (2 : ℝ) ^ (-(a₁ : ℤ)) * (γ : ℝ) ^ (1 : ℤ) - 1 ≠
      0 := by rw [zpow_one, hcoe]; exact balancingGamma_step5_ne_zero n₁ n₂ a₁
  have hlow := matveev_three_sqrtTwoField γ (n₂ : ℤ) (-(a₁ : ℤ)) 1 (2.56 * (n₁ : ℝ))
    (8.23 * 10 ^ 12 * (1 + Real.log (2.56 * (n₁ : ℝ))))
    hγ_pos hΓ_ne hb_n2 hb_na1 hb_1 hD1 (by linarith) (by linarith) (by linarith)
  rw [zpow_one, hcoe] at hlow
  have hup_log := Real.log_lt_log
    (abs_pos.mpr (balancingGamma_step5_ne_zero n₁ n₂ a₁)) (h.abs_mulForm_step5_lt hn₁)
  rw [Real.log_mul (by norm_num) (zpow_pos zero_lt_two _).ne', Real.log_zpow] at hup_log
  push_cast at hup_log
  have hlog22 : Real.log 2.2 ≤ 1.2 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2.2)]
  have hprod_eq : -(2.37 * 10 ^ 12) * (1 + Real.log (2.56 * (n₁ : ℝ))) *
      (8.23 * 10 ^ 12 * (1 + Real.log (2.56 * (n₁ : ℝ)))) =
      -(1.95051 * 10 ^ 25 * (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 2) := by ring
  rw [hprod_eq] at hlow; linarith

/-- **Matveev Step 5 (Case 2)**: for any solution with $n_1 > 100$ satisfying
$(n_1 - n_2) \log \alpha < 8.22 \cdot 10^{12} (1 + \log(2.56 n_1))$,
$(a_1 - a_2) \log 2 < 2 \cdot 10^{25} (1 + \log(2.56 n_1))^2$. -/
theorem IsBalancingThreePowTwoSol.matveev_step5_lt {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) (hn₁ : 100 < n₁)
    (hcase2 : ((n₁ : ℝ) - (n₂ : ℝ)) * Real.log balancingAlpha <
      8.22 * 10 ^ 12 * (1 + Real.log (2.56 * (n₁ : ℝ)))) :
    ((a₁ : ℝ) - (a₂ : ℝ)) * Real.log 2 <
      2 * 10 ^ 25 * (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 2 := by
  have hsharp := matveev_step5_lt_sharp h hn₁ hcase2
  obtain ⟨_, hU2_gt, _, _⟩ := scaled_log_pows_gt hn₁
  linarith

/-- **Matveev Step 6 (Case 2 continued)**: for any solution with $n_1 > 100$ satisfying
$(n_1 - n_2) \log \alpha < 8.22 \cdot 10^{12} (1 + \log(2.56 n_1))$ and
$(a_1 - a_2) \log 2 < 2 \cdot 10^{25} (1 + \log(2.56 n_1))^2$,
$(a_1 - a_3) \log 2 < 9.96 \cdot 10^{37} (1 + \log(2.56 n_1))^3$. -/
theorem IsBalancingThreePowTwoSol.matveev_step6_lt {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) (hn₁ : 100 < n₁)
    (hcase2 : ((n₁ : ℝ) - (n₂ : ℝ)) * Real.log balancingAlpha <
      8.22 * 10 ^ 12 * (1 + Real.log (2.56 * (n₁ : ℝ))))
    (hstep5 : ((a₁ : ℝ) - (a₂ : ℝ)) * Real.log 2 <
      2 * 10 ^ 25 * (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 2) :
    ((a₁ : ℝ) - (a₃ : ℝ)) * Real.log 2 <
      9.96 * 10 ^ 37 * (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 3 := by
  obtain ⟨hU_gt, hU2_gt, _, _⟩ := scaled_log_pows_gt hn₁
  have hnum_lt : 2 * Real.log (4 * Real.sqrt 2) + 4 * Real.log 2 < 6.3 := by
    linarith [log_four_mul_sqrt_two_lt, log_two_lt_693148]
  exact matveev_step4_scaled (K := 4.2) (M := 9.96) h hn₁ (by norm_num) (by norm_num) (by nlinarith)

private lemma matveev_combined_gap_sum {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) (hn₁ : 100 < n₁) :
    ((a₁ : ℝ) - (a₂ : ℝ)) * Real.log 2 + ((a₁ : ℝ) - (a₃ : ℝ)) * Real.log 2 +
        ((n₁ : ℝ) - (n₂ : ℝ)) * (Real.log balancingAlpha / 2) <
      9.265 * 10 ^ 37 * (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 3 := by
  obtain ⟨hU_gt, hU2_gt, hU3_gt, _⟩ := scaled_log_pows_gt hn₁
  have hU_le_U3 : 1 + Real.log (2.56 * (n₁ : ℝ)) ≤ (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 3 := by
    nlinarith
  have hU2_le_U3 : (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 2 ≤ (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 3 := by
    nlinarith
  have hnum_lt : 2 * Real.log (4 * Real.sqrt 2) + 4 * Real.log 2 < 6.3 := by
    linarith [log_four_mul_sqrt_two_lt, log_two_lt_693148]
  have hstep1 := h.matveev_step1_min_lt hn₁
  rcases le_total (((a₁ : ℝ) - (a₂ : ℝ)) * Real.log 2)
      (((n₁ : ℝ) - (n₂ : ℝ)) * Real.log balancingAlpha) with hc1 | hc2
  · rw [min_eq_left hc1] at hstep1
    have hstep2 := matveev_step2_min_lt_sharp h hn₁ hstep1
    rcases le_total (((a₁ : ℝ) - (a₃ : ℝ)) * Real.log 2)
        (((n₁ : ℝ) - (n₂ : ℝ)) * Real.log balancingAlpha) with hc1A | hc1B
    · rw [min_eq_left hc1A] at hstep2
      have hstep3 := matveev_step3_lt_sharp (C₂ := 3.90) h hn₁ hstep1 hstep2 (le_refl _)
      linarith
    · rw [min_eq_right hc1B] at hstep2
      have hstep4 := matveev_step4_scaled (K := 3.902) (M := 9.25) h hn₁ (by norm_num) (by norm_num)
        (by nlinarith)
      linarith
  · rw [min_eq_right hc2] at hstep1
    have hstep5 := matveev_step5_lt_sharp h hn₁ hstep1
    have hstep6 := matveev_step4_scaled (K := 3.906) (M := 9.26) h hn₁ (by norm_num) (by norm_num)
      (by nlinarith)
    linarith

private lemma matveev_step7_lt_sharp {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) (hn₁ : 100 < n₁) :
    (n₁ : ℝ) * Real.log balancingAlpha <
      4.40 * 10 ^ 50 * (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 4 := by
  obtain ⟨hn21, ha32, ha21, _⟩ := isBalancingThreePowTwoSol_iff.mp h
  obtain ⟨hD1, _, hb_nn1, _, _, hb_a1, _, _, hb_1, _⟩ := exponent_abs_le_scaled h hn₁
  obtain ⟨_, _, hU3_gt, hU4_gt⟩ := scaled_log_pows_gt hn₁
  have hsum_gaps := matveev_combined_gap_sum h hn₁
  obtain ⟨hnum_pos, _, hnum_le, hnum_coe, hnum_ht⟩ := height_three_pow_elem ha32 ha21
  set numElem : sqrtTwoField := fourSqrtTwoElem *
    ((1 + twoElem ^ ((a₂ : ℤ) - (a₁ : ℤ))) + twoElem ^ ((a₃ : ℤ) - (a₁ : ℤ)))
  set denElem : sqrtTwoField := 1 + alphaElem ^ ((n₂ : ℤ) - (n₁ : ℤ))
  set γ : sqrtTwoField := numElem / denElem
  have hden_coe : (denElem : ℝ) = 1 + balancingAlpha ^ ((n₂ : ℤ) - (n₁ : ℤ)) := by
    simp only [denElem, IntermediateField.coe_add, IntermediateField.coe_one, coe_zpow_sqrtTwo]; rfl
  have hcoe : (γ : ℝ) = 4 * Real.sqrt 2 *
      (1 + (2 : ℝ) ^ ((a₂ : ℤ) - (a₁ : ℤ)) + (2 : ℝ) ^ ((a₃ : ℤ) - (a₁ : ℤ))) /
      (1 + balancingAlpha ^ ((n₂ : ℤ) - (n₁ : ℤ))) := by
    rw [IntermediateField.coe_div, hnum_coe, hden_coe]
  have hαd_pos := zpow_pos balancingAlpha_pos ((n₂ : ℤ) - (n₁ : ℤ))
  have hαd_le1 := zpow_le_one_of_nonpos₀ one_lt_balancingAlpha.le
    (sub_nonpos.mpr (Int.ofNat_le.mpr hn21))
  have hfs2_gt : 5.65 < 4 * Real.sqrt 2 := by linarith [sqrt_two_gt_1414213]
  have hp2_pos : 0 < (2 : ℝ) ^ ((a₂ : ℤ) - (a₁ : ℤ)) := zpow_pos zero_lt_two _
  have hp3_pos : 0 < (2 : ℝ) ^ ((a₃ : ℤ) - (a₁ : ℤ)) := zpow_pos zero_lt_two _
  have hden_gt1 : 1 < (denElem : ℝ) := by rw [hden_coe]; linarith
  have hγ_gt1 : 1 < (γ : ℝ) := by
    rw [IntermediateField.coe_div, lt_div_iff₀ (zero_lt_one.trans hden_gt1), one_mul, hnum_coe]
    nlinarith
  have hγ_pos : 0 < (γ : ℝ) := zero_lt_one.trans hγ_gt1
  have hγ_le : (γ : ℝ) ≤ 12 * Real.sqrt 2 := by
    rw [IntermediateField.coe_div]; exact (div_le_self hnum_pos.le hden_gt1.le).trans hnum_le
  have hht : NumberField.absLogHeight₁ (γ : ℝ) ≤
      Real.log (4 * Real.sqrt 2) + ((a₁ : ℝ) - (a₂ : ℝ)) * Real.log 2 +
        ((a₁ : ℝ) - (a₃ : ℝ)) * Real.log 2 +
        ((n₁ : ℝ) - (n₂ : ℝ)) * (Real.log balancingAlpha / 2) + 3 * Real.log 2 := by
    have h1 := absLogHeight₁_coe_div_le numElem denElem
    have h2 := absLogHeight₁_coe_add_le 1 (alphaElem ^ ((n₂ : ℤ) - (n₁ : ℤ)))
    have h3 := absLogHeight₁_coe_zpow alphaElem ((n₂ : ℤ) - (n₁ : ℤ))
    rw [height_one_sqrtTwoField, h3, height_alphaElem] at h2
    have habsn : |(((n₂ : ℤ) - (n₁ : ℤ) : ℤ) : ℝ)| = (n₁ : ℝ) - (n₂ : ℝ) := by
      push_cast; rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hn21))]; ring
    rw [habsn] at h2; linarith
  have hlog_const := log_four_mul_sqrt_two_lt
  have hlog2_lt := log_two_lt_693148
  have hA₂_ht : 2 * NumberField.absLogHeight₁ (γ : ℝ) ≤
      18.54 * 10 ^ 37 * (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 3 := by linarith
  have hA₂_log : |Real.log (γ : ℝ)| ≤
      18.54 * 10 ^ 37 * (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 3 := by
    rw [abs_of_pos (Real.log_pos hγ_gt1)]
    have h12 : 12 * Real.sqrt 2 < 18 := by linarith [sqrt_two_lt_1414214]
    have hlog_lt : Real.log (γ : ℝ) < 17 := by linarith [Real.log_le_sub_one_of_pos hγ_pos]
    linarith
  have hΓ_ne : balancingAlpha ^ (-(n₁ : ℤ)) * (2 : ℝ) ^ (a₁ : ℤ) * (γ : ℝ) ^ (1 : ℤ) - 1 ≠
      0 := by
    rw [zpow_one, hcoe]; intro h0
    exact balancingGamma_step7_ne_zero n₁ n₂ a₁ a₂ a₃ (by linarith)
  have hlow := matveev_three_sqrtTwoField γ (-(n₁ : ℤ)) (a₁ : ℤ) 1 (2.56 * (n₁ : ℝ))
    (18.54 * 10 ^ 37 * (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 3)
    hγ_pos hΓ_ne hb_nn1 hb_a1 hb_1 hD1 hA₂_ht hA₂_log (by linarith)
  rw [zpow_one, hcoe, abs_sub_comm] at hlow
  have hup_log := Real.log_lt_log
    (abs_pos.mpr (balancingGamma_step7_ne_zero n₁ n₂ a₁ a₂ a₃)) (h.abs_mulForm_step7_lt hn₁)
  rw [Real.log_mul (by norm_num) (zpow_pos balancingAlpha_pos _).ne',
    Real.log_zpow] at hup_log
  push_cast at hup_log
  have hlog101 : Real.log 1.01 ≤ 0.01 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.01)]
  have hprod_eq : -(2.37 * 10 ^ 12) * (1 + Real.log (2.56 * (n₁ : ℝ))) *
      (18.54 * 10 ^ 37 * (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 3) =
      -(4.39398 * 10 ^ 50 * (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 4) := by ring
  rw [hprod_eq] at hlow; linarith

/-- **Matveev Step 7**: for any solution with $n_1 > 100$,
$n_1 \log \alpha < 4.73 \cdot 10^{50} (1 + \log(2.56 n_1))^4$. -/
theorem IsBalancingThreePowTwoSol.matveev_step7_lt {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) (hn₁ : 100 < n₁) :
    (n₁ : ℝ) * Real.log balancingAlpha <
      4.73 * 10 ^ 50 * (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 4 := by
  have hsharp := matveev_step7_lt_sharp h hn₁
  obtain ⟨_, _, _, hU4_gt⟩ := scaled_log_pows_gt hn₁
  linarith

private lemma log_two_point_five_six_lt : Real.log 2.56 < 0.940014 := by
  rw [show (2.56 : ℝ) = (2 : ℝ) ^ 8 / (10 : ℝ) ^ 2 by norm_num,
    Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast; linarith [log_two_lt_693148, log_ten_gt_2302585]

private lemma log_first_gt_of_gt_100 {n₁ : ℕ} (hn₁ : 100 < n₁) : 4.60517 < Real.log (n₁ : ℝ) := by
  have hlog := Real.log_lt_log (by positivity) (by norm_num; exact_mod_cast hn₁ : (10 ^ 2 : ℝ) < n₁)
  rw [Real.log_pow] at hlog; push_cast at hlog; linarith [log_ten_gt_2302585]

/-- **Logarithmic fourth-power bound in $1 + \log n_1$**: for any solution with $n_1 > 100$,
$n_1 \log \alpha < 8.2 \cdot 10^{50} (1 + \log n_1)^4$. -/
theorem IsBalancingThreePowTwoSol.mul_log_balancingAlpha_lt_log_pow_four {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) (hn₁ : 100 < n₁) :
    (n₁ : ℝ) * Real.log balancingAlpha <
      8.2 * 10 ^ 50 * (1 + Real.log (n₁ : ℝ)) ^ 4 := by
  have hsharp := matveev_step7_lt_sharp h hn₁
  have hn1_pos : (0 : ℝ) < (n₁ : ℝ) := by positivity
  have hlogn1_gt := log_first_gt_of_gt_100 hn₁
  have hlog256 := log_two_point_five_six_lt
  have hratio : 1 + Real.log (2.56 * (n₁ : ℝ)) < 1.1678 * (1 + Real.log (n₁ : ℝ)) := by
    rw [Real.log_mul (by norm_num) hn1_pos.ne']; linarith
  have hpos_lhs : 0 ≤ 1 + Real.log (2.56 * (n₁ : ℝ)) := by
    rw [Real.log_mul (by norm_num) hn1_pos.ne']
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2.56)]
  have hpow4 : (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 4 <
      (1.1678 : ℝ) ^ 4 * (1 + Real.log (n₁ : ℝ)) ^ 4 :=
    (pow_lt_pow_left₀ hratio hpos_lhs (by decide)).trans_eq (mul_pow _ _ 4)
  have h4pos : 0 < (1 + Real.log (n₁ : ℝ)) ^ 4 := pow_pos (by linarith) 4
  have hcoeff : 4.40 * (10 : ℝ) ^ 50 * (1.1678 : ℝ) ^ 4 < 8.2 * 10 ^ 50 := by norm_num
  nlinarith

/-! ### Absolute upper bound $n_1 < 7.9 \cdot 10^{59}$ via Gúzman Sánchez--Luca -/

/-- **Matveev absolute upper bound on $n_1$ (over $\mathbb{R}$).** Every non-negative integer
solution $(n_1, n_2, a_1, a_2, a_3)$ of $B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2} + 2^{a_3}$ with
$n_2 \le n_1$ and $a_3 \le a_2 \le a_1$ satisfies $(n_1 : \mathbb{R}) < 7.9 \cdot 10^{59}$. -/
theorem IsBalancingThreePowTwoSol.first_lt_matveev_bound {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) :
    (n₁ : ℝ) < 7.9 * 10 ^ 59 := by
  by_cases hn₁ : n₁ ≤ 100
  · exact (Nat.cast_le.mpr hn₁).trans_lt (by norm_num)
  · push Not at hn₁
    have hstep7 := h.matveev_step7_lt hn₁
    have hn1_pos : (0 : ℝ) < (n₁ : ℝ) := by positivity
    have hlogn1_gt := log_first_gt_of_gt_100 hn₁
    have hlogn1_pos : 0 < Real.log (n₁ : ℝ) := by linarith
    have hlog256 := log_two_point_five_six_lt
    have hlogα_gt : 1.762747 < Real.log balancingAlpha := by
      rw [balancingAlpha_def]; linarith [log_three_add_sqrt_eight_gt]
    have hU_lt : 1 + Real.log (2.56 * (n₁ : ℝ)) < 1.422 * Real.log (n₁ : ℝ) := by
      rw [Real.log_mul (by norm_num) hn1_pos.ne']; linarith
    have hU_nn : 0 ≤ 1 + Real.log (2.56 * (n₁ : ℝ)) := by
      rw [Real.log_mul (by norm_num) hn1_pos.ne']
      linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2.56)]
    have hU4_lt : (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 4 <
        (1.422 : ℝ) ^ 4 * (Real.log (n₁ : ℝ)) ^ 4 :=
      (pow_lt_pow_left₀ hU_lt hU_nn (by decide)).trans_eq (mul_pow _ _ 4)
    set H : ℝ := 1.1 * 10 ^ 51
    have hdiv_lt : (n₁ : ℝ) / (Real.log (n₁ : ℝ)) ^ (4 : ℝ) < H := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        div_lt_iff₀ (pow_pos hlogn1_pos 4)]
      have hcoeff : 4.73 * (10 : ℝ) ^ 50 * (1.422 : ℝ) ^ 4 < 1.762747 * (1.1 * 10 ^ 51) := by
        norm_num
      have hlog4_pos : 0 < (Real.log (n₁ : ℝ)) ^ 4 := pow_pos hlogn1_pos 4
      dsimp only [H]; nlinarith [log_balancingAlpha_pos]
    have hH_cond : (4 * (4 : ℝ) ^ 2) ^ (4 : ℝ) < H := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; dsimp only [H]; norm_num
    have hgsl := lt_two_rpow_mul_log_rpow (r := (4 : ℝ)) (H := H) (L := (n₁ : ℝ))
      (by norm_num) (by dsimp only [H]; positivity) hH_cond hdiv_lt
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast] at hgsl
    have hlogH_pos : 0 < Real.log H := Real.log_pos (by dsimp only [H]; norm_num)
    have hlogH_lt : Real.log H < 118 := by
      dsimp only [H]; rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.1), log_ten_lt_2302586]
    have hn1_init : (n₁ : ℝ) < 3.5 * 10 ^ 60 := by
      have hc : (2 : ℝ) ^ 4 * H * (118 : ℝ) ^ 4 < 3.5 * 10 ^ 60 := by dsimp only [H]; norm_num
      have h2H : 0 < (2 : ℝ) ^ 4 * H := by dsimp only [H]; positivity
      exact hgsl.trans ((mul_lt_mul_of_pos_left
        (pow_lt_pow_left₀ hlogH_lt hlogH_pos.le (by decide)) h2H).trans hc)
    have hlog_ub : Real.log (2.56 * (n₁ : ℝ)) < 140.5 := by
      have hlt := Real.log_lt_log (by positivity) (by linarith : 2.56 * (n₁ : ℝ) < (10 : ℝ) ^ 61)
      rw [Real.log_pow] at hlt; push_cast at hlt; linarith [log_ten_lt_2302586]
    have hU4_ub : (1 + Real.log (2.56 * (n₁ : ℝ))) ^ 4 < (141.5 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ (by linarith) hU_nn (by decide)
    have hrhs_lt : 4.73 * (10 : ℝ) ^ 50 * (141.5 : ℝ) ^ 4 < 7.9 * 10 ^ 59 * 1.762747 := by
      norm_num
    nlinarith

/-- **Matveev absolute upper bound on $n_1$ (over $\mathbb{N}$).** Every non-negative integer
solution $(n_1, n_2, a_1, a_2, a_3)$ of $B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2} + 2^{a_3}$ with
$n_2 \le n_1$ and $a_3 \le a_2 \le a_1$ satisfies $n_1 < 79 \cdot 10^{58}$. -/
theorem IsBalancingThreePowTwoSol.first_lt_matveev_bound_nat {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) :
    n₁ < 79 * 10 ^ 58 := by
  have hreal := h.first_lt_matveev_bound
  have heq : (7.9 * 10 ^ 59 : ℝ) = ((79 * 10 ^ 58 : ℕ) : ℝ) := by push_cast; norm_num
  rw [heq] at hreal; exact Nat.cast_lt.mp hreal

end Papers.arxiv_2212_06372
