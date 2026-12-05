module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Lifshits, Gilles Mordant, "Extrema
   of multinomial assignment process", arXiv:2209.05028, https://arxiv.org/abs/2209.05028.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05028.Defs
public import Papers.arxiv_2209_05028.BinomialAndGreedy
public import Papers.arxiv_2209_05028.QuasiGaussian
public import Papers.arxiv_2209_05028.QuasiPoisson

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Rather Sparse Regime for Maximum Multinomial Assignment (Theorem 7 and Irregular Case)

This module formalizes under standard Lean axioms Theorem 7 and the
irregular sparse analysis of Mikhail Lifshits and Gilles Mordant, *Extrema of multinomial
assignment process* (`arXiv:2209.05028v1`):

1. **Regular rather sparse regime (Theorem 7 )**:
   when $m_n p_n \sim c n^{-a}$ with $c > 0$, $a \in (0, 1)$, and
   $a \notin \{1 / k : k \in \mathbb{N}\}$, there exists a unique positive integer $k$ with
   $\frac{1}{k+1} < a < \frac{1}{k}$ (`existsUnique_sparseOrder`), and
   $\mathbb{E}[\max_\sigma \sum_{i=1}^n X_{i, \sigma(i)}] \sim k n$.
2. **Irregular sparse regime ($a = 1 / k$ for $k \ge 2$)**:
   for $m_n p_n \sim c n^{-1/k}$ ($k \ge 2$, $c > 0$), we establish the asymptotic sandwich bounds
   $((k - 1) - \varepsilon) n \le \mathbb{E}[\max_\sigma \sum_{i=1}^n X_{i, \sigma(i)}] \le
   (k + \varepsilon) n$ and state `IrregularMultinomialAssignmentConjecture`.
3. **Concrete non-vacuity witnesses**:
   explicit parameter sequences $m_n = \lfloor n^{8/5} \rfloor$ ($a = 2 / 5$, $k = 2$) and
   $m_n = \lfloor n^{3/2} \rfloor$ ($a = 1 / 2$, $k = 2$).

## Main declarations

* `existsUnique_sparseOrder`
* `tendsto_integral_maxAssignment_div_ratherSparse`
* `HasMultinomialMatrixLaw.tendsto_integral_maxAssignment_div_ratherSparse`
* `eventually_integral_maxAssignment_le_irregularSparse`
* `eventually_le_integral_maxAssignment_irregularSparse`
* `IrregularMultinomialAssignmentConjecture`
* `IrregularMultinomialAssignmentConjecture.sandwich_bounds`
* `witness_ratherSparse`
* `witness_irregularSparse`

## Source correspondence

- `main.tex`, Section 1.1 (,
  `\eqref{neg_polynomial}`, `\eqref{regular_a}`, `\eqref{bounds_a}`, `\eqref{Emax_a}`,
  lines 260–281) and Section 2 (lines 951–1018): `existsUnique_sparseOrder`,
  `tendsto_integral_maxAssignment_div_ratherSparse`,
  `HasMultinomialMatrixLaw.tendsto_integral_maxAssignment_div_ratherSparse`.
- `main.tex`, Section 1.1 (lines 283–304):
  `eventually_integral_maxAssignment_le_irregularSparse`,
  `eventually_le_integral_maxAssignment_irregularSparse`,
  `IrregularMultinomialAssignmentConjecture`,
  `IrregularMultinomialAssignmentConjecture.sandwich_bounds`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

namespace Papers.arxiv_2209_05028

/-! ### Rather sparse regime (Theorem 7) and irregular sparse regime -/

section RatherSparseRegime

private def cellMeanSparse (m : ℕ → ℕ) (n : ℕ) : ℝ := (m n : ℝ) * (matrixCellProb n : ℝ)

/-- **Unique sparse exponent order (`\eqref{bounds_a}`)**: for every regular exponent
$a \in (0, 1) \setminus \{1 / k : k \in \mathbb{N}\}$, there exists a unique positive integer $k$
such that $\frac{1}{k + 1} < a < \frac{1}{k}$. -/
theorem existsUnique_sparseOrder {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hreg : ∀ k : ℕ, a ≠ 1 / (k : ℝ)) :
    ∃! k : ℕ, 0 < k ∧ 1 / ((k : ℝ) + 1) < a ∧ a < 1 / (k : ℝ) := by
  obtain ⟨ha0, ha1⟩ := ha
  refine ⟨⌊1 / a⌋₊, ?_, ?_⟩
  · have h1_le : (1 : ℝ) ≤ 1 / a := (one_le_div ha0).mpr ha1.le
    have hk_pos : 0 < ⌊1 / a⌋₊ := Nat.floor_pos.mpr h1_le
    have hkr_pos : (0 : ℝ) < (⌊1 / a⌋₊ : ℝ) := Nat.cast_pos.mpr hk_pos
    have hle : (⌊1 / a⌋₊ : ℝ) ≤ 1 / a := Nat.floor_le (by positivity)
    have hlt_sup : 1 / a < (⌊1 / a⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (1 / a)
    have hne : (⌊1 / a⌋₊ : ℝ) ≠ 1 / a := fun h ↦ hreg ⌊1 / a⌋₊ (by
      have : a = ((⌊1 / a⌋₊ : ℝ))⁻¹ := by rw [h, one_div, inv_inv]
      simpa [one_div] using this)
    have hlt : (⌊1 / a⌋₊ : ℝ) < 1 / a := lt_of_le_of_ne hle hne
    refine ⟨hk_pos, ?_, ?_⟩
    · rw [div_lt_iff₀ (by positivity)]
      have h1 := (div_lt_iff₀ ha0).mp hlt_sup; linarith [mul_comm a ((⌊1 / a⌋₊ : ℝ) + 1)]
    · rw [lt_div_iff₀ hkr_pos]
      have h1 := (lt_div_iff₀ ha0).mp hlt; linarith [mul_comm a (⌊1 / a⌋₊ : ℝ)]
  · rintro k' ⟨hk', hlo, hhi⟩
    have hk'r : (0 : ℝ) < (k' : ℝ) := Nat.cast_pos.mpr hk'
    have hle : (k' : ℝ) ≤ 1 / a := by
      have h1 := (lt_div_iff₀ hk'r).mp hhi
      exact (le_div_iff₀ ha0).mpr (by linarith [mul_comm a (k' : ℝ)])
    have hlt : 1 / a < (k' : ℝ) + 1 := by
      have h1 := (div_lt_iff₀ (by positivity : 0 < (k' : ℝ) + 1)).mp hlo
      exact (div_lt_iff₀ ha0).mpr (by linarith [mul_comm a ((k' : ℝ) + 1)])
    exact ((Nat.floor_eq_iff (by positivity)).mpr ⟨hle, hlt⟩).symm

private lemma binomial_real_singleton_le_pow_div_factorial (m l : ℕ) (p : unitInterval) :
    Bin(m, p).real {l} ≤ ((m : ℝ) * (p : ℝ)) ^ l / (l.factorial : ℝ) := by
  by_cases hlm : l ≤ m
  · rw [binomial_real_singleton, Nat.choose_eq_descFactorial_div_factorial,
      Nat.cast_div (Nat.factorial_dvd_descFactorial m l)
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l))]
    have hp0 : 0 ≤ (p : ℝ) := p.2.1; have hp1 : (p : ℝ) ≤ 1 := p.2.2
    have h1p : (1 - (p : ℝ)) ^ (m - l) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hdesc : ((m.descFactorial l : ℕ) : ℝ) ≤ (m : ℝ) ^ l := by
      exact_mod_cast Nat.descFactorial_le_pow m l
    calc ((m.descFactorial l : ℕ) : ℝ) / (l.factorial : ℝ) * (p : ℝ) ^ l *
          (1 - (p : ℝ)) ^ (m - l)
        ≤ ((m.descFactorial l : ℕ) : ℝ) / (l.factorial : ℝ) * (p : ℝ) ^ l * 1 :=
          mul_le_mul_of_nonneg_left h1p (by positivity)
      _ ≤ (m : ℝ) ^ l / (l.factorial : ℝ) * (p : ℝ) ^ l * 1 := by gcongr
      _ = ((m : ℝ) * (p : ℝ)) ^ l / (l.factorial : ℝ) := by rw [mul_pow]; ring
  · rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt (Nat.not_le.mp hlm)]
    simp only [Nat.cast_zero, zero_mul]
    exact div_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) p.2.1) l) (Nat.cast_nonneg _)

private lemma integral_binomial_gt_le_pow_mul_exp (m k : ℕ) (p : unitInterval) :
    ∫ x : ℕ, ({z : ℕ | k < z} : Set ℕ).indicator (fun z ↦ (z : ℝ)) x ∂Bin(m, p) ≤
      ((m : ℝ) * (p : ℝ)) ^ (k + 1) * Real.exp ((m : ℝ) * (p : ℝ)) := by
  let f : ℕ → ℝ := ({z : ℕ | k < z} : Set ℕ).indicator (fun z ↦ (z : ℝ))
  have hae : ∀ᵐ x ∂Bin(m, p),
      f x = ∑ l ∈ Finset.range (m + 1), ({l} : Set ℕ).indicator f x := by
    filter_upwards [ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(m, p)))] with x hx
    symm; rw [Finset.sum_eq_single x]
    · simp
    · intro l _ hne; simp [hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hx)))
  have hint_eq : ∫ x : ℕ, f x ∂Bin(m, p) =
      ∑ l ∈ Finset.range (m + 1), Bin(m, p).real {l} * f l := by
    rw [integral_congr_ae hae,
      integral_finsetSum (Finset.range (m + 1)) fun l _ ↦
        Integrable.indicator (integrable_binomial _) (measurableSet_singleton l)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hcong : ∫ x in ({l} : Set ℕ), f x ∂Bin(m, p) = ∫ _x in ({l} : Set ℕ), f l ∂Bin(m, p) :=
      setIntegral_congr_fun (measurableSet_singleton l)
        fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]
    rw [integral_indicator (measurableSet_singleton l), hcong, setIntegral_const, smul_eq_mul,
      mul_comm]
  rw [hint_eq]
  have hmp_nn : 0 ≤ (m : ℝ) * (p : ℝ) := mul_nonneg (Nat.cast_nonneg _) p.2.1
  by_cases hkm : k + 1 ≤ m
  · have hsplit : Finset.range (m + 1) = Finset.range (k + 1) ∪ Finset.Icc (k + 1) m := by
      ext l; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun l hl1 hl2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Icc] at hl1 hl2; omega)]
    have hhead : ∑ l ∈ Finset.range (k + 1), Bin(m, p).real {l} * f l = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      have hnot : l ∉ ({z : ℕ | k < z} : Set ℕ) := by
        simp only [Finset.mem_range] at hl; simp; omega
      simp [f, Set.indicator_of_notMem hnot]
    rw [hhead, zero_add]
    have hterm (l : ℕ) (hl : l ∈ Finset.Icc (k + 1) m) :
        Bin(m, p).real {l} * f l ≤
          ((m : ℝ) * (p : ℝ)) ^ (k + 1) *
            (((m : ℝ) * (p : ℝ)) ^ (l - (k + 1)) / ((l - (k + 1)).factorial : ℝ)) := by
      have hl1 : k + 1 ≤ l := (Finset.mem_Icc.mp hl).1
      rw [show f l = (l : ℝ) from Set.indicator_of_mem (by simp; omega) _]
      have hbin := binomial_real_singleton_le_pow_div_factorial m l p
      have hl_eq : l = (l - 1) + 1 := by omega
      have hfact_eq : (l.factorial : ℝ) = (l : ℝ) * ((l - 1).factorial : ℝ) := by
        conv_lhs => rw [hl_eq, Nat.factorial_succ, Nat.cast_mul, ← hl_eq]
      have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
      have hpow_eq : ((m : ℝ) * (p : ℝ)) ^ l =
          ((m : ℝ) * (p : ℝ)) ^ (k + 1) * ((m : ℝ) * (p : ℝ)) ^ (l - (k + 1)) := by
        rw [← pow_add, show k + 1 + (l - (k + 1)) = l by omega]
      have hfact_le : (((l - (k + 1)).factorial : ℝ)) ≤ ((l - 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega : l - (k + 1) ≤ l - 1)
      calc Bin(m, p).real {l} * (l : ℝ)
          ≤ (((m : ℝ) * (p : ℝ)) ^ l / (l.factorial : ℝ)) * (l : ℝ) :=
            mul_le_mul_of_nonneg_right hbin hl_pos.le
        _ = ((m : ℝ) * (p : ℝ)) ^ l / ((l - 1).factorial : ℝ) := by
            rw [hfact_eq]; field_simp [hl_pos.ne']
        _ = ((m : ℝ) * (p : ℝ)) ^ (k + 1) *
              (((m : ℝ) * (p : ℝ)) ^ (l - (k + 1)) / ((l - 1).factorial : ℝ)) := by
            rw [hpow_eq, mul_div_assoc]
        _ ≤ ((m : ℝ) * (p : ℝ)) ^ (k + 1) *
              (((m : ℝ) * (p : ℝ)) ^ (l - (k + 1)) / ((l - (k + 1)).factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (pow_nonneg hmp_nn _) (by positivity) hfact_le)
              (pow_nonneg hmp_nn _)
    calc ∑ l ∈ Finset.Icc (k + 1) m, Bin(m, p).real {l} * f l
        ≤ ∑ l ∈ Finset.Icc (k + 1) m,
            ((m : ℝ) * (p : ℝ)) ^ (k + 1) *
              (((m : ℝ) * (p : ℝ)) ^ (l - (k + 1)) / ((l - (k + 1)).factorial : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = ((m : ℝ) * (p : ℝ)) ^ (k + 1) *
            ∑ q ∈ Finset.range (m - k),
              ((m : ℝ) * (p : ℝ)) ^ q / (q.factorial : ℝ) := by
          rw [← Finset.mul_sum]; congr 1
          refine Finset.sum_nbij' (fun l ↦ l - (k + 1)) (fun q ↦ q + (k + 1))
            (fun l hl ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hl; omega))
            (fun q hq ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hq; omega⟩)
            (fun l hl ↦ by have := Finset.mem_Icc.mp hl; omega)
            (fun _ _ ↦ by omega) (fun _ _ ↦ rfl)
      _ ≤ ((m : ℝ) * (p : ℝ)) ^ (k + 1) * Real.exp ((m : ℝ) * (p : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hmp_nn (m - k))
            (pow_nonneg hmp_nn _)
  · have hzero : ∑ l ∈ Finset.range (m + 1), Bin(m, p).real {l} * f l = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      have hnot : l ∉ ({z : ℕ | k < z} : Set ℕ) := by
        simp only [Finset.mem_range] at hl; simp; omega
      simp [f, Set.indicator_of_notMem hnot]
    rw [hzero]; exact mul_nonneg (pow_nonneg hmp_nn _) (Real.exp_pos _).le

private lemma integral_prefixSup_le_add_pow_mul_exp (m k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ X, (prefixSup n n X : ℝ) ∂multinomialMatrixMeasure m n ≤
      (k : ℝ) + (n : ℝ) * ((m : ℝ) * (matrixCellProb n : ℝ)) ^ (k + 1) *
        Real.exp ((m : ℝ) * (matrixCellProb n : ℝ)) := by
  let ind : ℕ → ℝ := ({z : ℕ | k < z} : Set ℕ).indicator (fun z ↦ (z : ℝ))
  have hpt (X : Fin n → Fin n → ℕ) :
      (prefixSup n n X : ℝ) ≤ (k : ℝ) + ∑ j : Fin n, ind (X ⟨0, hn⟩ j) := by
    by_cases hle : prefixSup n n X ≤ k
    · exact (Nat.cast_le.mpr hle).trans (le_add_of_nonneg_right
        (Finset.sum_nonneg fun j _ ↦ show (0 : ℝ) ≤ ind (X ⟨0, hn⟩ j) from
          Set.indicator_nonneg (fun z _ ↦ Nat.cast_nonneg z) _))
    · push Not at hle
      rw [prefixSup_eq_sup' hn le_rfl] at hle ⊢
      obtain ⟨j₀, _, hj₀_eq⟩ :=
        Finset.exists_mem_eq_sup' (rowPrefixFinset_nonempty hn le_rfl) (fun j ↦ X ⟨0, hn⟩ j)
      rw [hj₀_eq] at hle ⊢
      have hsingle : (X ⟨0, hn⟩ j₀ : ℝ) ≤ ∑ j : Fin n, ind (X ⟨0, hn⟩ j) := by
        have hind_eq : ind (X ⟨0, hn⟩ j₀) = (X ⟨0, hn⟩ j₀ : ℝ) :=
          Set.indicator_of_mem (s := ({z : ℕ | k < z} : Set ℕ)) hle _
        rw [← hind_eq]
        exact Finset.single_le_sum
          (fun j _ ↦ show (0 : ℝ) ≤ ind (X ⟨0, hn⟩ j) from
            Set.indicator_nonneg (fun z _ ↦ Nat.cast_nonneg z) _)
          (Finset.mem_univ j₀)
      have hle' : (k : ℝ) ≤ (X ⟨0, hn⟩ j₀ : ℝ) := Nat.cast_le.mpr hle.le
      linarith
  have hterm (j : Fin n) :
      ∫ X, ind (X ⟨0, hn⟩ j) ∂multinomialMatrixMeasure m n ≤
        ((m : ℝ) * (matrixCellProb n : ℝ)) ^ (k + 1) *
          Real.exp ((m : ℝ) * (matrixCellProb n : ℝ)) := by
    have hcomp := (hasLaw_eval_multinomialMatrixMeasure m ⟨0, hn⟩ j).integral_comp
      (Measurable.of_discrete : Measurable ind).aestronglyMeasurable
    change ∫ X, (ind ∘ fun X ↦ X ⟨0, hn⟩ j) X ∂multinomialMatrixMeasure m n ≤ _
    rw [hcomp]; exact integral_binomial_gt_le_pow_mul_exp m k (matrixCellProb n)
  calc ∫ X, (prefixSup n n X : ℝ) ∂multinomialMatrixMeasure m n
      ≤ ∫ X, ((k : ℝ) + ∑ j : Fin n, ind (X ⟨0, hn⟩ j)) ∂multinomialMatrixMeasure m n :=
        integral_mono (integrable_multinomialMatrixMeasure m n _)
          (integrable_multinomialMatrixMeasure m n _) hpt
    _ = (k : ℝ) + ∑ j : Fin n, ∫ X, ind (X ⟨0, hn⟩ j) ∂multinomialMatrixMeasure m n := by
        rw [integral_add (integrable_const _) (integrable_multinomialMatrixMeasure m n _),
          integral_const,
          integral_finsetSum Finset.univ fun _ _ ↦ integrable_multinomialMatrixMeasure m n _]
        simp
    _ ≤ (k : ℝ) + ∑ _j : Fin n,
          (((m : ℝ) * (matrixCellProb n : ℝ)) ^ (k + 1) *
            Real.exp ((m : ℝ) * (matrixCellProb n : ℝ))) :=
        add_le_add_right (Finset.sum_le_sum fun j _ ↦ hterm j) _
    _ = (k : ℝ) + (n : ℝ) * ((m : ℝ) * (matrixCellProb n : ℝ)) ^ (k + 1) *
          Real.exp ((m : ℝ) * (matrixCellProb n : ℝ)) := by simp [mul_assoc]

private lemma tendsto_cellMeanSparse_zero_of_rpow {m : ℕ → ℕ} {c a : ℝ} (ha0 : 0 < a)
    (hm : Tendsto (fun n : ℕ ↦ cellMeanSparse m n / (c * (n : ℝ) ^ (-a))) atTop (𝓝 1)) :
    Tendsto (cellMeanSparse m) atTop (𝓝 0) := by
  have hrpow0 : Tendsto (fun n : ℕ ↦ c * (n : ℝ) ^ (-a)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_natCast_nhds_zero ha0).const_mul c
  have hprod : Tendsto (fun n : ℕ ↦
      (cellMeanSparse m n / (c * (n : ℝ) ^ (-a))) * (c * (n : ℝ) ^ (-a))) atTop (𝓝 0) := by
    simpa only [one_mul, mul_zero] using hm.mul hrpow0
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_order.mp hm).1 (1 / 2) (by norm_num)] with n hn hhalf
  have hne : c * (n : ℝ) ^ (-a) ≠ 0 := by intro h0; simp [h0] at hhalf; linarith
  exact div_mul_cancel₀ _ hne

private lemma eventually_integral_maxAssignment_le_add_mul_of_rpow {m : ℕ → ℕ} {c a : ℝ}
    (ha0 : 0 < a) {k : ℕ} (hlo : 1 / ((k : ℝ) + 1) < a)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) * (matrixCellProb n : ℝ) / (c * (n : ℝ) ^ (-a)))
      atTop (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ∫ X, maxAssignment X ∂multinomialMatrixMeasure (m n) n ≤ ((k : ℝ) + ε) * (n : ℝ) := by
  have hlam0 := tendsto_cellMeanSparse_zero_of_rpow ha0 hm
  have hexp1 : Tendsto (fun n : ℕ ↦ Real.exp (cellMeanSparse m n)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp hlam0
  have hratio_pow :
      Tendsto (fun n : ℕ ↦ (cellMeanSparse m n / (c * (n : ℝ) ^ (-a))) ^ (k + 1)) atTop (𝓝 1) := by
    dsimp only [cellMeanSparse]; simpa only [one_pow] using hm.pow (k + 1)
  have hdecay :
      Tendsto (fun n : ℕ ↦ c ^ (k + 1) * (n : ℝ) ^ (1 - a * ((k : ℝ) + 1))) atTop (𝓝 0) := by
    have hlt0 : 0 < a * ((k : ℝ) + 1) - 1 := by
      have h1 := (div_lt_iff₀ (by positivity : 0 < (k : ℝ) + 1)).mp hlo; linarith
    simpa only [mul_zero, show -(a * ((k : ℝ) + 1) - 1) = 1 - a * ((k : ℝ) + 1) by ring] using
      (tendsto_rpow_neg_natCast_nhds_zero hlt0).const_mul (c ^ (k + 1))
  have herr0 :
      Tendsto (fun n : ℕ ↦
        (n : ℝ) * (cellMeanSparse m n) ^ (k + 1) * Real.exp (cellMeanSparse m n)) atTop (𝓝 0) := by
    have hprod : Tendsto (fun n : ℕ ↦
        (cellMeanSparse m n / (c * (n : ℝ) ^ (-a))) ^ (k + 1) *
          (c ^ (k + 1) * (n : ℝ) ^ (1 - a * ((k : ℝ) + 1))) * Real.exp (cellMeanSparse m n))
        atTop (𝓝 0) := by
      simpa only [one_mul, zero_mul] using (hratio_pow.mul hdecay).mul hexp1
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1,
      (tendsto_order.mp hm).1 (1 / 2) (by norm_num)] with n hn hhalf
    have hnr_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hne : c * (n : ℝ) ^ (-a) ≠ 0 := by intro h0; simp [h0] at hhalf; linarith
    have hc0 : c ^ (k + 1) ≠ 0 := pow_ne_zero _ (left_ne_zero_of_mul hne)
    have hn0 : (n : ℝ) ^ (-a * ((k : ℝ) + 1)) ≠ 0 := (Real.rpow_pos_of_pos hnr_pos _).ne'
    have h1 : (cellMeanSparse m n / (c * (n : ℝ) ^ (-a))) ^ (k + 1) *
        (c ^ (k + 1) * (n : ℝ) ^ (1 - a * ((k : ℝ) + 1))) =
        (n : ℝ) * (cellMeanSparse m n) ^ (k + 1) := by
      rw [div_pow, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-a)) (k + 1),
        ← Real.rpow_mul hnr_pos.le, Nat.cast_add, Nat.cast_one,
        show (n : ℝ) ^ (1 - a * ((k : ℝ) + 1)) = (n : ℝ) * (n : ℝ) ^ (-a * ((k : ℝ) + 1)) by
          rw [sub_eq_add_neg, Real.rpow_add hnr_pos, Real.rpow_one, neg_mul]]
      field_simp [hc0, hn0]
    rw [h1]
  filter_upwards [eventually_ge_atTop 1, (tendsto_order.mp herr0).2 ε hε] with n hn herr
  have hnr_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  calc ∫ X, maxAssignment X ∂multinomialMatrixMeasure (m n) n
      ≤ (n : ℝ) * ∫ X, (prefixSup n n X : ℝ) ∂multinomialMatrixMeasure (m n) n :=
        integral_maxAssignment_le_mul_integral_prefixSup (m n) hn
    _ ≤ (n : ℝ) * ((k : ℝ) +
          (n : ℝ) * (cellMeanSparse m n) ^ (k + 1) * Real.exp (cellMeanSparse m n)) :=
        mul_le_mul_of_nonneg_left (integral_prefixSup_le_add_pow_mul_exp (m n) k hn) hnr_pos.le
    _ ≤ (n : ℝ) * ((k : ℝ) + ε) := mul_le_mul_of_nonneg_left (by linarith) hnr_pos.le
    _ = ((k : ℝ) + ε) * (n : ℝ) := by ring

private lemma tendsto_binomial_poisson_params_of_rpow {m : ℕ → ℕ} {c a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hc : 0 < c) (k : ℕ)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) * (matrixCellProb n : ℝ) / (c * (n : ℝ) ^ (-a)))
      atTop (𝓝 1)) :
    Tendsto (fun n : ℕ ↦ (matrixCellProb n : ℝ) ^ 2 * (m n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (matrixCellProb n : ℝ) * (k : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ ((k : ℝ) ^ 2) / (m n : ℝ)) atTop (𝓝 0) := by
  refine ⟨?_, ?_, ?_⟩
  · have hrpow : Tendsto (fun n : ℕ ↦ c * (n : ℝ) ^ (-a - 2)) atTop (𝓝 0) := by
      simpa only [mul_zero, show -(a + 2) = -a - 2 by ring] using
        (tendsto_rpow_neg_natCast_nhds_zero (by linarith : 0 < a + 2)).const_mul c
    have hprod : Tendsto (fun n : ℕ ↦
        (cellMeanSparse m n / (c * (n : ℝ) ^ (-a))) * (c * (n : ℝ) ^ (-a - 2))) atTop (𝓝 0) := by
      dsimp only [cellMeanSparse]; simpa only [one_mul, mul_zero] using hm.mul hrpow
    refine hprod.congr' ?_; filter_upwards [eventually_ge_atTop 1] with n hn
    have hnr_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hna0 : (n : ℝ) ^ (-a) ≠ 0 := (Real.rpow_pos_of_pos hnr_pos _).ne'
    have hrpow_split : (n : ℝ) ^ (-a - 2) = (n : ℝ) ^ (-a) * ((n : ℝ) ^ 2)⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hnr_pos, Real.rpow_neg hnr_pos.le,
        ← Real.rpow_natCast (n : ℝ) 2]; norm_num
    dsimp only [cellMeanSparse]; rw [coe_matrixCellProb_of_one_le hn, hrpow_split]
    field_simp [hc.ne', hna0]
  · have hinv2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ * (k : ℝ)) atTop (𝓝 0) := by
      simpa only [sq, one_div, mul_inv_rev, zero_mul] using
        (tendsto_one_div_natCast_nhds_zero.mul tendsto_one_div_natCast_nhds_zero).mul_const (k : ℝ)
    refine hinv2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn; rw [coe_matrixCellProb_of_one_le hn]
  · have hinv_rpow :
        Tendsto (fun n : ℕ ↦ ((k : ℝ) ^ 2 / c) * (n : ℝ) ^ (-(2 - a))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_rpow_neg_natCast_nhds_zero (by linarith : 0 < 2 - a)).const_mul ((k : ℝ) ^ 2 / c)
    have hquot : Tendsto (fun n : ℕ ↦ (((k : ℝ) ^ 2 / c) * (n : ℝ) ^ (-(2 - a))) /
        ((m n : ℝ) * (matrixCellProb n : ℝ) / (c * (n : ℝ) ^ (-a)))) atTop (𝓝 0) := by
      have h0 := hinv_rpow.div hm one_ne_zero; rw [zero_div] at h0; exact h0
    refine hquot.congr' ?_
    filter_upwards [eventually_ge_atTop 1,
      (tendsto_order.mp hm).1 (1 / 2) (by norm_num)] with n hn hhalf
    have hnr_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hna0 : (n : ℝ) ^ (-a) ≠ 0 := (Real.rpow_pos_of_pos hnr_pos _).ne'
    have hcn_pos : 0 < c * (n : ℝ) ^ (-a) := mul_pos hc (Real.rpow_pos_of_pos hnr_pos _)
    have hlam_pos : 0 < cellMeanSparse m n := (div_pos_iff_of_pos_right hcn_pos).mp
      (by linarith [show (1 / 2 : ℝ) < cellMeanSparse m n / (c * (n : ℝ) ^ (-a)) from hhalf])
    have hm0 : (m n : ℝ) ≠ 0 := by intro h0; simp [cellMeanSparse, h0] at hlam_pos
    have hrpow_prod : (n : ℝ) ^ (-(2 - a)) * (n : ℝ) ^ (-a) = ((n : ℝ) ^ 2)⁻¹ := by
      rw [← Real.rpow_add hnr_pos, show -(2 - a) + -a = (-2 : ℝ) by ring,
        Real.rpow_neg hnr_pos.le, ← Real.rpow_natCast (n : ℝ) 2]; norm_num
    rw [coe_matrixCellProb_of_one_le hn]
    calc ((k : ℝ) ^ 2 / c) * (n : ℝ) ^ (-(2 - a)) /
          ((m n : ℝ) * ((n : ℝ) ^ 2)⁻¹ / (c * (n : ℝ) ^ (-a)))
        = ((k : ℝ) ^ 2 * ((n : ℝ) ^ (-(2 - a)) * (n : ℝ) ^ (-a))) /
            ((m n : ℝ) * ((n : ℝ) ^ 2)⁻¹) := by field_simp [hc.ne', hna0, hm0]
      _ = ((k : ℝ) ^ 2 * ((n : ℝ) ^ 2)⁻¹) / ((m n : ℝ) * ((n : ℝ) ^ 2)⁻¹) := by rw [hrpow_prod]
      _ = (k : ℝ) ^ 2 / (m n : ℝ) := by field_simp [hm0]

private lemma eventually_sub_mul_le_integral_maxAssignment_of_rpow {m : ℕ → ℕ} {c a : ℝ}
    (ha0 : 0 < a) (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k) (hhi : a < 1 / (k : ℝ))
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) * (matrixCellProb n : ℝ) / (c * (n : ℝ) ^ (-a)))
      atTop (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((k : ℝ) - ε) * (n : ℝ) ≤ ∫ X, maxAssignment X ∂multinomialMatrixMeasure (m n) n := by
  have hkr_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have ha1 : a < 1 := hhi.trans_le ((div_le_one hkr_pos).mpr (by exact_mod_cast hk))
  have hak_lt1 : a * (k : ℝ) < 1 := (lt_div_iff₀ hkr_pos).mp hhi
  let δ : ℝ := min (ε / (2 * (k : ℝ))) (1 / 2)
  have hδ : 0 < δ := lt_min (div_pos hε (by positivity)) (by norm_num)
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let v : ℕ → ℕ := fun n ↦ ⌊δ * (n : ℝ)⌋₊
  have hv_all := eventually_floor_mul_bounds_four hδ hδ_lt1
  obtain ⟨hp2m, hpk, hk2m⟩ := tendsto_binomial_poisson_params_of_rpow ha0 ha1 hc k hm
  have hev_lam_pos : ∀ᶠ n : ℕ in atTop, 0 < cellMeanSparse m n := by
    filter_upwards [eventually_ge_atTop 1,
      (tendsto_order.mp hm).1 (1 / 2) (by norm_num)] with n hn hhalf
    have hnr_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hcn_pos : 0 < c * (n : ℝ) ^ (-a) := mul_pos hc (Real.rpow_pos_of_pos hnr_pos _)
    exact (div_pos_iff_of_pos_right hcn_pos).mp
      (by linarith [show (1 / 2 : ℝ) < cellMeanSparse m n / (c * (n : ℝ) ^ (-a)) from hhalf])
  have hpois_equiv := tendsto_binomial_real_singleton_div_poissonPmf hp2m hpk hk2m
    (hev_lam_pos.mono fun _ h ↦ Or.inl h)
  have hexp_neg1 : Tendsto (fun n : ℕ ↦ Real.exp (-cellMeanSparse m n)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, neg_zero, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp (tendsto_cellMeanSparse_zero_of_rpow ha0 hm).neg
  have hbin_ratio : Tendsto (fun n : ℕ ↦ Bin(m n, matrixCellProb n).real {k} /
        ((c ^ k / (k.factorial : ℝ)) * (n : ℝ) ^ (-a * (k : ℝ)))) atTop (𝓝 1) := by
    have hprod : Tendsto (fun n : ℕ ↦
        (Bin(m n, matrixCellProb n).real {k} /
            poissonPmf ((m n : ℝ) * (matrixCellProb n : ℝ)) k) *
          Real.exp (-cellMeanSparse m n) *
          ((m n : ℝ) * (matrixCellProb n : ℝ) / (c * (n : ℝ) ^ (-a))) ^ k) atTop (𝓝 1) := by
      simpa only [Pi.mul_apply, Pi.pow_apply, one_mul, one_pow] using
        (hpois_equiv.mul hexp_neg1).mul (hm.pow k)
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hev_lam_pos,
      (tendsto_order.mp hm).1 (1 / 2) (by norm_num)] with n hn hlam_pos hhalf
    have hnr_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hne : c * (n : ℝ) ^ (-a) ≠ 0 := by intro h0; simp [h0] at hhalf; linarith
    have hfact0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    dsimp only [cellMeanSparse] at hlam_pos ⊢
    rw [poissonPmf_def, show (n : ℝ) ^ (-a * (k : ℝ)) = ((n : ℝ) ^ (-a)) ^ k by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (-a)) k, ← Real.rpow_mul hnr_pos.le], div_pow,
      mul_pow c ((n : ℝ) ^ (-a)) k]
    field_simp [(Real.exp_pos _).ne', hfact0, pow_ne_zero k hne, (pow_pos hlam_pos k).ne']
  have hprod_top : Tendsto (fun n : ℕ ↦
      (v n : ℝ) * Bin(m n, matrixCellProb n).real (Set.Ici k)) atTop atTop := by
    let c₁ : ℝ := (δ / 2) * ((1 / 2) * (c ^ k / (k.factorial : ℝ)))
    have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
    have hlow_rpow : Tendsto (fun n : ℕ ↦ c₁ * (n : ℝ) ^ (1 - a * (k : ℝ))) atTop atTop :=
      (tendsto_rpow_pos_natCast_atTop (by linarith : 0 < 1 - a * (k : ℝ))).const_mul_atTop hc₁
    refine tendsto_atTop_mono' atTop ?_ hlow_rpow
    filter_upwards [eventually_ge_atTop 1, hv_all,
      (tendsto_order.mp hbin_ratio).1 (1 / 2) (by norm_num)] with n hn ⟨_, _, hv_lo, _⟩ hbin_lo
    have hnr_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hscale_pos : 0 < (c ^ k / (k.factorial : ℝ)) * (n : ℝ) ^ (-a * (k : ℝ)) := by
      have : 0 < (n : ℝ) ^ (-a * (k : ℝ)) := Real.rpow_pos_of_pos hnr_pos _; positivity
    have hbin_ge :
        (1 / 2) * ((c ^ k / (k.factorial : ℝ)) * (n : ℝ) ^ (-a * (k : ℝ))) ≤
          Bin(m n, matrixCellProb n).real (Set.Ici k) :=
      ((le_div_iff₀ hscale_pos).mp hbin_lo.le).trans
        (measureReal_mono (Set.singleton_subset_iff.mpr (Set.mem_Ici.mpr le_rfl)))
    calc c₁ * (n : ℝ) ^ (1 - a * (k : ℝ))
        = ((δ / 2) * (n : ℝ)) *
            ((1 / 2) * ((c ^ k / (k.factorial : ℝ)) * (n : ℝ) ^ (-a * (k : ℝ)))) := by
          dsimp [c₁]; rw [sub_eq_add_neg, Real.rpow_add hnr_pos, Real.rpow_one]; ring
      _ ≤ (v n : ℝ) * Bin(m n, matrixCellProb n).real (Set.Ici k) :=
          mul_le_mul hv_lo hbin_ge (by positivity) (Nat.cast_nonneg _)
  have hexp_zero : Tendsto (fun n : ℕ ↦
      Real.exp (-(v n : ℝ) * Bin(m n, matrixCellProb n).real (Set.Ici k))) atTop (𝓝 0) := by
    have hneg : Tendsto (fun n : ℕ ↦
        -(v n : ℝ) * Bin(m n, matrixCellProb n).real (Set.Ici k)) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp hprod_top).congr fun n ↦ by dsimp [Function.comp_def]; ring
    simpa only [Function.comp_def] using Real.tendsto_exp_atBot.comp hneg
  filter_upwards [eventually_ge_atTop 1, hv_all,
    (tendsto_order.mp hexp_zero).2 (ε / (2 * (k : ℝ))) (by positivity)]
    with n hn ⟨hv1, hvn, _, hnv_ge⟩ hexp_lt
  have hnr_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have huniv_v : (Finset.univ : Finset (Fin (v n))).Nonempty :=
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hv1⟩, Finset.mem_univ _⟩
  let Y : Fin (v n) → (Fin n → Fin n → ℕ) → ℕ := fun j X ↦ X ⟨0, hn⟩ (Fin.castLE hvn j)
  have hna : IsNegAssociated Y (multinomialMatrixMeasure (m n) n) :=
    IsNegAssociated.reindex (isNegAssociated_row_multinomialMatrixMeasure (m n) ⟨0, hn⟩)
      (Fin.castLE_injective hvn)
  have hlaw (j : Fin (v n)) :
      HasLaw (Y j) Bin(m n, matrixCellProb n) (multinomialMatrixMeasure (m n) n) :=
    hasLaw_eval_multinomialMatrixMeasure (m n) ⟨0, hn⟩ (Fin.castLE hvn j)
  have hlow := le_integral_sup_of_isNegAssociated_binomial huniv_v hna hlaw
    (Nat.cast_nonneg k) le_rfl
  have hlow' :
      (k : ℝ) * (1 - Real.exp (-(v n : ℝ) * Bin(m n, matrixCellProb n).real (Set.Ici k))) ≤
        ∫ X, (prefixSup n (v n) X : ℝ) ∂multinomialMatrixMeasure (m n) n :=
    hlow.trans_eq (integral_congr_ae (Eventually.of_forall fun X ↦
      sup'_castLE_eq_prefixSup hv1 hvn huniv_v X))
  have hpref_ge : (k : ℝ) - ε / 2 ≤
      ∫ X, (prefixSup n (v n) X : ℝ) ∂multinomialMatrixMeasure (m n) n := by
    have h1 : (k : ℝ) * (1 - ε / (2 * (k : ℝ))) ≤
        (k : ℝ) * (1 - Real.exp (-(v n : ℝ) * Bin(m n, matrixCellProb n).real (Set.Ici k))) :=
      mul_le_mul_of_nonneg_left (by linarith) hkr_pos.le
    have h2 : (k : ℝ) * (1 - ε / (2 * (k : ℝ))) = (k : ℝ) - ε / 2 := by field_simp [hkr_pos.ne']
    linarith
  have hδ_le : δ ≤ ε / (2 * (k : ℝ)) := min_le_left _ _
  have hcoef : (k : ℝ) - ε ≤ (1 - δ) * ((k : ℝ) - ε / 2) := by
    have hdk : δ * (k : ℝ) ≤ ε / 2 := by
      linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))).mp hδ_le]
    nlinarith
  calc ((k : ℝ) - ε) * (n : ℝ)
      ≤ ((1 - δ) * ((k : ℝ) - ε / 2)) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hcoef hnr_pos.le
    _ = ((1 - δ) * (n : ℝ)) * ((k : ℝ) - ε / 2) := by ring
    _ ≤ ((n - v n + 1 : ℕ) : ℝ) *
          (∫ X, (prefixSup n (v n) X : ℝ) ∂multinomialMatrixMeasure (m n) n) := by
        by_cases hk_eps : 0 ≤ (k : ℝ) - ε / 2
        · exact mul_le_mul hnv_ge hpref_ge hk_eps (Nat.cast_nonneg _)
        · push Not at hk_eps
          exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) hnr_pos.le)
            hk_eps.le).trans (mul_nonneg (Nat.cast_nonneg _)
              (integral_nonneg fun _ ↦ Nat.cast_nonneg _))
    _ ≤ ∫ X, maxAssignment X ∂multinomialMatrixMeasure (m n) n :=
        mul_integral_prefixSup_le_integral_maxAssignment (m n) hv1 hvn

/-- **Theorem 7** for `multinomialMatrixMeasure`: in the regular rather
sparse regime $m_n p_n \sim c n^{-a}$ with $c > 0$, $a \in (0, 1)$, and
$\frac{1}{k + 1} < a < \frac{1}{k}$ ($0 < k$),
$\lim_{n \to \infty} \frac{\mathbb{E}[\max_\sigma \sum_{i=1}^n X_{i, \sigma(i)}]}{k n} = 1$. -/
theorem tendsto_integral_maxAssignment_div_ratherSparse {m : ℕ → ℕ} {c a : ℝ}
    (hc : 0 < c) (ha : a ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} (hk : 0 < k)
    (hlo : 1 / ((k : ℝ) + 1) < a) (hhi : a < 1 / (k : ℝ))
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) * (matrixCellProb n : ℝ) / (c * (n : ℝ) ^ (-a)))
      atTop (𝓝 1)) :
    Tendsto (fun n : ℕ ↦
      (∫ X, maxAssignment X ∂multinomialMatrixMeasure (m n) n) / ((k : ℝ) * (n : ℝ)))
      atTop (𝓝 1) := by
  have hkr_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [Metric.tendsto_atTop]; intro ε hε
  let η : ℝ := ε * (k : ℝ) / 2
  have hη : 0 < η := by dsimp [η]; positivity
  have hev : ∀ᶠ n : ℕ in atTop,
      dist ((∫ X, maxAssignment X ∂multinomialMatrixMeasure (m n) n) / ((k : ℝ) * (n : ℝ))) 1 <
        ε := by
    filter_upwards [eventually_ge_atTop 1,
      eventually_integral_maxAssignment_le_add_mul_of_rpow ha.1 hlo hm hη,
      eventually_sub_mul_le_integral_maxAssignment_of_rpow ha.1 hc hk hhi hm hη]
      with n hn hub hlb
    have hnr_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hkn_pos : 0 < (k : ℝ) * (n : ℝ) := mul_pos hkr_pos hnr_pos
    rw [Real.dist_eq, abs_lt]
    refine ⟨?_, ?_⟩
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hkn_pos]
      have h1 : (1 - ε) * ((k : ℝ) * (n : ℝ)) = ((k : ℝ) - ε * (k : ℝ)) * (n : ℝ) := by ring
      have h2 : ε * (k : ℝ) / 2 < ε * (k : ℝ) := by linarith [show 0 < ε * (k : ℝ) by positivity]
      dsimp [η] at hlb; nlinarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hkn_pos]
      have h1 : (1 + ε) * ((k : ℝ) * (n : ℝ)) = ((k : ℝ) + ε * (k : ℝ)) * (n : ℝ) := by ring
      have h2 : ε * (k : ℝ) / 2 < ε * (k : ℝ) := by linarith [show 0 < ε * (k : ℝ) by positivity]
      dsimp [η] at hub; nlinarith
  exact eventually_atTop.mp hev

/-- **Theorem 7** for general random matrices `X n` satisfying
`HasMultinomialMatrixLaw (m n) n (X n) (P n)`. -/
theorem HasMultinomialMatrixLaw.tendsto_integral_maxAssignment_div_ratherSparse {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X : ∀ n, Ω n → Fin n → Fin n → ℕ} {m : ℕ → ℕ} {c a : ℝ}
    (hX : ∀ n, HasMultinomialMatrixLaw (m n) n (X n) (P n))
    (hc : 0 < c) (ha : a ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} (hk : 0 < k)
    (hlo : 1 / ((k : ℝ) + 1) < a) (hhi : a < 1 / (k : ℝ))
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) * (matrixCellProb n : ℝ) / (c * (n : ℝ) ^ (-a)))
      atTop (𝓝 1)) :
    Tendsto (fun n : ℕ ↦
      (∫ ω, maxAssignment (X n ω) ∂P n) / ((k : ℝ) * (n : ℝ))) atTop (𝓝 1) :=
  (Papers.arxiv_2209_05028.tendsto_integral_maxAssignment_div_ratherSparse
    hc ha hk hlo hhi hm).congr fun n ↦ by rw [(hX n).integral_eq maxAssignment]

/-- **Irregular sparse regime upper bound ($a = 1 / k$, $k \ge 2$)**: when
$m_n p_n \sim c n^{-1/k}$ with $c > 0$ and $k \ge 2$, for every $\varepsilon > 0$, eventually
$\mathbb{E}[\max_\sigma \sum_{i=1}^n X_{i, \sigma(i)}] \le (k + \varepsilon) n$. -/
theorem eventually_integral_maxAssignment_le_irregularSparse {m : ℕ → ℕ} {c : ℝ}
    {k : ℕ} (hk : 2 ≤ k)
    (hm : Tendsto (fun n : ℕ ↦
      (m n : ℝ) * (matrixCellProb n : ℝ) / (c * (n : ℝ) ^ (-(1 / (k : ℝ))))) atTop (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ∫ X, maxAssignment X ∂multinomialMatrixMeasure (m n) n ≤ ((k : ℝ) + ε) * (n : ℝ) := by
  have hkr_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  exact eventually_integral_maxAssignment_le_add_mul_of_rpow (by positivity)
    (one_div_lt_one_div_of_lt hkr_pos (by linarith)) hm hε

/-- **Irregular sparse regime lower bound ($a = 1 / k$, $k \ge 2$)**: when
$m_n p_n \sim c n^{-1/k}$ with $c > 0$ and $k \ge 2$, for every $\varepsilon > 0$, eventually
$((k - 1) - \varepsilon) n \le \mathbb{E}[\max_\sigma \sum_{i=1}^n X_{i, \sigma(i)}]$. -/
theorem eventually_le_integral_maxAssignment_irregularSparse {m : ℕ → ℕ} {c : ℝ}
    (hc : 0 < c) {k : ℕ} (hk : 2 ≤ k)
    (hm : Tendsto (fun n : ℕ ↦
      (m n : ℝ) * (matrixCellProb n : ℝ) / (c * (n : ℝ) ^ (-(1 / (k : ℝ))))) atTop (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((k : ℝ) - 1 - ε) * (n : ℝ) ≤ ∫ X, maxAssignment X ∂multinomialMatrixMeasure (m n) n := by
  have hk1_pos : 1 ≤ k - 1 := by omega
  have hkr : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hhi : 1 / (k : ℝ) < 1 / ((k - 1 : ℕ) : ℝ) := by
    rw [hk_cast]; exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have hlow := eventually_sub_mul_le_integral_maxAssignment_of_rpow (by positivity) hc
    hk1_pos hhi hm hε
  refine hlow.mono fun n hn ↦ ?_; rwa [hk_cast] at hn

/-- **Irregular sparse regime scaling conjecture** (`main.tex`,
Section 1.1, lines 299–303): for every integer $k \ge 2$ and every $c > 0$, there exists
$\kappa \in [0, 1]$ (depending on $k$ and $c$) such that whenever
$m_n p_n \sim c n^{-1/k}$,
$\lim_{n \to \infty} \mathbb{E}[\max_\sigma \sum_{i=1}^n X_{i, \sigma(i)}] / ((k - \kappa) n) = 1$.
-/
def IrregularMultinomialAssignmentConjecture : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (c : ℝ), 0 < c →
    ∃ κ ∈ Set.Icc (0 : ℝ) 1, ∀ (m : ℕ → ℕ),
      Tendsto (fun n : ℕ ↦
        (m n : ℝ) * (matrixCellProb n : ℝ) / (c * (n : ℝ) ^ (-(1 / (k : ℝ))))) atTop (𝓝 1) →
      Tendsto (fun n : ℕ ↦
        (∫ X, maxAssignment X ∂multinomialMatrixMeasure (m n) n) /
          (((k : ℝ) - κ) * (n : ℝ))) atTop (𝓝 1)

/-- Definitional unfolding of `IrregularMultinomialAssignmentConjecture`. -/
@[simp]
theorem irregularMultinomialAssignmentConjecture_def :
    IrregularMultinomialAssignmentConjecture =
      ∀ (k : ℕ), 2 ≤ k → ∀ (c : ℝ), 0 < c →
        ∃ κ ∈ Set.Icc (0 : ℝ) 1, ∀ (m : ℕ → ℕ),
          Tendsto (fun n : ℕ ↦
            (m n : ℝ) * (matrixCellProb n : ℝ) / (c * (n : ℝ) ^ (-(1 / (k : ℝ))))) atTop (𝓝 1) →
          Tendsto (fun n : ℕ ↦
            (∫ X, maxAssignment X ∂multinomialMatrixMeasure (m n) n) /
              (((k : ℝ) - κ) * (n : ℝ))) atTop (𝓝 1) := (rfl)

/-- `IrregularMultinomialAssignmentConjecture` implies the unconditional irregular sparse sandwich
bounds $((k - 1) - \varepsilon) n \le \mathbb{E}[\max_\sigma \sum_{i=1}^n X_{i, \sigma(i)}] \le
(k + \varepsilon) n$ for every $\varepsilon > 0$. -/
theorem IrregularMultinomialAssignmentConjecture.sandwich_bounds
    (hconj : IrregularMultinomialAssignmentConjecture) {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc : 0 < c)
    {m : ℕ → ℕ}
    (hm : Tendsto (fun n : ℕ ↦
      (m n : ℝ) * (matrixCellProb n : ℝ) / (c * (n : ℝ) ^ (-(1 / (k : ℝ))))) atTop (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((k : ℝ) - 1 - ε) * (n : ℝ) ≤ ∫ X, maxAssignment X ∂multinomialMatrixMeasure (m n) n ∧
        ∫ X, maxAssignment X ∂multinomialMatrixMeasure (m n) n ≤ ((k : ℝ) + ε) * (n : ℝ) := by
  obtain ⟨κ, ⟨hκ0, hκ1⟩, hlim⟩ := hconj k hk c hc
  have hkr : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkκ_pos : 0 < (k : ℝ) - κ := by linarith
  have htend := hlim m hm
  let δ : ℝ := ε / ((k : ℝ) - κ)
  have hδ : 0 < δ := div_pos hε hkκ_pos
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_order.mp htend).1 (1 - δ) (by linarith),
    (tendsto_order.mp htend).2 (1 + δ) (by linarith)] with n hn hlo hhi
  have hnr_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdenom_pos : 0 < ((k : ℝ) - κ) * (n : ℝ) := mul_pos hkκ_pos hnr_pos
  have hδ_mul : δ * ((k : ℝ) - κ) = ε := div_mul_cancel₀ ε hkκ_pos.ne'
  refine ⟨?_, ?_⟩
  · have h1 := (lt_div_iff₀ hdenom_pos).mp hlo
    have h2 : ((k : ℝ) - 1 - ε) * (n : ℝ) ≤ (1 - δ) * (((k : ℝ) - κ) * (n : ℝ)) := by
      have h3 : (1 - δ) * (((k : ℝ) - κ) * (n : ℝ)) =
          ((k : ℝ) - κ - δ * ((k : ℝ) - κ)) * (n : ℝ) := by ring
      rw [h3, hδ_mul]; nlinarith
    linarith
  · have h1 := (div_lt_iff₀ hdenom_pos).mp hhi
    have h2 : (1 + δ) * (((k : ℝ) - κ) * (n : ℝ)) ≤ ((k : ℝ) + ε) * (n : ℝ) := by
      have h3 : (1 + δ) * (((k : ℝ) - κ) * (n : ℝ)) =
          ((k : ℝ) - κ + δ * ((k : ℝ) - κ)) * (n : ℝ) := by ring
      rw [h3, hδ_mul]; nlinarith
    linarith

/-- Concrete non-vacuity witness for Theorem 7: taking $c = 1$, $a = 2 / 5$, $k = 2$, and
$m_n = \lfloor n^{8/5} \rfloor$ satisfies $\frac{1}{3} < \frac{2}{5} < \frac{1}{2}$ and
$m_n p_n \sim n^{-2/5}$, yielding $\mathbb{E}[\max_\sigma \sum_{i=1}^n X_{i, \sigma(i)}] / (2 n)
\to 1$. -/
theorem witness_ratherSparse :
    (2 / 5 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      0 < (2 : ℕ) ∧
      1 / ((2 : ℝ) + 1) < 2 / 5 ∧
      (2 / 5 : ℝ) < 1 / (2 : ℝ) ∧
      Tendsto (fun n : ℕ ↦
        (⌊(n : ℝ) ^ (8 / 5 : ℝ)⌋₊ : ℝ) * (matrixCellProb n : ℝ) / (1 * (n : ℝ) ^ (-(2 / 5 : ℝ))))
        atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦
        (∫ X, maxAssignment X ∂multinomialMatrixMeasure ⌊(n : ℝ) ^ (8 / 5 : ℝ)⌋₊ n) /
          ((2 : ℝ) * (n : ℝ)))
        atTop (𝓝 1) := by
  have ha : (2 / 5 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hk : 0 < (2 : ℕ) := by norm_num
  have hlo : 1 / ((2 : ℝ) + 1) < 2 / 5 := by norm_num
  have hhi : (2 / 5 : ℝ) < 1 / (2 : ℝ) := by norm_num
  have hm : Tendsto (fun n : ℕ ↦
      (⌊(n : ℝ) ^ (8 / 5 : ℝ)⌋₊ : ℝ) * (matrixCellProb n : ℝ) / (1 * (n : ℝ) ^ (-(2 / 5 : ℝ))))
      atTop (𝓝 1) := by
    simpa [show (2 : ℝ) - 8 / 5 = 2 / 5 by norm_num] using
      tendsto_floor_rpow_mul_matrixCellProb_div (by norm_num : (0 : ℝ) < 8 / 5)
  exact ⟨ha, hk, hlo, hhi, hm,
    tendsto_integral_maxAssignment_div_ratherSparse zero_lt_one ha hk hlo hhi hm⟩

/-- Concrete non-vacuity witness for the irregular sparse regime: taking $c = 1$, $k = 2$, and
$m_n = \lfloor n^{3/2} \rfloor$ satisfies $m_n p_n \sim n^{-1/2}$ and yields the sandwich bounds
$(1 - \varepsilon) n \le \mathbb{E}[\max_\sigma \sum_{i=1}^n X_{i, \sigma(i)}] \le
(2 + \varepsilon) n$ for every $\varepsilon > 0$. -/
theorem witness_irregularSparse :
    Tendsto (fun n : ℕ ↦
      (⌊(n : ℝ) ^ (3 / 2 : ℝ)⌋₊ : ℝ) * (matrixCellProb n : ℝ) /
        (1 * (n : ℝ) ^ (-(1 / ((2 : ℕ) : ℝ)))))
      atTop (𝓝 1) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        ((2 : ℝ) - 1 - ε) * (n : ℝ) ≤
          ∫ X, maxAssignment X ∂multinomialMatrixMeasure ⌊(n : ℝ) ^ (3 / 2 : ℝ)⌋₊ n ∧
          ∫ X, maxAssignment X ∂multinomialMatrixMeasure ⌊(n : ℝ) ^ (3 / 2 : ℝ)⌋₊ n ≤
            ((2 : ℝ) + ε) * (n : ℝ)) := by
  have hm : Tendsto (fun n : ℕ ↦
      (⌊(n : ℝ) ^ (3 / 2 : ℝ)⌋₊ : ℝ) * (matrixCellProb n : ℝ) /
        (1 * (n : ℝ) ^ (-(1 / ((2 : ℕ) : ℝ)))))
      atTop (𝓝 1) := by
    simpa [show (2 : ℝ) - 3 / 2 = 1 / ((2 : ℕ) : ℝ) by norm_num] using
      tendsto_floor_rpow_mul_matrixCellProb_div (by norm_num : (0 : ℝ) < 3 / 2)
  refine ⟨hm, fun ε hε ↦ ?_⟩
  filter_upwards [eventually_le_integral_maxAssignment_irregularSparse zero_lt_one le_rfl hm hε,
    eventually_integral_maxAssignment_le_irregularSparse le_rfl hm hε] with n hlo hhi
  exact ⟨hlo, hhi⟩

end RatherSparseRegime

end Papers.arxiv_2209_05028

end

end
