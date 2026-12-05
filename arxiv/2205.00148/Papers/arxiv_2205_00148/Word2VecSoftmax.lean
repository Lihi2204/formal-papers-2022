module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Ryland Williams, Hunter Scott
   Heidenreich, "To Know by the Company Words Keep and What Else Lies in the Vicinity",
   arXiv:2205.00148 (v1), https://arxiv.org/abs/2205.00148. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2205_00148.CoOccurrenceIFM

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Word2Vec Log-Softmax Factorization and Frequency-Ratios Property

Formalizes the Word2Vec log-softmax objective, gradient critical-point condition, global variational
optimality via Kullback–Leibler divergence, limiting ansatz solution, and asymmetric
frequency-ratios property under the Independent Frequencies Model (IFM) from Section 4.2.4 and
Appendices A–B of Williams and Heidenreich (`arXiv:2205.00148v1`).

## Main declarations

- `Papers.arxiv_2205_00148.rowSoftmax`, `Papers.arxiv_2205_00148.vecScore`,
  `Papers.arxiv_2205_00148.softmaxRowObj`, `Papers.arxiv_2205_00148.softmaxObj`:
  row-wise softmax probabilities, inner-product score matrix, row negative log-likelihood, and
  total log-softmax objective `\mathcal{L}_{\mathrm{soft}}`.
- `Papers.arxiv_2205_00148.softmaxRowObj_eq_neg_sum_add_inflatedFreq_mul_logSumExp`:
  log-sum-exp decomposition of the row objective.
- `Papers.arxiv_2205_00148.hasDerivAt_softmaxRowObj`,
  `Papers.arxiv_2205_00148.softmaxRowObj_deriv_split`:
  entrywise partial derivative and numerator/denominator Jacobian decomposition.
- `Papers.arxiv_2205_00148.softmax_critical_point_iff`,
  `Papers.arxiv_2205_00148.softmaxRowObj_ge_of_nonneg`,
  `Papers.arxiv_2205_00148.softmaxRowObj_eq_lowerBound_iff`:
  stationary-point condition `\varphi(Z_{t,s}) = F^m_{t,s} / f^m_t` and global KL lower bound.
- `Papers.arxiv_2205_00148.rowSoftmax_eq_of_pos`, `Papers.arxiv_2205_00148.nonOccCount`,
  `Papers.arxiv_2205_00148.ansatzRow`, `Papers.arxiv_2205_00148.sum_exp_ansatzRow`,
  `Papers.arxiv_2205_00148.rowSoftmax_ansatzRow_pos`,
  `Papers.arxiv_2205_00148.rowSoftmax_ansatzRow_zero`,
  `Papers.arxiv_2205_00148.softmaxRowObj_ansatzRow_eq`,
  `Papers.arxiv_2205_00148.tendsto_ansatzRow_pos`,
  `Papers.arxiv_2205_00148.tendsto_ansatzRow_zero`,
  `Papers.arxiv_2205_00148.exists_vec_realizing_scores`:
  exact zero-free solution, `\beta_t \in (0, 1)` ansatz for rows with zero co-occurrences,
  `\beta_t \to 1^-` limits, and Euclidean inner-product realization.
- `Papers.arxiv_2205_00148.softmax_ifm_right_frp`,
  `Papers.arxiv_2205_00148.softmax_ifm_left_diff`,
  `Papers.arxiv_2205_00148.softmax_ifm_left_diff_of_beta_prop`,
  `Papers.arxiv_2205_00148.softmax_ifm_left_diff_of_ifm_marginal`:
  asymmetric frequency-ratios property on `V`-differences and symmetry recovery when
  `\beta_t = f^m_t / M^m_F`.

## Source correspondence

- `acl_latex.tex:158-180`:
  Word2Vec log-softmax objective, conditional-probability factorization, and asymmetric
  frequency-ratios corollary.
- `acl_latex.tex:252-317`:
  Appendix A proof via row-wise partial derivatives, stationary-point condition, and
  `\beta_t \to 1^-` ansatz with positive and non-occurrent error limits.
- `acl_latex.tex:319-334`:
  Appendix B proof of right-hand `V`-difference frequency ratios and left-hand `U`-difference
  dependence on `\beta_t` and `f^m_t`.

## Formalization Notes

In `acl_latex.tex:304-308`, the non-occurrent ansatz error is printed as
`\varepsilon_{t,l} = -\varphi(\vec{u}_t\vec{v}_l^T) = (1 - \beta_t)/k_t` with a missing leading
minus sign and `k_t` written for the non-occurrent count `n_t`; the exact value is
`0 - \varphi(\vec{u}_t\vec{v}_l^T) = -((1 - \beta_t)/n_t)` (`rowSoftmax_ansatzRow_zero`,
`ansatz_error_zero_eq`).
-/

public section

namespace Papers.arxiv_2205_00148

section SoftmaxObjective

variable {V : Type*} [Fintype V]

/-- Row-wise softmax probability `\varphi(Z_{t,s}) = \exp(Z_{t,s}) / \sum_{l \in V} \exp(Z_{t,l})`
over a finite vocabulary `V`. -/
noncomputable def rowSoftmax (Z : V → V → ℝ) (t s : V) : ℝ :=
  Finset.univ.softmax (Z t) s

/-- Definitional unfolding of `rowSoftmax`. -/
lemma rowSoftmax_def (Z : V → V → ℝ) (t s : V) :
    rowSoftmax Z t s = Finset.univ.softmax (Z t) s := by
  rw [rowSoftmax]

/-- Row-wise softmax weights are nonnegative. -/
theorem rowSoftmax_nonneg (Z : V → V → ℝ) (t s : V) : 0 ≤ rowSoftmax Z t s := by
  rw [rowSoftmax_def]
  exact Finset.univ.softmax_nonneg (Z t) s

/-- On a nonempty vocabulary `V`, every row-wise softmax weight is strictly positive. -/
theorem rowSoftmax_pos [Nonempty V] (Z : V → V → ℝ) (t s : V) : 0 < rowSoftmax Z t s := by
  rw [rowSoftmax_def]
  exact Finset.softmax_pos Finset.univ_nonempty (Z t) s

/-- On a nonempty vocabulary `V`, row-wise softmax weights sum to `1`. -/
@[simp]
theorem sum_rowSoftmax [Nonempty V] (Z : V → V → ℝ) (t : V) :
    ∑ s : V, rowSoftmax Z t s = 1 := by
  simp only [rowSoftmax_def]
  exact Finset.sum_softmax Finset.univ_nonempty (Z t)

/-- On a nonempty vocabulary `V`, `Real.log (rowSoftmax Z t s)` equals
`Z t s - Finset.univ.logSumExp (Z t)`. -/
theorem log_rowSoftmax [Nonempty V] (Z : V → V → ℝ) (t s : V) :
    Real.log (rowSoftmax Z t s) = Z t s - Finset.univ.logSumExp (Z t) := by
  rw [rowSoftmax_def]
  exact Finset.log_softmax Finset.univ_nonempty (Z t) s

omit [Fintype V] in
/-- Bilinear inner-product score matrix `Z_{t,s} = \langle u_t, v_s \rangle` for target embeddings
`u : V → E` and context embeddings `v : V → E` in a real inner product space `E`. -/
noncomputable def vecScore {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : V → E) (t s : V) : ℝ :=
  inner ℝ (u t) (v s)

omit [Fintype V] in
/-- Definitional unfolding of `vecScore`. -/
lemma vecScore_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : V → E) (t s : V) :
    vecScore u v t s = inner ℝ (u t) (v s) := by
  rw [vecScore]

/-- Row-`t` Word2Vec log-softmax objective `-\sum_{s \in V} F^m_{t,s} \log \varphi(Z_{t,s})`. -/
noncomputable def softmaxRowObj (F Z : V → V → ℝ) (t : V) : ℝ :=
  -∑ s : V, F t s * Real.log (rowSoftmax Z t s)

/-- Definitional unfolding of `softmaxRowObj`. -/
lemma softmaxRowObj_def (F Z : V → V → ℝ) (t : V) :
    softmaxRowObj F Z t = -∑ s : V, F t s * Real.log (rowSoftmax Z t s) := by
  rw [softmaxRowObj]

/-- Total Word2Vec log-softmax objective
`\mathcal{L}_{\mathrm{soft}} = -\sum_{t \in V} \sum_{s \in V} F^m_{t,s} \log \varphi(Z_{t,s})`. -/
noncomputable def softmaxObj (F Z : V → V → ℝ) : ℝ :=
  ∑ t : V, softmaxRowObj F Z t

/-- Definitional unfolding of `softmaxObj`. -/
lemma softmaxObj_def (F Z : V → V → ℝ) :
    softmaxObj F Z = ∑ t : V, softmaxRowObj F Z t := by
  rw [softmaxObj]

/-- Log-sum-exp expansion of the row-`t` log-softmax objective on a nonempty vocabulary:
`softmaxRowObj F Z t = -(∑ s, F t s * Z t s) + inflatedFreq F t * Finset.univ.logSumExp (Z t)`. -/
theorem softmaxRowObj_eq_neg_sum_add_inflatedFreq_mul_logSumExp [Nonempty V]
    (F Z : V → V → ℝ) (t : V) :
    softmaxRowObj F Z t =
      -(∑ s : V, F t s * Z t s) + inflatedFreq F t * Finset.univ.logSumExp (Z t) := by
  rw [softmaxRowObj_def, inflatedFreq_def]
  have hsum :
      ∑ s : V, F t s * Real.log (rowSoftmax Z t s) =
        (∑ s : V, F t s * Z t s) - (∑ l : V, F t l) * Finset.univ.logSumExp (Z t) := by
    calc
      ∑ s : V, F t s * Real.log (rowSoftmax Z t s)
        = ∑ s : V, (F t s * Z t s - F t s * Finset.univ.logSumExp (Z t)) := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [log_rowSoftmax Z t s, mul_sub]
      _ = (∑ s : V, F t s * Z t s) - (∑ l : V, F t l) * Finset.univ.logSumExp (Z t) := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hsum]
  ring

end SoftmaxObjective

section SoftmaxGradientAndOptimality

variable {V : Type*} [Fintype V]

/-- Entrywise partial derivative of `softmaxRowObj F Z t` with respect to `Z t s`:
`\frac{\partial}{\partial Z_{t,s}} \mathcal{L}_{\mathrm{soft},t} =`
`-F^m_{t,s} + f^m_t \varphi(Z_{t,s})`. -/
theorem hasDerivAt_softmaxRowObj [DecidableEq V] [Nonempty V]
    (F Z : V → V → ℝ) (t s : V) (x : ℝ) :
    HasDerivAt
      (fun y : ℝ ↦ softmaxRowObj F (Function.update Z t (Function.update (Z t) s y)) t)
      (-F t s + inflatedFreq F t *
        rowSoftmax (Function.update Z t (Function.update (Z t) s x)) t s) x := by
  have hrew :
      (fun y : ℝ ↦ softmaxRowObj F (Function.update Z t (Function.update (Z t) s y)) t) =
        fun y : ℝ ↦
          -(F t s * y + ∑ l ∈ Finset.univ.erase s, F t l * Z t l) +
            inflatedFreq F t *
              Real.log (Real.exp y + ∑ l ∈ Finset.univ.erase s, Real.exp (Z t l)) := by
    ext y
    rw [softmaxRowObj_eq_neg_sum_add_inflatedFreq_mul_logSumExp, Function.update_self,
      Finset.logSumExp_def]
    congr 1
    · congr 1
      rw [← Finset.add_sum_erase Finset.univ (fun l ↦ F t l * Function.update (Z t) s y l)
        (Finset.mem_univ s), Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    · congr 2
      rw [← Finset.add_sum_erase Finset.univ (fun l ↦ Real.exp (Function.update (Z t) s y l))
        (Finset.mem_univ s), Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [hrew]
  have hd1 :
      HasDerivAt (fun y : ℝ ↦ -(F t s * y + ∑ l ∈ Finset.univ.erase s, F t l * Z t l))
        (-F t s) x := by
    have h1 := (((hasDerivAt_id x).const_mul (F t s)).add_const
      (∑ l ∈ Finset.univ.erase s, F t l * Z t l)).neg
    rwa [mul_one] at h1
  let g : ℝ → ℝ := fun y ↦ Real.exp y + ∑ l ∈ Finset.univ.erase s, Real.exp (Z t l)
  have hgx_eq : g x = ∑ l : V, Real.exp (Function.update (Z t) s x l) := by
    dsimp only [g]
    rw [← Finset.add_sum_erase Finset.univ (fun l ↦ Real.exp (Function.update (Z t) s x l))
      (Finset.mem_univ s), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  have hgx_ne : g x ≠ 0 := by
    rw [hgx_eq]
    exact (Finset.sum_exp_pos Finset.univ_nonempty _).ne'
  have hlog :
      HasDerivAt (fun y : ℝ ↦ Real.log (g y))
        (rowSoftmax (Function.update Z t (Function.update (Z t) s x)) t s) x := by
    have h1 := ((Real.hasDerivAt_exp x).add_const
      (∑ l ∈ Finset.univ.erase s, Real.exp (Z t l))).log hgx_ne
    have hval :
        Real.exp x / g x =
          rowSoftmax (Function.update Z t (Function.update (Z t) s x)) t s := by
      rw [hgx_eq, rowSoftmax_def, Finset.softmax_apply, Function.update_self, Function.update_self]
    rwa [hval] at h1
  exact hd1.add (hlog.const_mul (inflatedFreq F t))

/-- Decomposition of the row-`t` softmax gradient into the numerator contribution
`-F^m_{t,s} (1 - p)` and the denominator contribution `(\sum_{l \ne s} F^m_{t,l}) p`. -/
theorem softmaxRowObj_deriv_split [DecidableEq V] (F : V → V → ℝ) (t s : V) (p : ℝ) :
    -F t s + inflatedFreq F t * p =
      -F t s * (1 - p) + (∑ l ∈ Finset.univ.erase s, F t l) * p := by
  rw [inflatedFreq_def, ← Finset.add_sum_erase Finset.univ (F t) (Finset.mem_univ s)]
  ring

/-- Stationary-point characterization for row `t`: when `f^m_t ≠ 0`, the partial derivative
vanishes iff `\varphi(Z_{t,s}) = F^m_{t,s} / f^m_t`. -/
theorem softmax_critical_point_iff {F : V → V → ℝ} {t : V} (hf : inflatedFreq F t ≠ 0)
    (Z : V → V → ℝ) (s : V) :
    -F t s + inflatedFreq F t * rowSoftmax Z t s = 0 ↔
      rowSoftmax Z t s = F t s / inflatedFreq F t := by
  rw [neg_add_eq_zero, eq_comm, mul_comm, ← eq_div_iff hf]

/-- Exact Kullback–Leibler representation of `softmaxRowObj F Z t` on a nonempty vocabulary when
`inflatedFreq F t ≠ 0`:
`softmaxRowObj F Z t = f^m_t * (discreteKLDiv p (rowSoftmax Z t) - ∑ s, p s * log (p s))`
where `p s = F t s / f^m_t`. -/
theorem softmaxRowObj_eq_inflatedFreq_mul_discreteKLDiv_sub [Nonempty V]
    {F : V → V → ℝ} {t : V} (hf : inflatedFreq F t ≠ 0) (Z : V → V → ℝ) :
    softmaxRowObj F Z t =
      inflatedFreq F t *
        (InformationTheory.discreteKLDiv (fun s ↦ F t s / inflatedFreq F t) (rowSoftmax Z t) -
          ∑ s : V, (F t s / inflatedFreq F t) * Real.log (F t s / inflatedFreq F t)) := by
  rw [softmaxRowObj_def, ← Finset.sum_neg_distrib, InformationTheory.discreteKLDiv_eq_sum,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hFs : F t s = 0
  · simp only [hFs, zero_mul, neg_zero, zero_div, sub_zero, mul_zero]
  · have hp_ne : F t s / inflatedFreq F t ≠ 0 := div_ne_zero hFs hf
    have hq_ne : rowSoftmax Z t s ≠ 0 := (rowSoftmax_pos Z t s).ne'
    rw [Real.log_div hp_ne hq_ne]
    have hmul : inflatedFreq F t * (F t s / inflatedFreq F t) = F t s :=
      mul_div_cancel₀ (F t s) hf
    calc
      -(F t s * Real.log (rowSoftmax Z t s))
        = (inflatedFreq F t * (F t s / inflatedFreq F t)) *
            ((Real.log (F t s / inflatedFreq F t) - Real.log (rowSoftmax Z t s)) -
              Real.log (F t s / inflatedFreq F t)) := by
            rw [hmul]
            ring
      _ = inflatedFreq F t *
            ((F t s / inflatedFreq F t) *
                (Real.log (F t s / inflatedFreq F t) - Real.log (rowSoftmax Z t s)) -
              (F t s / inflatedFreq F t) * Real.log (F t s / inflatedFreq F t)) := by
            ring

/-- Global variational lower bound for `softmaxRowObj F Z t`: when `F t s ≥ 0` for all `s` and
`f^m_t > 0`, `softmaxRowObj F Z t` is bounded below by the conditional Shannon entropy times
`f^m_t`. -/
theorem softmaxRowObj_ge_of_nonneg [Nonempty V] {F : V → V → ℝ} {t : V}
    (hF : ∀ s : V, 0 ≤ F t s) (hf : 0 < inflatedFreq F t) (Z : V → V → ℝ) :
    inflatedFreq F t *
        (-∑ s : V, (F t s / inflatedFreq F t) * Real.log (F t s / inflatedFreq F t)) ≤
      softmaxRowObj F Z t := by
  rw [softmaxRowObj_eq_inflatedFreq_mul_discreteKLDiv_sub hf.ne' Z]
  have hkl :
      0 ≤ InformationTheory.discreteKLDiv (fun s ↦ F t s / inflatedFreq F t) (rowSoftmax Z t) := by
    refine InformationTheory.discreteKLDiv_nonneg
      (fun s ↦ div_nonneg (hF s) hf.le)
      (fun s ↦ rowSoftmax_nonneg Z t s)
      ?_ (sum_rowSoftmax Z t) ?_
    · rw [← Finset.sum_div, ← inflatedFreq_def, div_self hf.ne']
    · intro s hq
      exact absurd hq (rowSoftmax_pos Z t s).ne'
  nlinarith

/-- Global optimality characterization for `softmaxRowObj F Z t`: when `F t s ≥ 0` for all `s` and
`f^m_t > 0`, the lower bound is attained iff `rowSoftmax Z t s = F t s / f^m_t` for every `s`. -/
theorem softmaxRowObj_eq_lowerBound_iff [Nonempty V] {F : V → V → ℝ} {t : V}
    (hF : ∀ s : V, 0 ≤ F t s) (hf : 0 < inflatedFreq F t) (Z : V → V → ℝ) :
    softmaxRowObj F Z t =
        inflatedFreq F t *
          (-∑ s : V, (F t s / inflatedFreq F t) * Real.log (F t s / inflatedFreq F t)) ↔
      ∀ s : V, rowSoftmax Z t s = F t s / inflatedFreq F t := by
  let p : V → ℝ := fun s ↦ F t s / inflatedFreq F t
  let q : V → ℝ := rowSoftmax Z t
  have hp_nonneg : ∀ s : V, 0 ≤ p s := fun s ↦ div_nonneg (hF s) hf.le
  have hp_sum : ∑ s : V, p s = 1 := by
    dsimp only [p]
    rw [← Finset.sum_div, ← inflatedFreq_def, div_self hf.ne']
  have hq_pos : ∀ s : V, 0 < q s := fun s ↦ rowSoftmax_pos Z t s
  have hq_sum : ∑ s : V, q s = 1 := sum_rowSoftmax Z t
  rw [softmaxRowObj_eq_inflatedFreq_mul_discreteKLDiv_sub hf.ne' Z]
  have hkl_iff :
      inflatedFreq F t * (InformationTheory.discreteKLDiv p q - ∑ s : V, p s * Real.log (p s)) =
          inflatedFreq F t * (-∑ s : V, p s * Real.log (p s)) ↔
        InformationTheory.discreteKLDiv p q = 0 := by
    constructor
    · intro h
      have h' :
          InformationTheory.discreteKLDiv p q - ∑ s : V, p s * Real.log (p s) =
            -∑ s : V, p s * Real.log (p s) :=
        mul_left_cancel₀ hf.ne' h
      linarith
    · intro h0
      rw [h0]
      ring
  rw [hkl_iff]
  constructor
  · intro hkl0
    have hsum0 : ∑ s : V, (p s * Real.log (p s / q s) - (p s - q s)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← InformationTheory.discreteKLDiv_eq_sum,
        hkl0, hp_sum, hq_sum]
      ring
    have hterm_nn :
        ∀ s ∈ (Finset.univ : Finset V), 0 ≤ p s * Real.log (p s / q s) - (p s - q s) := by
      intro s _
      rcases eq_or_lt_of_le (hp_nonneg s) with hp0 | hp_pos
      · simp [← hp0, (hq_pos s).le]
      · have hlog := Real.log_le_sub_one_of_pos (div_pos (hq_pos s) hp_pos)
        rw [show Real.log (q s / p s) = -Real.log (p s / q s) by rw [← inv_div, Real.log_inv]]
          at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
        have hsimp : p s * (q s / p s - 1) = q s - p s := by field_simp [hp_pos.ne']
        linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0
    intro s
    have hs0 := hall s (Finset.mem_univ s)
    rcases eq_or_lt_of_le (hp_nonneg s) with hp0 | hp_pos
    · exfalso
      simp only [← hp0, zero_mul, zero_sub, neg_neg] at hs0
      exact (hq_pos s).ne' hs0
    · by_contra hne
      have hdiv_ne : q s / p s ≠ 1 := by
        intro h1
        exact hne ((div_eq_one_iff_eq hp_pos.ne').mp h1)
      have hlog_lt := Real.log_lt_sub_one_of_pos (div_pos (hq_pos s) hp_pos) hdiv_ne
      rw [show Real.log (q s / p s) = -Real.log (p s / q s) by rw [← inv_div, Real.log_inv]]
        at hlog_lt
      have hmul_lt := mul_lt_mul_of_pos_left hlog_lt hp_pos
      have hsimp : p s * (q s / p s - 1) = q s - p s := by field_simp [hp_pos.ne']
      linarith
  · intro hqp
    have hfun : q = p := funext hqp
    change InformationTheory.discreteKLDiv p q = 0
    rw [hfun]
    exact InformationTheory.discreteKLDiv_self p

end SoftmaxGradientAndOptimality

section SoftmaxAnsatzAndRealization

variable {V : Type*} [Fintype V]

/-- Exact zero-free factorization: when every co-occurrence `F t l` in row `t` is strictly
positive, setting `Z t l = Real.log (F t l / inflatedFreq F t)` attains the exact conditional
probability distribution `rowSoftmax Z t s = F t s / inflatedFreq F t`. -/
theorem rowSoftmax_eq_of_pos [Nonempty V] {F : V → V → ℝ} {t : V}
    (hF : ∀ l : V, 0 < F t l) {Z : V → V → ℝ}
    (hZ : ∀ l : V, Z t l = Real.log (F t l / inflatedFreq F t)) (s : V) :
    rowSoftmax Z t s = F t s / inflatedFreq F t := by
  have hf : 0 < inflatedFreq F t := by
    rw [inflatedFreq_def]
    exact Finset.sum_pos (fun l _ ↦ hF l) Finset.univ_nonempty
  have hexp : ∀ l : V, Real.exp (Z t l) = F t l / inflatedFreq F t := fun l ↦ by
    rw [hZ l, Real.exp_log (div_pos (hF l) hf)]
  rw [rowSoftmax_def, Finset.softmax_apply]
  simp_rw [hexp, ← Finset.sum_div, ← inflatedFreq_def, div_self hf.ne', div_one]

/-- Number `n_t` of non-occurrent context words `l ∈ V` with `F t l = 0` in row `t`. -/
noncomputable def nonOccCount (F : V → V → ℝ) (t : V) : ℕ :=
  (Finset.univ.filter (fun l : V ↦ F t l = 0)).card

/-- Definitional unfolding of `nonOccCount`. -/
lemma nonOccCount_def (F : V → V → ℝ) (t : V) :
    nonOccCount F t = (Finset.univ.filter (fun l : V ↦ F t l = 0)).card := by
  rw [nonOccCount]

/-- Limiting ansatz row `Z_{t,s}(\beta)` for `0 < \beta < 1`: sets
`Z_{t,s} = \log(\beta F^m_{t,s} / f^m_t)` on positive co-occurrences (`F^m_{t,s} ≠ 0`) and
`Z_{t,l} = \log((1 - \beta) / n_t)` on non-occurrent pairs (`F^m_{t,l} = 0`). -/
noncomputable def ansatzRow (F : V → V → ℝ) (t : V) (β : ℝ) (s : V) : ℝ :=
  if F t s = 0 then
    Real.log ((1 - β) / (nonOccCount F t : ℝ))
  else
    Real.log (β * (F t s / inflatedFreq F t))

/-- Definitional unfolding of `ansatzRow`. -/
lemma ansatzRow_def (F : V → V → ℝ) (t : V) (β : ℝ) (s : V) :
    ansatzRow F t β s =
      if F t s = 0 then
        Real.log ((1 - β) / (nonOccCount F t : ℝ))
      else
        Real.log (β * (F t s / inflatedFreq F t)) := by
  rw [ansatzRow]

/-- Evaluation of `ansatzRow` at a non-occurrent entry `F t s = 0`. -/
@[simp]
lemma ansatzRow_of_eq_zero {F : V → V → ℝ} {t : V} {β : ℝ} {s : V} (hs : F t s = 0) :
    ansatzRow F t β s = Real.log ((1 - β) / (nonOccCount F t : ℝ)) := by
  rw [ansatzRow_def]
  split_ifs
  rfl

/-- Evaluation of `ansatzRow` at a nonzero entry `F t s ≠ 0`. -/
@[simp]
lemma ansatzRow_of_ne_zero {F : V → V → ℝ} {t : V} {β : ℝ} {s : V} (hs : F t s ≠ 0) :
    ansatzRow F t β s = Real.log (β * (F t s / inflatedFreq F t)) := by
  rw [ansatzRow_def]
  split_ifs
  · contradiction
  · rfl

/-- Partition function normalization of `ansatzRow`: for `0 < nonOccCount F t`, `0 ≤ F t s`,
`0 < inflatedFreq F t`, and `β ∈ (0, 1)`, the row exponentials sum to `1`. -/
theorem sum_exp_ansatzRow {F : V → V → ℝ} {t : V}
    (hn : 0 < nonOccCount F t) (hF : ∀ s : V, 0 ≤ F t s) (hf : 0 < inflatedFreq F t)
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    ∑ s : V, Real.exp (ansatzRow F t β s) = 1 := by
  have hn_pos : (0 : ℝ) < nonOccCount F t := Nat.cast_pos.mpr hn
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : V ↦ F t l = 0)]
  have hzero_sum :
      ∑ l ∈ Finset.univ.filter (fun l : V ↦ F t l = 0), Real.exp (ansatzRow F t β l) = 1 - β := by
    have hterm :
        ∀ l ∈ Finset.univ.filter (fun l : V ↦ F t l = 0),
          Real.exp (ansatzRow F t β l) = (1 - β) / (nonOccCount F t : ℝ) := by
      intro l hl
      rw [ansatzRow_of_eq_zero (Finset.mem_filter.mp hl).2, Real.exp_log (div_pos h1β hn_pos)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← nonOccCount_def,
      mul_div_cancel₀ _ hn_pos.ne']
  have hpos_sum :
      ∑ l ∈ Finset.univ.filter (fun l : V ↦ ¬ F t l = 0), Real.exp (ansatzRow F t β l) = β := by
    have hterm :
        ∀ l ∈ Finset.univ.filter (fun l : V ↦ ¬ F t l = 0),
          Real.exp (ansatzRow F t β l) = β * (F t l / inflatedFreq F t) := by
      intro l hl
      have hne : F t l ≠ 0 := (Finset.mem_filter.mp hl).2
      have hpos : 0 < F t l := lt_of_le_of_ne (hF l) (Ne.symm hne)
      rw [ansatzRow_of_ne_zero hne, Real.exp_log (mul_pos hβ.1 (div_pos hpos hf))]
    have hF_sum :
        ∑ l ∈ Finset.univ.filter (fun l : V ↦ ¬ F t l = 0), F t l = inflatedFreq F t := by
      have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : V ↦ F t l = 0) (F t)
      have h0 : ∑ l ∈ Finset.univ.filter (fun l : V ↦ F t l = 0), F t l = 0 :=
        Finset.sum_eq_zero fun l hl ↦ (Finset.mem_filter.mp hl).2
      rw [h0, zero_add] at hsplit
      rw [inflatedFreq_def, hsplit]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.sum_div, hF_sum, div_self hf.ne',
      mul_one]
  rw [hzero_sum, hpos_sum]
  ring

/-- Softmax probability under `ansatzRow` at a positive co-occurrence `0 < F t s`:
`\varphi(Z_{t,s}(\beta)) = \beta (F^m_{t,s} / f^m_t)`. -/
theorem rowSoftmax_ansatzRow_pos {F : V → V → ℝ} {t : V}
    (hn : 0 < nonOccCount F t) (hF : ∀ u : V, 0 ≤ F t u) (hf : 0 < inflatedFreq F t)
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) {s : V} (hs : 0 < F t s) :
    rowSoftmax (fun _ ↦ ansatzRow F t β) t s = β * (F t s / inflatedFreq F t) := by
  rw [rowSoftmax_def, Finset.softmax_apply, sum_exp_ansatzRow hn hF hf hβ, div_one,
    ansatzRow_of_ne_zero hs.ne', Real.exp_log (mul_pos hβ.1 (div_pos hs hf))]

/-- Approximation error `\varepsilon_{t,s} = F^m_{t,s} / f^m_t - \varphi(Z_{t,s}(\beta))` at a
positive co-occurrence equals `(F^m_{t,s} / f^m_t)(1 - \beta)`. -/
theorem ansatz_error_pos_eq {F : V → V → ℝ} {t : V}
    (hn : 0 < nonOccCount F t) (hF : ∀ u : V, 0 ≤ F t u) (hf : 0 < inflatedFreq F t)
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) {s : V} (hs : 0 < F t s) :
    F t s / inflatedFreq F t - rowSoftmax (fun _ ↦ ansatzRow F t β) t s =
      (F t s / inflatedFreq F t) * (1 - β) := by
  rw [rowSoftmax_ansatzRow_pos hn hF hf hβ hs]
  ring

/-- Softmax probability under `ansatzRow` at a non-occurrent pair `F t l = 0`:
`\varphi(Z_{t,l}(\beta)) = (1 - \beta) / n_t`. -/
theorem rowSoftmax_ansatzRow_zero {F : V → V → ℝ} {t : V}
    (hn : 0 < nonOccCount F t) (hF : ∀ u : V, 0 ≤ F t u) (hf : 0 < inflatedFreq F t)
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) {l : V} (hl : F t l = 0) :
    rowSoftmax (fun _ ↦ ansatzRow F t β) t l = (1 - β) / (nonOccCount F t : ℝ) := by
  have hn_pos : (0 : ℝ) < nonOccCount F t := Nat.cast_pos.mpr hn
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  rw [rowSoftmax_def, Finset.softmax_apply, sum_exp_ansatzRow hn hF hf hβ, div_one,
    ansatzRow_of_eq_zero hl, Real.exp_log (div_pos h1β hn_pos)]

/-- Approximation error `\varepsilon_{t,l} = 0 - \varphi(Z_{t,l}(\beta))` at a non-occurrent pair
equals `-((1 - \beta) / n_t)`. -/
theorem ansatz_error_zero_eq {F : V → V → ℝ} {t : V}
    (hn : 0 < nonOccCount F t) (hF : ∀ u : V, 0 ≤ F t u) (hf : 0 < inflatedFreq F t)
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) {l : V} (hl : F t l = 0) :
    0 - rowSoftmax (fun _ ↦ ansatzRow F t β) t l = -((1 - β) / (nonOccCount F t : ℝ)) := by
  rw [rowSoftmax_ansatzRow_zero hn hF hf hβ hl, zero_sub]

/-- Row negative log-likelihood evaluated along the ansatz `ansatzRow F t β`:
`softmaxRowObj F (fun _ ↦ ansatzRow F t β) t` equals
`(-∑ s ∈ Finset.univ.filter (fun s ↦ 0 < F t s), F t s * Real.log (F t s / f^m_t)) -`
`f^m_t * Real.log β`. -/
theorem softmaxRowObj_ansatzRow_eq {F : V → V → ℝ} {t : V}
    (hn : 0 < nonOccCount F t) (hF : ∀ u : V, 0 ≤ F t u) (hf : 0 < inflatedFreq F t)
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    softmaxRowObj F (fun _ ↦ ansatzRow F t β) t =
      (-∑ s ∈ Finset.univ.filter (fun s : V ↦ 0 < F t s),
          F t s * Real.log (F t s / inflatedFreq F t)) -
        inflatedFreq F t * Real.log β := by
  rw [softmaxRowObj_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : V ↦ 0 < F t s)]
  have hnonpos :
      ∑ s ∈ Finset.univ.filter (fun s : V ↦ ¬ 0 < F t s),
        F t s * Real.log (rowSoftmax (fun _ ↦ ansatzRow F t β) t s) = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hle : F t s ≤ 0 := not_lt.mp (Finset.mem_filter.mp hs).2
    have h0 : F t s = 0 := le_antisymm hle (hF s)
    simp [h0]
  have hF_pos_sum :
      ∑ s ∈ Finset.univ.filter (fun s : V ↦ 0 < F t s), F t s = inflatedFreq F t := by
    have hsplit :=
      Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : V ↦ 0 < F t s) (F t)
    have h0 : ∑ s ∈ Finset.univ.filter (fun s : V ↦ ¬ 0 < F t s), F t s = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      exact le_antisymm (not_lt.mp (Finset.mem_filter.mp hs).2) (hF s)
    rw [h0, add_zero] at hsplit
    rw [inflatedFreq_def, hsplit]
  have hpos :
      ∑ s ∈ Finset.univ.filter (fun s : V ↦ 0 < F t s),
          F t s * Real.log (rowSoftmax (fun _ ↦ ansatzRow F t β) t s) =
        inflatedFreq F t * Real.log β +
          ∑ s ∈ Finset.univ.filter (fun s : V ↦ 0 < F t s),
            F t s * Real.log (F t s / inflatedFreq F t) := by
    have hterm :
        ∀ s ∈ Finset.univ.filter (fun s : V ↦ 0 < F t s),
          F t s * Real.log (rowSoftmax (fun _ ↦ ansatzRow F t β) t s) =
            F t s * Real.log β + F t s * Real.log (F t s / inflatedFreq F t) := by
      intro s hs
      have hFs : 0 < F t s := (Finset.mem_filter.mp hs).2
      rw [rowSoftmax_ansatzRow_pos hn hF hf hβ hFs,
        Real.log_mul hβ.1.ne' (div_pos hFs hf).ne', mul_add]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hF_pos_sum]
  rw [hnonpos, add_zero, hpos]
  ring

/-- Driving `β` closer to `1` in `(0, 1)` strictly decreases the row negative log-likelihood
`softmaxRowObj F (fun _ ↦ ansatzRow F t β) t`. -/
theorem softmaxRowObj_ansatzRow_lt_of_lt {F : V → V → ℝ} {t : V}
    (hn : 0 < nonOccCount F t) (hF : ∀ u : V, 0 ≤ F t u) (hf : 0 < inflatedFreq F t)
    {β₁ β₂ : ℝ} (hβ₁ : β₁ ∈ Set.Ioo (0 : ℝ) 1) (hβ₂ : β₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hlt : β₁ < β₂) :
    softmaxRowObj F (fun _ ↦ ansatzRow F t β₂) t <
      softmaxRowObj F (fun _ ↦ ansatzRow F t β₁) t := by
  rw [softmaxRowObj_ansatzRow_eq hn hF hf hβ₁, softmaxRowObj_ansatzRow_eq hn hF hf hβ₂]
  have hlog : Real.log β₁ < Real.log β₂ := Real.log_lt_log hβ₁.1 hlt
  nlinarith

/-- Positive-occurrence limit: as `β → 1⁻`, `ansatzRow F t β s` converges to
`Real.log (F t s / inflatedFreq F t)` whenever `0 < F t s` and `0 < inflatedFreq F t`. -/
theorem tendsto_ansatzRow_pos {F : V → V → ℝ} {t : V}
    (hf : 0 < inflatedFreq F t) {s : V} (hs : 0 < F t s) :
    Filter.Tendsto (fun β : ℝ ↦ ansatzRow F t β s)
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (Real.log (F t s / inflatedFreq F t))) := by
  have hrew :
      (fun β : ℝ ↦ ansatzRow F t β s) =
        fun β : ℝ ↦ Real.log (β * (F t s / inflatedFreq F t)) := by
    ext β
    exact ansatzRow_of_ne_zero hs.ne'
  rw [hrew]
  have hmul :
      Filter.Tendsto (fun β : ℝ ↦ β * (F t s / inflatedFreq F t))
        (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (F t s / inflatedFreq F t)) := by
    have hmul' :
        Filter.Tendsto (fun β : ℝ ↦ β * (F t s / inflatedFreq F t))
          (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (1 * (F t s / inflatedFreq F t))) :=
      (tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id).mul_const (F t s / inflatedFreq F t)
    rwa [one_mul] at hmul'
  exact (Real.continuousAt_log (div_pos hs hf).ne').tendsto.comp hmul

/-- Non-occurrence divergence: as `β → 1⁻`, `ansatzRow F t β l` diverges to `Filter.atBot` (`-∞`)
whenever `F t l = 0` and `0 < nonOccCount F t`. -/
theorem tendsto_ansatzRow_zero {F : V → V → ℝ} {t : V}
    (hn : 0 < nonOccCount F t) {l : V} (hl : F t l = 0) :
    Filter.Tendsto (fun β : ℝ ↦ ansatzRow F t β l)
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) Filter.atBot := by
  have hn_pos : (0 : ℝ) < nonOccCount F t := Nat.cast_pos.mpr hn
  have hrew :
      (fun β : ℝ ↦ ansatzRow F t β l) =
        fun β : ℝ ↦ Real.log ((1 - β) / (nonOccCount F t : ℝ)) := by
    ext β
    exact ansatzRow_of_eq_zero hl
  rw [hrew]
  have hratio :
      Filter.Tendsto (fun β : ℝ ↦ (1 - β) / (nonOccCount F t : ℝ))
        (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 :
          Filter.Tendsto (fun β : ℝ ↦ (1 - β) / (nonOccCount F t : ℝ))
            (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds ((1 - 1) / (nonOccCount F t : ℝ))) :=
        (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_const_nhds.sub Filter.tendsto_id)).div_const _
      simpa only [sub_self, zero_div] using h0
    · filter_upwards [self_mem_nhdsWithin] with β hβ
      exact div_pos (sub_pos.mpr hβ) hn_pos
  exact Real.tendsto_log_nhdsGT_zero.comp hratio

/-- Positive-occurrence probability error vanishes as `β → 1⁻`. -/
theorem tendsto_ansatz_error_pos {F : V → V → ℝ} {t : V}
    (hn : 0 < nonOccCount F t) (hF : ∀ u : V, 0 ≤ F t u) (hf : 0 < inflatedFreq F t)
    {s : V} (hs : 0 < F t s) :
    Filter.Tendsto
      (fun β : ℝ ↦ F t s / inflatedFreq F t - rowSoftmax (fun _ ↦ ansatzRow F t β) t s)
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0) := by
  have hlim :
      Filter.Tendsto (fun β : ℝ ↦ (F t s / inflatedFreq F t) * (1 - β))
        (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0) := by
    have h0 :
        Filter.Tendsto (fun β : ℝ ↦ (F t s / inflatedFreq F t) * (1 - β))
          (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds ((F t s / inflatedFreq F t) * (1 - 1))) :=
      (tendsto_nhdsWithin_of_tendsto_nhds
        (tendsto_const_nhds.sub Filter.tendsto_id)).const_mul (F t s / inflatedFreq F t)
    simpa only [sub_self, mul_zero] using h0
  refine hlim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)),
    self_mem_nhdsWithin] with β hβ0 hβ1
  exact (ansatz_error_pos_eq hn hF hf ⟨hβ0, hβ1⟩ hs).symm

/-- Non-occurrence probability error vanishes as `β → 1⁻`. -/
theorem tendsto_ansatz_error_zero {F : V → V → ℝ} {t : V}
    (hn : 0 < nonOccCount F t) (hF : ∀ u : V, 0 ≤ F t u) (hf : 0 < inflatedFreq F t)
    {l : V} (hl : F t l = 0) :
    Filter.Tendsto
      (fun β : ℝ ↦ 0 - rowSoftmax (fun _ ↦ ansatzRow F t β) t l)
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0) := by
  have hlim :
      Filter.Tendsto (fun β : ℝ ↦ -((1 - β) / (nonOccCount F t : ℝ)))
        (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0) := by
    have h0 :
        Filter.Tendsto (fun β : ℝ ↦ -((1 - β) / (nonOccCount F t : ℝ)))
          (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (-((1 - 1) / (nonOccCount F t : ℝ)))) :=
      ((tendsto_nhdsWithin_of_tendsto_nhds
        (tendsto_const_nhds.sub Filter.tendsto_id)).div_const (nonOccCount F t : ℝ)).neg
    simpa only [sub_self, zero_div, neg_zero] using h0
  refine hlim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)),
    self_mem_nhdsWithin] with β hβ0 hβ1
  exact (ansatz_error_zero_eq hn hF hf ⟨hβ0, hβ1⟩ hl).symm

/-- Exact inner-product realization on `EuclideanSpace ℝ V`: every score matrix `Z : V → V → ℝ`
is realized as `inner ℝ (u t) (v s) = Z t s` by unit-basis target vectors and score-column context
vectors. -/
theorem exists_vec_realizing_scores (Z : V → V → ℝ) :
    ∃ u v : V → EuclideanSpace ℝ V, ∀ t s : V, inner ℝ (u t) (v s) = Z t s := by
  classical
  refine ⟨fun t ↦ WithLp.toLp 2 (fun l : V ↦ if l = t then (1 : ℝ) else 0),
    fun s ↦ WithLp.toLp 2 (fun l : V ↦ Z l s), fun t s ↦ ?_⟩
  rw [PiLp.inner_apply]
  have hsum :
      ∑ l : V, inner ℝ (if l = t then (1 : ℝ) else 0) (Z l s) =
        inner ℝ (if t = t then (1 : ℝ) else 0) (Z t s) := by
    refine Finset.sum_eq_single t ?_ (fun ht ↦ absurd (Finset.mem_univ t) ht)
    intro l _ hlt
    simp [hlt]
  rw [hsum]
  simp

end SoftmaxAnsatzAndRealization

section SoftmaxFrequencyRatios

variable {V E : Type*} [Fintype V] [Nonempty V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Appendix B right-hand frequency-ratios property: when row `t` satisfies the softmax ansatz
factorization `\langle u_t, v_s \rangle = \log(\beta_t \hat{F}^m_{t,s} / f^m_t)` on the IFM,
differences of context vectors act on `u_t` as
`\langle u_t, v_s - v_{s'} \rangle = \log(f_s / f_{s'})`. -/
theorem softmax_ifm_right_frp {m : ℕ} (hm : 0 < m) {f : V → ℝ} (hf : ∀ w : V, 0 < f w)
    {u v : V → E} {β f_m : V → ℝ} {t : V} (hβt : 0 < β t) (hfmt : 0 < f_m t)
    (hfac : ∀ s : V, inner ℝ (u t) (v s) = Real.log (β t * (ifmMatrix m f t s / f_m t)))
    (s s' : V) :
    inner ℝ (u t) (v s - v s') = Real.log (f s / f s') := by
  have hM : totalTokens f ≠ 0 := (totalTokens_pos hf).ne'
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have hft_ne : f t ≠ 0 := (hf t).ne'
  have hfs'_ne : f s' ≠ 0 := (hf s').ne'
  have hpos_s : 0 < β t * (ifmMatrix m f t s / f_m t) :=
    mul_pos hβt (div_pos (ifmMatrix_pos hm hf t s) hfmt)
  have hpos_s' : 0 < β t * (ifmMatrix m f t s' / f_m t) :=
    mul_pos hβt (div_pos (ifmMatrix_pos hm hf t s') hfmt)
  rw [inner_sub_right, hfac s, hfac s', ← Real.log_div hpos_s.ne' hpos_s'.ne']
  congr 1
  rw [ifmMatrix_def, ifmMatrix_def]
  field_simp [hβt.ne', hfmt.ne', hM, hm_ne, hft_ne, hfs'_ne]

/-- Appendix B left-hand `U`-vector difference formula: on the IFM,
`\langle u_t - u_{t'}, v_s \rangle = \log((\beta_t f_t f^m_{t'}) / (\beta_{t'} f_{t'} f^m_t))`. -/
theorem softmax_ifm_left_diff {m : ℕ} (hm : 0 < m) {f : V → ℝ} (hf : ∀ w : V, 0 < f w)
    {u v : V → E} {β f_m : V → ℝ} {t t' : V}
    (hβt : 0 < β t) (hβt' : 0 < β t') (hfmt : 0 < f_m t) (hfmt' : 0 < f_m t')
    (hfact : ∀ s : V, inner ℝ (u t) (v s) = Real.log (β t * (ifmMatrix m f t s / f_m t)))
    (hfact' : ∀ s : V, inner ℝ (u t') (v s) = Real.log (β t' * (ifmMatrix m f t' s / f_m t')))
    (s : V) :
    inner ℝ (u t - u t') (v s) =
      Real.log ((β t * f t * f_m t') / (β t' * f t' * f_m t)) := by
  have hM : totalTokens f ≠ 0 := (totalTokens_pos hf).ne'
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have hft'_ne : f t' ≠ 0 := (hf t').ne'
  have hfs_ne : f s ≠ 0 := (hf s).ne'
  have hpos_t : 0 < β t * (ifmMatrix m f t s / f_m t) :=
    mul_pos hβt (div_pos (ifmMatrix_pos hm hf t s) hfmt)
  have hpos_t' : 0 < β t' * (ifmMatrix m f t' s / f_m t') :=
    mul_pos hβt' (div_pos (ifmMatrix_pos hm hf t' s) hfmt')
  rw [inner_sub_left, hfact s, hfact' s, ← Real.log_div hpos_t.ne' hpos_t'.ne']
  congr 1
  rw [ifmMatrix_def, ifmMatrix_def]
  field_simp [hβt.ne', hβt'.ne', hfmt.ne', hfmt'.ne', hM, hm_ne, hft'_ne, hfs_ne]

/-- Symmetric frequency-ratios recovery: when `\beta_t = f^m_t / M_F` and
`\beta_{t'} = f^m_{t'} / M_F` for `0 < M_F`, left-hand `U`-differences recover
`\langle u_t - u_{t'}, v_s \rangle = \log(f_t / f_{t'})`. -/
theorem softmax_ifm_left_diff_of_beta_prop {m : ℕ} (hm : 0 < m) {f : V → ℝ} (hf : ∀ w : V, 0 < f w)
    {u v : V → E} {β f_m : V → ℝ} {M_F : ℝ} (hMF : 0 < M_F) {t t' : V}
    (hfmt : 0 < f_m t) (hfmt' : 0 < f_m t')
    (hβt_eq : β t = f_m t / M_F) (hβt'_eq : β t' = f_m t' / M_F)
    (hfact : ∀ s : V, inner ℝ (u t) (v s) = Real.log (β t * (ifmMatrix m f t s / f_m t)))
    (hfact' : ∀ s : V, inner ℝ (u t') (v s) = Real.log (β t' * (ifmMatrix m f t' s / f_m t')))
    (s : V) :
    inner ℝ (u t - u t') (v s) = Real.log (f t / f t') := by
  have hβt : 0 < β t := hβt_eq ▸ div_pos hfmt hMF
  have hβt' : 0 < β t' := hβt'_eq ▸ div_pos hfmt' hMF
  rw [softmax_ifm_left_diff hm hf hβt hβt' hfmt hfmt' hfact hfact' s, hβt_eq, hβt'_eq]
  congr 1
  have hft'_ne : f t' ≠ 0 := (hf t').ne'
  field_simp [hfmt.ne', hfmt'.ne', hMF.ne', hft'_ne]

/-- When `f_m` is taken to be the exact IFM row marginal `inflatedFreq (ifmMatrix m f)`, the
frequency factors cancel in left-hand `U`-differences, leaving
`\langle u_t - u_{t'}, v_s \rangle = \log(\beta_t / \beta_{t'})`. -/
theorem softmax_ifm_left_diff_of_ifm_marginal {m : ℕ} (hm : 0 < m) {f : V → ℝ}
    (hf : ∀ w : V, 0 < f w) {u v : V → E} {β f_m : V → ℝ} {t t' : V}
    (hβt : 0 < β t) (hβt' : 0 < β t')
    (hfmt_eq : f_m t = inflatedFreq (ifmMatrix m f) t)
    (hfmt'_eq : f_m t' = inflatedFreq (ifmMatrix m f) t')
    (hfact : ∀ s : V, inner ℝ (u t) (v s) = Real.log (β t * (ifmMatrix m f t s / f_m t)))
    (hfact' : ∀ s : V, inner ℝ (u t') (v s) = Real.log (β t' * (ifmMatrix m f t' s / f_m t')))
    (s : V) :
    inner ℝ (u t - u t') (v s) = Real.log (β t / β t') := by
  have hM : totalTokens f ≠ 0 := (totalTokens_pos hf).ne'
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hfmt_val : f_m t = 2 * (m : ℝ) * f t := by
    rw [hfmt_eq, inflatedFreq_ifmMatrix m hM t]
  have hfmt'_val : f_m t' = 2 * (m : ℝ) * f t' := by
    rw [hfmt'_eq, inflatedFreq_ifmMatrix m hM t']
  have hfmt : 0 < f_m t := by
    rw [hfmt_val]
    have hft := hf t
    positivity
  have hfmt' : 0 < f_m t' := by
    rw [hfmt'_val]
    have hft' := hf t'
    positivity
  rw [softmax_ifm_left_diff hm hf hβt hβt' hfmt hfmt' hfact hfact' s, hfmt_val, hfmt'_val]
  congr 1
  have hft_ne : f t ≠ 0 := (hf t).ne'
  have hft'_ne : f t' ≠ 0 := (hf t').ne'
  field_simp [hm_pos.ne', hft_ne, hft'_ne, hβt'.ne']

/-- When `f_m` is the exact IFM row marginal and `\beta_t = \beta_{t'}`, left-hand `U`-differences
vanish identically: `\langle u_t - u_{t'}, v_s \rangle = 0`. -/
theorem softmax_ifm_left_diff_eq_zero_of_ifm_marginal {m : ℕ} (hm : 0 < m) {f : V → ℝ}
    (hf : ∀ w : V, 0 < f w) {u v : V → E} {β f_m : V → ℝ} {t t' : V}
    (hβt : 0 < β t) (hβ_eq : β t = β t')
    (hfmt_eq : f_m t = inflatedFreq (ifmMatrix m f) t)
    (hfmt'_eq : f_m t' = inflatedFreq (ifmMatrix m f) t')
    (hfact : ∀ s : V, inner ℝ (u t) (v s) = Real.log (β t * (ifmMatrix m f t s / f_m t)))
    (hfact' : ∀ s : V, inner ℝ (u t') (v s) = Real.log (β t' * (ifmMatrix m f t' s / f_m t')))
    (s : V) :
    inner ℝ (u t - u t') (v s) = 0 := by
  have hβt' : 0 < β t' := hβ_eq ▸ hβt
  rw [softmax_ifm_left_diff_of_ifm_marginal hm hf hβt hβt' hfmt_eq hfmt'_eq hfact hfact' s,
    hβ_eq, div_self hβt'.ne', Real.log_one]

end SoftmaxFrequencyRatios

section NondegenerateWitness

/-- Intended-domain sanity check: on a 2-word vocabulary with row co-occurrences `(4, 0)` and
`β = 1 / 2`, `nonOccCount = 1`, `inflatedFreq = 4`, and the ansatz row yields softmax weights
`(1 / 2, 1 / 2)` with positive approximation error `1 / 2` and non-occurrence error `-1 / 2`. -/
theorem exists_nondegenerate_softmax_ansatz :
    ∃ (F : Fin 2 → Fin 2 → ℝ),
      nonOccCount F 0 = 1 ∧
      inflatedFreq F 0 = 4 ∧
      rowSoftmax (fun _ ↦ ansatzRow F 0 (1 / 2)) 0 0 = 1 / 2 ∧
      rowSoftmax (fun _ ↦ ansatzRow F 0 (1 / 2)) 0 1 = 1 / 2 := by
  let F : Fin 2 → Fin 2 → ℝ := fun _ s ↦ if s = 0 then 4 else 0
  have hF_nn : ∀ s : Fin 2, 0 ≤ F 0 s := fun s ↦ by
    fin_cases s <;> simp [F]
  have hf : inflatedFreq F 0 = 4 := by
    simp [inflatedFreq_def, F]
  have hn : nonOccCount F 0 = 1 := by
    rw [nonOccCount_def]
    have hfilt : Finset.univ.filter (fun l : Fin 2 ↦ F 0 l = 0) = {1} := by
      ext l
      fin_cases l <;> simp [F]
    rw [hfilt, Finset.card_singleton]
  have hβ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hn_pos : 0 < nonOccCount F 0 := by omega
  have hf_pos : 0 < inflatedFreq F 0 := by linarith
  refine ⟨F, hn, hf, ?_, ?_⟩
  · rw [rowSoftmax_ansatzRow_pos hn_pos hF_nn hf_pos hβ (by simp [F]), hf]
    simp [F]
  · rw [rowSoftmax_ansatzRow_zero hn_pos hF_nn hf_pos hβ (by simp [F]), hn]
    norm_num

end NondegenerateWitness

end Papers.arxiv_2205_00148

end
