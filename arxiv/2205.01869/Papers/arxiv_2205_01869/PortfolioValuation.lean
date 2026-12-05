module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Kapur, Sung-Pil Hong, "The College
   Application Problem", arXiv:2205.01869, https://arxiv.org/abs/2205.01869. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.Submodular
public import Mathlib.Probability.Distributions.Bernoulli

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Portfolio Valuation, Variable Elimination, Submodularity, and Risk Aversion

Formalizes Sections 1, 2.1, 2.2, 2.3, and 6.1 (variance identity) of Max Kapur and Sung-Pil Hong,
*The College Application Problem* (`arXiv:2205.01869`, 2022-05-03, English branch): random-utility
model, closed-form valuations, shift lemma, variable elimination, monotonicity, submodularity,
risk-aversion variance identity, and optimal portfolio existence. All declarations live in
`namespace Papers.arxiv_2205_01869`.

## Main declarations

* `portfolioUtilityRV`, `portfolioValRV`, `canonicalMarketMeasure`: random utility and product
  Bernoulli model.
* `attendProb`, `portfolioValClosed`, `portfolioValSigned`, `portfolioVal`,
  `portfolioValRV_eq_portfolioVal`: closed-form formulas and bridge.
* `portfolioVal_sub_const`, `portfolioValRV_sub_const`: shift invariance reducing baseline utility
  to `t₀ = 0`.
* `elimUtility`, `portfolioVal_insert_elim`, `portfolioValRV_insert_elim`: conditional
  variable-elimination recursion.
* `portfolioVal_monotone`, `portfolioVal_isSubmodular`, `portfolioValRV_monotone`,
  `portfolioValRV_isSubmodular`: monotonicity and submodularity.
* `portfolioValRV_sub_beta_variance_signed`, `portfolioValRV_sub_beta_variance_closed`,
  `portfolioValRV_sub_beta_variance`, `portfolioValRV_sub_beta_variance_rv`: risk-aversion
  variance identities.
* `IsFeasiblePortfolio`, `IsOptimalPortfolio`, `exists_isOptimalPortfolio`: budget-constrained
  optimization and existence.

## Source correspondence

*  (Section 1): `portfolioUtilityRV`, `portfolioValRV`,
  `IsFeasiblePortfolio`, `IsOptimalPortfolio`, `exists_isOptimalPortfolio`.
*  (Section 2.1): `attendProb`, `sum_attendProb_eq_one`,
  `portfolioValClosed`, `portfolioValClosed_eq_sum_insert`, `portfolioValClosed_eq_add_sum`,
  `portfolioVal`, `portfolioVal_eq_portfolioValClosed`, `portfolioVal_comp_equiv`,
  `portfolioVal_insert_of_le`, `portfolioValRV_eq_portfolioVal`,
  `portfolioValRV_eq_portfolioValClosed`.
*  (Section 2.1): `portfolioVal_sub_const`, `portfolioValRV_sub_const`.
*  (Section 2.2): `elimUtility`, `elimUtility_monotone`,
  `elimUtility_nonneg`, `portfolioVal_insert_elim_general`, `portfolioVal_insert_elim`,
  `portfolioValRV_insert_elim_general`, `portfolioValRV_insert_elim`.
*  (Section 2.3): `portfolioVal_monotone`, `portfolioVal_isSubmodular`,
  `portfolioValRV_monotone`, `portfolioValRV_isSubmodular`.
* Section 6.1: `portfolioValSigned`, `portfolioValRV_sub_beta_variance_signed`,
  `portfolioValRV_sub_beta_variance_closed`, `portfolioValRV_sub_beta_variance`,
  `portfolioValRV_sub_beta_variance_rv`, `riskAversion_closed_ne_resorted_witness`,
  `riskAversion_pos_tau_order_counterexample`, `riskAversion_positive_witness`.

## Formalization Notes

In Section 6.1, expanding `\mathrm{E}[X] - \beta \mathrm{Var}(X)` gives
`\sum_{j \in \{0\} \cup \mathcal{X}} f_j (t_j - \beta t_j^2) \prod_{i > j} (1 - f_i)` plus
`\beta v(\mathcal{X}; t)^2`, and identifying the first sum with `v(\mathcal{X}; \tau)` for
`\tau_j = t_j - \beta t_j^2` silently assumes `\tau` preserves the utility order of `t` and
`\tau_j \ge 0`. For `m = 2`, `t = (1, 2)`, `f = (1/2, 1/2)`, `\beta = 1`, `\mathcal{X} = \{0, 1\}`
(satisfying `0 < 1 \le 2` and `f_j \in (0, 1]`), `riskAversion_closed_ne_resorted_witness` proves
that the first term satisfies `portfolioValClosed 0 \tau f \mathcal{X} = -1`, whereas re-sorted
`portfolioVal 0 \tau f \mathcal{X} = -1/2` and `portfolioValRV` gives `0` (which after adding
`\beta v(\mathcal{X}; t)^2 = 25/16` gives total values `9/16`, `17/16`, and `25/16`). Even when
`\tau_j > 0` holds strictly — e.g., `t = (2, 5)`, `f = (1/2, 1/2)`, `\beta = 1/6`,
`\tau = (4/3, 5/6)` — order inversion still separates
`portfolioValClosed 0 \tau f \mathcal{X} = 3/4` from `portfolioVal 0 \tau f \mathcal{X} = 7/8` and
`9/4` from `19/8` (`riskAversion_pos_tau_order_counterexample`). We prove the unrestricted
identity in `portfolioValSigned` / `portfolioValClosed`, and `portfolioVal` / `portfolioValRV` forms
explicit monotonicity and nonnegativity hypotheses (with non-vacuity witness
`riskAversion_positive_witness`).
-/

@[expose] public section

namespace Papers.arxiv_2205_01869

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

/-! ### 1. Random Utility Model and Canonical Product Space -/

section RandomUtility
variable {m : ℕ} {Ω : Type*}

/-- Random portfolio utility `\max(t_0, \max_{j \in X} t_j Z_j(\omega))`. -/
noncomputable def portfolioUtilityRV (t₀ : ℝ) (t : Fin m → ℝ) (Z : Fin m → Ω → ℝ)
    (X : Finset (Fin m)) (ω : Ω) : ℝ := X.fold max t₀ (fun j ↦ t j * Z j ω)
theorem portfolioUtilityRV_def (t₀ : ℝ) (t : Fin m → ℝ) (Z : Fin m → Ω → ℝ)
    (X : Finset (Fin m)) (ω : Ω) :
    portfolioUtilityRV t₀ t Z X ω = X.fold max t₀ (fun j ↦ t j * Z j ω) := rfl
@[simp, grind =] theorem portfolioUtilityRV_empty (t₀ : ℝ) (t : Fin m → ℝ) (Z : Fin m → Ω → ℝ)
    (ω : Ω) : portfolioUtilityRV t₀ t Z ∅ ω = t₀ := rfl
@[simp] theorem portfolioUtilityRV_insert (t₀ : ℝ) (t : Fin m → ℝ) (Z : Fin m → Ω → ℝ)
    (k : Fin m) (X : Finset (Fin m)) (ω : Ω) :
    portfolioUtilityRV t₀ t Z (insert k X) ω =
      max (t k * Z k ω) (portfolioUtilityRV t₀ t Z X ω) := Finset.fold_insert_idem
/-- On a singleton `{k}`, `portfolioUtilityRV` equals `max (t k * Z k ω) t₀`. -/
theorem portfolioUtilityRV_singleton (t₀ : ℝ) (t : Fin m → ℝ) (Z : Fin m → Ω → ℝ)
    (k : Fin m) (ω : Ω) : portfolioUtilityRV t₀ t Z {k} ω = max (t k * Z k ω) t₀ := rfl
/-- Upper-bound characterization for `portfolioUtilityRV`. -/
theorem portfolioUtilityRV_le_iff (t₀ : ℝ) (t : Fin m → ℝ) (Z : Fin m → Ω → ℝ)
    (X : Finset (Fin m)) (ω : Ω) (c : ℝ) :
    portfolioUtilityRV t₀ t Z X ω ≤ c ↔ t₀ ≤ c ∧ ∀ j ∈ X, t j * Z j ω ≤ c := Finset.fold_max_le c
/-- Lower-bound characterization for `portfolioUtilityRV`. -/
theorem le_portfolioUtilityRV_iff (t₀ : ℝ) (t : Fin m → ℝ) (Z : Fin m → Ω → ℝ)
    (X : Finset (Fin m)) (ω : Ω) (c : ℝ) :
    c ≤ portfolioUtilityRV t₀ t Z X ω ↔ c ≤ t₀ ∨ ∃ j ∈ X, c ≤ t j * Z j ω := Finset.le_fold_max c
/-- `portfolioUtilityRV` is always at least `t₀`. -/
theorem le_portfolioUtilityRV_base (t₀ : ℝ) (t : Fin m → ℝ) (Z : Fin m → Ω → ℝ)
    (X : Finset (Fin m)) (ω : Ω) : t₀ ≤ portfolioUtilityRV t₀ t Z X ω :=
  (le_portfolioUtilityRV_iff t₀ t Z X ω t₀).mpr (Or.inl le_rfl)
/-- Pointwise monotonicity of `portfolioUtilityRV` in the portfolio `X`. -/
theorem portfolioUtilityRV_mono (t₀ : ℝ) (t : Fin m → ℝ) (Z : Fin m → Ω → ℝ) (ω : Ω) :
    Monotone (fun X ↦ portfolioUtilityRV t₀ t Z X ω) := fun _ Y hXY ↦ by
  rw [portfolioUtilityRV_le_iff]
  have hy := (portfolioUtilityRV_le_iff t₀ t Z Y ω (portfolioUtilityRV t₀ t Z Y ω)).mp le_rfl
  exact ⟨hy.1, fun j hj ↦ hy.2 j (hXY hj)⟩
/-- Pointwise submodularity of `X ↦ portfolioUtilityRV t₀ t Z X ω`. -/
theorem portfolioUtilityRV_isSubmodular (t₀ : ℝ) (t : Fin m → ℝ) (Z : Fin m → Ω → ℝ) (ω : Ω) :
    TauCeti.IsSubmodular (fun X ↦ portfolioUtilityRV t₀ t Z X ω) := by
  rw [TauCeti.isSubmodular_def]; intro A B
  have hun : portfolioUtilityRV t₀ t Z (A ∪ B) ω =
      max (portfolioUtilityRV t₀ t Z A ω) (portfolioUtilityRV t₀ t Z B ω) := by
    refine le_antisymm ?_ (max_le (portfolioUtilityRV_mono t₀ t Z ω Finset.subset_union_left)
      (portfolioUtilityRV_mono t₀ t Z ω Finset.subset_union_right))
    rw [portfolioUtilityRV_le_iff]
    have hA := (portfolioUtilityRV_le_iff t₀ t Z A ω (portfolioUtilityRV t₀ t Z A ω)).mp le_rfl
    have hB := (portfolioUtilityRV_le_iff t₀ t Z B ω (portfolioUtilityRV t₀ t Z B ω)).mp le_rfl
    exact ⟨le_max_of_le_left hA.1, fun j hj ↦ (Finset.mem_union.mp hj).elim
      (fun h ↦ le_max_of_le_left (hA.2 j h)) (fun h ↦ le_max_of_le_right (hB.2 j h))⟩
  have hinter : portfolioUtilityRV t₀ t Z (A ∩ B) ω ≤
      min (portfolioUtilityRV t₀ t Z A ω) (portfolioUtilityRV t₀ t Z B ω) :=
    le_min (portfolioUtilityRV_mono t₀ t Z ω Finset.inter_subset_left)
      (portfolioUtilityRV_mono t₀ t Z ω Finset.inter_subset_right)
  rw [hun]; linarith [max_add_min (portfolioUtilityRV t₀ t Z A ω) (portfolioUtilityRV t₀ t Z B ω)]
end RandomUtility

section RandomMeasurable
variable {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- `portfolioUtilityRV` is measurable whenever each admission variable `Z j` is measurable. -/
theorem measurable_portfolioUtilityRV (t₀ : ℝ) (t : Fin m → ℝ) {Z : Fin m → Ω → ℝ}
    (hZ : ∀ j, Measurable (Z j)) (X : Finset (Fin m)) :
    Measurable (portfolioUtilityRV t₀ t Z X) := by
  induction X using Finset.induction_on with
  | empty =>
    rw [show portfolioUtilityRV t₀ t Z ∅ = fun _ ↦ t₀ from funext (portfolioUtilityRV_empty t₀ t Z)]
    exact measurable_const
  | @insert k X _ ih =>
    rw [show portfolioUtilityRV t₀ t Z (insert k X) = fun ω ↦ max (t k * Z k ω)
      (portfolioUtilityRV t₀ t Z X ω) from funext (portfolioUtilityRV_insert t₀ t Z k X)]
    exact (measurable_const.mul (hZ k)).max ih
/-- `portfolioUtilityRV` is a.e.-measurable whenever each `Z j` is a.e.-measurable. -/
theorem aemeasurable_portfolioUtilityRV {P : Measure Ω} (t₀ : ℝ) (t : Fin m → ℝ)
    {Z : Fin m → Ω → ℝ} (hZ : ∀ j, AEMeasurable (Z j) P) (X : Finset (Fin m)) :
    AEMeasurable (portfolioUtilityRV t₀ t Z X) P := by
  induction X using Finset.induction_on with
  | empty =>
    rw [show portfolioUtilityRV t₀ t Z ∅ = fun _ ↦ t₀ from funext (portfolioUtilityRV_empty t₀ t Z)]
    exact aemeasurable_const
  | @insert k X _ ih =>
    rw [show portfolioUtilityRV t₀ t Z (insert k X) = fun ω ↦ max (t k * Z k ω)
      (portfolioUtilityRV t₀ t Z X ω) from funext (portfolioUtilityRV_insert t₀ t Z k X)]
    exact (aemeasurable_const.mul (hZ k)).max ih
private lemma ae_zero_or_one_of_hasLaw_bernoulli {P : Measure Ω} {X : Ω → ℝ} {p : I}
    (hX : HasLaw X Ber((1 : ℝ), 0, p) P) : ∀ᵐ ω ∂P, X ω = 1 ∨ X ω = 0 := by
  rw [HasLaw.ae_iff hX (p := fun x : ℝ ↦ x = 1 ∨ x = 0)]
  · rw [ae_iff]; exact bernoulliMeasure_apply_of_notMem_of_notMem p
      ((measurableSet_singleton (1 : ℝ)).union (measurableSet_singleton (0 : ℝ))).compl
      (· (Or.inl rfl)) (· (Or.inr rfl))
  · exact (measurable_id.eq measurable_const).or (measurable_id.eq measurable_const)
/-- Under `Z j ~ Ber(1, 0, f j)`, `portfolioUtilityRV` lies in `L^p` for every `p : ℝ≥0∞`. -/
theorem memLp_portfolioUtilityRV {P : Measure Ω} [IsProbabilityMeasure P] (t₀ : ℝ)
    (t : Fin m → ℝ) {f : Fin m → I} {Z : Fin m → Ω → ℝ}
    (hlaw : ∀ j, HasLaw (Z j) Ber((1 : ℝ), 0, f j) P) (X : Finset (Fin m)) (p : ℝ≥0∞) :
    MemLp (portfolioUtilityRV t₀ t Z X) p P := by
  refine (memLp_top_of_bound
    (aemeasurable_portfolioUtilityRV t₀ t (fun j ↦ (hlaw j).aemeasurable) X).aestronglyMeasurable
    (|t₀| + ∑ j ∈ X, |t j|) ?_).mono_exponent le_top
  filter_upwards [ae_all_iff.mpr fun j ↦ ae_zero_or_one_of_hasLaw_bernoulli (hlaw j)] with ω hω
  rw [Real.norm_eq_abs]; induction X using Finset.induction_on with
  | empty => simp
  | @insert k X hk ih =>
    rw [portfolioUtilityRV_insert, Finset.sum_insert hk]
    have hzk : |t k * Z k ω| ≤ |t k| := by rcases hω k with h | h <;> simp [h]
    have hsnn : 0 ≤ ∑ j ∈ X, |t j| := Finset.sum_nonneg fun j _ ↦ abs_nonneg (t j)
    exact abs_le.mpr ⟨le_max_of_le_right (by linarith [abs_le.mp ih, abs_nonneg (t k)]),
      max_le (by linarith [abs_le.mp hzk, abs_nonneg t₀, hsnn])
        (by linarith [abs_le.mp ih, abs_nonneg (t k)])⟩
/-- Under `Z j ~ Ber(1, 0, f j)`, `portfolioUtilityRV` is integrable. -/
theorem integrable_portfolioUtilityRV {P : Measure Ω} [IsProbabilityMeasure P] (t₀ : ℝ)
    (t : Fin m → ℝ) {f : Fin m → I} {Z : Fin m → Ω → ℝ}
    (hlaw : ∀ j, HasLaw (Z j) Ber((1 : ℝ), 0, f j) P) (X : Finset (Fin m)) :
    Integrable (portfolioUtilityRV t₀ t Z X) P :=
  (memLp_portfolioUtilityRV t₀ t hlaw X 1).integrable le_rfl
/-- Expected portfolio valuation `\mathrm{E}[\max\{t_0, \max_{j \in X} t_j Z_j\}]` under `P`. -/
noncomputable def portfolioValRV (P : Measure Ω) (t₀ : ℝ) (t : Fin m → ℝ)
    (Z : Fin m → Ω → ℝ) (X : Finset (Fin m)) : ℝ := ∫ ω, portfolioUtilityRV t₀ t Z X ω ∂P
theorem portfolioValRV_def (P : Measure Ω) (t₀ : ℝ) (t : Fin m → ℝ) (Z : Fin m → Ω → ℝ)
    (X : Finset (Fin m)) : portfolioValRV P t₀ t Z X = ∫ ω, portfolioUtilityRV t₀ t Z X ω ∂P := rfl
@[simp, grind =] theorem portfolioValRV_empty (P : Measure Ω) [IsProbabilityMeasure P] (t₀ : ℝ)
    (t : Fin m → ℝ) (Z : Fin m → Ω → ℝ) : portfolioValRV P t₀ t Z ∅ = t₀ := by
  simp [portfolioValRV_def]
end RandomMeasurable

section CanonicalSpace
/-- Canonical product probability measure `\bigotimes_{j=0}^{m-1} \mathrm{Ber}(1, 0, f_j)`. -/
noncomputable def canonicalMarketMeasure {m : ℕ} (f : Fin m → I) : Measure (Fin m → ℝ) :=
  Measure.pi (fun j ↦ Ber((1 : ℝ), 0, f j))
theorem canonicalMarketMeasure_def {m : ℕ} (f : Fin m → I) :
    canonicalMarketMeasure f = Measure.pi (fun j ↦ Ber((1 : ℝ), 0, f j)) := rfl
/-- `canonicalMarketMeasure f` is a probability measure. -/
instance instIsProbabilityMeasureCanonicalMarketMeasure {m : ℕ} (f : Fin m → I) :
    IsProbabilityMeasure (canonicalMarketMeasure f) := by
  rw [canonicalMarketMeasure_def]; infer_instance
/-- Under `canonicalMarketMeasure f`, coordinate projections are mutually independent. -/
theorem iIndepFun_eval_canonicalMarketMeasure {m : ℕ} (f : Fin m → I) :
    iIndepFun (fun j (ω : Fin m → ℝ) ↦ ω j) (canonicalMarketMeasure f) := by
  rw [canonicalMarketMeasure_def]; exact iIndepFun_pi (X := fun _ (x : ℝ) ↦ x) fun _ ↦
    aemeasurable_id
/-- Under `canonicalMarketMeasure f`, the `j`-th coordinate has law `Ber(1, 0, f j)`. -/
theorem hasLaw_eval_canonicalMarketMeasure {m : ℕ} (f : Fin m → I) (j : Fin m) :
    HasLaw (fun ω : Fin m → ℝ ↦ ω j) Ber((1 : ℝ), 0, f j) (canonicalMarketMeasure f) :=
  (measurePreserving_eval (fun i ↦ Ber((1 : ℝ), 0, f i)) j).hasLaw
end CanonicalSpace

/-! ### 2. Closed-Form Valuation Formulas -/

section ClosedForm
variable {m : ℕ}

/-- Attendance probability `p_j(\mathcal{X})` for option `j : Option (Fin m)`. -/
noncomputable def attendProb (f : Fin m → ℝ) (X : Finset (Fin m)) (j : Option (Fin m)) : ℝ :=
  match j with
  | none => ∏ i ∈ X, (1 - f i)
  | some k => if k ∈ X then f k * ∏ i ∈ X with k < i, (1 - f i) else 0
theorem attendProb_def (f : Fin m → ℝ) (X : Finset (Fin m)) (j : Option (Fin m)) :
    attendProb f X j = match j with
      | none => ∏ i ∈ X, (1 - f i)
      | some k => if k ∈ X then f k * ∏ i ∈ X with k < i, (1 - f i) else 0 := rfl
@[simp, grind =] theorem attendProb_none (f : Fin m → ℝ) (X : Finset (Fin m)) :
    attendProb f X none = ∏ i ∈ X, (1 - f i) := rfl
@[simp, grind =] theorem attendProb_some (f : Fin m → ℝ) (X : Finset (Fin m)) (k : Fin m) :
    attendProb f X (some k) = if k ∈ X then f k * ∏ i ∈ X with k < i, (1 - f i) else 0 := rfl
/-- Evaluation of `attendProb` at `some k` when `k ∈ X`. -/
theorem attendProb_some_of_mem (f : Fin m → ℝ) {X : Finset (Fin m)} {k : Fin m} (hk : k ∈ X) :
    attendProb f X (some k) = f k * ∏ i ∈ X with k < i, (1 - f i) := by simp [hk]
/-- Evaluation of `attendProb` at `some k` when `k ∉ X`. -/
theorem attendProb_some_of_notMem (f : Fin m → ℝ) {X : Finset (Fin m)} {k : Fin m} (hk : k ∉ X) :
    attendProb f X (some k) = 0 := by simp [hk]
/-- Nonnegativity of attendance probabilities when `0 ≤ f j ≤ 1` for all `j`. -/
theorem attendProb_nonneg {f : Fin m → ℝ} (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (X : Finset (Fin m))
    (j : Option (Fin m)) : 0 ≤ attendProb f X j := by
  cases j with
  | none => exact Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hf i).2
  | some k =>
    simp only [attendProb_some]; split_ifs
    · exact mul_nonneg (hf k).1 (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hf i).2)
    · exact le_rfl
private lemma prod_add_sum_attend_eq_one (f : Fin m → ℝ) (X : Finset (Fin m)) :
    (∏ i ∈ X, (1 - f i)) + ∑ k ∈ X, f k * ∏ i ∈ X with k < i, (1 - f i) = 1 := by
  induction X using Finset.induction_on_max with
  | empty => simp
  | @insert a s ha ih =>
    have ha_not : a ∉ s := fun h ↦ (ha a h).false
    rw [Finset.prod_insert ha_not, Finset.sum_insert ha_not,
      show (insert a s).filter (a < ·) = ∅ from by
        ext i; simp only [Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty, iff_false,
          not_and]; rintro (rfl | hi); exacts [lt_irrefl _, not_lt_of_gt (ha i hi)],
      Finset.prod_empty, mul_one,
      show ∑ k ∈ s, f k * ∏ i ∈ (insert a s).filter (k < ·), (1 - f i) =
        (1 - f a) * ∑ k ∈ s, f k * ∏ i ∈ s.filter (k < ·), (1 - f i) from by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [show (insert a s).filter (k < ·) = insert a (s.filter (k < ·)) from by
            ext i; simp only [Finset.mem_filter, Finset.mem_insert]
            exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim Or.inl (fun h ↦ Or.inr ⟨h, h2⟩), fun h ↦
              h.elim (fun r ↦ ⟨Or.inl r, r ▸ ha k hk⟩) (fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩)⟩,
          Finset.prod_insert (fun hm ↦ ha_not (Finset.mem_filter.mp hm).1)]; ring]
    linear_combination (1 - f a) * ih
/-- The attendance probabilities `attendProb f X j` sum to `1` over `j : Option (Fin m)`. -/
theorem sum_attendProb_eq_one (f : Fin m → ℝ) (X : Finset (Fin m)) :
    ∑ j : Option (Fin m), attendProb f X j = 1 := by
  rw [Fintype.sum_option, attendProb_none,
    ← Finset.sum_subset (Finset.subset_univ X) (fun k _ hk ↦ by simp [hk])]
  simpa only [Finset.sum_congr rfl fun k hk ↦ attendProb_some_of_mem f hk] using
    prod_add_sum_attend_eq_one f X

/-- Index-ordered closed-form portfolio valuation `t_0 p_0(X) + \sum_{j=0}^{m-1} t_j p_j(X)`. -/
noncomputable def portfolioValClosed (t₀ : ℝ) (t f : Fin m → ℝ) (X : Finset (Fin m)) : ℝ :=
  t₀ * attendProb f X none + ∑ j : Fin m, t j * attendProb f X (some j)
theorem portfolioValClosed_def (t₀ : ℝ) (t f : Fin m → ℝ) (X : Finset (Fin m)) :
    portfolioValClosed t₀ t f X =
      t₀ * attendProb f X none + ∑ j : Fin m, t j * attendProb f X (some j) := rfl
@[simp, grind =] theorem portfolioValClosed_empty (t₀ : ℝ) (t f : Fin m → ℝ) :
    portfolioValClosed t₀ t f ∅ = t₀ := by simp [portfolioValClosed_def]
/-- Summation over `\{0\} \cup \mathcal{X}` matching the closed form in the source paper. -/
theorem portfolioValClosed_eq_sum_insert (t₀ : ℝ) (t f : Fin m → ℝ) (X : Finset (Fin m)) :
    portfolioValClosed t₀ t f X =
      ∑ j ∈ insert none (X.image some), Option.elim j t₀ t * attendProb f X j := by
  rw [Finset.sum_insert (by simp), Option.elim_none, Finset.sum_image (by simp)]
  simp only [Option.elim_some, portfolioValClosed_def]; congr 1
  exact (Finset.sum_subset (Finset.subset_univ X) (fun j _ hj ↦ by simp [hj])).symm
/-- Expanded sum form
`t_0 \prod_{i \in X}(1 - f_i) + \sum_{j \in X} f_j t_j \prod_{i \in X, j < i}(1 - f_i)`. -/
theorem portfolioValClosed_eq_add_sum (t₀ : ℝ) (t f : Fin m → ℝ) (X : Finset (Fin m)) :
    portfolioValClosed t₀ t f X =
      t₀ * (∏ i ∈ X, (1 - f i)) + ∑ j ∈ X, f j * t j * ∏ i ∈ X with j < i, (1 - f i) := by
  rw [portfolioValClosed_eq_sum_insert, Finset.sum_insert (by simp), Option.elim_none,
    attendProb_none, Finset.sum_image (by simp)]
  congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Option.elim_some, attendProb_some_of_mem f hj]; ring

/-- General rank-ordered signed closed-form valuation with product order determined by `rank`. -/
noncomputable def portfolioValSigned (t₀ : ℝ) (t f rank : Fin m → ℝ) (X : Finset (Fin m)) : ℝ :=
  t₀ * (∏ i ∈ X, (1 - f i)) + ∑ j ∈ X, f j * t j *
    ∏ i ∈ X with (rank j < rank i ∨ (rank j = rank i ∧ j < i)), (1 - f i)
theorem portfolioValSigned_def (t₀ : ℝ) (t f rank : Fin m → ℝ) (X : Finset (Fin m)) :
    portfolioValSigned t₀ t f rank X = t₀ * (∏ i ∈ X, (1 - f i)) + ∑ j ∈ X, f j * t j *
      ∏ i ∈ X with (rank j < rank i ∨ (rank j = rank i ∧ j < i)), (1 - f i) := rfl
@[simp, grind =] theorem portfolioValSigned_empty (t₀ : ℝ) (t f rank : Fin m → ℝ) :
    portfolioValSigned t₀ t f rank ∅ = t₀ := by simp [portfolioValSigned_def]
/-- When `rank` is monotone, `portfolioValSigned` coincides with `portfolioValClosed`. -/
theorem portfolioValSigned_eq_portfolioValClosed_of_monotone (t₀ : ℝ) (t f : Fin m → ℝ)
    {rank : Fin m → ℝ} (hrank : Monotone rank) (X : Finset (Fin m)) :
    portfolioValSigned t₀ t f rank X = portfolioValClosed t₀ t f X := by
  rw [portfolioValSigned_def, portfolioValClosed_eq_add_sum]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
  exact Finset.prod_congr (by
    ext i; simp only [Finset.mem_filter, and_congr_right_iff]; intro _
    exact ⟨fun h ↦ h.elim (fun hlt ↦ by_contra fun hn ↦ hlt.not_ge (hrank (not_lt.mp hn)))
      And.right, fun h ↦ (hrank h.le).lt_or_eq.elim Or.inl fun heq ↦ Or.inr ⟨heq, h⟩⟩)
    fun _ _ ↦ rfl

/-- General rank-order closed-form portfolio valuation with tie-breaking by index `j < i`. -/
noncomputable def portfolioVal (t₀ : ℝ) (t f : Fin m → ℝ) (X : Finset (Fin m)) : ℝ :=
  t₀ * (∏ i ∈ X, (1 - f i)) +
    ∑ j ∈ X, f j * t j * ∏ i ∈ X with (t j < t i ∨ (t j = t i ∧ j < i)), (1 - f i)
theorem portfolioVal_def (t₀ : ℝ) (t f : Fin m → ℝ) (X : Finset (Fin m)) :
    portfolioVal t₀ t f X = t₀ * (∏ i ∈ X, (1 - f i)) +
      ∑ j ∈ X, f j * t j * ∏ i ∈ X with (t j < t i ∨ (t j = t i ∧ j < i)), (1 - f i) := rfl
/-- `portfolioVal` is `portfolioValSigned` with `rank = t`. -/
theorem portfolioVal_eq_portfolioValSigned (t₀ : ℝ) (t f : Fin m → ℝ) (X : Finset (Fin m)) :
    portfolioVal t₀ t f X = portfolioValSigned t₀ t f t X := rfl
@[simp, grind =] theorem portfolioVal_empty (t₀ : ℝ) (t f : Fin m → ℝ) :
    portfolioVal t₀ t f ∅ = t₀ := by simp [portfolioVal_def]
/-- On a singleton `{k}`, `portfolioVal` equals `(1 - f k) * t₀ + f k * t k`. -/
theorem portfolioVal_singleton (t₀ : ℝ) (t f : Fin m → ℝ) (k : Fin m) :
    portfolioVal t₀ t f {k} = (1 - f k) * t₀ + f k * t k := by
  simp only [portfolioVal_def, Finset.prod_singleton, Finset.sum_singleton]
  rw [show ({k} : Finset (Fin m)).filter (fun i ↦ t k < t i ∨ (t k = t i ∧ k < i)) = ∅ from by
      ext i; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
        not_and]; rintro rfl; simp, Finset.prod_empty]; ring
/-- When `t` is monotone, `portfolioVal` coincides with `portfolioValClosed`. -/
theorem portfolioVal_eq_portfolioValClosed (t₀ : ℝ) {t : Fin m → ℝ} (ht : Monotone t)
    (f : Fin m → ℝ) (X : Finset (Fin m)) :
    portfolioVal t₀ t f X = portfolioValClosed t₀ t f X :=
  portfolioValSigned_eq_portfolioValClosed_of_monotone t₀ t f ht X

private lemma portfolioValSigned_comp_sort (t₀ : ℝ) (t f rank : Fin m → ℝ) (X : Finset (Fin m)) :
    portfolioValSigned t₀ t f rank X = portfolioValClosed t₀ (t ∘ Tuple.sort rank)
      (f ∘ Tuple.sort rank) (X.map (Tuple.sort rank).symm.toEmbedding) := by
  let e := Tuple.sort rank
  have hrel : ∀ j' i' : Fin m,
      (rank (e j') < rank (e i') ∨ (rank (e j') = rank (e i') ∧ e j' < e i')) ↔ j' < i' :=
    fun j' i' ↦ ⟨fun h ↦ h.elim (fun hlt ↦ by_contra fun hn ↦ hlt.not_ge
        (Tuple.monotone_sort rank (not_lt.mp hn))) (fun ⟨heq, hij⟩ ↦ by_contra fun hn ↦
        hij.not_ge (Tuple.isStable_sort rank (not_lt.mp hn) heq.symm)),
      fun h ↦ (Tuple.monotone_sort rank h.le).lt_or_eq.elim Or.inl fun heq ↦
        Or.inr ⟨heq, lt_of_le_of_ne (Tuple.isStable_sort rank h.le heq) (e.injective.ne h.ne)⟩⟩
  rw [portfolioValSigned_def, portfolioValClosed_eq_add_sum,
    show ∏ i ∈ X, (1 - f i) = ∏ i' ∈ X.map e.symm.toEmbedding, (1 - (f ∘ e) i') from by
      rw [Finset.prod_map]; exact Finset.prod_congr rfl fun i _ ↦ by simp [e]]
  congr 1; rw [Finset.sum_map]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Equiv.toEmbedding_apply, Function.comp_apply, Equiv.apply_symm_apply]; congr 1
  rw [Finset.filter_map, Finset.prod_map]
  exact Finset.prod_congr (by
    ext i; simp only [Finset.mem_filter, Function.comp_apply, and_congr_right_iff]
    intro _; simpa [e] using hrel (e.symm j) (e.symm i)) fun _ _ ↦ by simp

private lemma portfolioVal_eq_sum_image (t₀ : ℝ) (t f : Fin m → ℝ) (X : Finset (Fin m)) :
    portfolioVal t₀ t f X = t₀ * (∏ i ∈ X, (1 - f i)) + ∑ v ∈ X.image t,
      v * (∏ i ∈ X with v < t i, (1 - f i)) * (1 - ∏ i ∈ X with t i = v, (1 - f i)) := by
  rw [portfolioVal_def, ← Finset.sum_fiberwise_of_maps_to (g := t) (t := X.image t)
    (fun j hj ↦ Finset.mem_image_of_mem t hj)]
  congr 1; refine Finset.sum_congr rfl fun v _ ↦ ?_; let S := X.filter (fun i ↦ t i = v)
  rw [show ∑ j ∈ S, f j * t j * ∏ i ∈ X with (t j < t i ∨ (t j = t i ∧ j < i)), (1 - f i) =
      v * (∏ i ∈ X with v < t i, (1 - f i)) * ∑ j ∈ S, f j * ∏ i ∈ S with j < i, (1 - f i)
      from by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have htj : t j = v := (Finset.mem_filter.mp hj).2
    rw [show X.filter (fun i ↦ t j < t i ∨ (t j = t i ∧ j < i)) =
        (X.filter (fun i ↦ v < t i)) ∪ (S.filter (fun i ↦ j < i)) from by
        ext i; simp only [Finset.mem_filter, Finset.mem_union, S, htj]; tauto,
      Finset.prod_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ (Finset.mem_filter.mp h1).2.ne'
        (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2), htj]; ring]
  congr 1; linarith [prod_add_sum_attend_eq_one f S]

/-- Permutation invariance of `portfolioVal` (even when `t` has ties). -/
theorem portfolioVal_comp_equiv (e : Fin m ≃ Fin m) (t₀ : ℝ) (t f : Fin m → ℝ)
    (X : Finset (Fin m)) :
    portfolioVal t₀ (t ∘ e) (f ∘ e) X = portfolioVal t₀ t f (X.map e.toEmbedding) := by
  rw [portfolioVal_eq_sum_image, portfolioVal_eq_sum_image,
    show X.image (t ∘ e) = (X.map e.toEmbedding).image t from by
      ext v; simp only [Finset.mem_image, Finset.mem_map, Equiv.toEmbedding_apply,
        Function.comp_apply]
      exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨e a, ⟨a, ha, rfl⟩, h⟩, fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨a, ha, h⟩⟩,
    show ∏ i ∈ X, (1 - (f ∘ e) i) = ∏ i ∈ X.map e.toEmbedding, (1 - f i) from by
      rw [Finset.prod_map]; rfl]
  congr 1; refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [show ∏ i ∈ X with v < (t ∘ e) i, (1 - (f ∘ e) i) =
        ∏ i ∈ X.map e.toEmbedding with v < t i, (1 - f i) from by
      rw [Finset.filter_map, Finset.prod_map]; rfl,
    show ∏ i ∈ X with (t ∘ e) i = v, (1 - (f ∘ e) i) =
        ∏ i ∈ X.map e.toEmbedding with t i = v, (1 - f i) from by
      rw [Finset.filter_map, Finset.prod_map]; rfl]

/-- When `r i ≤ r j → t i ≤ t j`, `portfolioValSigned` coincides with `portfolioVal`. -/
theorem portfolioValSigned_eq_portfolioVal_of_imp_le (t₀ : ℝ) {t r : Fin m → ℝ}
    (hr : ∀ i j, r i ≤ r j → t i ≤ t j) (f : Fin m → ℝ) (X : Finset (Fin m)) :
    portfolioValSigned t₀ t f r X = portfolioVal t₀ t f X := by
  let e := Tuple.sort r
  have hte : Monotone (t ∘ e) := fun i j hij ↦ hr (e i) (e j) (Tuple.monotone_sort r hij)
  rw [portfolioValSigned_comp_sort, ← portfolioVal_eq_portfolioValClosed t₀ hte,
    portfolioVal_comp_equiv]
  congr 1; ext i; simp [e]

/-- Inserting `k ∉ X` whose utility `t k` dominates all `t j` (`j ∈ X`) updates `portfolioVal`
via `(1 - f k) * portfolioVal t₀ t f X + f k * t k`. -/
theorem portfolioVal_insert_of_le (t₀ : ℝ) (t f : Fin m → ℝ) {k : Fin m} {X : Finset (Fin m)}
    (hk : k ∉ X) (hle : ∀ j ∈ X, t j ≤ t k) :
    portfolioVal t₀ t f (insert k X) = (1 - f k) * portfolioVal t₀ t f X + f k * t k := by
  have hk_not : ∀ P : Fin m → Prop, ∀ [DecidablePred P], k ∉ X.filter P := fun P _ hm ↦
    hk (Finset.mem_filter.mp hm).1
  let term : Finset (Fin m) → ℝ → ℝ := fun S v ↦
    v * (∏ i ∈ S with v < t i, (1 - f i)) * (1 - ∏ i ∈ S with t i = v, (1 - f i))
  have htop : term (insert k X) (t k) = (1 - f k) * term X (t k) + f k * t k := by
    simp only [term, Finset.filter_insert, lt_irrefl (t k), ↓reduceIte,
      show X.filter (fun i ↦ t k < t i) = ∅ from by
        ext i; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        exact fun hi ↦ not_lt_of_ge (hle i hi),
      Finset.prod_empty, mul_one, Finset.prod_insert (hk_not _)]; ring
  have hlt : ∑ v ∈ (X.image t).erase (t k), term (insert k X) v =
      (1 - f k) * ∑ v ∈ (X.image t).erase (t k), term X v := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v hv ↦ ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hv)
    have hlt_j : t j < t k := lt_of_le_of_ne (hle j hj) (Finset.ne_of_mem_erase hv)
    simp only [term, Finset.filter_insert, hlt_j, ↓reduceIte, hlt_j.ne',
      Finset.prod_insert (hk_not _)]; ring
  rw [portfolioVal_eq_sum_image, portfolioVal_eq_sum_image, Finset.image_insert,
    Finset.prod_insert hk]
  change t₀ * ((1 - f k) * ∏ i ∈ X, (1 - f i)) +
      ∑ v ∈ insert (t k) (X.image t), term (insert k X) v =
    (1 - f k) * (t₀ * ∏ i ∈ X, (1 - f i) + ∑ v ∈ X.image t, term X v) + f k * t k
  by_cases hv₀ : t k ∈ X.image t
  · rw [Finset.insert_eq_of_mem hv₀, ← Finset.add_sum_erase _ _ hv₀,
      ← Finset.add_sum_erase (X.image t) (term X) hv₀, htop, hlt]; ring
  · rw [Finset.erase_eq_of_notMem hv₀] at hlt
    have hX_eq : X.filter (fun i ↦ t i = t k) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      exact fun hi hti ↦ hv₀ (Finset.mem_image.mpr ⟨i, hi, hti⟩)
    rw [Finset.sum_insert hv₀, htop, show term X (t k) = 0 by simp [term, hX_eq], hlt]; ring

/-- Nonnegativity of `portfolioVal` when `0 ≤ f j ≤ 1`, `0 ≤ t₀`, and `∀ j, t₀ ≤ t j`. -/
theorem portfolioVal_nonneg {t₀ : ℝ} {t f : Fin m → ℝ}
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (ht₀ : 0 ≤ t₀) (ht : ∀ j, t₀ ≤ t j) (X : Finset (Fin m)) :
    0 ≤ portfolioVal t₀ t f X := by
  rw [portfolioVal_def]
  exact add_nonneg (mul_nonneg ht₀ (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hf i).2))
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (hf j).1 (ht₀.trans (ht j)))
      (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hf i).2))

/-- Upper bound `portfolioVal 0 t f X ≤ ∑ j ∈ X, f j * t j` (union bound). -/
theorem portfolioVal_le_sum {t f : Fin m → ℝ}
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (ht : ∀ j, 0 ≤ t j) (X : Finset (Fin m)) :
    portfolioVal 0 t f X ≤ ∑ j ∈ X, f j * t j := by
  rw [portfolioVal_def, zero_mul, zero_add]
  refine Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_right (mul_nonneg (hf j).1 (ht j)) ?_
  exact Finset.prod_le_one₀ (fun i _ ↦ sub_nonneg.mpr (hf i).2) (fun i _ ↦ sub_le_self 1 (hf i).1)
end ClosedForm

/-! ### 3. Probability-to-Closed-Form Bridge -/

section Bridge

private lemma integral_comp_portfolioUtilityRV_canonical_monotone {m : ℕ} (t₀ : ℝ)
    {t : Fin m → ℝ} (hmono : Monotone t) (ht₀ : 0 ≤ t₀) (ht : ∀ j, t₀ ≤ t j)
    (f : Fin m → I) (X : Finset (Fin m)) (φ : ℝ → ℝ) :
    AEStronglyMeasurable
        (fun z : Fin m → ℝ ↦ φ (portfolioUtilityRV t₀ t (fun j ω ↦ ω j) X z))
        (canonicalMarketMeasure f) ∧
      ∫ z : Fin m → ℝ, φ (portfolioUtilityRV t₀ t (fun j ω ↦ ω j) X z)
          ∂(canonicalMarketMeasure f) =
        φ t₀ * attendProb (fun j ↦ (f j : ℝ)) X none +
          ∑ j : Fin m, φ (t j) * attendProb (fun j ↦ (f j : ℝ)) X (some j) := by
  let μ := canonicalMarketMeasure f
  let Anone : Set (Fin m → ℝ) := (X : Set (Fin m)).pi fun _ ↦ {(0 : ℝ)}
  let Asome : Fin m → Set (Fin m → ℝ) := fun k ↦
    ((X.filter (k ≤ ·) : Finset (Fin m)) : Set (Fin m)).pi fun i ↦ if i = k then {(1 : ℝ)} else {0}
  have hAn : MeasurableSet Anone :=
    MeasurableSet.pi X.countable_toSet fun _ _ ↦ measurableSet_singleton 0
  have hAs : ∀ k, MeasurableSet (Asome k) := fun k ↦ MeasurableSet.pi
    (X.filter (k ≤ ·)).countable_toSet fun i _ ↦ by split_ifs <;> exact measurableSet_singleton _
  have hμn : μ.real Anone = attendProb (fun j ↦ (f j : ℝ)) X none := by
    dsimp only [μ, Anone]; rw [measureReal_def, canonicalMarketMeasure_def, Measure.pi_pi_finset,
      ENNReal.toReal_prod, attendProb_none]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [← measureReal_def]
      exact bernoulliMeasure_real_apply_of_notMem_of_mem (f i)
        (measurableSet_singleton 0) (by norm_num) rfl
  have hμs : ∀ k ∈ X, μ.real (Asome k) = attendProb (fun j ↦ (f j : ℝ)) X (some k) := fun k hk ↦ by
    have hsplit : X.filter (k ≤ ·) = insert k (X.filter (k < ·)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨hi, hki⟩ ↦ hki.eq_or_lt.elim (fun r ↦ Or.inl r.symm) (fun h ↦ Or.inr ⟨hi, h⟩),
        fun h ↦ h.elim (fun r ↦ ⟨r ▸ hk, r ▸ le_rfl⟩) (fun ⟨hi, hlt⟩ ↦ ⟨hi, hlt.le⟩)⟩
    dsimp only [μ, Asome]; rw [measureReal_def, canonicalMarketMeasure_def, Measure.pi_pi_finset,
      ENNReal.toReal_prod, hsplit, Finset.prod_insert (fun h ↦ (Finset.mem_filter.mp h).2.false),
      attendProb_some_of_mem _ hk]
    congr 1
    · simp only [↓reduceIte, ← measureReal_def]
      exact bernoulliMeasure_real_apply_of_mem_of_notMem (f k)
        (measurableSet_singleton 1) rfl (by norm_num)
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp only [(Finset.mem_filter.mp hi).2.ne', ↓reduceIte, ← measureReal_def]
      exact bernoulliMeasure_real_apply_of_notMem_of_mem (f i)
        (measurableSet_singleton 0) (by norm_num) rfl
  let F : (Fin m → ℝ) → ℝ := fun z ↦
    Anone.indicator (fun _ ↦ φ t₀) z + ∑ k ∈ X, (Asome k).indicator (fun _ ↦ φ (t k)) z
  have hae : (fun z : Fin m → ℝ ↦ φ (portfolioUtilityRV t₀ t (fun j ω ↦ ω j) X z)) =ᵐ[μ] F := by
    filter_upwards [ae_all_iff.mpr fun i ↦
      ae_zero_or_one_of_hasLaw_bernoulli (hasLaw_eval_canonicalMarketMeasure f i)] with z hz
    dsimp only [F]; by_cases hall0 : ∀ i ∈ X, z i = 0
    · rw [show portfolioUtilityRV t₀ t (fun j ω ↦ ω j) X z = t₀ from le_antisymm
          ((portfolioUtilityRV_le_iff _ _ _ _ _ _).mpr ⟨le_rfl, fun j hj ↦ by
            simpa [hall0 j hj] using ht₀⟩) (le_portfolioUtilityRV_base _ _ _ _ _),
        Set.indicator_of_mem (fun i hi ↦ hall0 i hi), Finset.sum_eq_zero fun k hk ↦
          Set.indicator_of_notMem (fun hm ↦ by linarith [hall0 k hk, (show z k = 1 from by
            simpa using hm k (Finset.mem_filter.mpr ⟨hk, le_rfl⟩))]) _, add_zero]
    · push Not at hall0; obtain ⟨j₀, hj₀, hj₀ne⟩ := hall0
      let S := X.filter (fun i ↦ z i = 1)
      have hSne : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨hj₀, (hz j₀).resolve_right hj₀ne⟩⟩
      let k := S.max' hSne; have hk_mem := Finset.max'_mem S hSne
      have hkX : k ∈ X := (Finset.mem_filter.mp hk_mem).1
      have hzk1 : z k = 1 := (Finset.mem_filter.mp hk_mem).2
      have hsome : z ∈ Asome k := fun i hi ↦ by
        have hki := (Finset.mem_filter.mp hi).2; dsimp only; split_ifs with hik
        · simpa [hik] using hzk1
        · exact (hz i).elim (fun hi1 ↦ absurd (Finset.le_max' S i (Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hi).1, hi1⟩)) (lt_of_le_of_ne hki (Ne.symm hik)).not_ge)
            (fun hi0 ↦ by simpa using hi0)
      rw [show portfolioUtilityRV t₀ t (fun j ω ↦ ω j) X z = t k from le_antisymm (by
          rw [portfolioUtilityRV_le_iff]; refine ⟨ht k, fun j hj ↦ ?_⟩
          rcases le_or_gt j k with hjk | hkj
          · rcases hz j with hj1 | hj0 <;> simp [*, hmono hjk, ht₀.trans (ht k)]
          · have hj0 : z j = 0 := by
              simpa [hkj.ne'] using hsome j (Finset.mem_filter.mpr ⟨hj, hkj.le⟩)
            simpa [hj0] using ht₀.trans (ht k))
          ((le_portfolioUtilityRV_iff _ _ _ _ _ _).mpr (Or.inr ⟨k, hkX, by simp [hzk1]⟩)),
        Set.indicator_of_notMem (fun hm ↦ by linarith [show z k = 0 from hm k hkX, hzk1]),
        zero_add, Finset.sum_eq_single_of_mem k hkX (fun j hj hjk ↦ Set.indicator_of_notMem
          (fun hm ↦ by
            rcases lt_or_gt_of_ne hjk with hlt | hgt
            · linarith [(show z k = 0 from by
                simpa [hlt.ne'] using hm k (Finset.mem_filter.mpr ⟨hkX, hlt.le⟩)), hzk1]
            · linarith [(show z j = 1 from by
                  simpa using hm j (Finset.mem_filter.mpr ⟨hj, le_rfl⟩)),
                (show z j = 0 from by
                  simpa [hgt.ne'] using hsome j (Finset.mem_filter.mpr ⟨hj, hgt.le⟩))]) _),
        Set.indicator_of_mem hsome]
  refine ⟨((measurable_const.indicator hAn).add (Finset.measurable_sum X fun k _ ↦
    measurable_const.indicator (hAs k))).aestronglyMeasurable.congr hae.symm, ?_⟩
  have hInt_n : Integrable (Anone.indicator fun _ ↦ φ t₀) μ := (integrable_const _).indicator hAn
  have hInt_s : ∀ k ∈ X, Integrable ((Asome k).indicator fun _ ↦ φ (t k)) μ :=
    fun k _ ↦ (integrable_const _).indicator (hAs k)
  rw [integral_congr_ae hae]
  change ∫ z, (Anone.indicator (fun _ ↦ φ t₀) z +
      ∑ k ∈ X, (Asome k).indicator (fun _ ↦ φ (t k)) z) ∂μ = _
  rw [integral_add hInt_n (integrable_finsetSum X hInt_s), integral_indicator_const _ hAn,
    smul_eq_mul, mul_comm _ (φ t₀), hμn, integral_finsetSum X hInt_s]
  congr 1; rw [← Finset.sum_subset (Finset.subset_univ X) (fun k _ hk ↦ by simp [hk])]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [integral_indicator_const _ (hAs k), smul_eq_mul, mul_comm, hμs k hk]

private lemma integral_comp_portfolioUtilityRV {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {t₀ : ℝ} {t : Fin m → ℝ} {f : Fin m → I}
    {Z : Fin m → Ω → ℝ} (hind : iIndepFun Z P) (hlaw : ∀ j, HasLaw (Z j) Ber((1 : ℝ), 0, f j) P)
    (ht₀ : 0 ≤ t₀) (ht : ∀ j, t₀ ≤ t j) (X : Finset (Fin m)) (φ : ℝ → ℝ) :
    ∫ ω, φ (portfolioUtilityRV t₀ t Z X ω) ∂P =
      portfolioValSigned (φ t₀) (fun j ↦ φ (t j)) (fun j ↦ (f j : ℝ)) t X := by
  let e := Tuple.sort t; let X' := X.map e.symm.toEmbedding
  have hutil : ∀ ω, portfolioUtilityRV t₀ t Z X ω = portfolioUtilityRV t₀ (t ∘ e) (Z ∘ e) X' ω :=
    fun ω ↦ by
      rw [portfolioUtilityRV_def, portfolioUtilityRV_def, Finset.fold_map]
      exact Finset.fold_congr fun j _ ↦ by simp [e]
  have hpi : HasLaw (fun ω j ↦ (Z ∘ e) j ω) (canonicalMarketMeasure (f ∘ e)) P := by
    rw [canonicalMarketMeasure_def]
    exact (hind.precomp (g := e) e.injective).hasLaw_pi fun j ↦ hlaw (e j)
  obtain ⟨haesm, hint⟩ := integral_comp_portfolioUtilityRV_canonical_monotone t₀
    (Tuple.monotone_sort t) ht₀ (fun j ↦ ht (e j)) (f ∘ e) X' φ
  rw [show ∫ ω, φ (portfolioUtilityRV t₀ t Z X ω) ∂P =
      ∫ z : Fin m → ℝ, φ (portfolioUtilityRV t₀ (t ∘ e) (fun j ω ↦ ω j) X' z)
        ∂(canonicalMarketMeasure (f ∘ e)) from by simp_rw [hutil]; exact hpi.integral_comp haesm,
    hint, portfolioValSigned_comp_sort]; rfl

/-- **Probability-to-closed-form bridge**: for independent Bernoulli admissions
`Z j ~ Ber(1, 0, f j)`, with `0 ≤ t₀` and `∀ j, t₀ ≤ t j`, `portfolioValRV` = `portfolioVal`. -/
theorem portfolioValRV_eq_portfolioVal {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {t₀ : ℝ} {t : Fin m → ℝ} {f : Fin m → I} {Z : Fin m → Ω → ℝ}
    (hind : iIndepFun Z P) (hlaw : ∀ j, HasLaw (Z j) Ber((1 : ℝ), 0, f j) P)
    (ht₀ : 0 ≤ t₀) (ht : ∀ j, t₀ ≤ t j) (X : Finset (Fin m)) :
    portfolioValRV P t₀ t Z X = portfolioVal t₀ t (fun j ↦ (f j : ℝ)) X :=
  integral_comp_portfolioUtilityRV hind hlaw ht₀ ht X id
/-- When `t` is monotone, `portfolioValRV` equals `portfolioValClosed`. -/
theorem portfolioValRV_eq_portfolioValClosed {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {t₀ : ℝ} {t : Fin m → ℝ} {f : Fin m → I}
    {Z : Fin m → Ω → ℝ} (hind : iIndepFun Z P)
    (hlaw : ∀ j, HasLaw (Z j) Ber((1 : ℝ), 0, f j) P) (ht₀ : 0 ≤ t₀) (ht : ∀ j, t₀ ≤ t j)
    (hmono : Monotone t) (X : Finset (Fin m)) :
    portfolioValRV P t₀ t Z X = portfolioValClosed t₀ t (fun j ↦ (f j : ℝ)) X := by
  rw [portfolioValRV_eq_portfolioVal hind hlaw ht₀ ht X,
    portfolioVal_eq_portfolioValClosed t₀ hmono]
end Bridge

/-! ### 4. Shift Lemma (Normalization to Zero Outside Utility) -/

section ShiftLemma
variable {m : ℕ}

/-- Subtracting a constant `γ` from `t₀` and every `t j` shifts `portfolioValSigned` by `-γ`. -/
theorem portfolioValSigned_sub_const (t₀ : ℝ) (t f rank : Fin m → ℝ) (γ : ℝ)
    (X : Finset (Fin m)) :
    portfolioValSigned (t₀ - γ) (fun j ↦ t j - γ) f rank X =
      portfolioValSigned t₀ t f rank X - γ := by
  rw [portfolioValSigned_comp_sort, portfolioValSigned_comp_sort]
  simp only [portfolioValClosed_def, Function.comp_apply, sub_mul, Finset.sum_sub_distrib]
  have h1 : γ * attendProb (f ∘ Tuple.sort rank) (X.map (Tuple.sort rank).symm.toEmbedding) none +
      ∑ x : Fin m, γ * attendProb (f ∘ Tuple.sort rank)
        (X.map (Tuple.sort rank).symm.toEmbedding) (some x) = γ := by
    rw [← Finset.mul_sum, ← mul_add, ← Fintype.sum_option, sum_attendProb_eq_one, mul_one]
  linarith
/-- **Shift lemma**: subtracting `γ` from `t₀` and `t` shifts `portfolioVal` by `-γ`. -/
theorem portfolioVal_sub_const (t₀ : ℝ) (t f : Fin m → ℝ) (γ : ℝ) (X : Finset (Fin m)) :
    portfolioVal (t₀ - γ) (fun j ↦ t j - γ) f X = portfolioVal t₀ t f X - γ := by
  have hrank : portfolioVal (t₀ - γ) (fun j ↦ t j - γ) f X =
      portfolioValSigned (t₀ - γ) (fun j ↦ t j - γ) f t X := by
    simp only [portfolioVal_def, portfolioValSigned_def, sub_lt_sub_iff_right, sub_left_inj]
  rw [hrank, portfolioValSigned_sub_const, ← portfolioVal_eq_portfolioValSigned]
/-- **Shift lemma (probabilistic form)**: for `0 ≤ t₀` and `γ ≤ t₀`, shifting all utilities by
`-γ` shifts `portfolioValRV` by `-γ`. -/
theorem portfolioValRV_sub_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {t₀ γ : ℝ} {t : Fin m → ℝ} {f : Fin m → I} {Z : Fin m → Ω → ℝ}
    (hlaw : ∀ j, HasLaw (Z j) Ber((1 : ℝ), 0, f j) P) (ht₀ : 0 ≤ t₀) (hγ : γ ≤ t₀)
    (X : Finset (Fin m)) :
    portfolioValRV P (t₀ - γ) (fun j ↦ t j - γ) Z X = portfolioValRV P t₀ t Z X - γ := by
  have hae : (fun ω ↦ portfolioUtilityRV (t₀ - γ) (fun j ↦ t j - γ) Z X ω) =ᵐ[P]
      (fun ω ↦ portfolioUtilityRV t₀ t Z X ω - γ) := by
    filter_upwards [ae_all_iff.mpr fun j ↦ ae_zero_or_one_of_hasLaw_bernoulli (hlaw j)] with ω hω
    induction X using Finset.induction_on with
    | empty => simp
    | @insert k X hk ih =>
      rw [portfolioUtilityRV_insert, portfolioUtilityRV_insert, ih]
      rcases hω k with hk1 | hk0
      · simp [hk1, max_sub_sub_right]
      · simp [hk0, max_eq_right ((sub_nonneg.mpr hγ).trans
            (sub_le_sub_right (le_portfolioUtilityRV_base t₀ t Z X ω) γ)),
          max_eq_right (ht₀.trans (le_portfolioUtilityRV_base t₀ t Z X ω))]
  rw [portfolioValRV_def, portfolioValRV_def, integral_congr_ae hae,
    integral_sub (integrable_portfolioUtilityRV t₀ t hlaw X) (integrable_const γ), integral_const]
  simp
end ShiftLemma

/-! ### 5. Variable Elimination Technique -/

section Elimination
variable {m : ℕ}

/-- Conditional transformed utility of college `j` given application to `k`. -/
noncomputable def elimUtility (tk fk tj : ℝ) : ℝ :=
  if tj ≤ tk then (1 - fk) * tj else tj - fk * tk
theorem elimUtility_def (tk fk tj : ℝ) :
    elimUtility tk fk tj = if tj ≤ tk then (1 - fk) * tj else tj - fk * tk := rfl
@[simp] theorem elimUtility_of_le {tk fk tj : ℝ} (h : tj ≤ tk) :
    elimUtility tk fk tj = (1 - fk) * tj := by simp [elimUtility_def, h]
@[simp] theorem elimUtility_of_lt {tk fk tj : ℝ} (h : tk < tj) :
    elimUtility tk fk tj = tj - fk * tk := by simp [elimUtility_def, h.not_ge]
/-- When `fk ≤ 1`, `elimUtility tk fk` is monotone. -/
theorem elimUtility_monotone {tk fk : ℝ} (hfk : fk ≤ 1) : Monotone (elimUtility tk fk) := by
  intro t₁ t₂ ht; by_cases h1 : t₁ ≤ tk <;> by_cases h2 : t₂ ≤ tk
  · simp only [elimUtility_of_le h1, elimUtility_of_le h2]
    exact mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hfk)
  · simp only [elimUtility_of_le h1, elimUtility_of_lt (lt_of_not_ge h2)]
    linarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hfk)]
  · exact absurd (ht.trans h2) h1
  · simp only [elimUtility_of_lt (lt_of_not_ge h1), elimUtility_of_lt (lt_of_not_ge h2)]; linarith
/-- When `0 ≤ tj`, `0 ≤ tk`, and `fk ≤ 1`, `elimUtility tk fk tj` is nonnegative. -/
theorem elimUtility_nonneg {tk fk tj : ℝ} (htj : 0 ≤ tj) (htk : 0 ≤ tk) (hfk : fk ≤ 1) :
    0 ≤ elimUtility tk fk tj := by
  by_cases h : tj ≤ tk
  · rw [elimUtility_of_le h]; exact mul_nonneg (sub_nonneg.mpr hfk) htj
  · rw [elimUtility_of_lt (lt_of_not_ge h)]; linarith [mul_le_mul_of_nonneg_right hfk htk]

private lemma portfolioVal_congr_on (t₀ : ℝ) {t₁ t₂ : Fin m → ℝ} (f : Fin m → ℝ)
    {X : Finset (Fin m)} (h : ∀ j ∈ X, t₁ j = t₂ j) :
    portfolioVal t₀ t₁ f X = portfolioVal t₀ t₂ f X := by
  rw [portfolioVal_def, portfolioVal_def]; congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [h j hj]; congr 1
  exact Finset.prod_congr (by
    ext i; simp only [Finset.mem_filter, and_congr_right_iff]; intro hi; rw [h i hi])
    fun _ _ ↦ rfl

private lemma portfolioVal_filter_le_gt (t₀ : ℝ) (t f : Fin m → ℝ) (X : Finset (Fin m)) (c : ℝ) :
    portfolioVal t₀ t f X = portfolioVal (portfolioVal t₀ t f (X.filter (fun j ↦ t j ≤ c)))
      t f (X.filter (fun j ↦ c < t j)) := by
  let Xle := X.filter (fun j ↦ t j ≤ c); let Xgt := X.filter (fun j ↦ c < t j)
  have hdisj : Disjoint Xle Xgt := Finset.disjoint_left.mpr fun j h1 h2 ↦
    not_lt_of_ge (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hunion : X = Xle ∪ Xgt := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter, Xle, Xgt]
    exact ⟨fun hj ↦ (le_or_gt (t j) c).elim (fun h ↦ Or.inl ⟨hj, h⟩) (fun h ↦ Or.inr ⟨hj, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  rw [portfolioVal_def, show ∏ i ∈ X, (1 - f i) = (∏ i ∈ Xle, (1 - f i)) * ∏ i ∈ Xgt, (1 - f i)
      from by nth_rw 1 [hunion]; exact Finset.prod_union hdisj,
    show ∑ j ∈ X, f j * t j * ∏ i ∈ X with (t j < t i ∨ (t j = t i ∧ j < i)), (1 - f i) =
        (∑ j ∈ Xle, f j * t j * ∏ i ∈ X with (t j < t i ∨ (t j = t i ∧ j < i)), (1 - f i)) +
        (∑ j ∈ Xgt, f j * t j * ∏ i ∈ X with (t j < t i ∨ (t j = t i ∧ j < i)), (1 - f i)) from by
      nth_rw 1 [hunion]; exact Finset.sum_union hdisj,
    show ∑ j ∈ Xle, f j * t j * ∏ i ∈ X with (t j < t i ∨ (t j = t i ∧ j < i)), (1 - f i) =
        (∏ i ∈ Xgt, (1 - f i)) * ∑ j ∈ Xle, f j * t j *
          ∏ i ∈ Xle with (t j < t i ∨ (t j = t i ∧ j < i)), (1 - f i) from by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have htj := (Finset.mem_filter.mp hj).2
      rw [show X.filter (fun i ↦ t j < t i ∨ (t j = t i ∧ j < i)) =
          Xle.filter (fun i ↦ t j < t i ∨ (t j = t i ∧ j < i)) ∪ Xgt from by
          ext i; simp only [Finset.mem_filter, Finset.mem_union, Xle, Xgt]
          exact ⟨fun ⟨hiX, hr⟩ ↦ (le_or_gt (t i) c).elim (fun h ↦ Or.inl ⟨⟨hiX, h⟩, hr⟩)
            (fun h ↦ Or.inr ⟨hiX, h⟩), fun h ↦ h.elim (fun ⟨⟨hiX, _⟩, hr⟩ ↦ ⟨hiX, hr⟩)
            (fun ⟨hiX, hci⟩ ↦ ⟨hiX, Or.inl (htj.trans_lt hci)⟩)⟩,
        Finset.prod_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ not_lt_of_ge
          (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).2)]; ring,
    show ∑ j ∈ Xgt, f j * t j * ∏ i ∈ X with (t j < t i ∨ (t j = t i ∧ j < i)), (1 - f i) =
        ∑ j ∈ Xgt, f j * t j * ∏ i ∈ Xgt with (t j < t i ∨ (t j = t i ∧ j < i)), (1 - f i) from by
      refine Finset.sum_congr rfl fun j hj ↦ ?_; have htj := (Finset.mem_filter.mp hj).2
      congr 1; exact Finset.prod_congr (by
        ext i; simp only [Finset.mem_filter, Xgt]
        exact ⟨fun ⟨hiX, hr⟩ ↦ ⟨⟨hiX, hr.elim (htj.trans ·) (fun ⟨he, _⟩ ↦ he ▸ htj)⟩, hr⟩,
          fun ⟨⟨hiX, _⟩, hr⟩ ↦ ⟨hiX, hr⟩⟩) fun _ _ ↦ rfl,
    portfolioVal_def, portfolioVal_def]; ring

private lemma portfolioVal_smul_nonneg (c t₀ : ℝ) (hc : 0 ≤ c) (t f : Fin m → ℝ)
    (X : Finset (Fin m)) :
    portfolioVal (c * t₀) (fun j ↦ c * t j) f X = c * portfolioVal t₀ t f X := by
  rcases hc.eq_or_lt with rfl | hpos
  · simp [portfolioVal_def]
  · rw [portfolioVal_def, portfolioVal_def, mul_add, Finset.mul_sum]; congr 1; · ring
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show X.filter (fun i ↦ c * t j < c * t i ∨ (c * t j = c * t i ∧ j < i)) =
        X.filter (fun i ↦ t j < t i ∨ (t j = t i ∧ j < i)) from by
        ext i; simp only [Finset.mem_filter, mul_lt_mul_iff_right₀ hpos, mul_eq_mul_left_iff,
          hpos.ne', or_false]]; ring

/-- **Variable elimination lemma (general baseline)**: for `k ∉ X` and `f k ≤ 1`, eliminating
`k` replaces `t₀` by `(1 - f k) * t₀`, `t j` by `elimUtility (t k) (f k) (t j)`, and adds
`f k * t k`. -/
theorem portfolioVal_insert_elim_general (t₀ : ℝ) (t f : Fin m → ℝ) {k : Fin m}
    {X : Finset (Fin m)} (hk : k ∉ X) (hfk : f k ≤ 1) :
    portfolioVal t₀ t f (insert k X) = portfolioVal ((1 - f k) * t₀)
      (fun j ↦ elimUtility (t k) (f k) (t j)) f X + f k * t k := by
  let t' : Fin m → ℝ := fun j ↦ elimUtility (t k) (f k) (t j)
  let Xle := X.filter (fun j ↦ t j ≤ t k); let Xgt := X.filter (fun j ↦ t k < t j)
  have hLHS' : portfolioVal t₀ t f (insert k X) = portfolioVal ((1 - f k) * portfolioVal t₀ t f Xle)
      (fun j ↦ t j - f k * t k) f Xgt + f k * t k := by
    rw [portfolioVal_filter_le_gt t₀ t f (insert k X) (t k),
      show (insert k X).filter (fun j ↦ t j ≤ t k) = insert k Xle by
        simp [Finset.filter_insert, Xle],
      show (insert k X).filter (fun j ↦ t k < t j) = Xgt by simp [Finset.filter_insert, Xgt],
      portfolioVal_insert_of_le t₀ t f (fun h ↦ hk (Finset.mem_filter.mp h).1)
        (fun j hj ↦ (Finset.mem_filter.mp hj).2)]
    have hsub := portfolioVal_sub_const ((1 - f k) * portfolioVal t₀ t f Xle + f k * t k) t f
      (f k * t k) Xgt
    simp only [add_sub_cancel_right] at hsub; linarith
  have hiff : ∀ j, t' j ≤ (1 - f k) * t k ↔ t j ≤ t k := fun j ↦ by
    by_cases hj : t j ≤ t k
    · simp only [t', elimUtility_of_le hj, hj, iff_true]
      exact mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr hfk)
    · simp only [t', elimUtility_of_lt (lt_of_not_ge hj), hj, iff_false, not_le]; linarith
  rw [hLHS', portfolioVal_filter_le_gt ((1 - f k) * t₀) t' f X ((1 - f k) * t k),
    show X.filter (fun j ↦ t' j ≤ (1 - f k) * t k) = Xle from by
      ext j; simp only [Finset.mem_filter, Xle, hiff],
    show X.filter (fun j ↦ (1 - f k) * t k < t' j) = Xgt from by
      ext j; simp only [Finset.mem_filter, Xgt, ← not_le, hiff],
    show portfolioVal ((1 - f k) * t₀) t' f Xle = (1 - f k) * portfolioVal t₀ t f Xle from by
      rw [← portfolioVal_smul_nonneg (1 - f k) t₀ (sub_nonneg.mpr hfk) t f Xle]
      exact portfolioVal_congr_on _ f fun j hj ↦ elimUtility_of_le (Finset.mem_filter.mp hj).2,
    portfolioVal_congr_on _ f fun j hj ↦ elimUtility_of_lt (Finset.mem_filter.mp hj).2]

/-- **Variable elimination lemma (zero baseline)**: for `k ∉ X` and `f k ≤ 1`,
`portfolioVal 0 t f (insert k X) = portfolioVal 0 (elimUtility (t k) (f k) ∘ t) f X + f k * t k`. -/
theorem portfolioVal_insert_elim (t f : Fin m → ℝ) {k : Fin m} {X : Finset (Fin m)}
    (hk : k ∉ X) (hfk : f k ≤ 1) :
    portfolioVal 0 t f (insert k X) =
      portfolioVal 0 (fun j ↦ elimUtility (t k) (f k) (t j)) f X + f k * t k := by
  simpa using portfolioVal_insert_elim_general 0 t f hk hfk

/-- **Variable elimination lemma (probabilistic form with general baseline)**. -/
theorem portfolioValRV_insert_elim_general {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {t₀ : ℝ} {t : Fin m → ℝ} {f : Fin m → I} {Z : Fin m → Ω → ℝ}
    (hind : iIndepFun Z P) (hlaw : ∀ j, HasLaw (Z j) Ber((1 : ℝ), 0, f j) P)
    (ht₀ : 0 ≤ t₀) (ht : ∀ j, t₀ ≤ t j) {k : Fin m} {X : Finset (Fin m)} (hk : k ∉ X) :
    portfolioValRV P t₀ t Z (insert k X) = portfolioValRV P ((1 - (f k : ℝ)) * t₀)
      (fun j ↦ elimUtility (t k) (f k : ℝ) (t j)) Z X + (f k : ℝ) * t k := by
  have hfk_le := unitInterval.le_one (f k)
  have ht' : ∀ j, (1 - (f k : ℝ)) * t₀ ≤ elimUtility (t k) (f k : ℝ) (t j) := fun j ↦
    (elimUtility_of_le (ht k)).symm.trans_le (elimUtility_monotone hfk_le (ht j))
  rw [portfolioValRV_eq_portfolioVal hind hlaw ht₀ ht (insert k X),
    portfolioValRV_eq_portfolioVal hind hlaw (mul_nonneg (sub_nonneg.mpr hfk_le) ht₀) ht' X]
  exact portfolioVal_insert_elim_general t₀ t (fun j ↦ (f j : ℝ)) hk hfk_le

/-- **Variable elimination lemma (probabilistic form with zero baseline)**. -/
theorem portfolioValRV_insert_elim {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {t : Fin m → ℝ} {f : Fin m → I} {Z : Fin m → Ω → ℝ}
    (hind : iIndepFun Z P) (hlaw : ∀ j, HasLaw (Z j) Ber((1 : ℝ), 0, f j) P)
    (ht : ∀ j, 0 ≤ t j) {k : Fin m} {X : Finset (Fin m)} (hk : k ∉ X) :
    portfolioValRV P 0 t Z (insert k X) = portfolioValRV P 0
      (fun j ↦ elimUtility (t k) (f k : ℝ) (t j)) Z X + (f k : ℝ) * t k := by
  simpa using portfolioValRV_insert_elim_general hind hlaw le_rfl ht hk
end Elimination

/-! ### 6. Monotonicity and Submodularity -/

section MonotonicitySubmodularity
variable {m : ℕ}

private lemma portfolioVal_eq_zero_base_add (t₀ : ℝ) (t f : Fin m → ℝ) (S : Finset (Fin m)) :
    portfolioVal t₀ t f S = portfolioVal 0 (fun j ↦ t j - t₀) f S + t₀ := by
  have h := portfolioVal_sub_const t₀ t f t₀ S; simp only [sub_self] at h; linarith

private lemma exists_elim_of_disjoint {t f : Fin m → ℝ} (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1)
    (ht : ∀ j, 0 ≤ t j) (X : Finset (Fin m)) :
    ∃ t' : Fin m → ℝ, (∀ j, 0 ≤ t' j) ∧ ∃ C : ℝ, ∀ Y : Finset (Fin m), Disjoint X Y →
      portfolioVal 0 t f (X ∪ Y) = portfolioVal 0 t' f Y + C := by
  induction X using Finset.induction_on generalizing t with
  | empty => exact ⟨t, ht, 0, fun Y _ ↦ by simp⟩
  | @insert x X hx ih =>
    obtain ⟨t', ht', C, hC⟩ := ih (fun j ↦ elimUtility_nonneg (ht j) (ht x) (hf x).2)
    refine ⟨t', ht', C + f x * t x, fun Y hdisj ↦ ?_⟩
    rw [Finset.disjoint_insert_left] at hdisj
    rw [Finset.insert_union, portfolioVal_insert_elim t f (by simp [hx, hdisj.1]) (hf x).2,
      hC Y hdisj.2]; ring

/-- Monotonicity of `portfolioVal t₀ t f` when `0 ≤ f j ≤ 1` and `t₀ ≤ t j` for all `j`. -/
theorem portfolioVal_monotone {t₀ : ℝ} {t f : Fin m → ℝ}
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (ht : ∀ j, t₀ ≤ t j) : Monotone (portfolioVal t₀ t f) := by
  intro X Y hXY
  rw [portfolioVal_eq_zero_base_add t₀ t f X, portfolioVal_eq_zero_base_add t₀ t f Y]
  let f' : Fin m → I := fun j ↦ ⟨f j, hf j⟩; let t' : Fin m → ℝ := fun j ↦ t j - t₀
  have ht' : ∀ j, 0 ≤ t' j := fun j ↦ sub_nonneg.mpr (ht j)
  linarith [show portfolioVal 0 t' f X ≤ portfolioVal 0 t' f Y from by
    rw [show f = (fun j ↦ (f' j : ℝ)) from rfl,
      ← portfolioValRV_eq_portfolioVal (iIndepFun_eval_canonicalMarketMeasure f')
        (hasLaw_eval_canonicalMarketMeasure f') le_rfl ht' X,
      ← portfolioValRV_eq_portfolioVal (iIndepFun_eval_canonicalMarketMeasure f')
        (hasLaw_eval_canonicalMarketMeasure f') le_rfl ht' Y]
    exact integral_mono
      (integrable_portfolioUtilityRV 0 t' (hasLaw_eval_canonicalMarketMeasure f') X)
      (integrable_portfolioUtilityRV 0 t' (hasLaw_eval_canonicalMarketMeasure f') Y)
      (fun ω ↦ portfolioUtilityRV_mono 0 t' (fun j ω ↦ ω j) ω hXY)]

private lemma portfolioVal_pair_le_add {t f : Fin m → ℝ} (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1)
    (ht : ∀ j, 0 ≤ t j) {j k : Fin m} (hjk : j ≠ k) :
    portfolioVal 0 t f {j, k} ≤ f j * t j + f k * t k := by
  wlog hle : t j ≤ t k generalizing j k
  · rw [Finset.pair_comm, add_comm]; exact this hjk.symm (le_of_not_ge hle)
  have hsing : portfolioVal 0 t f {j} = f j * t j := by rw [portfolioVal_singleton]; ring
  rw [show ({j, k} : Finset (Fin m)) = insert k {j} by ext x; simp [or_comm],
    portfolioVal_insert_of_le 0 t f (by simpa using hjk.symm)
      (fun i hi ↦ by simp only [Finset.mem_singleton] at hi; subst hi; exact hle), hsing]
  nlinarith [(hf k).1, mul_nonneg (hf j).1 (ht j)]

/-- **Submodularity of portfolio valuation**: `portfolioVal t₀ t f` is submodular on
`Finset (Fin m)` whenever `0 ≤ f j ≤ 1` and `t₀ ≤ t j` for all `j`. -/
theorem portfolioVal_isSubmodular {t₀ : ℝ} {t f : Fin m → ℝ}
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (ht : ∀ j, t₀ ≤ t j) :
    TauCeti.IsSubmodular (portfolioVal t₀ t f) := by
  have hzero : TauCeti.IsSubmodular (portfolioVal 0 (fun j ↦ t j - t₀) f) := by
    rw [isSubmodular_iff_marginalReturn_antitone]
    have hstep : ∀ (S : Finset (Fin m)) {j k : Fin m}, j ∉ S → k ∉ S → j ≠ k →
        marginalReturn (portfolioVal 0 (fun i ↦ t i - t₀) f) j (insert k S) ≤
          marginalReturn (portfolioVal 0 (fun i ↦ t i - t₀) f) j S := fun S j k hjS hkS hjk ↦ by
      obtain ⟨t', ht', C, hC⟩ := exists_elim_of_disjoint hf (fun i ↦ sub_nonneg.mpr (ht i)) S
      have h0 := hC ∅ (Finset.disjoint_empty_right S)
      have hj := hC {j} (Finset.disjoint_singleton_right.mpr hjS)
      have hk := hC {k} (Finset.disjoint_singleton_right.mpr hkS)
      simp only [Finset.union_empty, Finset.union_singleton] at h0 hj hk
      rw [marginalReturn_def, marginalReturn_def, h0, hj, hk,
        show portfolioVal 0 (fun i ↦ t i - t₀) f (insert j (insert k S)) =
            portfolioVal 0 t' f {j, k} + C from by
          simpa [show S ∪ {j, k} = insert j (insert k S) from by
            ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto]
            using hC {j, k} (by simp [Finset.disjoint_right, hjS, hkS]),
        portfolioVal_empty,
        show portfolioVal 0 t' f {j} = f j * t' j from by rw [portfolioVal_singleton]; ring,
        show portfolioVal 0 t' f {k} = f k * t' k from by rw [portfolioVal_singleton]; ring]
      linarith [portfolioVal_pair_le_add hf ht' hjk]
    intro S T hST j hjT
    have haux : ∀ D : Finset (Fin m), Disjoint S D → j ∉ S ∪ D →
        marginalReturn (portfolioVal 0 (fun i ↦ t i - t₀) f) j (S ∪ D) ≤
          marginalReturn (portfolioVal 0 (fun i ↦ t i - t₀) f) j S := fun D ↦ by
      induction D using Finset.induction_on with
      | empty => simp
      | @insert k D hkD ih =>
        intro hdisj hjSD; rw [Finset.disjoint_insert_right] at hdisj
        have hj_not : j ∉ S ∪ D := fun hm ↦ hjSD (by simp_all)
        rw [Finset.union_insert]
        exact (hstep (S ∪ D) hj_not (by simp [hdisj.1, hkD])
          (fun heq ↦ hjSD (by simp [heq]))).trans (ih hdisj.2 hj_not)
    rw [← Finset.union_sdiff_of_subset hST]
    exact haux (T \ S) Finset.disjoint_sdiff (by rwa [Finset.union_sdiff_of_subset hST])
  rw [TauCeti.isSubmodular_def]; intro A B
  rw [portfolioVal_eq_zero_base_add t₀ t f (A ⊔ B), portfolioVal_eq_zero_base_add t₀ t f (A ⊓ B),
    portfolioVal_eq_zero_base_add t₀ t f A, portfolioVal_eq_zero_base_add t₀ t f B]
  linarith [hzero.apply A B]

/-- Monotonicity of `portfolioValRV P t₀ t Z` under Bernoulli marginals. -/
theorem portfolioValRV_monotone {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (t₀ : ℝ) (t : Fin m → ℝ) {f : Fin m → I} {Z : Fin m → Ω → ℝ}
    (hlaw : ∀ j, HasLaw (Z j) Ber((1 : ℝ), 0, f j) P) : Monotone (portfolioValRV P t₀ t Z) :=
  fun X Y hXY ↦ integral_mono (integrable_portfolioUtilityRV t₀ t hlaw X)
    (integrable_portfolioUtilityRV t₀ t hlaw Y) (fun ω ↦ portfolioUtilityRV_mono t₀ t Z ω hXY)

/-- Submodularity of `portfolioValRV P t₀ t Z` under Bernoulli marginals. -/
theorem portfolioValRV_isSubmodular {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (t₀ : ℝ) (t : Fin m → ℝ) {f : Fin m → I} {Z : Fin m → Ω → ℝ}
    (hlaw : ∀ j, HasLaw (Z j) Ber((1 : ℝ), 0, f j) P) :
    TauCeti.IsSubmodular (portfolioValRV P t₀ t Z) := by
  rw [TauCeti.isSubmodular_def]; intro A B; simp only [portfolioValRV_def]
  rw [← integral_add (integrable_portfolioUtilityRV t₀ t hlaw (A ⊔ B))
      (integrable_portfolioUtilityRV t₀ t hlaw (A ⊓ B)),
    ← integral_add (integrable_portfolioUtilityRV t₀ t hlaw A)
      (integrable_portfolioUtilityRV t₀ t hlaw B)]
  exact integral_mono ((integrable_portfolioUtilityRV t₀ t hlaw (A ⊔ B)).add
      (integrable_portfolioUtilityRV t₀ t hlaw (A ⊓ B)))
    ((integrable_portfolioUtilityRV t₀ t hlaw A).add
      (integrable_portfolioUtilityRV t₀ t hlaw B))
    (fun ω ↦ (portfolioUtilityRV_isSubmodular t₀ t Z ω).apply A B)
end MonotonicitySubmodularity

/-! ### 7. Risk-Aversion Variance Identity -/

section RiskAversion
variable {m : ℕ}

private lemma portfolioValSigned_sub_mul_left (t₀₁ t₀₂ β : ℝ) (t₁ t₂ f rank : Fin m → ℝ)
    (X : Finset (Fin m)) :
    portfolioValSigned t₀₁ t₁ f rank X - β * portfolioValSigned t₀₂ t₂ f rank X =
      portfolioValSigned (t₀₁ - β * t₀₂) (fun j ↦ t₁ j - β * t₂ j) f rank X := by
  simp only [portfolioValSigned_def]
  have hsum : ∑ j ∈ X, (f j * t₁ j * ∏ i ∈ X with (rank j < rank i ∨
        (rank j = rank i ∧ j < i)), (1 - f i)) -
      β * ∑ j ∈ X, (f j * t₂ j * ∏ i ∈ X with (rank j < rank i ∨
        (rank j = rank i ∧ j < i)), (1 - f i)) =
      ∑ j ∈ X, f j * (t₁ j - β * t₂ j) * ∏ i ∈ X with (rank j < rank i ∨
        (rank j = rank i ∧ j < i)), (1 - f i) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  linear_combination hsum

/-- **Unrestricted risk-aversion variance identity (signed rank-ordered form)**: for independent
`Z j ~ Ber(1, 0, f j)`, `0 ≤ t j`, and `β : ℝ`, `E[U] - β Var(U)` equals
`portfolioValSigned 0 (t - β t²) f t X + β (portfolioVal 0 t f X)²`. -/
theorem portfolioValRV_sub_beta_variance_signed {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {t : Fin m → ℝ} {f : Fin m → I} {Z : Fin m → Ω → ℝ}
    (hind : iIndepFun Z P) (hlaw : ∀ j, HasLaw (Z j) Ber((1 : ℝ), 0, f j) P)
    (ht : ∀ j, 0 ≤ t j) (β : ℝ) (X : Finset (Fin m)) :
    portfolioValRV P 0 t Z X - β * Var[portfolioUtilityRV 0 t Z X; P] =
      portfolioValSigned 0 (fun j ↦ t j - β * (t j) ^ 2) (fun j ↦ (f j : ℝ)) t X +
        β * (portfolioVal 0 t (fun j ↦ (f j : ℝ)) X) ^ 2 := by
  rw [variance_eq_sub (memLp_portfolioUtilityRV 0 t hlaw X 2),
    portfolioValRV_eq_portfolioVal hind hlaw le_rfl ht X,
    show P[portfolioUtilityRV 0 t Z X] = portfolioVal 0 t (fun j ↦ (f j : ℝ)) X from
      portfolioValRV_eq_portfolioVal hind hlaw le_rfl ht X,
    show P[portfolioUtilityRV 0 t Z X ^ 2] =
        portfolioValSigned 0 (fun j ↦ (t j) ^ 2) (fun j ↦ (f j : ℝ)) t X from by
      have h := integral_comp_portfolioUtilityRV hind hlaw le_rfl ht X (· ^ 2)
      simpa [Pi.pow_apply] using h]
  have hsub := portfolioValSigned_sub_mul_left 0 0 β t (fun j ↦ (t j) ^ 2)
    (fun j ↦ (f j : ℝ)) t X
  rw [mul_zero, sub_zero, ← portfolioVal_eq_portfolioValSigned] at hsub; linarith

/-- **Unrestricted risk-aversion variance identity (index-ordered closed form)** when `t` is
monotone. -/
theorem portfolioValRV_sub_beta_variance_closed {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {t : Fin m → ℝ} {f : Fin m → I} {Z : Fin m → Ω → ℝ}
    (hind : iIndepFun Z P) (hlaw : ∀ j, HasLaw (Z j) Ber((1 : ℝ), 0, f j) P)
    (ht : ∀ j, 0 ≤ t j) (hmono : Monotone t) (β : ℝ) (X : Finset (Fin m)) :
    portfolioValRV P 0 t Z X - β * Var[portfolioUtilityRV 0 t Z X; P] =
      portfolioValClosed 0 (fun j ↦ t j - β * (t j) ^ 2) (fun j ↦ (f j : ℝ)) X +
        β * (portfolioValClosed 0 t (fun j ↦ (f j : ℝ)) X) ^ 2 := by
  rw [portfolioValRV_sub_beta_variance_signed hind hlaw ht β X,
    portfolioValSigned_eq_portfolioValClosed_of_monotone 0 _ _ hmono X,
    portfolioVal_eq_portfolioValClosed 0 hmono]

/-- **Risk-aversion variance identity (`portfolioVal` form)** when `\tau_j = t_j - \beta t_j^2`
preserves the utility order of `t`. -/
theorem portfolioValRV_sub_beta_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {t : Fin m → ℝ} {f : Fin m → I} {Z : Fin m → Ω → ℝ}
    (hind : iIndepFun Z P) (hlaw : ∀ j, HasLaw (Z j) Ber((1 : ℝ), 0, f j) P)
    (ht : ∀ j, 0 ≤ t j) (β : ℝ)
    (hmono_τ : ∀ i j, t i ≤ t j → t i - β * (t i) ^ 2 ≤ t j - β * (t j) ^ 2)
    (X : Finset (Fin m)) :
    portfolioValRV P 0 t Z X - β * Var[portfolioUtilityRV 0 t Z X; P] =
      portfolioVal 0 (fun j ↦ t j - β * (t j) ^ 2) (fun j ↦ (f j : ℝ)) X +
        β * (portfolioVal 0 t (fun j ↦ (f j : ℝ)) X) ^ 2 := by
  rw [portfolioValRV_sub_beta_variance_signed hind hlaw ht β X,
    portfolioValSigned_eq_portfolioVal_of_imp_le 0 hmono_τ]

/-- **Risk-aversion variance identity (`portfolioValRV` form)** when `\tau_j = t_j - \beta t_j^2`
is nonnegative and preserves the utility order of `t`. -/
theorem portfolioValRV_sub_beta_variance_rv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {t : Fin m → ℝ} {f : Fin m → I} {Z : Fin m → Ω → ℝ}
    (hind : iIndepFun Z P) (hlaw : ∀ j, HasLaw (Z j) Ber((1 : ℝ), 0, f j) P)
    (ht : ∀ j, 0 ≤ t j) (β : ℝ) (hτ_nonneg : ∀ j, 0 ≤ t j - β * (t j) ^ 2)
    (hmono_τ : ∀ i j, t i ≤ t j → t i - β * (t i) ^ 2 ≤ t j - β * (t j) ^ 2)
    (X : Finset (Fin m)) :
    portfolioValRV P 0 t Z X - β * Var[portfolioUtilityRV 0 t Z X; P] =
      portfolioValRV P 0 (fun j ↦ t j - β * (t j) ^ 2) Z X +
        β * (portfolioValRV P 0 t Z X) ^ 2 := by
  rw [portfolioValRV_sub_beta_variance hind hlaw ht β hmono_τ X,
    portfolioValRV_eq_portfolioVal hind hlaw le_rfl hτ_nonneg X,
    portfolioValRV_eq_portfolioVal hind hlaw le_rfl ht X]

/-- Separation witness for Section 6.1: for `m = 2`, `t = ![1, 2]`, `f = ![1/2, 1/2]`, `\beta = 1`,
`portfolioValClosed 0 \tau f Finset.univ = -1`, while re-sorted `portfolioVal 0 \tau f Finset.univ`
is `-1/2` and `portfolioValRV` is `0`. -/
theorem riskAversion_closed_ne_resorted_witness :
    let t : Fin 2 → ℝ := ![1, 2]
    let f : Fin 2 → I := ![⟨1 / 2, by norm_num⟩, ⟨1 / 2, by norm_num⟩]
    let τ : Fin 2 → ℝ := fun j ↦ t j - (t j) ^ 2
    portfolioValClosed 0 τ (fun j ↦ (f j : ℝ)) Finset.univ = -1 ∧
      portfolioVal 0 τ (fun j ↦ (f j : ℝ)) Finset.univ = -1 / 2 ∧
      portfolioValRV (canonicalMarketMeasure f) 0 τ (fun j ω ↦ ω j) Finset.univ = 0 := by
  intro t f τ; refine ⟨?_, ?_, ?_⟩
  · rw [portfolioValClosed_eq_add_sum, Fin.sum_univ_two,
      show (Finset.univ : Finset (Fin 2)).filter ((0 : Fin 2) < ·) = {1} from by
        ext i; fin_cases i <;> simp,
      show (Finset.univ : Finset (Fin 2)).filter ((1 : Fin 2) < ·) = ∅ from by
        ext i; fin_cases i <;> simp]
    simp only [zero_mul, zero_add, Finset.prod_singleton, Finset.prod_empty, mul_one, f, τ, t]
    norm_num
  · rw [portfolioVal_def, Fin.sum_univ_two,
      show (Finset.univ : Finset (Fin 2)).filter
          (fun i ↦ τ 0 < τ i ∨ (τ 0 = τ i ∧ (0 : Fin 2) < i)) = ∅ from by
        ext i; fin_cases i <;> norm_num [τ, t],
      show (Finset.univ : Finset (Fin 2)).filter
          (fun i ↦ τ 1 < τ i ∨ (τ 1 = τ i ∧ (1 : Fin 2) < i)) = {0} from by
        ext i; fin_cases i <;> norm_num [τ, t]]
    simp only [zero_mul, zero_add, Finset.prod_empty, Finset.prod_singleton, mul_one, f, τ, t]
    norm_num
  · have hae : (fun ω : Fin 2 → ℝ ↦
        portfolioUtilityRV 0 τ (fun j ω ↦ ω j) Finset.univ ω) =ᵐ[canonicalMarketMeasure f] 0 := by
      filter_upwards [ae_all_iff.mpr fun j ↦
        ae_zero_or_one_of_hasLaw_bernoulli (hasLaw_eval_canonicalMarketMeasure f j)] with ω hω
      refine le_antisymm ?_ (le_portfolioUtilityRV_base 0 τ (fun j ω ↦ ω j) Finset.univ ω)
      rw [portfolioUtilityRV_le_iff]; refine ⟨le_rfl, fun j _ ↦ ?_⟩
      fin_cases j
      · rcases hω 0 with h | h <;> norm_num [τ, t, h]
      · rcases hω 1 with h | h <;> norm_num [τ, t, h]
    rw [portfolioValRV_def, integral_congr_ae hae]; simp

/-- Strictly positive `\tau` order-inversion counterexample for Section 6.1: for `m = 2`,
`t = ![2, 5]`, `f = ![1/2, 1/2]`, `\beta = 1/6`, every `\tau_j = t_j - \beta t_j^2` is strictly
positive (`4/3` and `5/6`), yet `\tau_1 < \tau_0`, separating `portfolioValClosed 0 \tau f univ`
(`3/4`) from `portfolioVal 0 \tau f univ` (`7/8`, also matching `portfolioValRV`) and separating
`E[U] - \beta Var(U) = 9/4` from `v(univ; \tau) + \beta v(univ; t)^2 = 19/8`. -/
theorem riskAversion_pos_tau_order_counterexample :
    let t : Fin 2 → ℝ := ![2, 5]
    let f : Fin 2 → I := ![⟨1 / 2, by norm_num⟩, ⟨1 / 2, by norm_num⟩]
    let β : ℝ := 1 / 6
    let τ : Fin 2 → ℝ := fun j ↦ t j - β * (t j) ^ 2
    (∀ j, 0 < τ j) ∧
      portfolioValClosed 0 τ (fun j ↦ (f j : ℝ)) Finset.univ = 3 / 4 ∧
      portfolioVal 0 τ (fun j ↦ (f j : ℝ)) Finset.univ = 7 / 8 ∧
      portfolioValRV (canonicalMarketMeasure f) 0 τ (fun j ω ↦ ω j) Finset.univ = 7 / 8 ∧
      portfolioValRV (canonicalMarketMeasure f) 0 t (fun j ω ↦ ω j) Finset.univ -
        β * Var[portfolioUtilityRV 0 t (fun j ω ↦ ω j) Finset.univ; canonicalMarketMeasure f] =
        9 / 4 ∧
      portfolioVal 0 τ (fun j ↦ (f j : ℝ)) Finset.univ +
        β * (portfolioVal 0 t (fun j ↦ (f j : ℝ)) Finset.univ) ^ 2 = 19 / 8 := by
  intro t f β τ
  have hτpos : ∀ j, 0 < τ j := fun j ↦ by fin_cases j <;> norm_num [τ, t, β]
  have hcl : portfolioValClosed 0 τ (fun j ↦ (f j : ℝ)) Finset.univ = 3 / 4 := by
    rw [portfolioValClosed_eq_add_sum, Fin.sum_univ_two,
      show (Finset.univ : Finset (Fin 2)).filter ((0 : Fin 2) < ·) = {1} from by
        ext i; fin_cases i <;> simp,
      show (Finset.univ : Finset (Fin 2)).filter ((1 : Fin 2) < ·) = ∅ from by
        ext i; fin_cases i <;> simp]
    simp only [zero_mul, zero_add, Finset.prod_singleton, Finset.prod_empty, mul_one, f, τ, t, β]
    norm_num
  have hval : portfolioVal 0 τ (fun j ↦ (f j : ℝ)) Finset.univ = 7 / 8 := by
    rw [portfolioVal_def, Fin.sum_univ_two,
      show (Finset.univ : Finset (Fin 2)).filter
          (fun i ↦ τ 0 < τ i ∨ (τ 0 = τ i ∧ (0 : Fin 2) < i)) = ∅ from by
        ext i; fin_cases i <;> norm_num [τ, t, β],
      show (Finset.univ : Finset (Fin 2)).filter
          (fun i ↦ τ 1 < τ i ∨ (τ 1 = τ i ∧ (1 : Fin 2) < i)) = {0} from by
        ext i; fin_cases i <;> norm_num [τ, t, β]]
    simp only [zero_mul, zero_add, Finset.prod_empty, Finset.prod_singleton, mul_one, f, τ, t, β]
    norm_num
  have hmono : Monotone t := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [t]
  have hvt : portfolioVal 0 t (fun j ↦ (f j : ℝ)) Finset.univ = 3 := by
    rw [portfolioVal_eq_portfolioValClosed 0 hmono,
      portfolioValClosed_eq_add_sum, Fin.sum_univ_two,
      show (Finset.univ : Finset (Fin 2)).filter ((0 : Fin 2) < ·) = {1} from by
        ext i; fin_cases i <;> simp,
      show (Finset.univ : Finset (Fin 2)).filter ((1 : Fin 2) < ·) = ∅ from by
        ext i; fin_cases i <;> simp]
    simp only [zero_mul, zero_add, Finset.prod_singleton, Finset.prod_empty, mul_one, f, t]
    norm_num
  have hrv_τ : portfolioValRV (canonicalMarketMeasure f) 0 τ (fun j ω ↦ ω j) Finset.univ =
      7 / 8 := by
    rw [portfolioValRV_eq_portfolioVal (iIndepFun_eval_canonicalMarketMeasure f)
      (hasLaw_eval_canonicalMarketMeasure f) le_rfl (fun j ↦ (hτpos j).le), hval]
  have hvβ : portfolioValRV (canonicalMarketMeasure f) 0 t (fun j ω ↦ ω j) Finset.univ -
      β * Var[portfolioUtilityRV 0 t (fun j ω ↦ ω j) Finset.univ; canonicalMarketMeasure f] =
      9 / 4 := by
    rw [portfolioValRV_sub_beta_variance_closed (iIndepFun_eval_canonicalMarketMeasure f)
      (hasLaw_eval_canonicalMarketMeasure f) (fun j ↦ by fin_cases j <;> norm_num [t])
      hmono β Finset.univ, ← portfolioVal_eq_portfolioValClosed 0 hmono]
    change portfolioValClosed 0 τ (fun j ↦ (f j : ℝ)) Finset.univ +
      β * (portfolioVal 0 t (fun j ↦ (f j : ℝ)) Finset.univ) ^ 2 = 9 / 4
    rw [hcl, hvt]; norm_num [β]
  refine ⟨hτpos, hcl, hval, hrv_τ, hvβ, ?_⟩
  rw [hval, hvt]; norm_num [β]

/-- Positive non-degenerate non-vacuity witness for `portfolioValRV_sub_beta_variance_rv`:
for `m = 2`, `t = ![1, 2]`, `f = ![1/2, 1/2]`, `\beta = 1/5`, and `\tau = ![4/5, 6/5]`, all
positivity, monotonicity, and nonnegativity hypotheses hold and both sides of the variance
identity equal `89 / 80`. -/
theorem riskAversion_positive_witness :
    let t : Fin 2 → ℝ := ![1, 2]
    let f : Fin 2 → I := ![⟨1 / 2, by norm_num⟩, ⟨1 / 2, by norm_num⟩]
    let β : ℝ := 1 / 5
    let τ : Fin 2 → ℝ := fun j ↦ t j - β * (t j) ^ 2
    0 < β ∧ (∀ j, 0 < t j) ∧ Monotone t ∧ (∀ j, 0 < (f j : ℝ)) ∧
      (∀ j, 0 ≤ τ j) ∧ (∀ i j, t i ≤ t j → τ i ≤ τ j) ∧
      portfolioValRV (canonicalMarketMeasure f) 0 t (fun j ω ↦ ω j) Finset.univ -
        β * Var[portfolioUtilityRV 0 t (fun j ω ↦ ω j) Finset.univ; canonicalMarketMeasure f] =
        portfolioValRV (canonicalMarketMeasure f) 0 τ (fun j ω ↦ ω j) Finset.univ +
          β * (portfolioValRV (canonicalMarketMeasure f) 0 t (fun j ω ↦ ω j) Finset.univ) ^ 2 ∧
      portfolioValRV (canonicalMarketMeasure f) 0 τ (fun j ω ↦ ω j) Finset.univ +
        β * (portfolioValRV (canonicalMarketMeasure f) 0 t (fun j ω ↦ ω j) Finset.univ) ^ 2 =
        89 / 80 := by
  intro t f β τ
  have hβ : 0 < β := by norm_num [β]
  have htpos : ∀ j, 0 < t j := fun j ↦ by fin_cases j <;> norm_num [t]
  have htmono : Monotone t := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [t]
  have hfpos : ∀ j, 0 < (f j : ℝ) := fun j ↦ by fin_cases j <;> norm_num [f]
  have hτnn : ∀ j, 0 ≤ τ j := fun j ↦ by fin_cases j <;> norm_num [τ, t, β]
  have hτmono : ∀ i j, t i ≤ t j → τ i ≤ τ j := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [τ, t, β] at hij <;> norm_num [τ, t, β]
  have hid := portfolioValRV_sub_beta_variance_rv (iIndepFun_eval_canonicalMarketMeasure f)
    (hasLaw_eval_canonicalMarketMeasure f) (fun j ↦ (htpos j).le) β hτnn hτmono Finset.univ
  have hmono_τ : Monotone τ := fun i j hij ↦ hτmono i j (htmono hij)
  have hvt : portfolioValRV (canonicalMarketMeasure f) 0 t (fun j ω ↦ ω j) Finset.univ =
      5 / 4 := by
    rw [portfolioValRV_eq_portfolioValClosed (iIndepFun_eval_canonicalMarketMeasure f)
      (hasLaw_eval_canonicalMarketMeasure f) le_rfl (fun j ↦ (htpos j).le) htmono Finset.univ,
      portfolioValClosed_eq_add_sum, Fin.sum_univ_two,
      show (Finset.univ : Finset (Fin 2)).filter ((0 : Fin 2) < ·) = {1} from by
        ext i; fin_cases i <;> simp,
      show (Finset.univ : Finset (Fin 2)).filter ((1 : Fin 2) < ·) = ∅ from by
        ext i; fin_cases i <;> simp]
    simp only [zero_mul, zero_add, Finset.prod_singleton, Finset.prod_empty, mul_one, f, t]
    norm_num
  have hvτ : portfolioValRV (canonicalMarketMeasure f) 0 τ (fun j ω ↦ ω j) Finset.univ =
      4 / 5 := by
    rw [portfolioValRV_eq_portfolioValClosed (iIndepFun_eval_canonicalMarketMeasure f)
      (hasLaw_eval_canonicalMarketMeasure f) le_rfl hτnn hmono_τ Finset.univ,
      portfolioValClosed_eq_add_sum, Fin.sum_univ_two,
      show (Finset.univ : Finset (Fin 2)).filter ((0 : Fin 2) < ·) = {1} from by
        ext i; fin_cases i <;> simp,
      show (Finset.univ : Finset (Fin 2)).filter ((1 : Fin 2) < ·) = ∅ from by
        ext i; fin_cases i <;> simp]
    simp only [zero_mul, zero_add, Finset.prod_singleton, Finset.prod_empty, mul_one, f, τ, t, β]
    norm_num
  refine ⟨hβ, htpos, htmono, hfpos, hτnn, hτmono, hid, ?_⟩
  rw [hvτ, hvt]; norm_num [β]
end RiskAversion

/-! ### 8. Budget-Constrained Portfolio Optimization Problem -/

section Optimization
variable {m : ℕ}

/-- A portfolio `X : Finset (Fin m)` is feasible if `\sum_{j \in X} g_j \le H`. -/
def IsFeasiblePortfolio (g : Fin m → ℝ) (H : ℝ) (X : Finset (Fin m)) : Prop :=
  ∑ j ∈ X, g j ≤ H
theorem isFeasiblePortfolio_def (g : Fin m → ℝ) (H : ℝ) (X : Finset (Fin m)) :
    IsFeasiblePortfolio g H X = (∑ j ∈ X, g j ≤ H) := rfl
@[simp, grind =] theorem isFeasiblePortfolio_iff (g : Fin m → ℝ) (H : ℝ) (X : Finset (Fin m)) :
    IsFeasiblePortfolio g H X ↔ ∑ j ∈ X, g j ≤ H := Iff.rfl
/-- When `0 ≤ H`, the empty portfolio is feasible. -/
theorem isFeasiblePortfolio_empty (g : Fin m → ℝ) {H : ℝ} (hH : 0 ≤ H) :
    IsFeasiblePortfolio g H ∅ := by simpa using hH

/-- `X` is optimal for `(t₀, t, f, g, H)` if it is feasible and maximizes `portfolioVal t₀ t f`. -/
def IsOptimalPortfolio (t₀ : ℝ) (t f g : Fin m → ℝ) (H : ℝ) (X : Finset (Fin m)) : Prop :=
  IsFeasiblePortfolio g H X ∧
    ∀ Y : Finset (Fin m), IsFeasiblePortfolio g H Y → portfolioVal t₀ t f Y ≤ portfolioVal t₀ t f X
theorem isOptimalPortfolio_def (t₀ : ℝ) (t f g : Fin m → ℝ) (H : ℝ) (X : Finset (Fin m)) :
    IsOptimalPortfolio t₀ t f g H X = (IsFeasiblePortfolio g H X ∧
      ∀ Y : Finset (Fin m), IsFeasiblePortfolio g H Y →
        portfolioVal t₀ t f Y ≤ portfolioVal t₀ t f X) := rfl
@[simp, grind =] theorem isOptimalPortfolio_iff (t₀ : ℝ) (t f g : Fin m → ℝ) (H : ℝ)
    (X : Finset (Fin m)) : IsOptimalPortfolio t₀ t f g H X ↔ IsFeasiblePortfolio g H X ∧
      ∀ Y : Finset (Fin m), IsFeasiblePortfolio g H Y →
        portfolioVal t₀ t f Y ≤ portfolioVal t₀ t f X := Iff.rfl
/-- Whenever `0 ≤ H`, there exists at least one optimal portfolio. -/
theorem exists_isOptimalPortfolio (t₀ : ℝ) (t f g : Fin m → ℝ) {H : ℝ} (hH : 0 ≤ H) :
    ∃ X : Finset (Fin m), IsOptimalPortfolio t₀ t f g H X := by
  classical
  let feasible : Finset (Finset (Fin m)) := Finset.univ.filter (IsFeasiblePortfolio g H)
  have hne : feasible.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isFeasiblePortfolio_empty g hH⟩⟩
  obtain ⟨X, hX, hmax⟩ := Finset.exists_max_image feasible (portfolioVal t₀ t f) hne
  exact ⟨X, (Finset.mem_filter.mp hX).2, fun Y hY ↦
    hmax Y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hY⟩)⟩
end Optimization

end Papers.arxiv_2205_01869
