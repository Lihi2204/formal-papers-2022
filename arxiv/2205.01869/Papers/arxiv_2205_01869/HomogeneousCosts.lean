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

public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2205_01869.PortfolioValuation

/-!
# Homogeneous Application Costs and the Naïve Algorithm (Section 3.1)

Formalizes Alma's cardinality-constrained college application problem (Section 3) and the
`(1/h)`-approximation guarantee and tight asymptotic witness of the naïve algorithm (Section 3.1)
of Max Kapur and Sung-Pil Hong, *The College Application Problem* (`arXiv:2205.01869`, 2022-05-03,
English branch). See `Papers/arxiv_2205_01869/AlmaGreedy.lean` for nestedness, Algorithm 1,
concavity, and the 8-school benchmark. All declarations live in
`namespace Papers.arxiv_2205_01869`.

## Main declarations

* `IsCardFeasible`, `IsCardOptimal`, `exists_isCardOptimal`: cardinality-constrained portfolio
  optimization.
* `ae_zero_or_one_coord`, `portfolioVal_insert_of_le_all`: auxiliary valuation lemmas.
* `almaNaivePortfolio`, `IsAlmaNaivePortfolio`, `almaNaivePortfolio_isAlmaNaivePortfolio`,
  `section31_example`, `isAlmaNaivePortfolio_approx`, `isAlmaNaivePortfolio_approx_ratio`,
  `isAlmaNaivePortfolio_approx_rv`, `isAlmaNaivePortfolio_approx_ratio_rv`,
  `almaNaive_approx`, `almaNaive_approx_ratio`, `almaNaive_approx_rv`, `almaNaive_approx_ratio_rv`:
  naïve algorithm (with arbitrary tie-breaking) and `(1/h)`-approximation.
* `tightExampleF`, `tightExampleT`, `tightExample_eq11_counterexample`,
  `tightExample_opt_val_eq`, `tightExample_lower_bound`, `tightExample_isCardOptimal`,
  `tightExample_naive_val`, `tightExample_ratio_tendsto`: tightness witness and Eq. (11) erratum.

## Source correspondence

* Section 3 (Problem): `IsCardFeasible`, `IsCardOptimal`, `exists_isCardOptimal`.
* Section 3.1: `almaNaivePortfolio`, `IsAlmaNaivePortfolio`,
  `almaNaivePortfolio_isAlmaNaivePortfolio`, `section31_example`, `isAlmaNaivePortfolio_approx`,
  `isAlmaNaivePortfolio_approx_ratio`, `isAlmaNaivePortfolio_approx_rv`,
  `isAlmaNaivePortfolio_approx_ratio_rv`, `almaNaive_approx`, `almaNaive_approx_ratio`,
  `almaNaive_approx_rv`, `almaNaive_approx_ratio_rv`, `tightExample_eq11_counterexample`,
  `tightExample_opt_val_eq`, `tightExample_lower_bound`, `tightExample_isCardOptimal`,
  `tightExample_naive_val`, `tightExample_ratio_tendsto`.

## Formalization Notes

In Example  (Section 3.1, Eq. (11)), for `m = 2h`,
`f = (1, \dots, 1, \varepsilon^1, \dots, \varepsilon^h)`, and
`t = (1, \dots, 1, \varepsilon^{-1}, \dots, \varepsilon^{-h})` with `\varepsilon \in (0, 1)`,
the closed form of `v(\mathcal{X}_h)` for `\mathcal{X}_h = \{h + 1, \dots, 2h\}` equals
`\sum_{k=0}^{h-1} \prod_{k'=k+1}^{h-1} (1 - \varepsilon^{k'+1})`, which is bounded below by
`\sum_{j=0}^{h-1} (1 - \varepsilon)^j`, rather than the printed `\sum_{j=1}^h (1 - \varepsilon)^j`.
For `h = 1, \varepsilon = 1/2`, `v(\mathcal{X}_1) = 1 \neq 1/2`; for `h = 2, \varepsilon = 1/2`,
`v(\mathcal{X}_2) = 7/4 \neq 3/4` (`tightExample_eq11_counterexample`). The corrected valuation
still tends to `h` as `\varepsilon \to 0^+`, preserving `v(\mathcal{T}_h)/v(\mathcal{X}_h) \to 1/h`
(`tightExample_ratio_tendsto`).
-/

@[expose] public section

namespace Papers.arxiv_2205_01869

open Filter MeasureTheory ProbabilityTheory
open scoped Topology unitInterval

/-! ### 1. Alma's Problem (Cardinality-Constrained Optimization) -/

section AlmaProblem
variable {m : ℕ}

/-- A portfolio `X : Finset (Fin m)` is cardinality-feasible for limit `h` if `X.card ≤ h`. -/
def IsCardFeasible (h : ℕ) (X : Finset (Fin m)) : Prop := X.card ≤ h
theorem isCardFeasible_def (h : ℕ) (X : Finset (Fin m)) :
    IsCardFeasible h X = (X.card ≤ h) := rfl
@[simp, grind =] theorem isCardFeasible_iff (h : ℕ) (X : Finset (Fin m)) :
    IsCardFeasible h X ↔ X.card ≤ h := Iff.rfl
/-- The empty portfolio is cardinality-feasible for every limit `h`. -/
theorem isCardFeasible_empty (h : ℕ) : IsCardFeasible h (∅ : Finset (Fin m)) := by simp
/-- Equivalence between cardinality feasibility and unit-cost budget feasibility. -/
theorem isCardFeasible_iff_isFeasiblePortfolio (h : ℕ) (X : Finset (Fin m)) :
    IsCardFeasible h X ↔ IsFeasiblePortfolio (fun _ ↦ (1 : ℝ)) (h : ℝ) X := by
  simp [isCardFeasible_iff, isFeasiblePortfolio_iff]

/-- `X` is optimal for Alma's problem `(t₀, t, f, h)` if `X.card ≤ h` and `X` maximizes
`portfolioVal t₀ t f`. -/
def IsCardOptimal (t₀ : ℝ) (t f : Fin m → ℝ) (h : ℕ) (X : Finset (Fin m)) : Prop :=
  IsCardFeasible h X ∧
    ∀ Y : Finset (Fin m), IsCardFeasible h Y → portfolioVal t₀ t f Y ≤ portfolioVal t₀ t f X
theorem isCardOptimal_def (t₀ : ℝ) (t f : Fin m → ℝ) (h : ℕ) (X : Finset (Fin m)) :
    IsCardOptimal t₀ t f h X = (IsCardFeasible h X ∧
      ∀ Y : Finset (Fin m), IsCardFeasible h Y →
        portfolioVal t₀ t f Y ≤ portfolioVal t₀ t f X) := rfl
@[simp, grind =] theorem isCardOptimal_iff (t₀ : ℝ) (t f : Fin m → ℝ) (h : ℕ)
    (X : Finset (Fin m)) : IsCardOptimal t₀ t f h X ↔ IsCardFeasible h X ∧
      ∀ Y : Finset (Fin m), IsCardFeasible h Y →
        portfolioVal t₀ t f Y ≤ portfolioVal t₀ t f X := Iff.rfl
/-- Equivalence between `IsCardOptimal` and unit-cost `IsOptimalPortfolio`. -/
theorem isCardOptimal_iff_isOptimalPortfolio (t₀ : ℝ) (t f : Fin m → ℝ) (h : ℕ)
    (X : Finset (Fin m)) :
    IsCardOptimal t₀ t f h X ↔ IsOptimalPortfolio t₀ t f (fun _ ↦ (1 : ℝ)) (h : ℝ) X := by
  simp [isCardOptimal_iff, isOptimalPortfolio_iff]
/-- Shifting `t₀` and every `t j` by a constant `γ` preserves `IsCardOptimal`. -/
theorem isCardOptimal_sub_const (t₀ : ℝ) (t f : Fin m → ℝ) (γ : ℝ) (h : ℕ)
    (X : Finset (Fin m)) :
    IsCardOptimal (t₀ - γ) (fun j ↦ t j - γ) f h X ↔ IsCardOptimal t₀ t f h X := by
  simp only [isCardOptimal_iff, portfolioVal_sub_const, sub_le_sub_iff_right]
/-- Reduction of `IsCardOptimal` to zero baseline `0` and shifted utilities `t j - t₀`. -/
theorem isCardOptimal_iff_zero_base (t₀ : ℝ) (t f : Fin m → ℝ) (h : ℕ) (X : Finset (Fin m)) :
    IsCardOptimal t₀ t f h X ↔ IsCardOptimal 0 (fun j ↦ t j - t₀) f h X := by
  simpa only [sub_self] using (isCardOptimal_sub_const t₀ t f t₀ h X).symm
/-- Existence of an optimal portfolio for Alma's problem for every `h : ℕ`. -/
theorem exists_isCardOptimal (t₀ : ℝ) (t f : Fin m → ℝ) (h : ℕ) :
    ∃ X : Finset (Fin m), IsCardOptimal t₀ t f h X := by
  obtain ⟨X, hX⟩ := exists_isOptimalPortfolio t₀ t f (fun _ ↦ (1 : ℝ)) (Nat.cast_nonneg h)
  exact ⟨X, (isCardOptimal_iff_isOptimalPortfolio t₀ t f h X).mpr hX⟩

end AlmaProblem

/-! ### 2. Valuation Auxiliary Lemmas -/

section ValHelpers
variable {m : ℕ}

private lemma portfolioVal_congr_on (t₀ : ℝ) {t₁ t₂ : Fin m → ℝ} (f : Fin m → ℝ)
    {X : Finset (Fin m)} (h : ∀ j ∈ X, t₁ j = t₂ j) :
    portfolioVal t₀ t₁ f X = portfolioVal t₀ t₂ f X := by
  rw [portfolioVal_def, portfolioVal_def]; congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [h j hj]; congr 1
  exact Finset.prod_congr (by
    ext i; simp only [Finset.mem_filter, and_congr_right_iff]; intro hi; rw [h i hi])
    fun _ _ ↦ rfl

private lemma portfolioUtilityRV_mono_t {Ω : Type*} (t₀ : ℝ) {t₁ t₂ : Fin m → ℝ}
    (ht : ∀ j, t₁ j ≤ t₂ j) {Z : Fin m → Ω → ℝ} (ω : Ω) (hZ : ∀ j, 0 ≤ Z j ω)
    (X : Finset (Fin m)) :
    portfolioUtilityRV t₀ t₁ Z X ω ≤ portfolioUtilityRV t₀ t₂ Z X ω := by
  induction X using Finset.induction_on with
  | empty => simp
  | @insert k X _ ih =>
    rw [portfolioUtilityRV_insert, portfolioUtilityRV_insert]
    exact max_le_max (mul_le_mul_of_nonneg_right (ht k) (hZ k)) ih

/-- Almost every coordinate under `canonicalMarketMeasure fI` lies in `{0, 1}`. -/
theorem ae_zero_or_one_coord {m : ℕ} (fI : Fin m → I) (j : Fin m) :
    ∀ᵐ ω : Fin m → ℝ ∂(canonicalMarketMeasure fI), ω j = 1 ∨ ω j = 0 := by
  rw [HasLaw.ae_iff (hasLaw_eval_canonicalMarketMeasure fI j) (p := fun r : ℝ ↦ r = 1 ∨ r = 0)]
  · rw [ae_iff]; exact bernoulliMeasure_apply_of_notMem_of_notMem (fI j)
      ((measurableSet_singleton (1 : ℝ)).union (measurableSet_singleton (0 : ℝ))).compl
      (fun hm ↦ hm (Or.inl rfl)) (fun hm ↦ hm (Or.inr rfl))
  · exact (measurable_id.eq measurable_const).or (measurable_id.eq measurable_const)

private lemma portfolioVal_mono_t {t₀ : ℝ} {t₁ t₂ f : Fin m → ℝ}
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (ht₀ : 0 ≤ t₀) (ht₁ : ∀ j, t₀ ≤ t₁ j)
    (hle : ∀ j, t₁ j ≤ t₂ j) (X : Finset (Fin m)) :
    portfolioVal t₀ t₁ f X ≤ portfolioVal t₀ t₂ f X := by
  let fI : Fin m → I := fun j ↦ ⟨f j, hf j⟩
  have hlaw := hasLaw_eval_canonicalMarketMeasure fI
  have hind := iIndepFun_eval_canonicalMarketMeasure fI
  rw [show f = (fun j ↦ (fI j : ℝ)) from rfl,
    ← portfolioValRV_eq_portfolioVal hind hlaw ht₀ ht₁ X,
    ← portfolioValRV_eq_portfolioVal hind hlaw ht₀ (fun j ↦ (ht₁ j).trans (hle j)) X,
    portfolioValRV_def, portfolioValRV_def]
  refine integral_mono_ae (integrable_portfolioUtilityRV t₀ t₁ hlaw X)
    (integrable_portfolioUtilityRV t₀ t₂ hlaw X) ?_
  filter_upwards [ae_all_iff.mpr (ae_zero_or_one_coord fI)] with ω hω
  exact portfolioUtilityRV_mono_t t₀ hle ω (fun j ↦ by rcases hω j with h | h <;> linarith) X

/-- Adding a school `x ∉ B` whose utility `t x` is at most every `t j` (`j ∈ B`) increases
`portfolioVal 0 t f B` by `(∏ j ∈ B, (1 - f j)) * f x * t x`. -/
theorem portfolioVal_insert_of_le_all (t f : Fin m → ℝ) {x : Fin m} {B : Finset (Fin m)}
    (hx : x ∉ B) (hfx : f x ≤ 1) (hle : ∀ j ∈ B, t x ≤ t j) :
    portfolioVal 0 t f (insert x B) =
      portfolioVal 0 t f B + (∏ j ∈ B, (1 - f j)) * f x * t x := by
  rw [portfolioVal_insert_elim t f hx hfx]
  have hcongr : ∀ j ∈ B, elimUtility (t x) (f x) (t j) = t j - f x * t x := fun j hj ↦ by
    rcases (hle j hj).eq_or_lt with h | h
    · rw [elimUtility_of_le h.ge, h]; ring
    · exact elimUtility_of_lt h
  rw [portfolioVal_congr_on 0 f hcongr]
  have hsub := portfolioVal_sub_const (f x * t x) t f (f x * t x) B
  rw [sub_self] at hsub; rw [hsub]; simp only [portfolioVal_def, zero_mul, zero_add]; ring

end ValHelpers

/-! ### 3. Naïve Algorithm and 1/h-Approximation (Section 3.1) -/

section NaiveAlgorithm
variable {m : ℕ}

/-- Naïve portfolio selecting up to `h` schools with the largest expected utilities `f j * t j`,
ordered stably by `Tuple.sortDesc (fun j ↦ f j * t j)`. -/
noncomputable def almaNaivePortfolio (t f : Fin m → ℝ) (h : ℕ) : Finset (Fin m) :=
  let perm := Tuple.sortDesc (fun j ↦ f j * t j)
  (Finset.univ.filter (fun i : Fin m ↦ i.1 < h)).image perm
theorem almaNaivePortfolio_def (t f : Fin m → ℝ) (h : ℕ) :
    almaNaivePortfolio t f h = let perm := Tuple.sortDesc (fun j ↦ f j * t j)
      (Finset.univ.filter (fun i : Fin m ↦ i.1 < h)).image perm := rfl
private lemma card_filter_fin_lt (m h : ℕ) :
    (Finset.univ.filter (fun i : Fin m ↦ i.1 < h)).card = min h m := by
  have hbij : (Finset.univ.filter (fun i : Fin m ↦ i.1 < h)).image Fin.val =
      Finset.range (min h m) := by
    ext n; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range, lt_min_iff]
    exact ⟨fun ⟨i, hi, heq⟩ ↦ heq ▸ ⟨hi, i.isLt⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨n, h2⟩, h1, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]
/-- The naïve portfolio has cardinality `min h m`. -/
theorem almaNaivePortfolio_card (t f : Fin m → ℝ) (h : ℕ) :
    (almaNaivePortfolio t f h).card = min h m := by
  rw [almaNaivePortfolio_def, Finset.card_image_of_injective _ (Tuple.sortDesc _).injective,
    card_filter_fin_lt]
/-- The naïve portfolio is cardinality-feasible for `h`. -/
theorem almaNaivePortfolio_isCardFeasible (t f : Fin m → ℝ) (h : ℕ) :
    IsCardFeasible h (almaNaivePortfolio t f h) := by
  rw [isCardFeasible_iff, almaNaivePortfolio_card]; exact min_le_left h m

/-- Any school inside `almaNaivePortfolio t f h` has expected utility `f j * t j` at least as
large as any school outside it. -/
theorem almaNaivePortfolio_le_of_mem_of_notMem (t f : Fin m → ℝ) (h : ℕ) {i j : Fin m}
    (hi : i ∉ almaNaivePortfolio t f h) (hj : j ∈ almaNaivePortfolio t f h) :
    f i * t i ≤ f j * t j := by
  rw [almaNaivePortfolio_def] at hi hj; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hj
  let perm := Tuple.sortDesc (fun k ↦ f k * t k); let b := perm.symm i
  have hb_ge : h ≤ b.1 := by
    by_contra hlt
    exact hi (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hlt⟩,
      perm.apply_symm_apply i⟩)
  simpa [perm, b] using Tuple.antitone_sortDesc (fun k ↦ f k * t k)
    (Fin.le_def.mpr ((Finset.mem_filter.mp ha).2.trans_le hb_ge).le)

/-- A portfolio `T : Finset (Fin m)` is a valid naïve top-`h` portfolio if `T.card = min h m`
and every school in `T` has expected utility `f j * t j` at least as large as every school
outside `T` (allowing arbitrary tie-breaking). -/
def IsAlmaNaivePortfolio (t f : Fin m → ℝ) (h : ℕ) (T : Finset (Fin m)) : Prop :=
  T.card = min h m ∧ ∀ i ∉ T, ∀ j ∈ T, f i * t i ≤ f j * t j
theorem isAlmaNaivePortfolio_def (t f : Fin m → ℝ) (h : ℕ) (T : Finset (Fin m)) :
    IsAlmaNaivePortfolio t f h T =
      (T.card = min h m ∧ ∀ i ∉ T, ∀ j ∈ T, f i * t i ≤ f j * t j) := rfl
@[simp, grind =] theorem isAlmaNaivePortfolio_iff (t f : Fin m → ℝ) (h : ℕ)
    (T : Finset (Fin m)) :
    IsAlmaNaivePortfolio t f h T ↔
      T.card = min h m ∧ ∀ i ∉ T, ∀ j ∈ T, f i * t i ≤ f j * t j := Iff.rfl

/-- The canonical sorted naïve portfolio satisfies `IsAlmaNaivePortfolio`. -/
theorem almaNaivePortfolio_isAlmaNaivePortfolio (t f : Fin m → ℝ) (h : ℕ) :
    IsAlmaNaivePortfolio t f h (almaNaivePortfolio t f h) :=
  ⟨almaNaivePortfolio_card t f h,
    fun _ hi _ hj ↦ almaNaivePortfolio_le_of_mem_of_notMem t f h hi hj⟩

/-- Maximality of `∑ j ∈ T, f j * t j` among cardinality-feasible portfolios for any `T`
satisfying `IsAlmaNaivePortfolio t f h T` when `∀ j, 0 ≤ f j * t j`. -/
theorem isAlmaNaivePortfolio_sum_le {t f : Fin m → ℝ} (hft : ∀ j, 0 ≤ f j * t j) (h : ℕ)
    {T : Finset (Fin m)} (hT : IsAlmaNaivePortfolio t f h T)
    {X : Finset (Fin m)} (hX : X.card ≤ h) :
    ∑ j ∈ X, f j * t j ≤ ∑ j ∈ T, f j * t j := by
  by_cases hXT : (X \ T).Nonempty
  · obtain ⟨a, ha_mem, hmax⟩ := Finset.exists_max_image (X \ T) (fun j ↦ f j * t j) hXT
    have hcard_le : (X \ T).card ≤ (T \ X).card := by
      have hXc := (Finset.card_inter_add_card_sdiff X T).symm
      have hTc := (Finset.card_inter_add_card_sdiff T X).symm; rw [Finset.inter_comm T X] at hTc
      have hXT_card : X.card ≤ T.card := by
        rw [hT.1]; exact le_min hX (X.card_le_univ.trans_eq (Fintype.card_fin m))
      omega
    have hsplit_X := (Finset.sum_inter_add_sum_sdiff X T (fun j ↦ f j * t j)).symm
    have hsplit_T := (Finset.sum_inter_add_sum_sdiff T X (fun j ↦ f j * t j)).symm
    rw [Finset.inter_comm T X] at hsplit_T
    have h1 : ∑ j ∈ X \ T, f j * t j ≤ ((X \ T).card : ℝ) * (f a * t a) :=
      (Finset.sum_le_sum hmax).trans (by simp)
    have h2 : ((X \ T).card : ℝ) * (f a * t a) ≤ ((T \ X).card : ℝ) * (f a * t a) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) (hft a)
    have h3 : ((T \ X).card : ℝ) * (f a * t a) ≤ ∑ j ∈ T \ X, f j * t j := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun j hj ↦ hT.2 a
        (Finset.mem_sdiff.mp ha_mem).2 j (Finset.mem_sdiff.mp hj).1
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hXT
    exact Finset.sum_le_sum_of_subset_of_nonneg hXT fun j _ _ ↦ hft j

/-- Maximality of `∑ j ∈ almaNaivePortfolio t f h, f j * t j` among cardinality-feasible portfolios
when `∀ j, 0 ≤ f j * t j`. -/
theorem almaNaivePortfolio_sum_le {t f : Fin m → ℝ} (hft : ∀ j, 0 ≤ f j * t j) (h : ℕ)
    {X : Finset (Fin m)} (hX : X.card ≤ h) :
    ∑ j ∈ X, f j * t j ≤ ∑ j ∈ almaNaivePortfolio t f h, f j * t j :=
  isAlmaNaivePortfolio_sum_le hft h (almaNaivePortfolio_isAlmaNaivePortfolio t f h) hX

/-- When `f j * t j` is constant, `almaNaivePortfolio t f h` selects `{j | j.1 < h}`. -/
theorem almaNaivePortfolio_eq_filter_of_const {t f : Fin m → ℝ} {c : ℝ}
    (hc : ∀ j, f j * t j = c) (h : ℕ) :
    almaNaivePortfolio t f h = Finset.univ.filter (fun j : Fin m ↦ j.1 < h) := by
  have hsort : Tuple.sortDesc (fun j ↦ f j * t j) = Equiv.refl _ := by
    symm; rw [Tuple.eq_sortDesc_iff]; exact ⟨fun _ _ _ ↦ by simp [hc], fun _ _ hij _ ↦ hij⟩
  simp [almaNaivePortfolio_def, hsort]

/-- Section 3.1 Example: for `m = 3, h = 2, t = ![70, 80, 90], f = ![2/5, 2/5, 3/10]`, the naïve
algorithm picks `{0, 1}` with valuation `488/10`, while `{1, 2}` has valuation `494/10` and is
optimal. -/
theorem section31_example :
    let t : Fin 3 → ℝ := ![70, 80, 90]
    let f : Fin 3 → ℝ := ![2 / 5, 2 / 5, 3 / 10]
    almaNaivePortfolio t f 2 = {0, 1} ∧
      portfolioVal 0 t f {0, 1} = 488 / 10 ∧ portfolioVal 0 t f {1, 2} = 494 / 10 ∧
      IsCardOptimal 0 t f 2 {1, 2} ∧ ¬ IsCardOptimal 0 t f 2 (almaNaivePortfolio t f 2) := by
  intro t f
  have hsort : Tuple.sortDesc (fun j ↦ f j * t j) = Equiv.swap 0 1 := by
    symm; rw [Tuple.eq_sortDesc_iff]; refine ⟨fun i j hij ↦ ?_, fun i j hij heq ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [Equiv.swap_apply_def, t, f]
    · fin_cases i <;> fin_cases j <;> simp at hij heq <;>
        norm_num [Equiv.swap_apply_def, t, f] at heq <;> exact le_rfl
  have hnaive : almaNaivePortfolio t f 2 = {0, 1} := by
    rw [almaNaivePortfolio_def, hsort]; ext i; fin_cases i <;> decide
  have hv_pair : ∀ {a b : Fin 3}, a ≠ b → t a ≤ t b →
      portfolioVal 0 t f {a, b} = f a * t a * (1 - f b) + f b * t b := fun {a b} hab hle ↦ by
    rw [show ({a, b} : Finset (Fin 3)) = insert b {a} from by ext x; simp [or_comm],
      portfolioVal_insert_of_le 0 t f (by simpa using hab.symm)
        (fun j hj ↦ by simp only [Finset.mem_singleton] at hj; subst hj; exact hle),
      portfolioVal_singleton]; ring
  have hv01 : portfolioVal 0 t f {0, 1} = 488 / 10 := by
    rw [hv_pair (by decide) (by norm_num [t])]; norm_num [t, f]
  have hv12 : portfolioVal 0 t f {1, 2} = 494 / 10 := by
    rw [hv_pair (by decide) (by norm_num [t])]; norm_num [t, f]
  have hv02 : portfolioVal 0 t f {0, 2} = 466 / 10 := by
    rw [hv_pair (by decide) (by norm_num [t])]; norm_num [t, f]
  have hmono := portfolioVal_monotone (t₀ := 0) (t := t) (f := f)
    (fun j : Fin 3 ↦ by fin_cases j <;> norm_num [f])
    (fun j : Fin 3 ↦ by fin_cases j <;> norm_num [t])
  have hopt : IsCardOptimal 0 t f 2 {1, 2} := by
    refine ⟨by simp [isCardFeasible_iff], fun Y hY ↦ ?_⟩; rw [isCardFeasible_iff] at hY
    by_cases h0 : (0 : Fin 3) ∈ Y <;> by_cases h1 : (1 : Fin 3) ∈ Y <;>
      by_cases h2 : (2 : Fin 3) ∈ Y
    · have hc := Finset.card_le_card (show ({0, 1, 2} : Finset (Fin 3)) ⊆ Y from
        fun i _ ↦ by fin_cases i <;> assumption); norm_num at hc; omega
    · exact (hmono (show Y ⊆ {0, 1} from fun i hi ↦ by
        fin_cases i <;> simp_all)).trans (by linarith [hv01, hv12])
    · exact (hmono (show Y ⊆ {0, 2} from fun i hi ↦ by
        fin_cases i <;> simp_all)).trans (by linarith [hv02, hv12])
    · exact (hmono (show Y ⊆ {0, 2} from fun i hi ↦ by
        fin_cases i <;> simp_all)).trans (by linarith [hv02, hv12])
    all_goals exact hmono (show Y ⊆ {1, 2} from fun i hi ↦ by fin_cases i <;> simp_all)
  refine ⟨hnaive, hv01, hv12, hopt, fun hbad ↦ ?_⟩
  have hle := hbad.2 {1, 2} (by simp [isCardFeasible_iff])
  rw [hnaive, hv01, hv12] at hle; norm_num at hle

/-- **Naïve algorithm approximation theorem (closed form, arbitrary tie-breaking)**: whenever
`0 ≤ f j ≤ 1` and `0 ≤ t j`, any portfolio of size at most `h` has valuation at most `h` times
the valuation of any `T` satisfying `IsAlmaNaivePortfolio t f h T`. -/
theorem isAlmaNaivePortfolio_approx {t f : Fin m → ℝ} (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1)
    (ht : ∀ j, 0 ≤ t j) (h : ℕ) {T : Finset (Fin m)} (hT : IsAlmaNaivePortfolio t f h T)
    {X : Finset (Fin m)} (hX : X.card ≤ h) :
    portfolioVal 0 t f X ≤ (h : ℝ) * portfolioVal 0 t f T := by
  have hmono := portfolioVal_monotone (t₀ := 0) hf ht
  have h1 := portfolioVal_le_sum hf ht X
  have h2 := isAlmaNaivePortfolio_sum_le (fun j ↦ mul_nonneg (hf j).1 (ht j)) h hT hX
  have h3 : ∑ j ∈ T, f j * t j ≤ (T.card : ℝ) * portfolioVal 0 t f T := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [show f j * t j = portfolioVal 0 t f {j} by rw [portfolioVal_singleton]; ring]
    exact hmono (Finset.singleton_subset_iff.mpr hj)
  have hcard_le : (T.card : ℝ) ≤ (h : ℝ) := by
    exact_mod_cast hT.1.symm ▸ min_le_left h m
  exact h1.trans (h2.trans (h3.trans
    (mul_le_mul_of_nonneg_right hcard_le (portfolioVal_nonneg hf le_rfl ht T))))

/-- **Naïve algorithm approximation theorem (closed form)**: whenever `0 ≤ f j ≤ 1` and
`0 ≤ t j`, any portfolio of size at most `h` has valuation at most `h` times the valuation of
`almaNaivePortfolio t f h`. -/
theorem almaNaive_approx {t f : Fin m → ℝ} (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (ht : ∀ j, 0 ≤ t j)
    (h : ℕ) {X : Finset (Fin m)} (hX : X.card ≤ h) :
    portfolioVal 0 t f X ≤ (h : ℝ) * portfolioVal 0 t f (almaNaivePortfolio t f h) :=
  isAlmaNaivePortfolio_approx hf ht h (almaNaivePortfolio_isAlmaNaivePortfolio t f h) hX

/-- **Naïve algorithm `(1/h)`-approximation ratio (closed form, arbitrary tie-breaking)**. -/
theorem isAlmaNaivePortfolio_approx_ratio {t f : Fin m → ℝ} (hf : ∀ j, 0 < f j ∧ f j ≤ 1)
    (ht : ∀ j, 0 < t j) {h : ℕ} (hh₁ : 1 ≤ h) (hhm : h ≤ m) {T : Finset (Fin m)}
    (hT : IsAlmaNaivePortfolio t f h T) {X : Finset (Fin m)} (hX : IsCardOptimal 0 t f h X) :
    1 / (h : ℝ) ≤ portfolioVal 0 t f T / portfolioVal 0 t f X := by
  let j₀ : Fin m := ⟨0, hh₁.trans hhm⟩
  have hpos_sing : 0 < portfolioVal 0 t f {j₀} := by
    rw [portfolioVal_singleton]; nlinarith [(hf j₀).1, ht j₀]
  have hX_pos : 0 < portfolioVal 0 t f X :=
    hpos_sing.trans_le (hX.2 {j₀} (by simp [isCardFeasible_iff, hh₁]))
  have happrox :=
    isAlmaNaivePortfolio_approx (fun j ↦ ⟨(hf j).1.le, (hf j).2⟩) (fun j ↦ (ht j).le) h hT hX.1
  rw [le_div_iff₀ hX_pos, one_div, inv_mul_le_iff₀ (Nat.cast_pos.mpr hh₁)]
  linarith

/-- **Naïve algorithm `(1/h)`-approximation ratio (closed form)**. -/
theorem almaNaive_approx_ratio {t f : Fin m → ℝ} (hf : ∀ j, 0 < f j ∧ f j ≤ 1)
    (ht : ∀ j, 0 < t j) {h : ℕ} (hh₁ : 1 ≤ h) (hhm : h ≤ m) {X : Finset (Fin m)}
    (hX : IsCardOptimal 0 t f h X) :
    1 / (h : ℝ) ≤ portfolioVal 0 t f (almaNaivePortfolio t f h) / portfolioVal 0 t f X :=
  isAlmaNaivePortfolio_approx_ratio hf ht hh₁ hhm (almaNaivePortfolio_isAlmaNaivePortfolio t f h) hX

/-- **Naïve algorithm approximation theorem (`portfolioValRV` form, arbitrary tie-breaking)**. -/
theorem isAlmaNaivePortfolio_approx_rv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {t : Fin m → ℝ} {f : Fin m → I} {Z : Fin m → Ω → ℝ}
    (hind : iIndepFun Z P) (hlaw : ∀ j, HasLaw (Z j) Ber((1 : ℝ), 0, f j) P)
    (ht : ∀ j, 0 ≤ t j) (h : ℕ) {T : Finset (Fin m)}
    (hT : IsAlmaNaivePortfolio t (fun j ↦ (f j : ℝ)) h T)
    {X : Finset (Fin m)} (hX : X.card ≤ h) :
    portfolioValRV P 0 t Z X ≤ (h : ℝ) * portfolioValRV P 0 t Z T := by
  rw [portfolioValRV_eq_portfolioVal hind hlaw le_rfl ht X,
    portfolioValRV_eq_portfolioVal hind hlaw le_rfl ht T]
  exact isAlmaNaivePortfolio_approx (fun j ↦ ⟨unitInterval.nonneg (f j), unitInterval.le_one (f j)⟩)
    ht h hT hX

/-- **Naïve algorithm approximation theorem (`portfolioValRV` form)**. -/
theorem almaNaive_approx_rv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {t : Fin m → ℝ} {f : Fin m → I} {Z : Fin m → Ω → ℝ}
    (hind : iIndepFun Z P) (hlaw : ∀ j, HasLaw (Z j) Ber((1 : ℝ), 0, f j) P)
    (ht : ∀ j, 0 ≤ t j) (h : ℕ) {X : Finset (Fin m)} (hX : X.card ≤ h) :
    portfolioValRV P 0 t Z X ≤
      (h : ℝ) * portfolioValRV P 0 t Z (almaNaivePortfolio t (fun j ↦ (f j : ℝ)) h) :=
  isAlmaNaivePortfolio_approx_rv hind hlaw ht h
    (almaNaivePortfolio_isAlmaNaivePortfolio t (fun j ↦ (f j : ℝ)) h) hX

/-- **Naïve algorithm `(1/h)`-approximation ratio (`portfolioValRV` form, arbitrary
tie-breaking)**. -/
theorem isAlmaNaivePortfolio_approx_ratio_rv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {t : Fin m → ℝ} {f : Fin m → I} {Z : Fin m → Ω → ℝ}
    (hind : iIndepFun Z P) (hlaw : ∀ j, HasLaw (Z j) Ber((1 : ℝ), 0, f j) P)
    (hf_pos : ∀ j, 0 < (f j : ℝ)) (ht : ∀ j, 0 < t j) {h : ℕ} (hh₁ : 1 ≤ h) (hhm : h ≤ m)
    {T : Finset (Fin m)} (hT : IsAlmaNaivePortfolio t (fun j ↦ (f j : ℝ)) h T)
    {X : Finset (Fin m)} (hfeas : IsCardFeasible h X)
    (hopt : ∀ Y : Finset (Fin m), IsCardFeasible h Y →
      portfolioValRV P 0 t Z Y ≤ portfolioValRV P 0 t Z X) :
    1 / (h : ℝ) ≤ portfolioValRV P 0 t Z T / portfolioValRV P 0 t Z X := by
  have ht_nonneg : ∀ j, 0 ≤ t j := fun j ↦ (ht j).le
  rw [portfolioValRV_eq_portfolioVal hind hlaw le_rfl ht_nonneg T,
    portfolioValRV_eq_portfolioVal hind hlaw le_rfl ht_nonneg X]
  refine isAlmaNaivePortfolio_approx_ratio (fun j ↦ ⟨hf_pos j, unitInterval.le_one (f j)⟩)
    ht hh₁ hhm hT ⟨hfeas, fun Y hY ↦ ?_⟩
  rw [← portfolioValRV_eq_portfolioVal hind hlaw le_rfl ht_nonneg Y,
    ← portfolioValRV_eq_portfolioVal hind hlaw le_rfl ht_nonneg X]
  exact hopt Y hY

/-- **Naïve algorithm `(1/h)`-approximation ratio (`portfolioValRV` form)**. -/
theorem almaNaive_approx_ratio_rv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {t : Fin m → ℝ} {f : Fin m → I} {Z : Fin m → Ω → ℝ}
    (hind : iIndepFun Z P) (hlaw : ∀ j, HasLaw (Z j) Ber((1 : ℝ), 0, f j) P)
    (hf_pos : ∀ j, 0 < (f j : ℝ)) (ht : ∀ j, 0 < t j) {h : ℕ} (hh₁ : 1 ≤ h) (hhm : h ≤ m)
    {X : Finset (Fin m)} (hfeas : IsCardFeasible h X)
    (hopt : ∀ Y : Finset (Fin m), IsCardFeasible h Y →
      portfolioValRV P 0 t Z Y ≤ portfolioValRV P 0 t Z X) :
    1 / (h : ℝ) ≤ portfolioValRV P 0 t Z (almaNaivePortfolio t (fun j ↦ (f j : ℝ)) h) /
      portfolioValRV P 0 t Z X :=
  isAlmaNaivePortfolio_approx_ratio_rv hind hlaw hf_pos ht hh₁ hhm
    (almaNaivePortfolio_isAlmaNaivePortfolio t (fun j ↦ (f j : ℝ)) h) hfeas hopt

end NaiveAlgorithm

/-! ### 4. Tightness Example for the 1/h-Approximation (Example 2) -/

section TightExample

/-- Admission probabilities `f` in the `1/h`-approximation tightness example on `m = 2 * h`
schools: `1` for `j < h` and `\varepsilon^{j - h + 1}` for `h \le j`. -/
noncomputable def tightExampleF (h : ℕ) (ε : ℝ) (j : Fin (2 * h)) : ℝ :=
  if j.1 < h then 1 else ε ^ (j.1 - h + 1)
theorem tightExampleF_def (h : ℕ) (ε : ℝ) (j : Fin (2 * h)) :
    tightExampleF h ε j = if j.1 < h then 1 else ε ^ (j.1 - h + 1) := rfl

/-- Utilities `t` in the `1/h`-approximation tightness example on `m = 2 * h` schools: `1` for
`j < h` and `\varepsilon^{-(j - h + 1)}` for `h \le j`. -/
noncomputable def tightExampleT (h : ℕ) (ε : ℝ) (j : Fin (2 * h)) : ℝ :=
  if j.1 < h then 1 else (ε ^ (j.1 - h + 1))⁻¹
theorem tightExampleT_def (h : ℕ) (ε : ℝ) (j : Fin (2 * h)) :
    tightExampleT h ε j = if j.1 < h then 1 else (ε ^ (j.1 - h + 1))⁻¹ := rfl

/-- Naïve portfolio `{0, ..., h - 1}` in the tightness example. -/
def tightExampleNaiveSet (h : ℕ) : Finset (Fin (2 * h)) := Finset.univ.filter (fun j ↦ j.1 < h)
theorem tightExampleNaiveSet_def (h : ℕ) :
    tightExampleNaiveSet h = Finset.univ.filter (fun j ↦ j.1 < h) := rfl

/-- Optimal portfolio `{h, ..., 2 * h - 1}` in the tightness example. -/
def tightExampleOptSet (h : ℕ) : Finset (Fin (2 * h)) := Finset.univ.filter (fun j ↦ h ≤ j.1)
theorem tightExampleOptSet_def (h : ℕ) :
    tightExampleOptSet h = Finset.univ.filter (fun j ↦ h ≤ j.1) := rfl

private lemma tightExampleF_bounds {h : ℕ} {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (j : Fin (2 * h)) : 0 ≤ tightExampleF h ε j ∧ tightExampleF h ε j ≤ 1 := by
  rw [tightExampleF_def]; split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨pow_nonneg hε₀ _, pow_le_one₀ hε₀ hε₁⟩

private lemma tightExampleT_one_le {h : ℕ} {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (j : Fin (2 * h)) : 1 ≤ tightExampleT h ε j := by
  rw [tightExampleT_def]; split_ifs
  · exact le_rfl
  · exact (one_le_inv₀ (pow_pos hε₀ _)).mpr (pow_le_one₀ hε₀.le hε₁)

private lemma tightExampleF_mul_tightExampleT {h : ℕ} {ε : ℝ} (hε : ε ≠ 0)
    (j : Fin (2 * h)) : tightExampleF h ε j * tightExampleT h ε j = 1 := by
  rw [tightExampleF_def, tightExampleT_def]; split_ifs
  · exact mul_one 1
  · exact mul_inv_cancel₀ (pow_ne_zero _ hε)

private lemma tightExampleT_mono {h : ℕ} {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    Monotone (tightExampleT h ε) := fun i j hij ↦ by
  rw [tightExampleT_def, tightExampleT_def]; split_ifs with hi hj hj
  · exact le_rfl
  · exact (one_le_inv₀ (pow_pos hε₀ _)).mpr (pow_le_one₀ hε₀.le hε₁)
  · omega
  · exact (inv_le_inv₀ (pow_pos hε₀ _) (pow_pos hε₀ _)).mpr
      (pow_le_pow_of_le_one hε₀.le hε₁ (by omega))

private lemma tightExampleOptSet_card (h : ℕ) : (tightExampleOptSet h).card = h := by
  rw [tightExampleOptSet_def]
  have hbij : (Finset.univ.filter (fun j : Fin (2 * h) ↦ h ≤ j.1)).image (fun j ↦ j.1 - h) =
      Finset.range h := by
    ext k; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range]
    exact ⟨fun ⟨j, hj, hk⟩ ↦ by have := j.isLt; omega, fun hk ↦ ⟨⟨h + k, by omega⟩, by simp⟩⟩
  rw [← Finset.card_image_of_injOn (f := fun j : Fin (2 * h) ↦ j.1 - h) (fun a ha b hb hab ↦ by
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at ha hb
      dsimp only at hab; exact Fin.ext (by omega)), hbij, Finset.card_range]

/-- Exact valuation formula for `tightExampleOptSet h` when `0 < ε ≤ 1`. -/
theorem tightExample_opt_val_eq (h : ℕ) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    portfolioVal 0 (tightExampleT h ε) (tightExampleF h ε) (tightExampleOptSet h) =
      ∑ k ∈ Finset.range h, ∏ k' ∈ Finset.Ioo k h, (1 - ε ^ (k' + 1)) := by
  rw [portfolioVal_eq_portfolioValClosed 0 (tightExampleT_mono hε₀ hε₁),
    portfolioValClosed_eq_add_sum, zero_mul, zero_add]
  refine Finset.sum_bij (fun j _ ↦ j.1 - h)
    (fun j hj ↦ Finset.mem_range.mpr (by
      rw [tightExampleOptSet_def, Finset.mem_filter] at hj; have := j.isLt; omega))
    (fun a ha b hb hab ↦ by
      rw [tightExampleOptSet_def, Finset.mem_filter] at ha hb; exact Fin.ext (by omega))
    (fun k hk ↦ ⟨⟨h + k, by have := Finset.mem_range.mp hk; omega⟩,
      by rw [tightExampleOptSet_def, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by simp⟩,
      by simp⟩)
    (fun j hj ↦ ?_)
  rw [tightExampleOptSet_def, Finset.mem_filter] at hj
  rw [tightExampleF_mul_tightExampleT hε₀.ne', one_mul]
  refine Finset.prod_bij (fun i _ ↦ i.1 - h)
    (fun i hi ↦ by
      rw [Finset.mem_filter, tightExampleOptSet_def, Finset.mem_filter] at hi
      have := i.isLt; have : j.1 < i.1 := hi.2; simp only [Finset.mem_Ioo]; omega)
    (fun a ha b hb hab ↦ by
      rw [Finset.mem_filter, tightExampleOptSet_def, Finset.mem_filter] at ha hb
      exact Fin.ext (by omega))
    (fun k' hk' ↦ by
      rw [Finset.mem_Ioo] at hk'
      refine ⟨⟨h + k', by omega⟩, ?_, by simp⟩
      rw [Finset.mem_filter, tightExampleOptSet_def, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, by simp⟩, Fin.lt_def.mpr (by simp; omega)⟩)
    (fun i hi ↦ by
      rw [Finset.mem_filter, tightExampleOptSet_def, Finset.mem_filter] at hi
      rw [tightExampleF_def, ite_eq_right_iff.mpr fun hlt ↦ absurd hi.1.2 (not_le_of_gt hlt)])

/-- Counterexample to Eq. (11) in Section 3.1: for `h = 1, ε = 1/2` (`m = 2`) and `h = 2,
ε = 1/2` (`m = 4`), `portfolioVal 0 (tightExampleT h ε) (tightExampleF h ε) (tightExampleOptSet h)`
equals `1` (resp. `7/4`), differing from `\sum_{j=1}^h (1 - \varepsilon)^j` (`1/2`, resp. `3/4`). -/
theorem tightExample_eq11_counterexample :
    (portfolioVal 0 (tightExampleT 1 (1 / 2)) (tightExampleF 1 (1 / 2))
        (tightExampleOptSet 1) = 1 ∧
      ∑ j ∈ Finset.Icc 1 1, (1 - (1 / 2 : ℝ)) ^ j = 1 / 2 ∧
      portfolioVal 0 (tightExampleT 1 (1 / 2)) (tightExampleF 1 (1 / 2))
        (tightExampleOptSet 1) ≠ ∑ j ∈ Finset.Icc 1 1, (1 - (1 / 2 : ℝ)) ^ j) ∧
    (portfolioVal 0 (tightExampleT 2 (1 / 2)) (tightExampleF 2 (1 / 2))
        (tightExampleOptSet 2) = 7 / 4 ∧
      ∑ j ∈ Finset.Icc 1 2, (1 - (1 / 2 : ℝ)) ^ j = 3 / 4 ∧
      portfolioVal 0 (tightExampleT 2 (1 / 2)) (tightExampleF 2 (1 / 2))
        (tightExampleOptSet 2) ≠ ∑ j ∈ Finset.Icc 1 2, (1 - (1 / 2 : ℝ)) ^ j) := by
  have h1 : portfolioVal 0 (tightExampleT 1 (1 / 2)) (tightExampleF 1 (1 / 2))
      (tightExampleOptSet 1) = 1 := by
    rw [tightExample_opt_val_eq 1 (by norm_num) (by norm_num), Finset.sum_range_one,
      show Finset.Ioo 0 1 = ∅ from by ext x; simp; omega, Finset.prod_empty]
  have h2 : portfolioVal 0 (tightExampleT 2 (1 / 2)) (tightExampleF 2 (1 / 2))
      (tightExampleOptSet 2) = 7 / 4 := by
    rw [tightExample_opt_val_eq 2 (by norm_num) (by norm_num), Finset.sum_range_succ,
      Finset.sum_range_one, show Finset.Ioo 0 2 = {1} from by ext x; simp; omega,
      show Finset.Ioo 1 2 = ∅ from by ext x; simp]; norm_num
  have hs1 : ∑ j ∈ Finset.Icc 1 1, (1 - (1 / 2 : ℝ)) ^ j = 1 / 2 := by norm_num
  have hs2 : ∑ j ∈ Finset.Icc 1 2, (1 - (1 / 2 : ℝ)) ^ j = 3 / 4 := by
    norm_num [Finset.sum_Icc_succ_top]
  refine ⟨⟨h1, hs1, by linarith⟩, ⟨h2, hs2, by linarith⟩⟩

/-- Corrected lower bound for `tightExampleOptSet h`:
`\sum_{j=0}^{h-1} (1 - \varepsilon)^j \le v(\mathcal{X}_h)`. -/
theorem tightExample_lower_bound (h : ℕ) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    ∑ j ∈ Finset.range h, (1 - ε) ^ j ≤
      portfolioVal 0 (tightExampleT h ε) (tightExampleF h ε) (tightExampleOptSet h) := by
  rw [tightExample_opt_val_eq h hε₀ hε₁, ← Finset.sum_range_reflect (fun j ↦ (1 - ε) ^ j) h]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk_lt : k < h := Finset.mem_range.mp hk
  have hcard : (Finset.Ioo k h).card = h - 1 - k := by simp; omega
  calc (1 - ε) ^ (h - 1 - k) = ∏ _k' ∈ Finset.Ioo k h, (1 - ε) := by rw [Finset.prod_const, hcard]
    _ ≤ ∏ k' ∈ Finset.Ioo k h, (1 - ε ^ (k' + 1)) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ sub_nonneg.mpr hε₁) fun k' _ ↦ ?_
      linarith [show ε ^ (k' + 1) ≤ ε by
        simpa using pow_le_pow_of_le_one hε₀.le hε₁ (Nat.le_add_left 1 k')]

private lemma tightExample_elim_le_ge {h : ℕ} {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    {a i : Fin (2 * h)} (_ha : h ≤ a.1) :
    tightExampleT h ε i - 1 ≤
      elimUtility (tightExampleT h ε a) (tightExampleF h ε a) (tightExampleT h ε i) := by
  have hfa_ta := tightExampleF_mul_tightExampleT (h := h) hε₀.ne' a
  by_cases hia : tightExampleT h ε i ≤ tightExampleT h ε a
  · rw [elimUtility_of_le hia]
    have hmul : tightExampleF h ε a * tightExampleT h ε i ≤ 1 := by
      rw [← hfa_ta]; exact mul_le_mul_of_nonneg_left hia (tightExampleF_bounds hε₀.le hε₁ a).1
    linarith
  · rw [elimUtility_of_lt (lt_of_not_ge hia), hfa_ta]

private lemma portfolioVal_insert_eq_of_mem_prob_one {m : ℕ} (t f : Fin m → ℝ)
    {x j₀ : Fin m} {B : Finset (Fin m)} (hx : x ∉ B) (hj₀ : j₀ ∈ B)
    (hfj₀ : f j₀ = 1) (hfx : f x ≤ 1) (hle : ∀ i ∈ B, t x ≤ t i) :
    portfolioVal 0 t f (insert x B) = portfolioVal 0 t f B := by
  rw [portfolioVal_insert_of_le_all t f hx hfx hle, Finset.prod_eq_zero hj₀ (by simp [hfj₀])]; ring

/-- `tightExampleOptSet h` is cardinality-optimal for limit `h` when `0 < ε ≤ 1`. -/
theorem tightExample_isCardOptimal (h : ℕ) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    IsCardOptimal 0 (tightExampleT h ε) (tightExampleF h ε) h (tightExampleOptSet h) := by
  let t := tightExampleT h ε; let f := tightExampleF h ε
  have hf := tightExampleF_bounds (h := h) hε₀.le hε₁
  have ht1 := tightExampleT_one_le (h := h) hε₀ hε₁
  have hmono := portfolioVal_monotone (t₀ := 0) hf (fun j ↦ zero_le_one.trans (ht1 j))
  refine ⟨by rw [isCardFeasible_iff, tightExampleOptSet_card], fun Y hY ↦ ?_⟩
  rw [isCardFeasible_iff] at hY
  let Y₀ := Y.filter (fun j ↦ j.1 < h); let Y₁ := Y.filter (fun j ↦ h ≤ j.1)
  have hY_eq : Y = Y₀ ∪ Y₁ := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter, Y₀, Y₁]
    exact ⟨fun hj ↦ (lt_or_ge j.1 h).elim (fun hlt ↦ Or.inl ⟨hj, hlt⟩)
      (fun hge ↦ Or.inr ⟨hj, hge⟩), fun h ↦ h.elim And.left And.left⟩
  have hY₁_sub : Y₁ ⊆ tightExampleOptSet h := fun j hj ↦ by
    rw [tightExampleOptSet_def, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  by_cases hY₀ : Y₀.Nonempty
  · obtain ⟨j₀, hj₀⟩ := hY₀; have hj₀_lt := (Finset.mem_filter.mp hj₀).2
    have hfj₀ : f j₀ = 1 := by simp [f, tightExampleF_def, hj₀_lt]
    have hj₀_not_Y₁ : j₀ ∉ Y₁ := fun hm ↦ not_le_of_gt hj₀_lt (Finset.mem_filter.mp hm).2
    have hreduce : ∀ S : Finset (Fin (2 * h)), (∀ j ∈ S, j.1 < h) → Disjoint S (insert j₀ Y₁) →
        portfolioVal 0 t f (S ∪ insert j₀ Y₁) = portfolioVal 0 t f (insert j₀ Y₁) := by
      intro S hS_lt hdisj; induction S using Finset.induction_on with
      | empty => simp
      | @insert x S hx ih =>
        rw [Finset.disjoint_insert_left] at hdisj; rw [Finset.insert_union]
        have htx : t x = 1 := by simp [t, tightExampleT_def, hS_lt x (Finset.mem_insert_self _ _)]
        rw [portfolioVal_insert_eq_of_mem_prob_one t f (Finset.notMem_union.mpr ⟨hx, hdisj.1⟩)
          (Finset.mem_union_right S (Finset.mem_insert_self _ _)) hfj₀ (hf x).2
          (fun i _ ↦ htx ▸ ht1 i)]
        exact ih (fun j hj ↦ hS_lt j (Finset.mem_insert_of_mem hj)) hdisj.2
    have hY_val : portfolioVal 0 t f Y = portfolioVal 0 t f (insert j₀ Y₁) := by
      have hdisj : Disjoint (Y₀.erase j₀) (insert j₀ Y₁) := by
        rw [Finset.disjoint_insert_right]
        exact ⟨Finset.notMem_erase j₀ Y₀, Finset.disjoint_left.mpr fun j hj1 hj2 ↦
          not_le_of_gt (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj1)).2
            (Finset.mem_filter.mp hj2).2⟩
      rw [show Y = Y₀.erase j₀ ∪ insert j₀ Y₁ from by
        rw [Finset.union_insert, ← Finset.insert_union, Finset.insert_erase hj₀, ← hY_eq]]
      exact hreduce _ (fun j hj ↦ (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2) hdisj
    have hdiff_ne : (tightExampleOptSet h \ Y₁).Nonempty := by
      have hdisj01 : Disjoint Y₀ Y₁ := Finset.disjoint_left.mpr fun j h0 h1 ↦
        not_le_of_gt (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2
      have hc : Y₀.card + Y₁.card = Y.card := by
        rw [← Finset.card_union_of_disjoint hdisj01, ← hY_eq]
      have hY₀_pos := Finset.card_pos.mpr ⟨j₀, hj₀⟩
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hY₁_sub, tightExampleOptSet_card]; omega
    obtain ⟨a, ha⟩ := hdiff_ne
    have ha_opt := (Finset.mem_sdiff.mp ha).1; have ha_not_Y₁ := (Finset.mem_sdiff.mp ha).2
    have htj₀ : t j₀ = 1 := by simp [t, tightExampleT_def, hj₀_lt]
    have hv_j₀ : portfolioVal 0 t f (insert j₀ Y₁) = portfolioVal 0 (fun i ↦ t i - 1) f Y₁ + 1 := by
      rw [portfolioVal_insert_of_le_all t f hj₀_not_Y₁ (hf j₀).2 (fun i _ ↦ htj₀ ▸ ht1 i),
        hfj₀, htj₀, mul_one, mul_one]
      have hsub := portfolioVal_sub_const 1 t f 1 Y₁
      rw [sub_self] at hsub; rw [hsub]
      simp only [portfolioVal_def, one_mul, zero_mul, zero_add]; ring
    have hv_a : portfolioVal 0 t f (insert a Y₁) =
        portfolioVal 0 (fun i ↦ elimUtility (t a) (f a) (t i)) f Y₁ + 1 := by
      rw [portfolioVal_insert_elim t f ha_not_Y₁ (hf a).2,
        tightExampleF_mul_tightExampleT hε₀.ne' a]
    have hv_swap : portfolioVal 0 t f (insert j₀ Y₁) ≤ portfolioVal 0 t f (insert a Y₁) := by
      rw [hv_j₀, hv_a]; linarith [portfolioVal_mono_t hf le_rfl (fun i ↦ sub_nonneg.mpr (ht1 i))
        (fun i ↦ tightExample_elim_le_ge hε₀ hε₁ (Finset.mem_filter.mp ha_opt).2) Y₁]
    exact hY_val.le.trans (hv_swap.trans (hmono (Finset.insert_subset_iff.mpr ⟨ha_opt, hY₁_sub⟩)))
  · rw [Finset.not_nonempty_iff_eq_empty] at hY₀
    exact hmono (by rw [hY_eq, hY₀, Finset.empty_union]; exact hY₁_sub)

/-- On `tightExample`, for `1 ≤ h` and `ε ≠ 0`, the naïve algorithm picks
`tightExampleNaiveSet h` and achieves valuation `1`. -/
theorem tightExample_naive_val {h : ℕ} (hh : 1 ≤ h) {ε : ℝ} (hε : ε ≠ 0) :
    almaNaivePortfolio (tightExampleT h ε) (tightExampleF h ε) h = tightExampleNaiveSet h ∧
      portfolioVal 0 (tightExampleT h ε) (tightExampleF h ε)
        (almaNaivePortfolio (tightExampleT h ε) (tightExampleF h ε) h) = 1 := by
  have hnaive :=
    almaNaivePortfolio_eq_filter_of_const (tightExampleF_mul_tightExampleT (h := h) hε) h
  refine ⟨hnaive, ?_⟩; rw [hnaive]
  let t := tightExampleT h ε; let f := tightExampleF h ε
  have hval : ∀ S : Finset (Fin (2 * h)), S.Nonempty → (∀ j ∈ S, j.1 < h) →
      portfolioVal 0 t f S = 1 := by
    intro S hSne hSlt; induction S using Finset.induction_on with
    | empty => simp at hSne
    | @insert x B hx ih =>
      have hx_lt := hSlt x (Finset.mem_insert_self _ _)
      have hfx : f x = 1 := by simp [f, tightExampleF_def, hx_lt]
      have htx : t x = 1 := by simp [t, tightExampleT_def, hx_lt]
      by_cases hB : B.Nonempty
      · obtain ⟨j₀, hj₀⟩ := hB
        have hfj₀ : f j₀ = 1 := by
          simp [f, tightExampleF_def, hSlt j₀ (Finset.mem_insert_of_mem hj₀)]
        rw [portfolioVal_insert_eq_of_mem_prob_one t f hx hj₀ hfj₀ (by simp [hfx])
          (fun i hi ↦ by simp [t, tightExampleT_def, hx_lt, hSlt i (Finset.mem_insert_of_mem hi)])]
        exact ih ⟨j₀, hj₀⟩ (fun j hj ↦ hSlt j (Finset.mem_insert_of_mem hj))
      · rw [Finset.not_nonempty_iff_eq_empty] at hB; subst hB
        rw [show insert x ∅ = ({x} : Finset (Fin (2 * h))) from rfl,
          portfolioVal_singleton, hfx, htx]; ring
  exact hval (tightExampleNaiveSet h) ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩⟩
    (fun j hj ↦ (Finset.mem_filter.mp hj).2)

/-- Asymptotic tightness of the `1/h` approximation ratio as `\varepsilon \to 0^+`:
`v(\mathcal{T}_h) / v(\mathcal{X}_h) \to 1 / h`. -/
theorem tightExample_ratio_tendsto {h : ℕ} (hh : 1 ≤ h) :
    Tendsto (fun ε : ℝ ↦
        portfolioVal 0 (tightExampleT h ε) (tightExampleF h ε)
          (almaNaivePortfolio (tightExampleT h ε) (tightExampleF h ε) h) /
        portfolioVal 0 (tightExampleT h ε) (tightExampleF h ε) (tightExampleOptSet h))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / (h : ℝ))) := by
  let denom : ℝ → ℝ := fun ε ↦ ∑ k ∈ Finset.range h, ∏ k' ∈ Finset.Ioo k h, (1 - ε ^ (k' + 1))
  have h0 : denom 0 = (h : ℝ) := by simp [denom]
  have hc : ContinuousAt denom 0 := (by fun_prop : Continuous denom).continuousAt
  have hlim_div : Tendsto (fun ε : ℝ ↦ 1 / denom ε) (𝓝[>] (0 : ℝ)) (𝓝 (1 / (h : ℝ))) :=
    Tendsto.div tendsto_const_nhds ((by simpa [h0] using hc.tendsto :
      Tendsto denom (𝓝 (0 : ℝ)) (𝓝 (h : ℝ))).mono_left nhdsWithin_le_nhds)
      (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hh))
  refine hlim_div.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
  rw [(tightExample_naive_val hh hε.1.ne').2, tightExample_opt_val_eq h hε.1 hε.2.le]

end TightExample

end Papers.arxiv_2205_01869
