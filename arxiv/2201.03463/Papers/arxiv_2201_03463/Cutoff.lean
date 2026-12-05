module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Salez, "Universality of cutoff for
   exclusion with reservoirs", arXiv:2201.03463 (v1), https://arxiv.org/abs/2201.03463, DOI:
   https://doi.org/10.1214/22-aop1600. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_03463.MainResults
public import Papers.arxiv_2201_03463.SegmentSpectrum

/-!
# Characterization of Cutoff, Perron Delocalization, and Stronger-Metric Cutoff

Formalizes the sequence-level cutoff characterizations and delocalization theorems of Section 1.2
(`\label{co:cutoff}`, `\label{co:smooth}`, `\label{co:metrics}`) and Section 3.3
(`\label{sec:coro}`) of Justin Salez, *Universality of cutoff for exclusion with reservoirs*
(`arXiv:2201.03463v1`, `draft.tex`, lines 286–351 and 706–756):

1. **Discrepancy profile initial values, strict unit upper bound, and antitonicity**:
   - `exclMaxTvDist_zero`: exact initial worst-case total-variation distance
     `1 - rhoStar ρ ^ Fintype.card V`.
   - `tvDistVec_lt_one_of_pos` and `exclMaxTvDist_lt_one`: strict bound `< 1` against positive `π`.
   - `antitoneOn_exclMaxTvDist`, `antitoneOn_exclMaxL2Div`, `antitoneOn_exclMaxSepDist`,
     `antitoneOn_exclMaxLinfDiv`, and `antitoneOn_exclMaxKlDiv` on `Set.Ici 0`.
2. **Characterization of cutoff via the Peres product condition (`\label{co:cutoff}`)**:
   - `tendsto_spectralParam_mul_exclMixTime_iff`: precision invariance replacing `1 / 4` by any
     `ε ∈ (0, 1)`.
   - `exclCutoff_iff_product_condition_quarter`,
     `hasContinuousCutoff_exclMaxTvDist_iff_product_condition`, and
     `exclCutoff_const_rho_iff_product_condition`: equivalence between total-variation cutoff and
     `λ_n * t_mix^{(n)}(1/4) → +∞` for both fixed `ρ ∈ (0, 1)` and varying `ρ_n` bounded away from
     `0` and `1`.
3. **Delocalization implies cutoff (`\label{co:smooth}`) and bounded-size counterexample**:
   - `IsPerronDelocalized` (`⟨ψ_n, 1⟩² ≥ |V_n|^{1 - o(1)}`) and logarithmic equivalence
     `isPerronDelocalized_iff_tendsto_log_div` when `|V_n| → ∞`.
   - `perronVec_openSegment1D_two_dotProduct_one_sq`,
     `isPerronDelocalized_const_openSegment1D_two`, and `not_exclCutoff_const_openSegment1D_two`:
     on the constant 2-vertex open segment, `⟨ψ, 1⟩² = |V| = 2` holds with zero `o(1)` error while
     cutoff fails, showing that `|V_n| → ∞` is required in Corollary 7.
   - `hasContinuousCutoff_exclMaxTvDist_of_isPerronDelocalized` and
     `tendsto_exclMixTime_div_of_isPerronDelocalized`: total-variation cutoff at
     `log |V_n| / (2 λ_n)` for varying `ρ_n` bounded away from `0` and `1` (plus fixed-`ρ`
     specializations).
4. **Cutoff in relative entropy, Hilbert norm, separation distance, and supremum norm
   (`\label{co:metrics}`)**:
   - `hasUnboundedContinuousCutoff_exclMaxL2Div_of_isPerronDelocalized`,
     `tendsto_exclL2MixTime_div_of_isPerronDelocalized`,
     `hasUnboundedContinuousCutoff_exclMaxKlDiv_of_isPerronDelocalized`, and
     `tendsto_exclKlMixTime_div_of_isPerronDelocalized` at scale `log |V_n| / (2 λ_n)`.
   - `hasContinuousCutoff_exclMaxSepDist_of_isPerronDelocalized`,
     `tendsto_exclSepMixTime_div_of_isPerronDelocalized`,
     `hasUnboundedContinuousCutoff_exclMaxLinfDiv_of_isPerronDelocalized`, and
     `tendsto_exclLinfMixTime_div_of_isPerronDelocalized` at scale `log |V_n| / λ_n`.

## Main declarations

- `exclMaxTvDist_zero`, `exclMaxTvDist_lt_one`, `antitoneOn_exclMaxTvDist`,
  `antitoneOn_exclMaxL2Div`, `antitoneOn_exclMaxSepDist`, `antitoneOn_exclMaxLinfDiv`,
  `antitoneOn_exclMaxKlDiv`.
- `tendsto_spectralParam_mul_exclMixTime_iff`, `exclCutoff_iff_product_condition_quarter`,
  `hasContinuousCutoff_exclMaxTvDist_iff_product_condition`,
  `exclCutoff_const_rho_iff_product_condition`.
- `IsPerronDelocalized`, `isPerronDelocalized_iff_tendsto_log_div`,
  `isPerronDelocalized_const_openSegment1D_two`, `not_exclCutoff_const_openSegment1D_two`,
  `hasContinuousCutoff_exclMaxTvDist_of_isPerronDelocalized`,
  `tendsto_exclMixTime_div_of_isPerronDelocalized`.
- `hasUnboundedContinuousCutoff_exclMaxL2Div_of_isPerronDelocalized`,
  `tendsto_exclL2MixTime_div_of_isPerronDelocalized`,
  `hasUnboundedContinuousCutoff_exclMaxKlDiv_of_isPerronDelocalized`,
  `tendsto_exclKlMixTime_div_of_isPerronDelocalized`,
  `hasContinuousCutoff_exclMaxSepDist_of_isPerronDelocalized`,
  `tendsto_exclSepMixTime_div_of_isPerronDelocalized`,
  `hasUnboundedContinuousCutoff_exclMaxLinfDiv_of_isPerronDelocalized`,
  `tendsto_exclLinfMixTime_div_of_isPerronDelocalized`.

## Source correspondence

- `draft.tex` (`arXiv:2201.03463v1`):
  - Sections 1.2 & 3.3 (`lines 289–302, 706–712`, Corollary 4 `\label{co:cutoff}`,
    `\label{def:cutoff}`, `\label{def:product}`):
    `tendsto_spectralParam_mul_exclMixTime_iff`, `exclCutoff_iff_product_condition_quarter`,
    `hasContinuousCutoff_exclMaxTvDist_iff_product_condition`,
    `exclCutoff_const_rho_iff_product_condition`.
  - Sections 1.2 & 3.3 (`lines 322–332, 739–740`, Corollary 7 `\label{co:smooth}`,
    `\label{cutoff}`): `IsPerronDelocalized`, `isPerronDelocalized_iff_tendsto_log_div`,
    `hasContinuousCutoff_exclMaxTvDist_of_isPerronDelocalized`,
    `tendsto_exclMixTime_div_of_isPerronDelocalized`,
    `hasContinuousCutoff_exclMaxTvDist_const_rho_of_isPerronDelocalized`,
    `tendsto_exclMixTime_div_const_rho_of_isPerronDelocalized`.
  - Sections 1.2 & 3.3 (`lines 338, 349, 741–756`, Corollary 8 `\label{co:metrics}`):
    `hasUnboundedContinuousCutoff_exclMaxL2Div_of_isPerronDelocalized`,
    `tendsto_exclL2MixTime_div_of_isPerronDelocalized`,
    `hasUnboundedContinuousCutoff_exclMaxKlDiv_of_isPerronDelocalized`,
    `tendsto_exclKlMixTime_div_of_isPerronDelocalized`,
    `hasContinuousCutoff_exclMaxSepDist_of_isPerronDelocalized`,
    `tendsto_exclSepMixTime_div_of_isPerronDelocalized`,
    `hasUnboundedContinuousCutoff_exclMaxLinfDiv_of_isPerronDelocalized`,
    `tendsto_exclLinfMixTime_div_of_isPerronDelocalized`.

## Formalization notes

- `draft.tex` (`arXiv:2201.03463v1`, Section 1.2, `lines 322–332`,
  Corollary 7 `\label{co:smooth}`): the asymptotic delocalization statement leaves the diverging
  size condition `|V_n| → ∞` implicit; on the constant 2-vertex open segment `G_n = openSegment1D 2`
  one has exact balance `⟨ψ_n, 1⟩² = |V_n| = 2` (`isPerronDelocalized_const_openSegment1D_two`) yet
  cutoff fails (`not_exclCutoff_const_openSegment1D_two`). Adding `Tendsto (fun n ↦ Fintype.card
  (V n)) atTop atTop` yields Corollary 7 and all stronger-metric cutoff consequences in full.
-/

public section

namespace Papers.arxiv_2201_03463

noncomputable section

open scoped BigOperators Matrix NNReal ENNReal Topology
open Filter Finset ProbabilityTheory

/-! ### 1. Discrepancy profile regularity, initial values, and monotonicity -/

section ProfileRegularity

private lemma tvDistVec_single_one {S : Type*} [Fintype S] [DecidableEq S] {π : S → ℝ}
    (hπ : IsProbDist π) (x : S) :
    tvDistVec (Pi.single x 1 : S → ℝ) π = 1 - π x := by
  rw [tvDistVec_apply]
  have hsplit := (Finset.add_sum_erase Finset.univ
    (fun y : S ↦ |(Pi.single x 1 : S → ℝ) y - π y|) (Finset.mem_univ x)).symm
  have hx : |(Pi.single x 1 : S → ℝ) x - π x| = 1 - π x := by
    rw [Pi.single_eq_same, abs_of_nonneg (sub_nonneg.mpr (hπ.le_one x))]
  have herase : ∑ y ∈ Finset.univ.erase x, |(Pi.single x 1 : S → ℝ) y - π y| = 1 - π x := by
    have hcongr : ∑ y ∈ Finset.univ.erase x, |(Pi.single x 1 : S → ℝ) y - π y| =
        ∑ y ∈ Finset.univ.erase x, π y :=
      Finset.sum_congr rfl fun y hy ↦ by
        rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hy), zero_sub, abs_neg,
          abs_of_nonneg (hπ.nonneg y)]
    have hsum := Finset.add_sum_erase Finset.univ π (Finset.mem_univ x)
    rw [hcongr]; linarith [hπ.sum_eq_one]
  rw [hsplit, hx, herase]; ring

private lemma bernoulliProdDist_extremalState {V : Type*} [Fintype V] (ρ : ℝ) :
    bernoulliProdDist V ρ (extremalState V ρ) = rhoStar ρ ^ Fintype.card V := by
  rw [bernoulliProdDist_apply]
  have hfac (i : V) : (if extremalState V ρ i then ρ else 1 - ρ) = rhoStar ρ := by
    rw [extremalState_apply, rhoStar_eq]
    by_cases h : (2 : ℝ)⁻¹ < ρ
    · simp [h, min_eq_right (by linarith : 1 - ρ ≤ ρ)]
    · simp [h, min_eq_left (by linarith : ρ ≤ 1 - ρ)]
  simp_rw [hfac, Finset.prod_const, Finset.card_univ]

private lemma rhoStar_pow_le_bernoulliProdDist {V : Type*} [Fintype V] {ρ : ℝ}
    (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (x : V → Bool) :
    rhoStar ρ ^ Fintype.card V ≤ bernoulliProdDist V ρ x := by
  classical
  rw [bernoulliProdDist_apply, ← Finset.card_univ, ← Finset.prod_const]
  suffices ∀ s : Finset V, (∏ _ ∈ s, rhoStar ρ) ≤ ∏ i ∈ s, if x i then ρ else 1 - ρ from
    this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    exact mul_le_mul (rhoStar_le_bernoulliFactor (x j)) ih
      (Finset.prod_nonneg fun _ _ ↦ rhoStar_nonneg h0 h1)
      ((rhoStar_nonneg h0 h1).trans (rhoStar_le_bernoulliFactor (x j)))

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact initial worst-case total-variation distance at `t = 0`:
`exclMaxTvDist G ρ 0 = 1 - rhoStar ρ ^ Fintype.card V` for `0 ≤ ρ ≤ 1`. -/
theorem exclMaxTvDist_zero (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    exclMaxTvDist G ρ 0 = 1 - rhoStar ρ ^ Fintype.card V := by
  have hπ := isProbDist_bernoulliProdDist (V := V) h0 h1
  have htr0 (x : V → Bool) : exclTransition G ρ 0 x = (Pi.single x 1 : (V → Bool) → ℝ) := by
    rw [exclTransition_eq_vecMul_single, exclSemigroup_def, zero_smul, NormedSpace.exp_zero,
      Matrix.vecMul_one]
  rw [exclMaxTvDist_eq_sup']
  refine le_antisymm (Finset.sup'_le _ _ fun x _ ↦ ?_) ?_
  · rw [htr0 x, tvDistVec_single_one hπ x]
    linarith [rhoStar_pow_le_bernoulliProdDist h0 h1 x]
  · refine le_trans ?_ (Finset.le_sup'
      (fun x : V → Bool ↦ tvDistVec (exclTransition G ρ 0 x) (bernoulliProdDist V ρ))
      (Finset.mem_univ (extremalState V ρ)))
    rw [htr0, tvDistVec_single_one hπ, bernoulliProdDist_extremalState]

/-- Strict unit upper bound `tvDistVec μ π < 1` whenever `π > 0` pointwise on a finite type. -/
theorem tvDistVec_lt_one_of_pos {S : Type*} [Fintype S] {μ π : S → ℝ} (hμ : IsProbDist μ)
    (hπ : IsProbDist π) (hπ_pos : ∀ y, 0 < π y) : tvDistVec μ π < 1 := by
  classical
  have hex : ∃ y₀ : S, 0 < μ y₀ := by
    by_contra hall; push Not at hall
    have h0 : ∑ y : S, μ y = 0 := Finset.sum_eq_zero fun y _ ↦ le_antisymm (hall y) (hμ.nonneg y)
    linarith [hμ.sum_eq_one]
  obtain ⟨y₀, hy₀⟩ := hex
  have hstrict : |μ y₀ - π y₀| < μ y₀ + π y₀ :=
    abs_lt.mpr ⟨by linarith [hy₀], by linarith [hπ_pos y₀]⟩
  have hle (y : S) : |μ y - π y| ≤ μ y + π y :=
    abs_le.mpr ⟨by linarith [hμ.nonneg y, hπ.nonneg y], by linarith [hμ.nonneg y, hπ.nonneg y]⟩
  have hsum_lt : ∑ y : S, |μ y - π y| < ∑ y : S, (μ y + π y) := by
    rw [← Finset.add_sum_erase Finset.univ (fun y ↦ |μ y - π y|) (Finset.mem_univ y₀),
      ← Finset.add_sum_erase Finset.univ (fun y ↦ μ y + π y) (Finset.mem_univ y₀)]
    exact add_lt_add_of_lt_of_le hstrict (Finset.sum_le_sum fun y _ ↦ hle y)
  rw [Finset.sum_add_distrib, hμ.sum_eq_one, hπ.sum_eq_one] at hsum_lt
  rw [tvDistVec_apply]; linarith

/-- For `0 < ρ < 1` and `0 ≤ t`, `exclMaxTvDist G ρ t < 1`. -/
theorem exclMaxTvDist_lt_one (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1)
    {t : ℝ} (ht : 0 ≤ t) : exclMaxTvDist G ρ t < 1 := by
  obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun x : V → Bool ↦ tvDistVec (exclTransition G ρ t x) (bernoulliProdDist V ρ))
  rw [exclMaxTvDist_eq_sup', hx₀]
  exact tvDistVec_lt_one_of_pos (isProbDist_exclTransition G h0.le h1.le ht x₀)
    (isProbDist_bernoulliProdDist h0.le h1.le) (bernoulliProdDist_pos h0 h1)

/-- For `0 ≤ ρ ≤ 1` and `0 ≤ t`, `exclMaxTvDist G ρ t ∈ Set.Icc 0 1`. -/
theorem exclMaxTvDist_mem_Icc (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) : exclMaxTvDist G ρ t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Matrix.ctmcMaxTvDist_nonneg _ _ t, Matrix.ctmcMaxTvDist_le_one
    (isMarkovGenerator_exclGenerator G h0 h1) (isProbDist_bernoulliProdDist h0 h1) ht⟩

/-- For `0 ≤ ρ ≤ 1`, `exclMaxTvDist G ρ` is antitone on `Set.Ici 0`. -/
theorem antitoneOn_exclMaxTvDist (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    AntitoneOn (exclMaxTvDist G ρ) (Set.Ici 0) := by
  intro t _ u _ htu
  rw [exclMaxTvDist_def, exclMaxTvDist_def]
  exact Matrix.ctmcMaxTvDist_antitone (isMarkovGenerator_exclGenerator G h0 h1)
    (vecMul_bernoulliProdDist_exclGenerator G h0 h1) htu

/-- For `0 < ρ < 1`, `exclMaxL2Div G ρ` is antitone on `Set.Ici 0`. -/
theorem antitoneOn_exclMaxL2Div (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    AntitoneOn (exclMaxL2Div G ρ) (Set.Ici 0) := by
  intro t ht u _ htu
  have hs : 0 ≤ u - t := sub_nonneg.mpr htu
  have hrev := isReversibleGenerator_exclGenerator G h0.le h1.le
  have hπ_pos := bernoulliProdDist_pos (V := V) h0 h1
  rw [exclMaxL2Div_def]
  refine Finset.sup'_le _ _ fun x _ ↦ ?_
  have hcontr := Matrix.l2DivVec_exp_add_smul_le hrev hπ_pos t hs x
  rw [add_sub_cancel] at hcontr
  have hexp_le : Real.exp (-(exclGenerator G ρ).ctmcSpectralGap (bernoulliProdDist V ρ) * (u - t)) ≤
      1 := Real.exp_le_one_iff.mpr (by
        nlinarith [Matrix.ctmcSpectralGap_nonneg hrev, hs])
  have h1 : l2DivVec (exclTransition G ρ u x) (bernoulliProdDist V ρ) ≤
      l2DivVec (exclTransition G ρ t x) (bernoulliProdDist V ρ) :=
    hcontr.trans ((mul_le_mul_of_nonneg_right hexp_le (l2DivVec_nonneg _ _)).trans_eq (one_mul _))
  rw [exclMaxL2Div_def]
  exact h1.trans (Finset.le_sup'
    (fun y : V → Bool ↦ l2DivVec (exclTransition G ρ t y) (bernoulliProdDist V ρ))
    (Finset.mem_univ x))

/-- For `0 < ρ < 1` and `0 ≤ t`, `0 ≤ exclMaxSepDist G ρ t`. -/
theorem exclMaxSepDist_nonneg (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ exclMaxSepDist G ρ t :=
  (Matrix.ctmcMaxTvDist_nonneg _ _ t).trans (exclMaxTvDist_le_exclMaxSepDist G h0 h1 ht)

/-- For `0 < ρ < 1` and `0 ≤ t`, `exclMaxSepDist G ρ t ≤ 1`. -/
theorem exclMaxSepDist_le_one (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1)
    {t : ℝ} (ht : 0 ≤ t) : exclMaxSepDist G ρ t ≤ 1 := by
  rw [exclMaxSepDist_def]
  exact Finset.sup'_le _ _ fun x _ ↦ sepDistVec_le_one
    (isProbDist_exclTransition G h0.le h1.le ht x).nonneg (bernoulliProdDist_pos h0 h1)

/-- For `0 < ρ < 1`, `exclMaxSepDist G ρ` is antitone on `Set.Ici 0`. -/
theorem antitoneOn_exclMaxSepDist (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    AntitoneOn (exclMaxSepDist G ρ) (Set.Ici 0) := by
  intro t _ u _ htu
  have hs : 0 ≤ u - t := sub_nonneg.mpr htu
  have hrev := isReversibleGenerator_exclGenerator G h0.le h1.le
  have hπ_pos := bernoulliProdDist_pos (V := V) h0 h1
  have hS := Matrix.isStochasticMatrix_exp_smul hrev.isMarkovGenerator hs
  rw [exclMaxSepDist_def]
  refine Finset.sup'_le _ _ fun x _ ↦ (sepDistVec_le_iff _ _ _).mpr fun y ↦ ?_
  have hid := Matrix.exp_smul_mulVec_div_sub_one hrev hπ_pos t (u - t) x y
  rw [add_sub_cancel] at hid
  have hneg : 1 - exclTransition G ρ u x y / bernoulliProdDist V ρ y =
      ∑ z : V → Bool, NormedSpace.exp ((u - t) • exclGenerator G ρ) y z *
        (1 - exclTransition G ρ t x z / bernoulliProdDist V ρ z) := by
    have hlin : 1 - exclTransition G ρ u x y / bernoulliProdDist V ρ y =
        -(NormedSpace.exp (u • exclGenerator G ρ) x y / bernoulliProdDist V ρ y - 1) := by
      rw [exclTransition_def, exclSemigroup_def]; ring
    rw [hlin, ← hid, Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [exclTransition_def, exclSemigroup_def]; ring
  rw [hneg]
  refine (Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
    (le_sepDistVec (exclTransition G ρ t x) (bernoulliProdDist V ρ) z) (hS.nonneg y z)).trans ?_
  rw [← Finset.sum_mul, hS.row_sum y, one_mul, exclMaxSepDist_def]
  exact Finset.le_sup'
    (fun w : V → Bool ↦ sepDistVec (exclTransition G ρ t w) (bernoulliProdDist V ρ))
    (Finset.mem_univ x)

/-- Nonnegativity `0 ≤ exclMaxLinfDiv G ρ t`. -/
theorem exclMaxLinfDiv_nonneg (G : ReservoirNetwork V) (ρ t : ℝ) : 0 ≤ exclMaxLinfDiv G ρ t := by
  rw [exclMaxLinfDiv_def]
  exact (linfDivVec_nonneg _ _).trans (Finset.le_sup'
    (fun x : V → Bool ↦ linfDivVec (exclTransition G ρ t x) (bernoulliProdDist V ρ))
    (Finset.mem_univ (fun _ ↦ false)))

/-- For `0 < ρ < 1`, `exclMaxLinfDiv G ρ` is antitone on `Set.Ici 0`. -/
theorem antitoneOn_exclMaxLinfDiv (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    AntitoneOn (exclMaxLinfDiv G ρ) (Set.Ici 0) := by
  intro t _ u _ htu
  have hs : 0 ≤ u - t := sub_nonneg.mpr htu
  have hrev := isReversibleGenerator_exclGenerator G h0.le h1.le
  have hπ_pos := bernoulliProdDist_pos (V := V) h0 h1
  have hS := Matrix.isStochasticMatrix_exp_smul hrev.isMarkovGenerator hs
  rw [exclMaxLinfDiv_def]
  refine Finset.sup'_le _ _ fun x _ ↦ (linfDivVec_le_iff _ _ _).mpr fun y ↦ ?_
  have hid := Matrix.exp_smul_mulVec_div_sub_one hrev hπ_pos t (u - t) x y
  rw [add_sub_cancel] at hid
  change |NormedSpace.exp (u • exclGenerator G ρ) x y / bernoulliProdDist V ρ y - 1| ≤ _
  rw [← hid, Matrix.mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ z : V → Bool, |NormedSpace.exp ((u - t) • exclGenerator G ρ) y z *
          (NormedSpace.exp (t • exclGenerator G ρ) x z / bernoulliProdDist V ρ z - 1)|
      ≤ ∑ z : V → Bool, NormedSpace.exp ((u - t) • exclGenerator G ρ) y z *
          linfDivVec (exclTransition G ρ t x) (bernoulliProdDist V ρ) :=
        Finset.sum_le_sum fun z _ ↦ by
          rw [abs_mul, abs_of_nonneg (hS.nonneg y z)]
          exact mul_le_mul_of_nonneg_left
            (le_linfDivVec (exclTransition G ρ t x) (bernoulliProdDist V ρ) z) (hS.nonneg y z)
    _ ≤ exclMaxLinfDiv G ρ t := by
        rw [← Finset.sum_mul, hS.row_sum y, one_mul, exclMaxLinfDiv_def]
        exact Finset.le_sup'
          (fun w : V → Bool ↦ linfDivVec (exclTransition G ρ t w) (bernoulliProdDist V ρ))
          (Finset.mem_univ x)

/-- For `0 < ρ < 1` and `0 ≤ t`, `0 ≤ exclMaxKlDiv G ρ t`. -/
theorem exclMaxKlDiv_nonneg (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ exclMaxKlDiv G ρ t :=
  (mul_nonneg zero_le_two (sq_nonneg _)).trans (two_mul_exclMaxTvDist_sq_le_exclMaxKlDiv G h0 h1 ht)

/-- For `0 < ρ < 1`, `exclMaxKlDiv G ρ` is antitone on `Set.Ici 0`. -/
theorem antitoneOn_exclMaxKlDiv (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    AntitoneOn (exclMaxKlDiv G ρ) (Set.Ici 0) := by
  intro t ht u hu htu
  have hs : 0 ≤ u - t := sub_nonneg.mpr htu
  have hrev := isReversibleGenerator_exclGenerator G h0.le h1.le
  set π := bernoulliProdDist V ρ
  have hπ_pos := bernoulliProdDist_pos (V := V) h0 h1
  set M := NormedSpace.exp ((u - t) • exclGenerator G ρ)
  have hS := Matrix.isStochasticMatrix_exp_smul hrev.isMarkovGenerator hs
  rw [exclMaxKlDiv_def]
  refine Finset.sup'_le _ _ fun x _ ↦ ?_
  set r : (V → Bool) → ℝ := fun z ↦ exclTransition G ρ t x z / π z
  set v : (V → Bool) → ℝ := fun y ↦ exclTransition G ρ u x y / π y
  have hr_nn (z : V → Bool) : 0 ≤ r z :=
    div_nonneg ((isProbDist_exclTransition G h0.le h1.le ht x).nonneg z) (hπ_pos z).le
  have hv_nn (y : V → Bool) : 0 ≤ v y :=
    div_nonneg ((isProbDist_exclTransition G h0.le h1.le hu x).nonneg y) (hπ_pos y).le
  have hv_eq (y : V → Bool) : v y = ∑ z : V → Bool, M y z * r z := by
    have hid := Matrix.exp_smul_mulVec_div_sub_one hrev hπ_pos t (u - t) x y
    rw [add_sub_cancel] at hid
    simp only [Matrix.mulVec, dotProduct, mul_sub, mul_one, Finset.sum_sub_distrib,
      hS.row_sum y] at hid
    change NormedSpace.exp (u • exclGenerator G ρ) x y / π y =
      ∑ z : V → Bool, M y z * (NormedSpace.exp (t • exclGenerator G ρ) x z / π z)
    linarith
  have hrow_le (y : V → Bool) :
      π y * (v y * Real.log (v y)) ≤ ∑ z : V → Bool, π y * M y z * (r z * Real.log (r z)) := by
    rcases (hv_nn y).eq_or_lt with hv0 | hv_pos
    · rw [← hv0, zero_mul, mul_zero]
      have hsum0 : ∑ z : V → Bool, M y z * r z = 0 := by rw [← hv_eq y, ← hv0]
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun z _ ↦ mul_nonneg (hS.nonneg y z) (hr_nn z))).mp hsum0
      refine le_of_eq (Finset.sum_eq_zero fun z hz ↦ ?_).symm
      rcases mul_eq_zero.mp (hall0 z hz) with hM0 | hr0
      · change M y z = 0 at hM0; simp [hM0]
      · simp [hr0]
    · have hpt (z : V → Bool) :
          r z * Real.log (v y) ≤ r z * Real.log (r z) + v y - r z := by
        rcases (hr_nn z).eq_or_lt with hr0 | hr_pos
        · rw [← hr0]; simp [hv_pos.le]
        · have hlog := Real.log_le_sub_one_of_pos (div_pos hv_pos hr_pos)
          rw [Real.log_div hv_pos.ne' hr_pos.ne'] at hlog
          have hmul := mul_le_mul_of_nonneg_left hlog hr_pos.le
          rw [mul_sub, mul_sub, mul_div_cancel₀ _ hr_pos.ne', mul_one] at hmul
          linarith
      have hsum_pt :
          ∑ z : V → Bool, π y * M y z * (r z * Real.log (v y)) ≤
            ∑ z : V → Bool, π y * M y z * (r z * Real.log (r z) + v y - r z) :=
        Finset.sum_le_sum fun z _ ↦
          mul_le_mul_of_nonneg_left (hpt z) (mul_nonneg (hπ_pos y).le (hS.nonneg y z))
      have hlhs : ∑ z : V → Bool, π y * M y z * (r z * Real.log (v y)) =
          π y * (v y * Real.log (v y)) := by
        rw [hv_eq y, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ ↦ by ring
      have hrhs : ∑ z : V → Bool, π y * M y z * (r z * Real.log (r z) + v y - r z) =
          ∑ z : V → Bool, π y * M y z * (r z * Real.log (r z)) := by
        have h1 : ∑ z : V → Bool, π y * M y z * (r z * Real.log (r z) + v y - r z) =
            (∑ z : V → Bool, π y * M y z * (r z * Real.log (r z))) +
              (π y * v y) * (∑ z : V → Bool, M y z) -
              π y * (∑ z : V → Bool, M y z * r z) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun z _ ↦ by ring
        rw [h1, hS.row_sum y, ← hv_eq y]; ring
      linarith
  have hkl_eq {s : ℝ} : klDivVec (exclTransition G ρ s x) π =
      ∑ y : V → Bool, π y * ((exclTransition G ρ s x y / π y) *
        Real.log (exclTransition G ρ s x y / π y)) := by
    rw [klDivVec_def]
    exact Finset.sum_congr rfl fun y _ ↦ by
      rw [← mul_assoc, mul_div_cancel₀ _ (hπ_pos y).ne']
  have hstep : klDivVec (exclTransition G ρ u x) π ≤ klDivVec (exclTransition G ρ t x) π := by
    rw [hkl_eq, hkl_eq]
    refine (Finset.sum_le_sum fun y _ ↦ hrow_le y).trans_eq ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← Finset.sum_mul]
    congr 1
    calc ∑ y : V → Bool, π y * M y z
        = ∑ y : V → Bool, π z * M z y :=
          Finset.sum_congr rfl fun y _ ↦ hrev.mul_exp_smul_comm (u - t) y z
      _ = π z * ∑ y : V → Bool, M z y := (Finset.mul_sum ..).symm
      _ = π z := by rw [hS.row_sum z, mul_one]
  rw [exclMaxKlDiv_def]
  exact hstep.trans (Finset.le_sup'
    (fun w : V → Bool ↦ klDivVec (exclTransition G ρ t w) π) (Finset.mem_univ x))

end ProfileRegularity

/-! ### 2. Characterization of cutoff via the Peres product condition (`\label{co:cutoff}`) -/

section CutoffCharacterization

/-- **Precision invariance of the product condition**: for any sequence of connected reservoir
networks `(G_n)` with nonempty boundary and reservoir densities `ρ_n` bounded away from `0` and `1`,
`λ_n * t_mix^{(n)}(ε₁) → +∞` iff `λ_n * t_mix^{(n)}(ε₂) → +∞` for any `ε₁, ε₂ ∈ (0, 1)`. -/
theorem tendsto_spectralParam_mul_exclMixTime_iff {V : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] (G : ∀ n, ReservoirNetwork (V n))
    (hconn : ∀ᶠ n in atTop, (G n).IsConnected)
    (hbdy : ∀ᶠ n in atTop, (G n).HasNonemptyBoundary)
    {ρ : ℕ → ℝ} (hρ : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ ≤ ρ n ∧ ρ n ≤ 1 - δ)
    {ε₁ ε₂ : ℝ} (hε₁0 : 0 < ε₁) (hε₁1 : ε₁ < 1) (hε₂0 : 0 < ε₂) (hε₂1 : ε₂ < 1) :
    Tendsto (fun n ↦ (G n).spectralParam * exclMixTime (G n) (ρ n) ε₁) atTop atTop ↔
      Tendsto (fun n ↦ (G n).spectralParam * exclMixTime (G n) (ρ n) ε₂) atTop atTop := by
  have himp : ∀ {a b : ℝ}, 0 < a → a < 1 → 0 < b → b < 1 →
      Tendsto (fun n ↦ (G n).spectralParam * exclMixTime (G n) (ρ n) a) atTop atTop →
        Tendsto (fun n ↦ (G n).spectralParam * exclMixTime (G n) (ρ n) b) atTop atTop := by
    intro a b ha0 ha1 hb0 hb1 hta
    obtain ⟨δ, hδ_pos, hδ⟩ := hρ
    set η : ℝ := min (min a (1 - a)) (min b (1 - b))
    have hη0 : 0 < η := lt_min (lt_min ha0 (sub_pos.mpr ha1)) (lt_min hb0 (sub_pos.mpr hb1))
    have hη_le_a : η ≤ a := (min_le_left _ _).trans (min_le_left _ _)
    have hη_le_1b : η ≤ 1 - b := (min_le_right _ _).trans (min_le_right _ _)
    have hη1 : η < 1 := hη_le_a.trans_lt ha1
    set C : ℝ := 3 / (η * δ)
    refine Filter.tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (-C) hta)
    filter_upwards [hconn, hbdy, hδ] with n hcn hbn ⟨hlo, hhi⟩
    have hρ0 : 0 < ρ n := hδ_pos.trans_le hlo
    have hρ1 : ρ n < 1 := by linarith
    have hrs : δ ≤ rhoStar (ρ n) := le_min hlo (by linarith)
    have hlam : 0 < (G n).spectralParam := (G n).spectralParam_pos hcn hbn
    have hatt (r : ℝ) (hr : 0 < r) : ∃ t : ℝ, 0 ≤ t ∧ exclMaxTvDist (G n) (ρ n) t ≤ r := by
      obtain ⟨t, ht0, htr⟩ := ((eventually_ge_atTop (0 : ℝ)).and
        ((tendsto_exclMaxTvDist_atTop hcn hbn hρ0 hρ1).eventually (Iic_mem_nhds hr))).exists
      exact ⟨t, ht0, htr⟩
    have ha_le_η : exclMixTime (G n) (ρ n) a ≤ exclMixTime (G n) (ρ n) η := by
      rw [exclMixTime_eq_contProfileMixingTime, exclMixTime_eq_contProfileMixingTime]
      exact contProfileMixingTime_antitone_eps hη_le_a (hatt η hη0)
    have h1η_le_b : exclMixTime (G n) (ρ n) (1 - η) ≤ exclMixTime (G n) (ρ n) b := by
      rw [exclMixTime_eq_contProfileMixingTime, exclMixTime_eq_contProfileMixingTime]
      exact contProfileMixingTime_antitone_eps (by linarith) (hatt b hb0)
    have hwin := exclMixTime_sub_le hcn hbn hρ0 hρ1 hη0 hη1
    have hmul := mul_le_mul_of_nonneg_left hwin hlam.le
    rw [mul_div_cancel₀ _ hlam.ne'] at hmul
    have hC_le : 3 / (η * rhoStar (ρ n)) ≤ C :=
      div_le_div_of_nonneg_left (by norm_num) (mul_pos hη0 hδ_pos)
        (mul_le_mul_of_nonneg_left hrs hη0.le)
    have h3 : (G n).spectralParam * exclMixTime (G n) (ρ n) η -
        (G n).spectralParam * exclMixTime (G n) (ρ n) (1 - η) ≤ C := by
      rw [← mul_sub]; exact hmul.trans hC_le
    have h1 := mul_le_mul_of_nonneg_left ha_le_η hlam.le
    have h2 := mul_le_mul_of_nonneg_left h1η_le_b hlam.le
    rw [← sub_eq_add_neg, sub_le_iff_le_add]
    exact sub_le_iff_le_add'.mp ((sub_le_sub h1 h2).trans h3)
  exact ⟨himp hε₁0 hε₁1 hε₂0 hε₂1, himp hε₂0 hε₂1 hε₁0 hε₁1⟩

private lemma eventually_antitoneOn_and_mem_exclMaxTvDist {V : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] (G : ∀ n, ReservoirNetwork (V n))
    {ρ : ℕ → ℝ} {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ : ∀ᶠ n in atTop, δ ≤ ρ n ∧ ρ n ≤ 1 - δ) :
    (∀ᶠ n in atTop, AntitoneOn (exclMaxTvDist (G n) (ρ n)) (Set.Ici 0)) ∧
      (∀ᶠ n in atTop, ∀ s, 0 ≤ s → exclMaxTvDist (G n) (ρ n) s ∈ Set.Icc (0 : ℝ) 1) :=
  ⟨hδ.mono fun n ⟨hlo, hhi⟩ ↦ antitoneOn_exclMaxTvDist (G n) (hδ_pos.le.trans hlo) (by linarith),
    hδ.mono fun n ⟨hlo, hhi⟩ _ hs ↦
      exclMaxTvDist_mem_Icc (G n) (hδ_pos.le.trans hlo) (by linarith) hs⟩

/-- **Scale-invariant continuous-time cutoff iff product condition**: for any sequence of connected
reservoir networks `(G_n)` with nonempty boundary and reservoir densities `ρ_n` bounded away from
`0` and `1`, `exclMaxTvDist (G n) (ρ n)` exhibits continuous-time cutoff at some scale iff
`λ_n * t_mix^{(n)}(1/4) → +∞`. -/
theorem hasContinuousCutoff_exclMaxTvDist_iff_product_condition {V : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] (G : ∀ n, ReservoirNetwork (V n))
    (hconn : ∀ᶠ n in atTop, (G n).IsConnected)
    (hbdy : ∀ᶠ n in atTop, (G n).HasNonemptyBoundary)
    {ρ : ℕ → ℝ} (hρ : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ ≤ ρ n ∧ ρ n ≤ 1 - δ) :
    (∃ t, HasContinuousCutoff (fun n ↦ exclMaxTvDist (G n) (ρ n)) t) ↔
      Tendsto (fun n ↦ (G n).spectralParam * exclMixTime (G n) (ρ n) (1 / 4)) atTop atTop := by
  obtain ⟨δ, hδ_pos, hδ⟩ := hρ
  obtain ⟨hd_anti, hd_mem⟩ := eventually_antitoneOn_and_mem_exclMaxTvDist G hδ_pos hδ
  refine ⟨fun ⟨t, hc⟩ ↦ ?_, fun hprod ↦ ?_⟩
  · have hbound : ∀ᶠ n in atTop, ∀ s, 0 ≤ s →
        (1 / 2 : ℝ) * Real.exp (-(G n).spectralParam * s) ≤ exclMaxTvDist (G n) (ρ n) s := by
      filter_upwards [hconn, hδ] with n hcn ⟨hlo, hhi⟩ s hs
      have hρ0 : 0 < ρ n := hδ_pos.trans_le hlo
      have hρ1 : ρ n < 1 := by linarith
      have : Nonempty (V n) := hcn.nonempty
      have : Nontrivial (V n → Bool) :=
        ⟨⟨fun _ ↦ false, fun _ ↦ true,
          fun h ↦ Bool.false_ne_true (congrFun h (Classical.arbitrary (V n)))⟩⟩
      have hlb := Matrix.half_mul_exp_neg_ctmcSpectralGap_le_ctmcMaxTvDist
        (isReversibleGenerator_exclGenerator (G n) hρ0.le hρ1.le)
        (bernoulliProdDist_pos hρ0 hρ1) hs
      rwa [ctmcSpectralGap_exclGenerator (G n) hρ0 hρ1, ← exclMaxTvDist_def] at hlb
    have hlim := hc.tendsto_mul_contProfileMixingTime_atTop hd_anti (by norm_num) hbound
      (ε := 1 / 4) (by norm_num) (by norm_num)
    exact hlim.congr fun n ↦ by rw [exclMixTime_eq_contProfileMixingTime]
  · have hcard_atTop : Tendsto (fun n ↦ (Fintype.card (V n) : ℝ)) atTop atTop := by
      set C₀ : ℝ := max 0 (-Real.log (δ * Real.log (1 + (1 / 4 : ℝ) ^ 2)))
      have hlog_atTop : Tendsto (fun n ↦ Real.log (Fintype.card (V n) : ℝ)) atTop atTop := by
        have h2prod : Tendsto (fun n ↦ 2 * ((G n).spectralParam * exclMixTime (G n) (ρ n) (1 / 4)))
            atTop atTop := hprod.const_mul_atTop (by norm_num)
        refine Filter.tendsto_atTop_mono' atTop ?_
          (tendsto_atTop_add_const_right atTop (-C₀) h2prod)
        filter_upwards [hconn, hbdy, hδ] with n hcn hbn ⟨hlo, hhi⟩
        have hρ0 : 0 < ρ n := hδ_pos.trans_le hlo
        have hρ1 : ρ n < 1 := by linarith
        have hrs : δ ≤ rhoStar (ρ n) := le_min hlo (by linarith)
        have hlam : 0 < (G n).spectralParam := (G n).spectralParam_pos hcn hbn
        have hub := exclMixTime_le hcn hbn hρ0 hρ1 (ε := 1 / 4) (by norm_num)
        have hmul := (le_div_iff₀ (by positivity : 0 < 2 * (G n).spectralParam)).mp
          (by linarith [hub])
        have hlog1_pos : 0 < Real.log (1 + (1 / 4 : ℝ) ^ 2) := Real.log_pos (by norm_num)
        have hC_le : exclUpperConst (1 / 4) (ρ n) ≤ C₀ := by
          rw [exclUpperConst_def]
          refine max_le_max le_rfl (neg_le_neg (Real.log_le_log (by positivity) ?_))
          exact mul_le_mul_of_nonneg_right hrs hlog1_pos.le
        nlinarith [hmul, hC_le]
      refine (Real.tendsto_exp_atTop.comp hlog_atTop).congr' ?_
      filter_upwards [hconn] with n hcn
      have : Nonempty (V n) := hcn.nonempty
      exact Real.exp_log (Nat.cast_pos.mpr Fintype.card_pos)
    have hcard_nat : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop :=
      tendsto_natCast_atTop_iff.mp hcard_atTop
    have hd0 : Tendsto (fun n ↦ exclMaxTvDist (G n) (ρ n) 0) atTop (𝓝 1) := by
      have hpow0 : Tendsto (fun n ↦ (1 / 2 : ℝ) ^ Fintype.card (V n)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hcard_nat
      have hlo_lim : Tendsto (fun n ↦ 1 - (1 / 2 : ℝ) ^ Fintype.card (V n)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub hpow0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds ?_ ?_
      · filter_upwards [hδ] with n ⟨hlo, hhi⟩
        rw [exclMaxTvDist_zero (G n) (hδ_pos.le.trans hlo) (by linarith)]
        have hp : rhoStar (ρ n) ^ Fintype.card (V n) ≤ (1 / 2 : ℝ) ^ Fintype.card (V n) :=
          pow_le_pow_left₀ (rhoStar_nonneg (hδ_pos.le.trans hlo) (by linarith))
            (rhoStar_le_half (ρ n)) _
        linarith
      · filter_upwards [hδ] with n ⟨hlo, hhi⟩
        exact (exclMaxTvDist_mem_Icc (G n) (hδ_pos.le.trans hlo) (by linarith) le_rfl).2
    have hd_cont : ∀ᶠ n in atTop, ContinuousOn (exclMaxTvDist (G n) (ρ n)) (Set.Ici 0) :=
      Eventually.of_forall fun n ↦ (Matrix.continuous_ctmcMaxTvDist _ _).continuousOn
    have hd_att : ∀ᶠ n in atTop, ∀ ε, 0 < ε → ∃ s, 0 ≤ s ∧ exclMaxTvDist (G n) (ρ n) s ≤ ε := by
      filter_upwards [hconn, hbdy, hδ] with n hcn hbn ⟨hlo, hhi⟩ ε hε
      obtain ⟨s, hs0, hsε⟩ := ((eventually_ge_atTop (0 : ℝ)).and
        ((tendsto_exclMaxTvDist_atTop hcn hbn (hδ_pos.trans_le hlo) (by linarith)).eventually
          (Iic_mem_nhds hε))).exists
      exact ⟨s, hs0, hsε⟩
    have hwt : Tendsto (fun n ↦ (1 / (G n).spectralParam) /
        contProfileMixingTime (exclMaxTvDist (G n) (ρ n)) (1 / 4)) atTop (𝓝 0) := by
      refine hprod.inv_tendsto_atTop.congr' ?_
      filter_upwards [hconn, hbdy] with n hcn hbn
      have hlam : (G n).spectralParam ≠ 0 := ((G n).spectralParam_pos hcn hbn).ne'
      dsimp only [Pi.inv_apply]
      rw [← exclMixTime_eq_contProfileMixingTime]
      field_simp [hlam]
    have hwin : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ C ≥ 0, ∀ᶠ n in atTop,
        contProfileMixingTime (exclMaxTvDist (G n) (ρ n)) ε -
          contProfileMixingTime (exclMaxTvDist (G n) (ρ n)) (1 - ε) ≤
            C * (1 / (G n).spectralParam) := by
      rintro ε ⟨hε0, hε1⟩
      refine ⟨3 / (ε * δ), by positivity, ?_⟩
      filter_upwards [hconn, hbdy, hδ] with n hcn hbn ⟨hlo, hhi⟩
      have hρ0 : 0 < ρ n := hδ_pos.trans_le hlo
      have hρ1 : ρ n < 1 := by linarith
      have hrs : δ ≤ rhoStar (ρ n) := le_min hlo (by linarith)
      have hlam : 0 < (G n).spectralParam := (G n).spectralParam_pos hcn hbn
      rw [← exclMixTime_eq_contProfileMixingTime, ← exclMixTime_eq_contProfileMixingTime]
      refine (exclMixTime_sub_le hcn hbn hρ0 hρ1 hε0 hε1).trans ?_
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_left (by norm_num) (mul_pos hε0 hδ_pos)
          (mul_le_mul_of_nonneg_left hrs hε0.le)) hlam.le
    exact ⟨_, hasContinuousCutoff_of_window hd_anti hd_cont hd_mem hd_att hd0 hwt hwin⟩

/-- **Characterization of cutoff (varying reservoir density)**: for any sequence of connected
reservoir networks `(G_n)` with nonempty boundary and reservoir densities `ρ_n` bounded away from
`0` and `1`, the mixing-time ratio `t_mix^{(n)}(1 - ε) / t_mix^{(n)}(ε) → 1` holds for all
`ε ∈ (0, 1)` if and only if `λ_n * t_mix^{(n)}(1/4) → +∞`. -/
theorem exclCutoff_iff_product_condition_quarter {V : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] (G : ∀ n, ReservoirNetwork (V n))
    (hconn : ∀ᶠ n in atTop, (G n).IsConnected)
    (hbdy : ∀ᶠ n in atTop, (G n).HasNonemptyBoundary)
    {ρ : ℕ → ℝ} (hρ : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ ≤ ρ n ∧ ρ n ≤ 1 - δ) :
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      Tendsto (fun n ↦ exclMixTime (G n) (ρ n) (1 - ε) / exclMixTime (G n) (ρ n) ε)
        atTop (𝓝 1)) ↔
      Tendsto (fun n ↦ (G n).spectralParam * exclMixTime (G n) (ρ n) (1 / 4)) atTop atTop := by
  obtain ⟨δ, hδ_pos, hδ⟩ := hρ
  obtain ⟨hd_anti, hd_mem⟩ := eventually_antitoneOn_and_mem_exclMaxTvDist G hδ_pos hδ
  rw [← hasContinuousCutoff_exclMaxTvDist_iff_product_condition G hconn hbdy ⟨δ, hδ_pos, hδ⟩,
    exists_hasContinuousCutoff_iff hd_anti hd_mem]
  simp_rw [← exclMixTime_eq_contProfileMixingTime]
  exact ⟨fun h ε hε ↦ h ε hε.1 hε.2, fun h ε hε0 hε1 ↦ h ε ⟨hε0, hε1⟩⟩

/-- **Characterization of cutoff (fixed reservoir density `ρ ∈ (0, 1)`)**: total-variation cutoff
`∀ ε ∈ (0, 1), t_mix^{(n)}(1 - ε) / t_mix^{(n)}(ε) → 1` occurs if and only if the product
condition `λ_n * t_mix^{(n)}(1/4) → +∞` holds. -/
theorem exclCutoff_const_rho_iff_product_condition {V : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] (G : ∀ n, ReservoirNetwork (V n))
    (hconn : ∀ᶠ n in atTop, (G n).IsConnected)
    (hbdy : ∀ᶠ n in atTop, (G n).HasNonemptyBoundary) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      Tendsto (fun n ↦ exclMixTime (G n) ρ (1 - ε) / exclMixTime (G n) ρ ε) atTop (𝓝 1)) ↔
      Tendsto (fun n ↦ (G n).spectralParam * exclMixTime (G n) ρ (1 / 4)) atTop atTop :=
  exclCutoff_iff_product_condition_quarter G hconn hbdy
    ⟨rhoStar ρ, rhoStar_pos h0 h1,
      Eventually.of_forall fun _ ↦ ⟨rhoStar_le_left ρ, by linarith [rhoStar_le_right ρ]⟩⟩

end CutoffCharacterization

/-! ### 3. Delocalization implies cutoff (`\label{co:smooth}`) and bounded-size counterexample -/

section DelocalizationCutoff

/-- **Perron delocalization condition** `⟨ψ_n, 1⟩² ≥ |V_n|^{1 - o(1)}` along a sequence of finite
reservoir networks `(G_n)`: there exists a sequence `u : ℕ → ℝ` with `u n → 0` such that
eventually `(Fintype.card (V n) : ℝ) ^ (1 - u n) ≤ ((G n).perronVec ⬝ᵥ 1) ^ 2`. -/
def IsPerronDelocalized {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (G : ∀ n, ReservoirNetwork (V n)) : Prop :=
  ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, (Fintype.card (V n) : ℝ) ^ (1 - u n) ≤ ((G n).perronVec ⬝ᵥ (1 : V n → ℝ)) ^ 2

/-- Definitional expansion of `IsPerronDelocalized`. -/
theorem isPerronDelocalized_def {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (G : ∀ n, ReservoirNetwork (V n)) :
    IsPerronDelocalized G =
      (∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 0) ∧
        ∀ᶠ n in atTop,
          (Fintype.card (V n) : ℝ) ^ (1 - u n) ≤
            ((G n).perronVec ⬝ᵥ (1 : V n → ℝ)) ^ 2) := by rfl

/-- Characterization of `IsPerronDelocalized`. -/
@[simp, grind =]
theorem isPerronDelocalized_iff {V : ℕ → Type*} [∀ n, Fintype (V n)]
    {G : ∀ n, ReservoirNetwork (V n)} :
    IsPerronDelocalized G ↔
      ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 0) ∧
        ∀ᶠ n in atTop,
          (Fintype.card (V n) : ℝ) ^ (1 - u n) ≤ ((G n).perronVec ⬝ᵥ (1 : V n → ℝ)) ^ 2 :=
  Iff.rfl

/-- Logarithmic equivalence of `IsPerronDelocalized` on connected networks with `|V_n| → ∞`:
`IsPerronDelocalized G ↔ log(⟨ψ_n, 1⟩²) / log |V_n| → 1`. -/
theorem isPerronDelocalized_iff_tendsto_log_div {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (G : ∀ n, ReservoirNetwork (V n)) (hconn : ∀ᶠ n in atTop, (G n).IsConnected)
    (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop) :
    IsPerronDelocalized G ↔
      Tendsto (fun n ↦ Real.log (((G n).perronVec ⬝ᵥ (1 : V n → ℝ)) ^ 2) /
        Real.log (Fintype.card (V n) : ℝ)) atTop (𝓝 1) := by
  have hcard2 : ∀ᶠ n in atTop, 2 ≤ Fintype.card (V n) := hcard.eventually (eventually_ge_atTop 2)
  refine ⟨fun ⟨u, hu, hbd⟩ ↦ ?_, fun hlog ↦ ?_⟩
  · have hlo : Tendsto (fun n ↦ 1 - u n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [hconn, hcard2, hbd] with n hcn hc2 hn
      have hc_ge2 : (2 : ℝ) ≤ (Fintype.card (V n) : ℝ) := by exact_mod_cast hc2
      have hc_pos : (0 : ℝ) < (Fintype.card (V n) : ℝ) := by linarith
      have hlog_pos : 0 < Real.log (Fintype.card (V n) : ℝ) := Real.log_pos (by linarith)
      have hle_log := Real.log_le_log (Real.rpow_pos_of_pos hc_pos _) hn
      rw [Real.log_rpow hc_pos] at hle_log
      rwa [le_div_iff₀ hlog_pos]
    · filter_upwards [hconn, hcard2] with n hcn hc2
      have hc_ge2 : (2 : ℝ) ≤ (Fintype.card (V n) : ℝ) := by exact_mod_cast hc2
      have hlog_pos : 0 < Real.log (Fintype.card (V n) : ℝ) := Real.log_pos (by linarith)
      have hpsi_pos : 0 < ((G n).perronVec ⬝ᵥ (1 : V n → ℝ)) ^ 2 :=
        zero_lt_one.trans_le ((G n).one_le_sq_perronVec_dotProduct_one hcn)
      exact (div_le_one hlog_pos).mpr
        (Real.log_le_log hpsi_pos ((G n).sq_perronVec_dotProduct_one_le_card hcn))
  · refine ⟨fun n ↦ 1 - Real.log (((G n).perronVec ⬝ᵥ (1 : V n → ℝ)) ^ 2) /
        Real.log (Fintype.card (V n) : ℝ),
      by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlog, ?_⟩
    filter_upwards [hconn, hcard2] with n hcn hc2
    have hc_ge2 : (2 : ℝ) ≤ (Fintype.card (V n) : ℝ) := by exact_mod_cast hc2
    have hc_pos : (0 : ℝ) < (Fintype.card (V n) : ℝ) := by linarith
    have hlog_pos : 0 < Real.log (Fintype.card (V n) : ℝ) := Real.log_pos (by linarith)
    have hpsi_pos : 0 < ((G n).perronVec ⬝ᵥ (1 : V n → ℝ)) ^ 2 :=
      zero_lt_one.trans_le ((G n).one_le_sq_perronVec_dotProduct_one hcn)
    refine le_of_eq ?_
    rw [Real.rpow_def_of_pos hc_pos, sub_sub_cancel, mul_div_cancel₀ _ hlog_pos.ne',
      Real.exp_log hpsi_pos]

/-- Exact maximal Perron balance `⟨ψ, 1⟩² = 2` on the 2-vertex open segment `openSegment1D 2`. -/
theorem perronVec_openSegment1D_two_dotProduct_one_sq :
    ((openSegment1D 2).perronVec ⬝ᵥ (1 : Fin 2 → ℝ)) ^ 2 = 2 := by
  have h0 : (openSegment1D 2).perronVec 0 = Real.sqrt (2 / 3) * Real.sin (Real.pi / 3) := by
    rw [perronVec_openSegment1D (m := 2) (by decide) 0]
    congr 2 <;> [norm_num; (simp only [Fin.val_zero, Nat.cast_zero]; ring)]
  have h1 : (openSegment1D 2).perronVec 1 = Real.sqrt (2 / 3) * Real.sin (2 * Real.pi / 3) := by
    rw [perronVec_openSegment1D (m := 2) (by decide) 1]
    congr 2 <;> [norm_num; (simp only [Fin.val_one, Nat.cast_one]; ring)]
  have hsin2 : Real.sin (2 * Real.pi / 3) = Real.sin (Real.pi / 3) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub]
  have hsum : (openSegment1D 2).perronVec ⬝ᵥ (1 : Fin 2 → ℝ) =
      2 * Real.sqrt (2 / 3) * Real.sin (Real.pi / 3) := by
    simp only [dotProduct, Fin.sum_univ_two, Pi.one_apply, mul_one, h0, h1, hsin2]; ring
  rw [hsum, Real.sin_pi_div_three]
  have hsq : (2 * Real.sqrt (2 / 3) * (Real.sqrt 3 / 2)) ^ 2 =
      Real.sqrt (2 / 3) ^ 2 * Real.sqrt 3 ^ 2 := by ring
  rw [hsq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  norm_num

/-- The constant sequence `fun _ ↦ openSegment1D 2` satisfies `IsPerronDelocalized` with `u = 0`.
-/
theorem isPerronDelocalized_const_openSegment1D_two :
    IsPerronDelocalized (fun _ : ℕ ↦ openSegment1D 2) :=
  ⟨fun _ ↦ 0, tendsto_const_nhds, Eventually.of_forall fun _ ↦ by
    rw [perronVec_openSegment1D_two_dotProduct_one_sq, Fintype.card_fin]
    norm_num⟩

/-- **Bounded-size counterexample to Corollary 7 without `|V_n| → ∞`**: on the constant sequence
`G_n = openSegment1D 2` of connected loopless networks with nonempty boundary, `IsPerronDelocalized`
holds with `u_n = 0`, yet total-variation cutoff fails for every `ρ ∈ (0, 1)`. -/
theorem not_exclCutoff_const_openSegment1D_two {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    ¬ ∀ ε : ℝ, 0 < ε → ε < 1 →
      Tendsto (fun _ : ℕ ↦ exclMixTime (openSegment1D 2) ρ (1 - ε) /
        exclMixTime (openSegment1D 2) ρ ε) atTop (𝓝 1) := by
  rw [exclCutoff_const_rho_iff_product_condition (fun _ : ℕ ↦ openSegment1D 2)
    (Eventually.of_forall fun _ ↦ isConnected_openSegment1D (by decide))
    (Eventually.of_forall fun _ ↦ hasNonemptyBoundary_openSegment1D (by decide)) h0 h1]
  intro htop
  obtain ⟨_, hn⟩ := (htop.eventually (eventually_gt_atTop
    ((openSegment1D 2).spectralParam * exclMixTime (openSegment1D 2) ρ (1 / 4)))).exists
  exact lt_irrefl _ hn

/-- **Delocalization implies mixing-time asymptotics (Corollary 7, varying `ρ_n`)**: if `|V_n| → ∞`,
`IsPerronDelocalized G` holds, and `ρ_n` stays bounded away from `0` and `1`, then for every
`ε ∈ (0, 1)`, `t_mix^{(n)}(ε) / (log |V_n| / (2 λ_n)) → 1`. -/
theorem tendsto_exclMixTime_div_of_isPerronDelocalized {V : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] (G : ∀ n, ReservoirNetwork (V n))
    (hconn : ∀ᶠ n in atTop, (G n).IsConnected)
    (hbdy : ∀ᶠ n in atTop, (G n).HasNonemptyBoundary)
    (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (hdeloc : IsPerronDelocalized G)
    {ρ : ℕ → ℝ} (hρ : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ ≤ ρ n ∧ ρ n ≤ 1 - δ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n ↦ exclMixTime (G n) (ρ n) ε /
      (Real.log (Fintype.card (V n) : ℝ) / (2 * (G n).spectralParam))) atTop (𝓝 1) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := hρ
  have hlog_ratio := (isPerronDelocalized_iff_tendsto_log_div G hconn hcard).mp hdeloc
  have hcard_real : Tendsto (fun n ↦ (Fintype.card (V n) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_iff.mpr hcard
  have hlog_atTop : Tendsto (fun n ↦ Real.log (Fintype.card (V n) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hcard_real
  have hinv_log : Tendsto (fun n ↦ (Real.log (Fintype.card (V n) : ℝ))⁻¹) atTop (𝓝 0) :=
    hlog_atTop.inv_tendsto_atTop
  set cLo : ℝ := Real.log (4 / (1 - ε))
  set cHi : ℝ := max 0 (-Real.log (δ * Real.log (1 + ε ^ 2)))
  have hlo_lim : Tendsto (fun n ↦
      Real.log (((G n).perronVec ⬝ᵥ (1 : V n → ℝ)) ^ 2) / Real.log (Fintype.card (V n) : ℝ) -
        cLo * (Real.log (Fintype.card (V n) : ℝ))⁻¹) atTop (𝓝 1) := by
    simpa using hlog_ratio.sub (hinv_log.const_mul cLo)
  have hhi_lim : Tendsto (fun n ↦ 1 + cHi * (Real.log (Fintype.card (V n) : ℝ))⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (hinv_log.const_mul cHi)
  have hcard2 : ∀ᶠ n in atTop, 2 ≤ Fintype.card (V n) := hcard.eventually (eventually_ge_atTop 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [hconn, hbdy, hδ, hcard2] with n hcn hbn ⟨hlo, hhi⟩ hc2
    have hρ0 : 0 < ρ n := hδ_pos.trans_le hlo
    have hρ1 : ρ n < 1 := by linarith
    have hc_ge2 : (2 : ℝ) ≤ (Fintype.card (V n) : ℝ) := by exact_mod_cast hc2
    have hlog_pos : 0 < Real.log (Fintype.card (V n) : ℝ) := Real.log_pos (by linarith)
    have hlam_pos : 0 < (G n).spectralParam := (G n).spectralParam_pos hcn hbn
    have hscale_pos : 0 < Real.log (Fintype.card (V n) : ℝ) / (2 * (G n).spectralParam) :=
      div_pos hlog_pos (by positivity)
    have hlb := le_exclMixTime hcn hbn hρ0.le hρ1.le hε0 hε1
    refine (le_div_iff₀ hscale_pos).mpr ?_
    refine le_trans ?_ hlb
    have heq : (Real.log (((G n).perronVec ⬝ᵥ (1 : V n → ℝ)) ^ 2) /
          Real.log (Fintype.card (V n) : ℝ) - cLo * (Real.log (Fintype.card (V n) : ℝ))⁻¹) *
        (Real.log (Fintype.card (V n) : ℝ) / (2 * (G n).spectralParam)) =
        (Real.log (((G n).perronVec ⬝ᵥ (1 : V n → ℝ)) ^ 2) - cLo) / (2 * (G n).spectralParam) := by
      field_simp [hlog_pos.ne', hlam_pos.ne']
    exact le_of_eq heq
  · filter_upwards [hconn, hbdy, hδ, hcard2] with n hcn hbn ⟨hlo, hhi⟩ hc2
    have hρ0 : 0 < ρ n := hδ_pos.trans_le hlo
    have hρ1 : ρ n < 1 := by linarith
    have hrs : δ ≤ rhoStar (ρ n) := le_min hlo (by linarith)
    have hc_ge2 : (2 : ℝ) ≤ (Fintype.card (V n) : ℝ) := by exact_mod_cast hc2
    have hlog_pos : 0 < Real.log (Fintype.card (V n) : ℝ) := Real.log_pos (by linarith)
    have hlam_pos : 0 < (G n).spectralParam := (G n).spectralParam_pos hcn hbn
    have hscale_pos : 0 < Real.log (Fintype.card (V n) : ℝ) / (2 * (G n).spectralParam) :=
      div_pos hlog_pos (by positivity)
    have hlog1_pos : 0 < Real.log (1 + ε ^ 2) :=
      Real.log_pos (by linarith [sq_pos_of_pos hε0])
    have hc_le : exclUpperConst ε (ρ n) ≤ cHi := by
      rw [exclUpperConst_def]
      exact max_le_max le_rfl (neg_le_neg (Real.log_le_log (by positivity)
        (mul_le_mul_of_nonneg_right hrs hlog1_pos.le)))
    have hub := (exclMixTime_le hcn hbn hρ0 hρ1 hε0).trans
      (div_le_div_of_nonneg_right (add_le_add_right hc_le _) (by positivity))
    refine (div_le_iff₀ hscale_pos).mpr (hub.trans_eq ?_)
    field_simp [hlog_pos.ne', hlam_pos.ne']

/-- **Delocalization implies total-variation cutoff at `log |V_n| / (2 λ_n)` (Corollary 7, varying
`ρ_n`)**. -/
theorem hasContinuousCutoff_exclMaxTvDist_of_isPerronDelocalized {V : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] (G : ∀ n, ReservoirNetwork (V n))
    (hconn : ∀ᶠ n in atTop, (G n).IsConnected)
    (hbdy : ∀ᶠ n in atTop, (G n).HasNonemptyBoundary)
    (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (hdeloc : IsPerronDelocalized G)
    {ρ : ℕ → ℝ} (hρ : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ ≤ ρ n ∧ ρ n ≤ 1 - δ) :
    HasContinuousCutoff (fun n ↦ exclMaxTvDist (G n) (ρ n))
      (fun n ↦ Real.log (Fintype.card (V n) : ℝ) / (2 * (G n).spectralParam)) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := hρ
  obtain ⟨hd_anti, hd_mem⟩ := eventually_antitoneOn_and_mem_exclMaxTvDist G hδ_pos hδ
  rw [hasContinuousCutoff_iff_tendsto_contProfileMixingTime_div hd_anti hd_mem]
  refine ⟨?_, fun ε hε ↦ ?_⟩
  · filter_upwards [hconn, hbdy, hcard.eventually (eventually_ge_atTop 2)] with n hcn hbn hc2
    have hc_ge2 : (2 : ℝ) ≤ (Fintype.card (V n) : ℝ) := by exact_mod_cast hc2
    have hlam : 0 < (G n).spectralParam := (G n).spectralParam_pos hcn hbn
    exact div_pos (Real.log_pos (by linarith)) (by positivity)
  · simp_rw [← exclMixTime_eq_contProfileMixingTime]
    exact tendsto_exclMixTime_div_of_isPerronDelocalized G hconn hbdy hcard hdeloc
      ⟨δ, hδ_pos, hδ⟩ hε.1 hε.2

/-- Fixed-`ρ` specialization of `tendsto_exclMixTime_div_of_isPerronDelocalized`. -/
theorem tendsto_exclMixTime_div_const_rho_of_isPerronDelocalized {V : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] (G : ∀ n, ReservoirNetwork (V n))
    (hconn : ∀ᶠ n in atTop, (G n).IsConnected)
    (hbdy : ∀ᶠ n in atTop, (G n).HasNonemptyBoundary)
    (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (hdeloc : IsPerronDelocalized G) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n ↦ exclMixTime (G n) ρ ε /
      (Real.log (Fintype.card (V n) : ℝ) / (2 * (G n).spectralParam))) atTop (𝓝 1) :=
  tendsto_exclMixTime_div_of_isPerronDelocalized G hconn hbdy hcard hdeloc
    ⟨rhoStar ρ, rhoStar_pos h0 h1,
      Eventually.of_forall fun _ ↦ ⟨rhoStar_le_left ρ, by linarith [rhoStar_le_right ρ]⟩⟩
    hε0 hε1

/-- Fixed-`ρ` specialization of `hasContinuousCutoff_exclMaxTvDist_of_isPerronDelocalized`. -/
theorem hasContinuousCutoff_exclMaxTvDist_const_rho_of_isPerronDelocalized {V : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] (G : ∀ n, ReservoirNetwork (V n))
    (hconn : ∀ᶠ n in atTop, (G n).IsConnected)
    (hbdy : ∀ᶠ n in atTop, (G n).HasNonemptyBoundary)
    (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (hdeloc : IsPerronDelocalized G) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    HasContinuousCutoff (fun n ↦ exclMaxTvDist (G n) ρ)
      (fun n ↦ Real.log (Fintype.card (V n) : ℝ) / (2 * (G n).spectralParam)) :=
  hasContinuousCutoff_exclMaxTvDist_of_isPerronDelocalized G hconn hbdy hcard hdeloc
    ⟨rhoStar ρ, rhoStar_pos h0 h1,
      Eventually.of_forall fun _ ↦ ⟨rhoStar_le_left ρ, by linarith [rhoStar_le_right ρ]⟩⟩

end DelocalizationCutoff

/-! ### 4. Stronger-metric cutoff in relative entropy, $L^2_\pi$, separation, and supremum norm
(`\label{co:metrics}`) -/

section StrongerMetricCutoff

private lemma tendsto_survivalNormSq_upper_scale {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (G : ∀ n, ReservoirNetwork (V n)) (hconn : ∀ᶠ n in atTop, (G n).IsConnected)
    (hbdy : ∀ᶠ n in atTop, (G n).HasNonemptyBoundary)
    (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (G n).survivalNormSq
      ((1 + ε) * (Real.log (Fintype.card (V n) : ℝ) / (2 * (G n).spectralParam)))) atTop (𝓝 0) := by
  have hcard_real : Tendsto (fun n ↦ (Fintype.card (V n) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_iff.mpr hcard
  have hrpow0 : Tendsto (fun n ↦ (Fintype.card (V n) : ℝ) ^ (-ε)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hε).comp hcard_real
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrpow0
    (Eventually.of_forall fun n ↦ (G n).survivalNormSq_nonneg _) ?_
  filter_upwards [hconn, hbdy, hcard.eventually (eventually_ge_atTop 2)] with n hcn hbn hc2
  have hc_ge2 : (2 : ℝ) ≤ (Fintype.card (V n) : ℝ) := by exact_mod_cast hc2
  have hc_pos : (0 : ℝ) < (Fintype.card (V n) : ℝ) := by linarith
  have hlam : 0 < (G n).spectralParam := (G n).spectralParam_pos hcn hbn
  have hs0 : 0 ≤ (1 + ε) * (Real.log (Fintype.card (V n) : ℝ) / (2 * (G n).spectralParam)) :=
    mul_nonneg (by positivity) (div_nonneg (Real.log_nonneg (by linarith)) (by positivity))
  refine ((G n).survivalNormSq_le_card_mul_exp hs0).trans_eq ?_
  have hexp_arg : -2 * (G n).spectralParam *
      ((1 + ε) * (Real.log (Fintype.card (V n) : ℝ) / (2 * (G n).spectralParam))) =
      -Real.log (Fintype.card (V n) : ℝ) + Real.log (Fintype.card (V n) : ℝ) * (-ε) := by
    field_simp [hlam.ne']; ring
  rw [hexp_arg, Real.exp_add, Real.exp_neg, Real.exp_log hc_pos, ← Real.rpow_def_of_pos hc_pos,
    mul_inv_cancel_left₀ hc_pos.ne']

private lemma tendsto_survivalNormSq_lower_scale {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (G : ∀ n, ReservoirNetwork (V n)) (hconn : ∀ᶠ n in atTop, (G n).IsConnected)
    (hbdy : ∀ᶠ n in atTop, (G n).HasNonemptyBoundary)
    (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop) (hdeloc : IsPerronDelocalized G)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n ↦ (G n).survivalNormSq
      ((1 - ε) * (Real.log (Fintype.card (V n) : ℝ) / (2 * (G n).spectralParam))))
        atTop atTop := by
  obtain ⟨u, hu, hbd⟩ := hdeloc
  have hcard_real : Tendsto (fun n ↦ (Fintype.card (V n) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_iff.mpr hcard
  have hrpow_top : Tendsto (fun n ↦ (Fintype.card (V n) : ℝ) ^ (ε / 2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hε0)).comp hcard_real
  refine Filter.tendsto_atTop_mono' atTop ?_ hrpow_top
  filter_upwards [hconn, hbdy, hbd, hu.eventually (Iio_mem_nhds (half_pos hε0)),
    hcard.eventually (eventually_ge_atTop 2)] with n hcn hbn hn hu_lt hc2
  have hc_ge2 : (2 : ℝ) ≤ (Fintype.card (V n) : ℝ) := by exact_mod_cast hc2
  have hc_pos : (0 : ℝ) < (Fintype.card (V n) : ℝ) := by linarith
  have hlam : 0 < (G n).spectralParam := (G n).spectralParam_pos hcn hbn
  set s := (1 - ε) * (Real.log (Fintype.card (V n) : ℝ) / (2 * (G n).spectralParam))
  have hlb := (G n).perron_mul_exp_le_survivalNormSq hcn s
  have hexp_eq : Real.exp (-2 * (G n).spectralParam * s) =
      (Fintype.card (V n) : ℝ) ^ (-(1 - ε)) := by
    rw [Real.rpow_def_of_pos hc_pos]
    congr 1; dsimp only [s]; field_simp [hlam.ne']
  have hprod_ge : (Fintype.card (V n) : ℝ) ^ (1 - u n) * (Fintype.card (V n) : ℝ) ^ (-(1 - ε)) =
      (Fintype.card (V n) : ℝ) ^ (ε - u n) := by
    rw [← Real.rpow_add hc_pos]; congr 1; ring
  calc (Fintype.card (V n) : ℝ) ^ (ε / 2)
      ≤ (Fintype.card (V n) : ℝ) ^ (ε - u n) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = (Fintype.card (V n) : ℝ) ^ (1 - u n) * (Fintype.card (V n) : ℝ) ^ (-(1 - ε)) :=
        hprod_ge.symm
    _ = (Fintype.card (V n) : ℝ) ^ (1 - u n) * Real.exp (-2 * (G n).spectralParam * s) := by
        rw [hexp_eq]
    _ ≤ ((G n).perronVec ⬝ᵥ (1 : V n → ℝ)) ^ 2 * Real.exp (-2 * (G n).spectralParam * s) :=
        mul_le_mul_of_nonneg_right hn (Real.exp_nonneg _)
    _ ≤ (G n).survivalNormSq s := hlb

/-- **$L^2(\pi)$ Hilbert-norm cutoff under Perron delocalization** at scale `log |V_n| / (2 λ_n)`.
-/
theorem hasUnboundedContinuousCutoff_exclMaxL2Div_of_isPerronDelocalized {V : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] (G : ∀ n, ReservoirNetwork (V n))
    (hconn : ∀ᶠ n in atTop, (G n).IsConnected)
    (hbdy : ∀ᶠ n in atTop, (G n).HasNonemptyBoundary)
    (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (hdeloc : IsPerronDelocalized G)
    {ρ : ℕ → ℝ} (hρ : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ ≤ ρ n ∧ ρ n ≤ 1 - δ) :
    HasUnboundedContinuousCutoff (fun n ↦ exclMaxL2Div (G n) (ρ n))
      (fun n ↦ Real.log (Fintype.card (V n) : ℝ) / (2 * (G n).spectralParam)) := by
  have htv_cut := hasContinuousCutoff_exclMaxTvDist_of_isPerronDelocalized G hconn hbdy hcard
    hdeloc hρ
  obtain ⟨δ, hδ_pos, hδ⟩ := hρ
  have hφ : Tendsto (fun x : ℝ ↦ √(x ^ 2 / (1 - x))) (𝓝[<] 1) atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_sq_div_one_sub_nhdsWithin_one
  refine htv_cut.hasUnboundedContinuousCutoff_of_lt_one ?_ hφ ?_ ?_
  · filter_upwards [hδ] with n ⟨hlo, hhi⟩ s hs
    exact exclMaxTvDist_lt_one (G n) (hδ_pos.trans_le hlo) (by linarith) hs.le
  · filter_upwards [hδ] with n ⟨hlo, hhi⟩ s hs hlt
    have hρ0 : 0 < ρ n := hδ_pos.trans_le hlo
    have hρ1 : ρ n < 1 := by linarith
    obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun x : V n → Bool ↦ tvDistVec (exclTransition (G n) (ρ n) s x)
        (bernoulliProdDist (V n) (ρ n)))
    have hlt_x : tvDistVec (exclTransition (G n) (ρ n) s x₀) (bernoulliProdDist (V n) (ρ n)) < 1 :=
      by rwa [exclMaxTvDist_eq_sup', hx₀] at hlt
    have hsq := tvDistVec_sq_div_one_sub_le_l2DivVec_sq
      (isProbDist_exclTransition (G n) hρ0.le hρ1.le hs x₀)
      (isProbDist_bernoulliProdDist hρ0.le hρ1.le) (bernoulliProdDist_pos hρ0 hρ1) hlt_x
    rw [exclMaxTvDist_eq_sup', hx₀]
    refine (Real.sqrt_le_sqrt hsq).trans ?_
    rw [Real.sqrt_sq (l2DivVec_nonneg _ _), exclMaxL2Div_def]
    exact Finset.le_sup'
      (fun y : V n → Bool ↦ l2DivVec (exclTransition (G n) (ρ n) s y)
        (bernoulliProdDist (V n) (ρ n))) (Finset.mem_univ x₀)
  · intro ε hε
    have hsurv := tendsto_survivalNormSq_upper_scale G hconn hbdy hcard hε
    have hub_lim : Tendsto (fun n ↦ √(Real.exp ((G n).survivalNormSq
        ((1 + ε) * (Real.log (Fintype.card (V n) : ℝ) / (2 * (G n).spectralParam))) / δ) - 1))
        atTop (𝓝 0) := by
      have hdiv : Tendsto (fun n ↦ (G n).survivalNormSq
          ((1 + ε) * (Real.log (Fintype.card (V n) : ℝ) / (2 * (G n).spectralParam))) / δ)
          atTop (𝓝 0) := by simpa only [zero_div] using hsurv.div_const δ
      have hexp : Tendsto (fun n ↦ Real.exp ((G n).survivalNormSq
          ((1 + ε) * (Real.log (Fintype.card (V n) : ℝ) / (2 * (G n).spectralParam))) / δ) - 1)
          atTop (𝓝 0) := by simpa using ((Real.continuous_exp.tendsto 0).comp hdiv).sub_const 1
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hexp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_lim
      (Eventually.of_forall fun n ↦ exclMaxL2Div_nonneg (G n) (ρ n) _) ?_
    filter_upwards [htv_cut.eventually_pos, hδ] with n htn ⟨hlo, hhi⟩
    have hρ0 : 0 < ρ n := hδ_pos.trans_le hlo
    have hρ1 : ρ n < 1 := by linarith
    have hrs : δ ≤ rhoStar (ρ n) := le_min hlo (by linarith)
    have hs0 : 0 ≤ (1 + ε) * (Real.log (Fintype.card (V n) : ℝ) / (2 * (G n).spectralParam)) :=
      mul_nonneg (by positivity) htn.le
    refine (exclMaxL2Div_le (G n) hρ0 hρ1 hs0).trans (Real.sqrt_le_sqrt (sub_le_sub_right
      (Real.exp_le_exp.mpr ?_) 1))
    exact div_le_div_of_nonneg_left ((G n).survivalNormSq_nonneg _) hδ_pos hrs

/-- **$L^2(\pi)$ mixing-time asymptotics under Perron delocalization**: for every `ε > 0`,
`exclL2MixTime (G n) (ρ n) ε / (log |V_n| / (2 λ_n)) → 1`. -/
theorem tendsto_exclL2MixTime_div_of_isPerronDelocalized {V : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] (G : ∀ n, ReservoirNetwork (V n))
    (hconn : ∀ᶠ n in atTop, (G n).IsConnected)
    (hbdy : ∀ᶠ n in atTop, (G n).HasNonemptyBoundary)
    (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (hdeloc : IsPerronDelocalized G)
    {ρ : ℕ → ℝ} (hρ : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ ≤ ρ n ∧ ρ n ≤ 1 - δ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ exclL2MixTime (G n) (ρ n) ε /
      (Real.log (Fintype.card (V n) : ℝ) / (2 * (G n).spectralParam))) atTop (𝓝 1) := by
  have hc := hasUnboundedContinuousCutoff_exclMaxL2Div_of_isPerronDelocalized G hconn hbdy hcard
    hdeloc hρ
  obtain ⟨δ, hδ_pos, hδ⟩ := hρ
  have hd_anti : ∀ᶠ n in atTop, AntitoneOn (exclMaxL2Div (G n) (ρ n)) (Set.Ici 0) := by
    filter_upwards [hδ] with n ⟨hlo, hhi⟩
    exact antitoneOn_exclMaxL2Div (G n) (hδ_pos.trans_le hlo) (by linarith)
  simp_rw [exclL2MixTime_def]
  exact hc.tendsto_contProfileMixingTime_div hd_anti hε

/-- **Relative-entropy (`d_KL`) cutoff under Perron delocalization** at scale `log |V_n| / (2 λ_n)`.
-/
theorem hasUnboundedContinuousCutoff_exclMaxKlDiv_of_isPerronDelocalized {V : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] (G : ∀ n, ReservoirNetwork (V n))
    (hconn : ∀ᶠ n in atTop, (G n).IsConnected)
    (hbdy : ∀ᶠ n in atTop, (G n).HasNonemptyBoundary)
    (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (hdeloc : IsPerronDelocalized G)
    {ρ : ℕ → ℝ} (hρ : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ ≤ ρ n ∧ ρ n ≤ 1 - δ) :
    HasUnboundedContinuousCutoff (fun n ↦ exclMaxKlDiv (G n) (ρ n))
      (fun n ↦ Real.log (Fintype.card (V n) : ℝ) / (2 * (G n).spectralParam)) := by
  have htv_cut := hasContinuousCutoff_exclMaxTvDist_of_isPerronDelocalized G hconn hbdy hcard
    hdeloc hρ
  have hl2_cut := hasUnboundedContinuousCutoff_exclMaxL2Div_of_isPerronDelocalized G hconn hbdy
    hcard hdeloc hρ
  obtain ⟨δ, hδ_pos, hδ⟩ := hρ
  refine htv_cut.hasUnboundedContinuousCutoff_of_lt_one ?_
    tendsto_neg_log_one_sub_sq_nhdsWithin_one ?_ ?_
  · filter_upwards [hδ] with n ⟨hlo, hhi⟩ s hs
    exact exclMaxTvDist_lt_one (G n) (hδ_pos.trans_le hlo) (by linarith) hs.le
  · filter_upwards [hδ] with n ⟨hlo, hhi⟩ s hs hlt
    have hρ0 : 0 < ρ n := hδ_pos.trans_le hlo
    have hρ1 : ρ n < 1 := by linarith
    obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun x : V n → Bool ↦ tvDistVec (exclTransition (G n) (ρ n) s x)
        (bernoulliProdDist (V n) (ρ n)))
    have hlt_x : tvDistVec (exclTransition (G n) (ρ n) s x₀) (bernoulliProdDist (V n) (ρ n)) < 1 :=
      by rwa [exclMaxTvDist_eq_sup', hx₀] at hlt
    have hbh := neg_log_one_sub_tvDistVec_sq_le_klDivVec
      (isProbDist_exclTransition (G n) hρ0.le hρ1.le hs x₀)
      (isProbDist_bernoulliProdDist hρ0.le hρ1.le) (bernoulliProdDist_pos hρ0 hρ1) hlt_x
    rw [exclMaxTvDist_eq_sup', hx₀, exclMaxKlDiv_def]
    exact hbh.trans (Finset.le_sup'
      (fun y : V n → Bool ↦ klDivVec (exclTransition (G n) (ρ n) s y)
        (bernoulliProdDist (V n) (ρ n))) (Finset.mem_univ x₀))
  · intro ε hε
    have hl2_sq : Tendsto (fun n ↦ exclMaxL2Div (G n) (ρ n)
        ((1 + ε) * (Real.log (Fintype.card (V n) : ℝ) / (2 * (G n).spectralParam))) ^ 2)
        atTop (𝓝 0) := by simpa using (hl2_cut.tendsto_upper hε).pow 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl2_sq ?_ ?_
    · filter_upwards [htv_cut.eventually_pos, hδ] with n htn ⟨hlo, hhi⟩
      exact exclMaxKlDiv_nonneg (G n) (hδ_pos.trans_le hlo) (by linarith)
        (mul_nonneg (by positivity) htn.le)
    · filter_upwards [htv_cut.eventually_pos, hδ] with n htn ⟨hlo, hhi⟩
      exact exclMaxKlDiv_le_exclMaxL2Div_sq (G n) (hδ_pos.trans_le hlo) (by linarith)
        (mul_nonneg (by positivity) htn.le)

/-- **Relative-entropy mixing-time asymptotics under Perron delocalization**: for every `ε > 0`,
`exclKlMixTime (G n) (ρ n) ε / (log |V_n| / (2 λ_n)) → 1`. -/
theorem tendsto_exclKlMixTime_div_of_isPerronDelocalized {V : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] (G : ∀ n, ReservoirNetwork (V n))
    (hconn : ∀ᶠ n in atTop, (G n).IsConnected)
    (hbdy : ∀ᶠ n in atTop, (G n).HasNonemptyBoundary)
    (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (hdeloc : IsPerronDelocalized G)
    {ρ : ℕ → ℝ} (hρ : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ ≤ ρ n ∧ ρ n ≤ 1 - δ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ exclKlMixTime (G n) (ρ n) ε /
      (Real.log (Fintype.card (V n) : ℝ) / (2 * (G n).spectralParam))) atTop (𝓝 1) := by
  have hc := hasUnboundedContinuousCutoff_exclMaxKlDiv_of_isPerronDelocalized G hconn hbdy hcard
    hdeloc hρ
  obtain ⟨δ, hδ_pos, hδ⟩ := hρ
  have hd_anti : ∀ᶠ n in atTop, AntitoneOn (exclMaxKlDiv (G n) (ρ n)) (Set.Ici 0) := by
    filter_upwards [hδ] with n ⟨hlo, hhi⟩
    exact antitoneOn_exclMaxKlDiv (G n) (hδ_pos.trans_le hlo) (by linarith)
  simp_rw [exclKlMixTime_def]
  exact hc.tendsto_contProfileMixingTime_div hd_anti hε

/-- **Separation-distance cutoff under Perron delocalization at twice the TV scale
`log |V_n| / λ_n`** (Corollary 8, without the factor `2` in the denominator). -/
theorem hasContinuousCutoff_exclMaxSepDist_of_isPerronDelocalized {V : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] (G : ∀ n, ReservoirNetwork (V n))
    (hconn : ∀ᶠ n in atTop, (G n).IsConnected)
    (hbdy : ∀ᶠ n in atTop, (G n).HasNonemptyBoundary)
    (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (hdeloc : IsPerronDelocalized G)
    {ρ : ℕ → ℝ} (hρ : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ ≤ ρ n ∧ ρ n ≤ 1 - δ) :
    HasContinuousCutoff (fun n ↦ exclMaxSepDist (G n) (ρ n))
      (fun n ↦ Real.log (Fintype.card (V n) : ℝ) / (G n).spectralParam) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := hρ
  have ht_pos : ∀ᶠ n in atTop, 0 < Real.log (Fintype.card (V n) : ℝ) / (G n).spectralParam := by
    filter_upwards [hconn, hbdy, hcard.eventually (eventually_ge_atTop 2)] with n hcn hbn hc2
    have hc_ge2 : (2 : ℝ) ≤ (Fintype.card (V n) : ℝ) := by exact_mod_cast hc2
    exact div_pos (Real.log_pos (by linarith)) ((G n).spectralParam_pos hcn hbn)
  refine ⟨ht_pos, fun ε hε ↦ ?_, fun ε hε0 hε1 ↦ ?_⟩
  · have hsurv := tendsto_survivalNormSq_upper_scale G hconn hbdy hcard hε
    have hub_lim : Tendsto (fun n ↦ Real.exp ((G n).survivalNormSq
        ((1 + ε) * (Real.log (Fintype.card (V n) : ℝ) / (2 * (G n).spectralParam))) / δ) - 1)
        atTop (𝓝 0) := by
      have hdiv : Tendsto (fun n ↦ (G n).survivalNormSq
          ((1 + ε) * (Real.log (Fintype.card (V n) : ℝ) / (2 * (G n).spectralParam))) / δ)
          atTop (𝓝 0) := by simpa only [zero_div] using hsurv.div_const δ
      simpa using ((Real.continuous_exp.tendsto 0).comp hdiv).sub_const 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_lim ?_ ?_
    · filter_upwards [ht_pos, hδ] with n htn ⟨hlo, hhi⟩
      exact exclMaxSepDist_nonneg (G n) (hδ_pos.trans_le hlo) (by linarith)
        (mul_nonneg (by positivity) htn.le)
    · filter_upwards [ht_pos, hδ] with n htn ⟨hlo, hhi⟩
      have hρ0 : 0 < ρ n := hδ_pos.trans_le hlo
      have hρ1 : ρ n < 1 := by linarith
      have hrs : δ ≤ rhoStar (ρ n) := le_min hlo (by linarith)
      have hs0 : 0 ≤ (1 + ε) * (Real.log (Fintype.card (V n) : ℝ) / (G n).spectralParam) :=
        mul_nonneg (by positivity) htn.le
      have hhalf : ((1 + ε) * (Real.log (Fintype.card (V n) : ℝ) / (G n).spectralParam)) / 2 =
          (1 + ε) * (Real.log (Fintype.card (V n) : ℝ) / (2 * (G n).spectralParam)) := by ring
      refine (exclMaxSepDist_le (G n) hρ0 hρ1 hs0).trans ?_
      rw [hhalf]
      exact sub_le_sub_right (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_left ((G n).survivalNormSq_nonneg _) hδ_pos hrs)) 1
  · have hsurv := tendsto_survivalNormSq_lower_scale G hconn hbdy hcard hdeloc hε0 hε1
    have hfrac : Tendsto (fun u : ℝ ↦ u / (1 + u)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun u : ℝ ↦ 1 - (1 + u)⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_atTop_add_const_left atTop (1 : ℝ) (tendsto_id (α := ℝ))).inv_tendsto_atTop)
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      have hden : 1 + u ≠ 0 := by linarith
      field_simp [hden]; ring
    have hlo_lim := hfrac.comp hsurv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds ?_ ?_
    · filter_upwards [ht_pos, hδ] with n htn ⟨hlo, hhi⟩
      have hρ0 : 0 < ρ n := hδ_pos.trans_le hlo
      have hρ1 : ρ n < 1 := by linarith
      have hs0 : 0 ≤ (1 - ε) * (Real.log (Fintype.card (V n) : ℝ) / (G n).spectralParam) :=
        mul_nonneg (sub_nonneg.mpr hε1.le) htn.le
      have hhalf : ((1 - ε) * (Real.log (Fintype.card (V n) : ℝ) / (G n).spectralParam)) / 2 =
          (1 - ε) * (Real.log (Fintype.card (V n) : ℝ) / (2 * (G n).spectralParam)) := by ring
      simpa only [Function.comp_def, ← hhalf] using exclMaxSepDist_ge (G n) hρ0 hρ1 hs0
    · filter_upwards [ht_pos, hδ] with n htn ⟨hlo, hhi⟩
      exact exclMaxSepDist_le_one (G n) (hδ_pos.trans_le hlo) (by linarith)
        (mul_nonneg (sub_nonneg.mpr hε1.le) htn.le)

/-- **Separation-distance mixing-time asymptotics under Perron delocalization**: for every
`ε ∈ (0, 1)`, `exclSepMixTime (G n) (ρ n) ε / (log |V_n| / λ_n) → 1`. -/
theorem tendsto_exclSepMixTime_div_of_isPerronDelocalized {V : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] (G : ∀ n, ReservoirNetwork (V n))
    (hconn : ∀ᶠ n in atTop, (G n).IsConnected)
    (hbdy : ∀ᶠ n in atTop, (G n).HasNonemptyBoundary)
    (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (hdeloc : IsPerronDelocalized G)
    {ρ : ℕ → ℝ} (hρ : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ ≤ ρ n ∧ ρ n ≤ 1 - δ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n ↦ exclSepMixTime (G n) (ρ n) ε /
      (Real.log (Fintype.card (V n) : ℝ) / (G n).spectralParam)) atTop (𝓝 1) := by
  have hc := hasContinuousCutoff_exclMaxSepDist_of_isPerronDelocalized G hconn hbdy hcard
    hdeloc hρ
  obtain ⟨δ, hδ_pos, hδ⟩ := hρ
  have hd_anti : ∀ᶠ n in atTop, AntitoneOn (exclMaxSepDist (G n) (ρ n)) (Set.Ici 0) := by
    filter_upwards [hδ] with n ⟨hlo, hhi⟩
    exact antitoneOn_exclMaxSepDist (G n) (hδ_pos.trans_le hlo) (by linarith)
  simp_rw [exclSepMixTime_def]
  exact hc.tendsto_contProfileMixingTime_div hd_anti hε0 hε1

/-- **Supremum-norm (`L^\infty`) cutoff under Perron delocalization at twice the TV time
`log |V_n| / λ_n`** (Corollary 8). -/
theorem hasUnboundedContinuousCutoff_exclMaxLinfDiv_of_isPerronDelocalized {V : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] (G : ∀ n, ReservoirNetwork (V n))
    (hconn : ∀ᶠ n in atTop, (G n).IsConnected)
    (hbdy : ∀ᶠ n in atTop, (G n).HasNonemptyBoundary)
    (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (hdeloc : IsPerronDelocalized G)
    {ρ : ℕ → ℝ} (hρ : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ ≤ ρ n ∧ ρ n ≤ 1 - δ) :
    HasUnboundedContinuousCutoff (fun n ↦ exclMaxLinfDiv (G n) (ρ n))
      (fun n ↦ Real.log (Fintype.card (V n) : ℝ) / (G n).spectralParam) := by
  have hl2_cut := hasUnboundedContinuousCutoff_exclMaxL2Div_of_isPerronDelocalized G hconn hbdy
    hcard hdeloc hρ
  obtain ⟨δ, hδ_pos, hδ⟩ := hρ
  have ht_pos : ∀ᶠ n in atTop, 0 < Real.log (Fintype.card (V n) : ℝ) / (G n).spectralParam := by
    filter_upwards [hconn, hbdy, hcard.eventually (eventually_ge_atTop 2)] with n hcn hbn hc2
    have hc_ge2 : (2 : ℝ) ≤ (Fintype.card (V n) : ℝ) := by exact_mod_cast hc2
    exact div_pos (Real.log_pos (by linarith)) ((G n).spectralParam_pos hcn hbn)
  refine ⟨ht_pos, fun ε hε ↦ ?_, fun ε hε0 hε1 ↦ ?_⟩
  · have hsurv := tendsto_survivalNormSq_upper_scale G hconn hbdy hcard hε
    have hub_lim : Tendsto (fun n ↦ Real.exp ((G n).survivalNormSq
        ((1 + ε) * (Real.log (Fintype.card (V n) : ℝ) / (2 * (G n).spectralParam))) / δ) - 1)
        atTop (𝓝 0) := by
      have hdiv : Tendsto (fun n ↦ (G n).survivalNormSq
          ((1 + ε) * (Real.log (Fintype.card (V n) : ℝ) / (2 * (G n).spectralParam))) / δ)
          atTop (𝓝 0) := by simpa only [zero_div] using hsurv.div_const δ
      simpa using ((Real.continuous_exp.tendsto 0).comp hdiv).sub_const 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_lim
      (Eventually.of_forall fun n ↦ exclMaxLinfDiv_nonneg (G n) (ρ n) _) ?_
    filter_upwards [ht_pos, hδ] with n htn ⟨hlo, hhi⟩
    have hρ0 : 0 < ρ n := hδ_pos.trans_le hlo
    have hρ1 : ρ n < 1 := by linarith
    have hrs : δ ≤ rhoStar (ρ n) := le_min hlo (by linarith)
    have hs0 : 0 ≤ (1 + ε) * (Real.log (Fintype.card (V n) : ℝ) / (G n).spectralParam) :=
      mul_nonneg (by positivity) htn.le
    have hhalf : ((1 + ε) * (Real.log (Fintype.card (V n) : ℝ) / (G n).spectralParam)) / 2 =
        (1 + ε) * (Real.log (Fintype.card (V n) : ℝ) / (2 * (G n).spectralParam)) := by ring
    refine (exclMaxLinfDiv_le (G n) hρ0 hρ1 hs0).trans ?_
    rw [hhalf]
    exact sub_le_sub_right (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_left ((G n).survivalNormSq_nonneg _) hδ_pos hrs)) 1
  · have hl2_lo := hl2_cut.tendsto_lower hε0 hε1
    have hl2_sq_top : Tendsto (fun n ↦ exclMaxL2Div (G n) (ρ n)
        ((1 - ε) * (Real.log (Fintype.card (V n) : ℝ) / (2 * (G n).spectralParam))) ^ 2)
        atTop atTop :=
      (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hl2_lo
    refine Filter.tendsto_atTop_mono' atTop ?_ hl2_sq_top
    filter_upwards [ht_pos, hδ] with n _ ⟨hlo, hhi⟩
    have hρ0 : 0 < ρ n := hδ_pos.trans_le hlo
    have hρ1 : ρ n < 1 := by linarith
    have hrev := isReversibleGenerator_exclGenerator (G n) hρ0.le hρ1.le
    have hπ_pos := bernoulliProdDist_pos (V := V n) hρ0 hρ1
    set u := (1 - ε) * (Real.log (Fintype.card (V n) : ℝ) / (2 * (G n).spectralParam))
    obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun x : V n → Bool ↦ l2DivVec (exclTransition (G n) (ρ n) u x)
        (bernoulliProdDist (V n) (ρ n)))
    have h2u : 2 * u = (1 - ε) * (Real.log (Fintype.card (V n) : ℝ) / (G n).spectralParam) := by
      dsimp only [u]; ring
    have hdiag := Matrix.exp_two_mul_smul_diag_div_sub_one hrev hπ_pos u x₀
    change exclMaxL2Div (G n) (ρ n) u ^ 2 ≤ _
    rw [exclMaxL2Div_def, hx₀, exclTransition_def, exclSemigroup_def, ← hdiag, h2u]
    have habs : NormedSpace.exp (((1 - ε) * (Real.log (Fintype.card (V n) : ℝ) /
          (G n).spectralParam)) • exclGenerator (G n) (ρ n)) x₀ x₀ /
        bernoulliProdDist (V n) (ρ n) x₀ - 1 ≤
        linfDivVec (exclTransition (G n) (ρ n)
          ((1 - ε) * (Real.log (Fintype.card (V n) : ℝ) / (G n).spectralParam)) x₀)
          (bernoulliProdDist (V n) (ρ n)) := by
      refine (le_abs_self _).trans ?_
      simpa only [exclTransition_def, exclSemigroup_def] using
        le_linfDivVec (exclTransition (G n) (ρ n)
          ((1 - ε) * (Real.log (Fintype.card (V n) : ℝ) / (G n).spectralParam)) x₀)
          (bernoulliProdDist (V n) (ρ n)) x₀
    rw [exclMaxLinfDiv_def]
    exact habs.trans (Finset.le_sup'
      (fun y : V n → Bool ↦ linfDivVec (exclTransition (G n) (ρ n)
        ((1 - ε) * (Real.log (Fintype.card (V n) : ℝ) / (G n).spectralParam)) y)
        (bernoulliProdDist (V n) (ρ n))) (Finset.mem_univ x₀))

/-- **Supremum-norm mixing-time asymptotics under Perron delocalization**: for every `ε > 0`,
`exclLinfMixTime (G n) (ρ n) ε / (log |V_n| / λ_n) → 1`. -/
theorem tendsto_exclLinfMixTime_div_of_isPerronDelocalized {V : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] (G : ∀ n, ReservoirNetwork (V n))
    (hconn : ∀ᶠ n in atTop, (G n).IsConnected)
    (hbdy : ∀ᶠ n in atTop, (G n).HasNonemptyBoundary)
    (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (hdeloc : IsPerronDelocalized G)
    {ρ : ℕ → ℝ} (hρ : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ ≤ ρ n ∧ ρ n ≤ 1 - δ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ exclLinfMixTime (G n) (ρ n) ε /
      (Real.log (Fintype.card (V n) : ℝ) / (G n).spectralParam)) atTop (𝓝 1) := by
  have hc := hasUnboundedContinuousCutoff_exclMaxLinfDiv_of_isPerronDelocalized G hconn hbdy hcard
    hdeloc hρ
  obtain ⟨δ, hδ_pos, hδ⟩ := hρ
  have hd_anti : ∀ᶠ n in atTop, AntitoneOn (exclMaxLinfDiv (G n) (ρ n)) (Set.Ici 0) := by
    filter_upwards [hδ] with n ⟨hlo, hhi⟩
    exact antitoneOn_exclMaxLinfDiv (G n) (hδ_pos.trans_le hlo) (by linarith)
  simp_rw [exclLinfMixTime_def]
  exact hc.tendsto_contProfileMixingTime_div hd_anti hε

end StrongerMetricCutoff

end

end Papers.arxiv_2201_03463
