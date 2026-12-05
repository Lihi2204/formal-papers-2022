module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tolson Bell, Alan Frieze, "Rainbow powers
   of a Hamilton cycle in G n,p", arXiv:2210.08534v2, https://arxiv.org/abs/2210.08534v2, DOI:
   https://doi.org/10.1002/jgt.23054. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_08534.StageThreeChebyshev

import PaperLib.Combinatorics.BlockDesign.TDesign
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Main Rainbow Threshold Theorem and Non-Vacuity Witness

Main rainbow hypergraph threshold theorem `theorem_power` (`Theorem \ref{power}`) combining Stages
1–3, together with a joint intended-domain non-vacuity witness on `Fin N` for Bell and Frieze
(`arXiv:2210.08534`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2210.08534».theorem_power`: `Theorem \ref{power}` (`arXiv:2210.08534`).
- `Papers.«arxiv-2210.08534».exists_theorem_power_witness`: joint non-vacuity witness instantiating
  all hypotheses of `theorem_power` on `(Finset.univ : Finset (Fin N)).powersetCard r`.

## Source correspondence
Theorem 3 (`\label{power}`, lines 281–286) and Section 2.3 (`\label{fin}`, lines 409–420) of
`main.tex` (`arXiv:2210.08534v2`).
-/

public section

namespace Papers.arxiv_2210_08534

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### 1. Main Rainbow Threshold Theorem (`Theorem \ref{power}`) -/

section MainTheorem

private lemma exp_growth_threshold {A B : ℝ} {ω : ℕ} (hA : 0 < A) (hB : 0 < B) :
    ∃ r₁ : ℕ, ∀ {r : ℕ} {κ : ℝ},
      r₁ ≤ r → 2 * Real.exp 1 ≤ κ →
      (κ / A) ^ ω * B ≤ (κ / Real.exp 1) ^ r := by
  let C_const : ℝ := (Real.exp 1 / A) ^ ω * B
  have hC_pos : 0 < C_const := by positivity
  let d : ℕ := Nat.ceil (Real.log (max 1 C_const) / Real.log 2)
  refine ⟨ω + d, fun {r κ} hr hκ ↦ ?_⟩
  have hκ_pos : 0 < κ := lt_of_lt_of_le (by positivity) hκ
  have hke_ge2 : 2 ≤ κ / Real.exp 1 := (le_div_iff₀ (Real.exp_pos 1)).mpr (by linarith)
  have hke_ge1 : 1 ≤ κ / Real.exp 1 := by linarith
  have h2d : max 1 C_const ≤ (2 : ℝ) ^ d := by
    rw [show (2 : ℝ) ^ d = Real.exp ((d : ℝ) * Real.log 2) by
      conv_lhs => rw [← Real.exp_log zero_lt_two, ← Real.exp_nat_mul]]
    rw [← Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 C_const))]
    refine Real.exp_le_exp.mpr ?_
    have hd_ge : Real.log (max 1 C_const) / Real.log 2 ≤ (d : ℝ) := Nat.le_ceil _
    exact (div_le_iff₀ (Real.log_pos one_lt_two)).mp hd_ge
  have hCd : C_const ≤ (κ / Real.exp 1) ^ d :=
    ((le_max_right 1 C_const).trans h2d).trans (pow_le_pow_left₀ zero_le_two hke_ge2 d)
  calc (κ / A) ^ ω * B
      = (κ / Real.exp 1) ^ ω * C_const := by
        dsimp only [C_const]
        have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
        have hA_ne : A ≠ 0 := hA.ne'
        rw [show κ / A = (κ / Real.exp 1) * (Real.exp 1 / A) by field_simp, mul_pow, mul_assoc]
    _ ≤ (κ / Real.exp 1) ^ ω * (κ / Real.exp 1) ^ d :=
        mul_le_mul_of_nonneg_left hCd (by positivity)
    _ = (κ / Real.exp 1) ^ (ω + d) := (pow_add _ _ _).symm
    _ ≤ (κ / Real.exp 1) ^ r := pow_le_pow_right₀ hke_ge1 hr

/-- Rainbow hypergraph threshold theorem: for any `ε, ε₁, α > 0` and any `K₀ : ℝ`, there exist
`C > 0`, `r₀ : ℕ`, and `κ₀ ≥ 1` such that for every finite ground type `X` and every `r`-uniform,
`κ`-spread, edge-transitive hypergraph `ℋ` on `X` satisfying `ConditionP1 ℋ r κ α K₀` with
`r ≥ r₀`, `κ ≥ κ₀`, `q ≥ (1 + ε₁) r`, and `C |X| / κ ≤ m ≤ |X|`, a uniform random `q`-coloring of
`X` and an independent uniform random `m`-subset `W ⊆ X` contain a rainbow hyperedge `A ∈ ℋ`
inside `W` with probability at least `1 - ε`. -/
theorem theorem_power.{u} {ε ε₁ α K₀ : ℝ}
    (hε : 0 < ε) (hε₁ : 0 < ε₁) (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∃ r₀ : ℕ, ∃ κ₀ : ℝ, 1 ≤ κ₀ ∧
      ∀ {X : Type u} [Fintype X] [DecidableEq X] {r q m : ℕ} {κ : ℝ}
        {ℋ : Finset (Finset X)},
        r₀ ≤ r → κ₀ ≤ κ → (1 + ε₁) * (r : ℝ) ≤ (q : ℝ) →
        C * (Fintype.card X : ℝ) / κ ≤ (m : ℝ) → m ≤ Fintype.card X →
        (ℋ : Set (Finset X)).Sized r → ℋ.IsRSpread κ →
        IsEdgeTransitive ℋ → ConditionP1 ℋ r κ α K₀ →
        (jointSampleMeasure X q m).real
          {p : (X → Fin q) × Finset X | ∃ A ∈ ℋ, A ⊆ p.2 ∧ IsRainbow p.1 A} ≥ 1 - ε := by
  by_cases hK₀_nn : 0 ≤ K₀
  · let ε' : ℝ := min ε (1 / 2)
    have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
    have hε'_le_ε : ε' ≤ ε := min_le_left _ _
    let M : ℝ := (Nat.ceil (32 / ε') : ℝ)
    have hM_ge1 : 1 ≤ M := by
      have h32 : (1 : ℝ) ≤ 32 / ε' := by
        rw [le_div_iff₀ hε'_pos]; linarith [min_le_right ε (1 / 2)]
      exact h32.trans (Nat.le_ceil _)
    obtain ⟨r₁, κ₁, hκ₁, hStage1⟩ := coloringMeasure_real_goodColoring_ge.{u} hε'_pos hα hK₀_nn
    obtain ⟨c₀, ⟨hc₀_pos, hc₀_lt1⟩, C₀, hC₀_pos, κ₂, hκ₂, hStage2⟩ :=
      lemma_clt2020a_wellBehaved.{u} hα hK₀_nn hM_ge1
    let ω : ℕ := max 1 (Nat.ceil (Real.log (ε' / 8) / Real.log c₀))
    have hω_ge1 : 1 ≤ ω := le_max_left _ _
    have hc₀_pow_le : c₀ ^ ω ≤ ε' / 8 := by
      have hlogc₀ : Real.log c₀ < 0 := Real.log_neg hc₀_pos hc₀_lt1
      have hω_ge : Real.log (ε' / 8) / Real.log c₀ ≤ (ω : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
      have hmul : (ω : ℝ) * Real.log c₀ ≤ Real.log (ε' / 8) := by
        have := (div_le_iff_of_neg hlogc₀).mp hω_ge
        linarith
      rw [← Real.exp_log (pow_pos hc₀_pos ω), Real.log_pow,
        ← Real.exp_log (by positivity : 0 < ε' / 8)]
      exact Real.exp_le_exp.mpr hmul
    let δ : ℝ := ε' / 8
    have hδ_pos : 0 < δ := by positivity
    let L : ℝ := max 1 (max K₀ (Real.exp (Real.log 2 / α)))
    let K₂ : ℝ := 4 * Real.exp 1 * L
    let C₁ : ℝ := max 1 (32 * M / δ * K₂)
    have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hK₂_pos : 0 < K₂ := by positivity
    have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    obtain ⟨r₂, hr₂_growth⟩ := exp_growth_threshold (ω := ω) hC₁_pos (by positivity : 0 < 8 / δ)
    let C_req : ℝ := max (8 / ε') (max C₀ C₁)
    have hC_req_pos : 0 < C_req := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    let C : ℝ := 6 * C_req
    have hC_pos : 0 < C := by positivity
    let r₀ : ℕ := max 1 (max r₁ (max r₂ (Nat.ceil (1 / ε₁))))
    let κ₀ : ℝ := max κ₁ (max κ₂ (max (2 * Real.exp 1) (max 1 (2 * K₂))))
    have hκ₀_ge1 : 1 ≤ κ₀ := hκ₁.trans (le_max_left _ _)
    refine ⟨C, hC_pos, r₀, κ₀, hκ₀_ge1,
      fun {X} _ _ {r q m κ ℋ} hr hκ hqr hm_ge hm_le hsz hspread htrans hp1 ↦ ?_⟩
    classical
    obtain ⟨hκ_pos, ⟨A₀, hA₀⟩, -⟩ := Finset.isRSpread_iff.mp hspread
    have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
    have hr_r1 : r₁ ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
    have hr_r2 : r₂ ≤ r :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hr))
    have hr_ε1 : Nat.ceil (1 / ε₁) ≤ r :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hr))
    have hε1r_ge1 : 1 ≤ ε₁ * (r : ℝ) := by
      have hceil : 1 / ε₁ ≤ (r : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hr_ε1)
      have := (div_le_iff₀ hε₁).mp hceil
      linarith
    have hrq : r ≤ q := by
      have hr_lt_q : (r : ℝ) + 1 ≤ (q : ℝ) := by linarith
      exact_mod_cast (by linarith : (r : ℝ) ≤ (q : ℝ))
    have hq_pos : 0 < q := lt_of_lt_of_le hr1 hrq
    have hκ_1 : κ₁ ≤ κ := (le_max_left _ _).trans hκ
    have hκ_2 : κ₂ ≤ κ := (le_max_left _ _).trans ((le_max_right _ _).trans hκ)
    have hκ_2e : 2 * Real.exp 1 ≤ κ :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hκ))
    have hκ_stage3 : max 1 (2 * K₂) ≤ κ :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hκ))
    have hX_ge_κ : κ ≤ (Fintype.card X : ℝ) := le_card_of_isRSpread_sized hspread hsz hr1
    have hX_pos_nat : 0 < Fintype.card X := by
      have : (0 : ℝ) < (Fintype.card X : ℝ) := lt_of_lt_of_le hκ_pos hX_ge_κ
      exact_mod_cast this
    let m₀ : ℕ := m / 3
    have h3m₀_le : 3 * m₀ ≤ m := Nat.mul_div_le m 3
    have hm₀_le_X : m₀ ≤ Fintype.card X := (Nat.div_le_self m 3).trans hm_le
    have hm_ge_6 : 6 ≤ (m : ℝ) := by
      have h1 : 1 ≤ (Fintype.card X : ℝ) / κ := (le_div_iff₀ hκ_pos).mpr (by linarith)
      have hC6 : (6 : ℝ) ≤ C := by
        dsimp only [C]
        have : (1 : ℝ) ≤ C_req := by
          have : (1 : ℝ) ≤ 8 / ε' := by
            rw [le_div_iff₀ hε'_pos]; linarith [min_le_right ε (1 / 2)]
          exact this.trans (le_max_left _ _)
        linarith
      calc (6 : ℝ) = 6 * 1 := (mul_one 6).symm
        _ ≤ C * ((Fintype.card X : ℝ) / κ) := mul_le_mul hC6 h1 zero_le_one hC_pos.le
        _ = C * (Fintype.card X : ℝ) / κ := (mul_div_assoc _ _ _).symm
        _ ≤ (m : ℝ) := hm_ge
    have hm_nat_ge6 : 6 ≤ m := by exact_mod_cast hm_ge_6
    have hm₀_ge1 : 1 ≤ m₀ := by dsimp [m₀]; omega
    have hm₀_real_ge : C_req * (Fintype.card X : ℝ) / κ ≤ (m₀ : ℝ) := by
      have hdiv_nat : m - 2 ≤ 3 * m₀ := by dsimp [m₀]; omega
      have hdiv_R : (m : ℝ) - 2 ≤ 3 * (m₀ : ℝ) := by
        have : ((m - 2 : ℕ) : ℝ) ≤ ((3 * m₀ : ℕ) : ℝ) := Nat.cast_le.mpr hdiv_nat
        rw [Nat.cast_sub (by omega : 2 ≤ m)] at this
        simpa using this
      calc C_req * (Fintype.card X : ℝ) / κ
          = (C * (Fintype.card X : ℝ) / κ) / 6 := by dsimp [C]; ring
        _ ≤ (m : ℝ) / 6 := div_le_div_of_nonneg_right hm_ge (by norm_num)
        _ ≤ (m₀ : ℝ) := by linarith
    have hm₀_ge_8ε : 8 / ε' ≤ (m₀ : ℝ) := by
      have h1 : 1 ≤ (Fintype.card X : ℝ) / κ := (le_div_iff₀ hκ_pos).mpr (by linarith)
      calc 8 / ε' = (8 / ε') * 1 := (mul_one _).symm
        _ ≤ C_req * ((Fintype.card X : ℝ) / κ) :=
            mul_le_mul (le_max_left _ _) h1 zero_le_one hC_req_pos.le
        _ = C_req * (Fintype.card X : ℝ) / κ := (mul_div_assoc _ _ _).symm
        _ ≤ (m₀ : ℝ) := hm₀_real_ge
    have hinv_m₀_le : 1 / (m₀ : ℝ) ≤ ε' / 8 := by
      have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := by positivity
      rw [div_le_iff₀ hm₀_pos]
      have := (div_le_iff₀ hε'_pos).mp hm₀_ge_8ε
      linarith
    have hm₀_ge_C₀ : C₀ * (Fintype.card X : ℝ) / κ ≤ (m₀ : ℝ) :=
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
          (Nat.cast_nonneg _)) hκ_pos.le).trans hm₀_real_ge
    have hm₀_ge_C₁ : C₁ * (Fintype.card X : ℝ) / κ ≤ (m₀ : ℝ) :=
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
          (Nat.cast_nonneg _)) hκ_pos.le).trans hm₀_real_ge
    let p₁ : unitInterval := ⟨(m₀ : ℝ) / (Fintype.card X : ℝ),
      ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
       (div_le_one (Nat.cast_pos.mpr hX_pos_nat)).mpr (Nat.cast_le.mpr hm₀_le_X)⟩⟩
    let GoodC : Set (X → Fin q) := {c |
      |((rainbowEdges ℋ c).card : ℝ) -
          (ℋ.card : ℝ) * ((q.descFactorial r : ℝ) / (q : ℝ) ^ r)| ≤
        (1 / 4 : ℝ) * ((ℋ.card : ℝ) * ((q.descFactorial r : ℝ) / (q : ℝ) ^ r)) ∧
      ((rainbowEdges ℋ c \ wellBehavedRainbowEdges ℋ c r κ α K₀ M).card : ℝ) ≤
        (1 / 4 : ℝ) * ((ℋ.card : ℝ) * ((q.descFactorial r : ℝ) / (q : ℝ) ^ r)) ∧
      (1 / 2 : ℝ) * ((ℋ.card : ℝ) * ((q.descFactorial r : ℝ) / (q : ℝ) ^ r)) ≤
        ((wellBehavedRainbowEdges ℋ c r κ α K₀ M).card : ℝ)}
    have hGoodC_prob : (coloringMeasure X q).real GoodC ≥ 1 - ε' / 2 :=
      hStage1 hr_r1 hκ_1 hrq hsz hspread htrans hp1
    let ℱ (c : X → Fin q) : Set (Finset X) := {W : Finset X | ∃ A ∈ rainbowEdges ℋ c, A ⊆ W}
    have hℱ_up (c : X → Fin q) : ∀ ⦃W₁ W₂ : Finset X⦄, W₁ ⊆ W₂ → W₁ ∈ ℱ c → W₂ ∈ ℱ c :=
      fun _ _ hsub ⟨A, hA, hAW⟩ ↦ ⟨A, hA, hAW.trans hsub⟩
    have hcond_good : ∀ c ∈ GoodC,
        (subsetCardMeasure X m).real (ℱ c) ≥ 1 - 3 * ε' / 8 := fun c hc ↦ by
      have hwb : (1 / 2 : ℝ) * ((ℋ.card : ℝ) * ((q.descFactorial r : ℝ) / (q : ℝ) ^ r)) ≤
          ((wellBehavedRainbowEdges ℋ c r κ α K₀ M).card : ℝ) := hc.2.2
      let SuccW₀ : Set (Finset X) :=
        {W₀ : Finset X | IsSuccessSample (wellBehavedRainbowEdges ℋ c r κ α K₀ M) ω W₀}
      have hSuccW₀_prob : (subsetCardMeasure X m₀).real SuccW₀ ≥ 1 - ε' / 8 := by
        have hs2 := hStage2 (m := m₀) (ω := ω) hr1 hκ_2 hrq hm₀_ge_C₀ hm₀_le_X hsz hspread hp1 hwb
        linarith [hc₀_pow_le]
      have hcoupling := integral_subsetCardMeasure_setBernoulli_le hm₀_ge1 h3m₀_le hm_le p₁ rfl
        (hℱ_up c)
      let berProb (W₀ : Finset X) : ℝ :=
        setBer(((univ \ W₀ : Finset X) : Set X), p₁).real
          {W₁ : Set X | W₁ ⊆ ((univ \ W₀ : Finset X) : Set X) ∧
            ∃ W₁f : Finset X, (W₁f : Set X) = W₁ ∧ W₀ ∪ W₁f ∈ ℱ c}
      have hcoupling' : ∫ W₀, berProb W₀ ∂(subsetCardMeasure X m₀) ≤
          (subsetCardMeasure X m).real (ℱ c) + 1 / (m₀ : ℝ) := hcoupling
      have hber_good : ∀ W₀ ∈ SuccW₀, 1 - δ ≤ berProb W₀ := fun W₀ hW₀ ↦
        stageThree_setBernoulli_ge hδ_pos hα hK₀_nn hM_ge1 hr1 hω_ge1 hrq
          hκ_stage3 hm₀_ge_C₁ (hr₂_growth hr_r2 hκ_2e) hsz hspread hwb hW₀ p₁ rfl
      have hpw_lb : ∀ W₀ : Finset X,
          (1 - δ) * SuccW₀.indicator (1 : Finset X → ℝ) W₀ ≤ berProb W₀ := fun W₀ ↦ by
        by_cases hW₀ : W₀ ∈ SuccW₀
        · simp [Set.indicator_of_mem hW₀, hber_good W₀ hW₀]
        · rw [Set.indicator_of_notMem hW₀, mul_zero]; exact measureReal_nonneg
      have hint_lb : (1 - δ) * (subsetCardMeasure X m₀).real SuccW₀ ≤
          ∫ W₀, berProb W₀ ∂(subsetCardMeasure X m₀) := by
        have := isProbabilityMeasure_subsetCardMeasure X hm₀_le_X
        calc (1 - δ) * (subsetCardMeasure X m₀).real SuccW₀
            = ∫ W₀, (1 - δ) * SuccW₀.indicator (1 : Finset X → ℝ) W₀
                ∂(subsetCardMeasure X m₀) := by
              rw [integral_const_mul, integral_indicator_one MeasurableSet.of_discrete]
          _ ≤ ∫ W₀, berProb W₀ ∂(subsetCardMeasure X m₀) :=
              integral_mono Integrable.of_finite Integrable.of_finite hpw_lb
      have hprod_lb : 1 - δ - ε' / 8 ≤ (1 - δ) * (subsetCardMeasure X m₀).real SuccW₀ := by
        have h1δ_nn : 0 ≤ 1 - δ := by dsimp [δ]; linarith [min_le_right ε (1 / 2)]
        have h1δ_le1 : 1 - δ ≤ 1 := by dsimp [δ]; linarith
        nlinarith [hSuccW₀_prob]
      have hint_lb' : (1 - ε' / 8) * (subsetCardMeasure X m₀).real SuccW₀ ≤
          ∫ W₀, berProb W₀ ∂(subsetCardMeasure X m₀) := hint_lb
      dsimp only [δ] at hprod_lb
      linarith [hcoupling', hint_lb', hprod_lb, hinv_m₀_le]
    have := isProbabilityMeasure_coloringMeasure X hq_pos
    have := isProbabilityMeasure_subsetCardMeasure X hm_le
    let Target : Set ((X → Fin q) × Finset X) :=
      {p | ∃ A ∈ ℋ, A ⊆ p.2 ∧ IsRainbow p.1 A}
    have hTarget_eq : (jointSampleMeasure X q m).real Target =
        ∫ c, (subsetCardMeasure X m).real (ℱ c) ∂(coloringMeasure X q) := by
      rw [jointSampleMeasure_def, ← integral_indicator_one MeasurableSet.of_discrete,
        integral_prod _ Integrable.of_finite]
      refine integral_congr_ae (Filter.Eventually.of_forall fun c ↦ ?_)
      have hsec : (fun W : Finset X ↦ Target.indicator 1 (c, W)) =
          (ℱ c).indicator (1 : Finset X → ℝ) := by
        ext W
        by_cases hW : W ∈ ℱ c
        · rcases hW with ⟨A, hAr, hAW⟩
          obtain ⟨hAℋ, hRain⟩ := mem_rainbowEdges_iff.mp hAr
          have hpT : (c, W) ∈ Target := ⟨A, hAℋ, hAW, hRain⟩
          have hW' : W ∈ ℱ c := ⟨A, hAr, hAW⟩
          simp [Set.indicator_of_mem hpT, Set.indicator_of_mem hW']
        · have hpT : (c, W) ∉ Target := fun hp ↦ by
            rcases hp with ⟨A, hAℋ, hAW, hRain⟩
            exact hW ⟨A, mem_rainbowEdges_iff.mpr ⟨hAℋ, hRain⟩, hAW⟩
          simp [Set.indicator_of_notMem hpT, Set.indicator_of_notMem hW]
      dsimp only
      rw [hsec, integral_indicator_one MeasurableSet.of_discrete]
    have hTarget_lb : (1 - 3 * ε' / 8) * (coloringMeasure X q).real GoodC ≤
        (jointSampleMeasure X q m).real Target := by
      rw [hTarget_eq]
      calc (1 - 3 * ε' / 8) * (coloringMeasure X q).real GoodC
          = ∫ c, (1 - 3 * ε' / 8) * GoodC.indicator (1 : (X → Fin q) → ℝ) c
              ∂(coloringMeasure X q) := by
            rw [integral_const_mul, integral_indicator_one MeasurableSet.of_discrete]
        _ ≤ ∫ c, (subsetCardMeasure X m).real (ℱ c) ∂(coloringMeasure X q) :=
            integral_mono Integrable.of_finite Integrable.of_finite fun c ↦ by
              by_cases hc : c ∈ GoodC
              · simp [Set.indicator_of_mem hc, hcond_good c hc]
              · simp [Set.indicator_of_notMem hc, measureReal_nonneg]
    have hfinal_ε' : 1 - ε' ≤ (1 - 3 * ε' / 8) * (coloringMeasure X q).real GoodC := by
      have hnn : 0 ≤ 1 - 3 * ε' / 8 := by linarith [min_le_right ε (1 / 2)]
      nlinarith [hGoodC_prob, min_le_right ε (1 / 2)]
    linarith [hTarget_lb, hfinal_ε', hε'_le_ε]
  · push Not at hK₀_nn
    refine ⟨1, zero_lt_one, max 2 (Nat.ceil (1 / α)), 1, le_rfl,
      fun {X} _ _ {r q m κ ℋ} hr _ _ _ _ _ hspread _ hp1 ↦ ?_⟩
    exfalso
    obtain ⟨hκ_pos, ⟨A₀, hA₀⟩, -⟩ := Finset.isRSpread_iff.mp hspread
    have hrα : Nat.ceil (1 / α) ≤ r := (le_max_right _ _).trans hr
    have h1_le_αr : (1 : ℝ) ≤ α * (r : ℝ) := by
      have hceil : 1 / α ≤ (r : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hrα)
      have := (div_le_iff₀ hα).mp hceil
      linarith
    have hp1_1 := conditionP1_iff.mp hp1 A₀ hA₀ 1 le_rfl (by exact_mod_cast h1_le_αr)
    rw [pow_one] at hp1_1
    have hℋ_pos : (0 : ℝ) < (ℋ.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨A₀, hA₀⟩)
    have hneg : (K₀ / κ) * (ℋ.card : ℝ) < 0 :=
      mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hK₀_nn hκ_pos) hℋ_pos
    linarith [Nat.cast_nonneg (α := ℝ) (overlapCount ℋ A₀ 1)]

end MainTheorem

/-! ### 2. Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuity

private lemma choose_sub_mul_pow_le {N r s : ℕ} (hrN : r ≤ N) (hs : s ≤ r) :
    (N - s).choose (r - s) * N ^ s ≤ N.choose r * r ^ s := by
  induction s with
  | zero => simp
  | succ t ih =>
    have ht_lt : t < r := Nat.lt_of_succ_le hs
    have hstep : (N - t - 1).choose (r - t - 1) * N ≤ (N - t).choose (r - t) * r := by
      obtain ⟨m, hm⟩ : ∃ m, N - t = m + 1 := ⟨N - t - 1, by omega⟩
      obtain ⟨k, hk⟩ : ∃ k, r - t = k + 1 := ⟨r - t - 1, by omega⟩
      have hsub1 : N - t - 1 = m := by omega
      have hsub2 : r - t - 1 = k := by omega
      rw [hsub1, hsub2, hm, hk]
      have hid := Nat.add_one_mul_choose_eq m k
      calc m.choose k * N = (N - t + t) * m.choose k := by
            have hle : t ≤ N := by omega
            rw [Nat.sub_add_cancel hle, Nat.mul_comm]
        _ = ((m + 1) * m.choose k) + t * m.choose k := by rw [hm]; ring
        _ = (m + 1).choose (k + 1) * (k + 1) + t * m.choose k := by rw [hid]
        _ ≤ (m + 1).choose (k + 1) * (k + 1) + t * (m + 1).choose (k + 1) := by
            refine Nat.add_le_add_left (Nat.mul_le_mul_left t ?_) _
            rw [Nat.choose_succ_succ]
            exact Nat.le_add_right _ _
        _ = (m + 1).choose (k + 1) * ((k + 1) + t) := by ring
        _ = (m + 1).choose (k + 1) * r := by
            have : (k + 1) + t = r := by omega
            rw [this]
    have hsubN : N - (t + 1) = N - t - 1 := by omega
    have hsubr : r - (t + 1) = r - t - 1 := by omega
    rw [hsubN, hsubr, pow_succ, pow_succ]
    calc (N - t - 1).choose (r - t - 1) * (N ^ t * N)
        = ((N - t - 1).choose (r - t - 1) * N) * N ^ t := by ring
      _ ≤ ((N - t).choose (r - t) * r) * N ^ t := Nat.mul_le_mul_right _ hstep
      _ = ((N - t).choose (r - t) * N ^ t) * r := by ring
      _ ≤ (N.choose r * r ^ t) * r := Nat.mul_le_mul_right r (ih ht_lt.le)
      _ = N.choose r * (r ^ t * r) := by ring

private lemma card_starAt_powersetCard_eq {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (S : Finset V) (hs : S.card ≤ r) :
    (((univ : Finset V).powersetCard r).starAt S).card =
      (Fintype.card V - S.card).choose (r - S.card) := by
  refine (card_bij (t := (univ \ S).powersetCard (r - S.card))
    (fun A _ ↦ A \ S) ?_ ?_ ?_).trans ?_
  · intro A hA
    obtain ⟨hAp, hSA⟩ := mem_starAt.mp hA
    refine mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro x hx
      exact mem_sdiff.mpr ⟨mem_univ x, (mem_sdiff.mp hx).2⟩
    · rw [card_sdiff_of_subset hSA, (mem_powersetCard.mp hAp).2]
  · intro A₁ hA₁ A₂ hA₂ heq
    rw [← union_sdiff_of_subset (mem_starAt.mp hA₁).2,
      ← union_sdiff_of_subset (mem_starAt.mp hA₂).2, heq]
  · intro B hB
    obtain ⟨hBU, hBc⟩ := mem_powersetCard.mp hB
    have hdisj : Disjoint S B := disjoint_right.mpr fun x hxB hxS ↦ (mem_sdiff.mp (hBU hxB)).2 hxS
    refine ⟨S ∪ B, mem_starAt.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
      subset_union_left⟩, ?_⟩
    · rw [card_union_of_disjoint hdisj, hBc, Nat.add_sub_of_le hs]
    · exact union_sdiff_cancel_left hdisj
  · rw [card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ]

/-- Intended-domain non-vacuity witness for `theorem_power`: for any `ε, ε₁ > 0`, the complete
`r`-uniform hypergraph `ℋ = univ.powersetCard r` on `Fin N` simultaneously satisfies all
hypotheses of `theorem_power` (`r ≥ r₀`, `κ ≥ κ₀`, `q ≥ (1 + ε₁) r`, `C |X| / κ ≤ m ≤ |X|`,
`Sized r`, `IsRSpread κ`, `IsEdgeTransitive`, and `ConditionP1 ℋ r κ (1 / 2) 1`). -/
theorem exists_theorem_power_witness {ε ε₁ : ℝ} (hε : 0 < ε) (hε₁ : 0 < ε₁) :
    ∃ (C : ℝ) (r₀ : ℕ) (κ₀ : ℝ) (N r q m : ℕ) (κ : ℝ) (ℋ : Finset (Finset (Fin N))),
      0 < C ∧ 1 ≤ κ₀ ∧ r₀ ≤ r ∧ κ₀ ≤ κ ∧
      (1 + ε₁) * (r : ℝ) ≤ (q : ℝ) ∧
      C * (Fintype.card (Fin N) : ℝ) / κ ≤ (m : ℝ) ∧ m ≤ Fintype.card (Fin N) ∧
      (ℋ : Set (Finset (Fin N))).Sized r ∧ ℋ.IsRSpread κ ∧
      IsEdgeTransitive ℋ ∧ ConditionP1 ℋ r κ (1 / 2) 1 ∧
      (jointSampleMeasure (Fin N) q m).real
        {p : (Fin N → Fin q) × Finset (Fin N) | ∃ A ∈ ℋ, A ⊆ p.2 ∧ IsRainbow p.1 A} ≥
        1 - ε := by
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨C, hC, r₀, κ₀, hκ₀, hmain⟩ :=
    theorem_power.{0} (K₀ := 1) hε hε₁ hα
  let r : ℕ := max 2 r₀
  have hr_ge2 : 2 ≤ r := le_max_left _ _
  have hr₀ : r₀ ≤ r := le_max_right _ _
  let κ_nat : ℕ := max (Nat.ceil κ₀) (Nat.ceil C + 1)
  have hκ_nat_pos : 1 ≤ κ_nat :=
    (Nat.le_add_left 1 (Nat.ceil C)).trans (le_max_right _ _)
  let κ : ℝ := (κ_nat : ℝ)
  have hκ_ge_κ₀ : κ₀ ≤ κ := (Nat.le_ceil κ₀).trans (Nat.cast_le.mpr (le_max_left _ _))
  have hκ_ge_C : C ≤ κ :=
    (Nat.le_ceil C).trans (Nat.cast_le.mpr ((Nat.le_succ _).trans (le_max_right _ _)))
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one (hκ₀.trans hκ_ge_κ₀)
  let N : ℕ := κ_nat * r ^ 2
  have hr_pos : 1 ≤ r := by omega
  have hN_ge_r : r ≤ N := by
    dsimp only [N]
    calc r = 1 * r := (Nat.one_mul r).symm
      _ ≤ κ_nat * (r * r) := Nat.mul_le_mul hκ_nat_pos (Nat.le_mul_of_pos_left r hr_pos)
      _ = κ_nat * r ^ 2 := by rw [sq]
  let q : ℕ := Nat.ceil ((1 + ε₁) * (r : ℝ))
  have hqr : (1 + ε₁) * (r : ℝ) ≤ (q : ℝ) := Nat.le_ceil _
  let m : ℕ := N
  have hm_le : m ≤ Fintype.card (Fin N) := by simp [m]
  have hm_ge : C * (Fintype.card (Fin N) : ℝ) / κ ≤ (m : ℝ) := by
    rw [Fintype.card_fin]
    have hdiv : C / κ ≤ 1 := (div_le_one hκ_pos).mpr hκ_ge_C
    calc C * (N : ℝ) / κ = (C / κ) * (N : ℝ) := by ring
      _ ≤ 1 * (N : ℝ) := mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg _)
      _ = (m : ℝ) := by simp [m]
  let ℋ : Finset (Finset (Fin N)) := (univ : Finset (Fin N)).powersetCard r
  have hsz : (ℋ : Set (Finset (Fin N))).Sized r := fun _ hA ↦ (mem_powersetCard.mp hA).2
  have hℋ_ne : ℋ.Nonempty := by
    dsimp only [ℋ]; rw [powersetCard_nonempty, card_univ, Fintype.card_fin]; exact hN_ge_r
  have hℋ_card : ℋ.card = N.choose r := by simp [ℋ]
  have hstar_bound : ∀ S : Finset (Fin N),
      ((ℋ.starAt S).card : ℝ) ≤ (κ * (r : ℝ))⁻¹ ^ S.card * (ℋ.card : ℝ) := fun S ↦ by
    by_cases hs : S.card ≤ r
    · have hsc := card_starAt_powersetCard_eq (r := r) S hs
      rw [Fintype.card_fin] at hsc
      have hnat := choose_sub_mul_pow_le hN_ge_r hs
      have hN_eq : (N : ℝ) = κ * (r : ℝ) ^ 2 := by dsimp [N, κ]; push_cast; ring
      have hkr_pos : (0 : ℝ) < κ * (r : ℝ) := by positivity
      have hrR_pos : (0 : ℝ) < (r : ℝ) := by positivity
      have hnatR : (((N - S.card).choose (r - S.card) : ℕ) : ℝ) * (N : ℝ) ^ S.card ≤
          (N.choose r : ℝ) * (r : ℝ) ^ S.card := by exact_mod_cast hnat
      rw [show (ℋ.starAt S).card = (N - S.card).choose (r - S.card) from hsc, hℋ_card]
      have hpowN : (N : ℝ) ^ S.card = (κ * (r : ℝ)) ^ S.card * (r : ℝ) ^ S.card := by
        rw [hN_eq, show κ * (r : ℝ) ^ 2 = (κ * (r : ℝ)) * (r : ℝ) by ring, mul_pow]
      rw [hpowN] at hnatR
      have hstep : (((N - S.card).choose (r - S.card) : ℕ) : ℝ) * (κ * (r : ℝ)) ^ S.card ≤
          (N.choose r : ℝ) :=
        le_of_mul_le_mul_right (by linarith) (pow_pos hrR_pos S.card)
      calc (((N - S.card).choose (r - S.card) : ℕ) : ℝ)
          = (((N - S.card).choose (r - S.card) : ℕ) : ℝ) *
              ((κ * (r : ℝ)) ^ S.card * (κ * (r : ℝ))⁻¹ ^ S.card) := by
                rw [← mul_pow, mul_inv_cancel₀ hkr_pos.ne', one_pow, mul_one]
        _ = ((((N - S.card).choose (r - S.card) : ℕ) : ℝ) * (κ * (r : ℝ)) ^ S.card) *
              (κ * (r : ℝ))⁻¹ ^ S.card := by ring
        _ ≤ (N.choose r : ℝ) * (κ * (r : ℝ))⁻¹ ^ S.card :=
            mul_le_mul_of_nonneg_right hstep (by positivity)
        _ = (κ * (r : ℝ))⁻¹ ^ S.card * (N.choose r : ℝ) := mul_comm _ _
    · have hemp : ℋ.starAt S = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro A hA
        obtain ⟨hAℋ, hSA⟩ := mem_starAt.mp hA
        exact hs ((card_le_card hSA).trans_eq (hsz hAℋ))
      rw [hemp, card_empty, Nat.cast_zero]
      positivity
  have hspread_kr : ℋ.IsRSpread (κ * (r : ℝ)) :=
    Finset.isRSpread_iff.mpr ⟨by positivity, hℋ_ne, hstar_bound⟩
  have hspread : ℋ.IsRSpread κ :=
    hspread_kr.of_le hκ_pos (by
      have hr1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
      nlinarith)
  have htrans : IsEdgeTransitive ℋ := by
    rw [isEdgeTransitive_iff]
    intro A hA B hB
    have hcard_eq : A.card = B.card := (hsz hA).trans (hsz hB).symm
    obtain ⟨g, hg⟩ := Finset.exists_perm_image_smul_eq hcard_eq
    have hmap_eq : ∀ S : Finset (Fin N), S.map g.toEmbedding = S.image (g • ·) := fun S ↦ by
      ext x
      simp only [mem_map, Equiv.coe_toEmbedding, mem_image, Equiv.Perm.smul_def]
    refine ⟨g, BooleanFunction.mem_familyAutGroup_iff.mpr fun S ↦ ?_, (hmap_eq A).trans hg⟩
    simp only [ℋ, Finset.mem_coe, mem_powersetCard, subset_univ, true_and, card_map]
  have hp1 : ConditionP1 ℋ r κ (1 / 2) 1 := by
    rw [conditionP1_iff]
    intro A hA t _ _
    have hover := overlapCount_le_choose_div_pow_of_isRSpread hspread_kr hsz hA t
    have hch_le : (r.choose t : ℝ) ≤ (r : ℝ) ^ t := by
      have hnat : r.choose t ≤ r ^ t :=
        (Nat.le_mul_of_pos_left _ (Nat.factorial_pos t)).trans
          (by rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow r t)
      exact_mod_cast hnat
    refine hover.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    calc (r.choose t : ℝ) / (κ * (r : ℝ)) ^ t
        ≤ (r : ℝ) ^ t / ((κ : ℝ) ^ t * (r : ℝ) ^ t) := by
          rw [mul_pow]
          exact div_le_div_of_nonneg_right hch_le (by positivity)
      _ = (1 / κ) ^ t := by
          have hr_ne : (r : ℝ) ^ t ≠ 0 := by positivity
          have hκ_ne : κ ≠ 0 := hκ_pos.ne'
          rw [one_div, inv_pow]; field_simp [hr_ne, hκ_ne]
  exact ⟨C, r₀, κ₀, N, r, q, m, κ, ℋ, hC, hκ₀, hr₀, hκ_ge_κ₀, hqr, hm_ge, hm_le,
    hsz, hspread, htrans, hp1, hmain hr₀ hκ_ge_κ₀ hqr hm_ge hm_le hsz hspread htrans hp1⟩

end NonVacuity

end Papers.arxiv_2210_08534
