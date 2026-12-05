module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Jon Ryu, Alankrita Bhatt, "On Confidence
   Sequences for Bounded Random Processes via Universal Gambling Strategies", arXiv:2207.12382,
   https://arxiv.org/abs/2207.12382, DOI: https://doi.org/10.1109/tit.2024.3448461. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sequential.WaldIdentity
public import TauCeti.MeasureTheory.MeasurableSpace.StdSimplex

import PaperLib.Statistics.Sequential.Ville

/-!
# Multiplicative Gambling Martingales and Ville's Ratio Maximal Inequality

This module formalizes the game-theoretic martingale preliminaries for sequential gambling games
under standard Lean axioms:

- **Ville's ratio maximal inequality**: infinite-horizon `ℝ≥0∞`-supremum and existential crossing
  bounds for nonnegative supermartingales with a general strictly positive `ℱ 0`-measurable initial
  state.
- **Multiplicative gambling and causal betting**: pathwise cumulative wealth `gamblingWealth`,
  stochastic lift `gamblingWealthProcess`, coordinatewise conditional odds predicates
  `IsSubfairOddsSeq` and `IsFairOddsSeq`, and supermartingale and martingale laws requiring no
  boundedness assumption on the odds vectors.

## Main declarations

- `Papers.arxiv_2207_12382.ville_iSup_div_ge`,
  `Papers.arxiv_2207_12382.ville_exists_div_ge`
- `Papers.arxiv_2207_12382.gamblingWealth`,
  `Papers.arxiv_2207_12382.gamblingWealthProcess`,
  `Papers.arxiv_2207_12382.IsSubfairOddsSeq`,
  `Papers.arxiv_2207_12382.IsFairOddsSeq`,
  `Papers.arxiv_2207_12382.supermartingale_gamblingWealthProcess`,
  `Papers.arxiv_2207_12382.martingale_gamblingWealthProcess`

## Source correspondence

From `arXiv:2207.12382` (`main_text.tex`):

- `\label{thm:ville}` (`main_text.tex:77–83`):
  `Papers.arxiv_2207_12382.ville_iSup_div_ge`,
  `Papers.arxiv_2207_12382.ville_exists_div_ge`.
- `\label{prop:wealth_is_martingale}` (`main_text.tex:91–116`):
  `Papers.arxiv_2207_12382.gamblingWealth`,
  `Papers.arxiv_2207_12382.gamblingWealthProcess`,
  `Papers.arxiv_2207_12382.IsSubfairOddsSeq`,
  `Papers.arxiv_2207_12382.IsFairOddsSeq`,
  `Papers.arxiv_2207_12382.supermartingale_gamblingWealthProcess`,
  `Papers.arxiv_2207_12382.martingale_gamblingWealthProcess`.
-/

public section

namespace Papers.arxiv_2207_12382

open Filter Function Set Topology MeasureTheory ProbabilityTheory Convexity
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

/-! ### Ville's ratio maximal inequality for positive `ℱ 0`-measurable initial wealth -/

section Ville

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℕ mΩ} {W : ℕ → Ω → ℝ}

/-- **Ville's maximal inequality (normalized `ℝ≥0∞`-supremum form)**: for a nonnegative
`ℱ`-supermartingale `W` with strictly positive initial state `W 0 ω > 0` (which may be a general
`ℱ 0`-measurable random variable rather than a deterministic constant) and any `δ > 0`, the real
probability that `⨆ t ≥ 1, ENNReal.ofReal (W t ω / W 0 ω)` reaches `ENNReal.ofReal (1 / δ)` is at
most `δ`. -/
theorem ville_iSup_div_ge (hW : Supermartingale W ℱ P) (hW_nonneg : ∀ t ω, 0 ≤ W t ω)
    (hW₀ : ∀ ω, 0 < W 0 ω) {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | ENNReal.ofReal (1 / δ) ≤
      ⨆ t : {t : ℕ // 1 ≤ t}, ENNReal.ofReal (W t ω / W 0 ω)} ≤ δ := by
  let A : ℕ → Set Ω := fun k ↦ {ω | 1 / ((k : ℝ) + 1) ≤ W 0 ω ∧ W 0 ω ≤ (k : ℝ) + 1}
  have hW0_m0 : Measurable[ℱ 0] (W 0) := (hW.stronglyAdapted 0).measurable
  have hA_m0 (k : ℕ) : MeasurableSet[ℱ 0] (A k) :=
    (measurableSet_le measurable_const hW0_m0).inter (measurableSet_le hW0_m0 measurable_const)
  let g : ℕ → Ω → ℝ := fun k ↦ (A k).indicator fun ω ↦ (W 0 ω)⁻¹
  have hg_sm0 (k : ℕ) : StronglyMeasurable[ℱ 0] (g k) :=
    (hW0_m0.inv.indicator (hA_m0 k)).stronglyMeasurable
  have hg_nonneg (k : ℕ) (ω : Ω) : 0 ≤ g k ω :=
    Set.indicator_nonneg (fun ω' _ ↦ inv_nonneg.mpr (hW₀ ω').le) ω
  have hg_bdd (k : ℕ) (ω : Ω) : ‖g k ω‖ ≤ (k : ℝ) + 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg k ω)]
    dsimp only [g]
    by_cases hω : ω ∈ A k
    · rw [Set.indicator_of_mem hω]
      exact (inv_le_comm₀ (hW₀ ω) (by positivity)).mpr (by simpa only [one_div] using hω.1)
    · rw [Set.indicator_of_notMem hω]; positivity
  let U : ℕ → ℕ → Ω → ℝ := fun k t ω ↦ (A k).indicator (fun ω' ↦ W t ω' / W 0 ω') ω
  have hU_eq (k t : ℕ) : U k t = g k * W t := by
    ext ω; by_cases hω : ω ∈ A k <;> simp [U, g, hω, div_eq_inv_mul]
  have hU_sm (k t : ℕ) : StronglyMeasurable[ℱ t] (U k t) := by
    rw [hU_eq]; exact ((hg_sm0 k).mono (ℱ.mono (Nat.zero_le t))).mul (hW.stronglyAdapted t)
  have hU_int (k t : ℕ) : Integrable (U k t) P := by
    refine ((hW.integrable t).norm.const_mul ((k : ℝ) + 1)).mono'
      ((hU_sm k t).mono (ℱ.le t)).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [hU_eq, Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right (hg_bdd k ω) (norm_nonneg _)
  have hU_super (k : ℕ) : Supermartingale (U k) ℱ P := by
    refine supermartingale_nat (hU_sm k) (hU_int k) fun t ↦ ?_
    have hgt_sm : StronglyMeasurable[ℱ t] (g k) := (hg_sm0 k).mono (ℱ.mono (Nat.zero_le t))
    have hce : P[U k (t + 1) | ℱ t] =ᵐ[P] g k * P[W (t + 1) | ℱ t] := by
      rw [hU_eq k (t + 1)]
      exact condExp_mul_of_stronglyMeasurable_left hgt_sm
        (hU_eq k (t + 1) ▸ hU_int k (t + 1)) (hW.integrable (t + 1))
    filter_upwards [hce, hW.2.1 t (t + 1) (Nat.le_succ t)] with ω h1 h2
    rw [h1, hU_eq k t, Pi.mul_apply, Pi.mul_apply]
    exact mul_le_mul_of_nonneg_left h2 (hg_nonneg k ω)
  have hU_nn (k n : ℕ) : 0 ≤ᵐ[P] U k n := Filter.Eventually.of_forall fun ω ↦
    Set.indicator_nonneg (fun ω' _ ↦ div_nonneg (hW_nonneg n ω') (hW₀ ω').le) ω
  have hU0_le (k : ℕ) : ∫ ω, U k 0 ω ∂P ≤ 1 := by
    refine (integral_mono (hU_int k 0) (integrable_const 1) fun ω ↦ ?_).trans_eq (by simp)
    by_cases hω : ω ∈ A k <;> simp [U, hω, div_self (hW₀ ω).ne']
  let E : Set Ω :=
    {ω | ENNReal.ofReal (1 / δ) ≤ ⨆ t : {t : ℕ // 1 ≤ t}, ENNReal.ofReal (W t ω / W 0 ω)}
  have hAk_bound (k : ℕ) : ENNReal.ofReal (1 / δ) * P (A k ∩ E) ≤ 1 := by
    have hsub : A k ∩ E ⊆ {ω | ENNReal.ofReal (1 / δ) ≤ ⨆ n : ℕ, ENNReal.ofReal (U k n ω)} := by
      rintro ω ⟨hωA, hωE⟩
      have hωE' : ENNReal.ofReal (1 / δ) ≤
          ⨆ t : {t : ℕ // 1 ≤ t}, ENNReal.ofReal (W t ω / W 0 ω) := hωE
      refine le_trans hωE' (iSup_le fun t ↦ ?_)
      have heq : W t ω / W 0 ω = U k t ω :=
        (Set.indicator_of_mem hωA (fun ω' ↦ W t ω' / W 0 ω')).symm
      exact heq ▸ le_iSup (fun n : ℕ ↦ ENNReal.ofReal (U k n ω)) t.val
    calc ENNReal.ofReal (1 / δ) * P (A k ∩ E)
        ≤ ENNReal.ofReal (1 / δ) *
            P {ω | ENNReal.ofReal (1 / δ) ≤ ⨆ n : ℕ, ENNReal.ofReal (U k n ω)} :=
          mul_le_mul_right (measure_mono hsub) _
      _ ≤ ENNReal.ofReal (∫ ω, U k 0 ω ∂P) :=
          (hU_super k).mul_measure_le_iSup_ennreal_le (hU_nn k) (ENNReal.ofReal (1 / δ))
      _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (hU0_le k)
      _ = 1 := ENNReal.ofReal_one
  have hmono : Monotone fun k : ℕ ↦ A k ∩ E := fun i j hij _ ⟨hA, hE⟩ ↦ by
    have hij' : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hij 1
    exact ⟨⟨(one_div_le_one_div_of_le (by positivity) hij').trans hA.1, hA.2.trans hij'⟩, hE⟩
  have hunion : (⋃ k : ℕ, A k ∩ E) = E := by
    ext ω; simp only [mem_iUnion, mem_inter_iff]; refine ⟨fun ⟨_, _, hE⟩ ↦ hE, fun hE ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_ge (max (W 0 ω) (1 / W 0 ω))
    have hk1 : (k : ℝ) ≤ (k : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
    have h1 : 1 / ((k : ℝ) + 1) ≤ W 0 ω := by
      rw [div_le_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right (((le_max_right _ _).trans hk).trans hk1) (hW₀ ω).le
      rw [one_div_mul_cancel (hW₀ ω).ne'] at hmul; linarith
    exact ⟨k, ⟨h1, ((le_max_left _ _).trans hk).trans hk1⟩, hE⟩
  have hPE : ENNReal.ofReal (1 / δ) * P E ≤ 1 := by
    rw [← hunion, hmono.measure_iUnion, ENNReal.mul_iSup]; exact iSup_le hAk_bound
  have hc : 0 < 1 / δ := one_div_pos.mpr hδ
  have hreal := (ENNReal.toReal_le_toReal
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P E)) ENNReal.one_ne_top).mpr hPE
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le, ← measureReal_def, ENNReal.toReal_one]
    at hreal
  simpa only [one_div_one_div] using (le_div_iff₀' hc).mpr hreal

/-- **Ville's maximal inequality (existential threshold form)**: for a nonnegative
`ℱ`-supermartingale `W` with strictly positive initial state `W 0 ω > 0` and any `δ > 0`,
`P.real {ω | ∃ t ≥ 1, 1 / δ ≤ W t ω / W 0 ω} ≤ δ`. -/
theorem ville_exists_div_ge (hW : Supermartingale W ℱ P) (hW_nonneg : ∀ t ω, 0 ≤ W t ω)
    (hW₀ : ∀ ω, 0 < W 0 ω) {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | ∃ t ≥ 1, 1 / δ ≤ W t ω / W 0 ω} ≤ δ := by
  have hsub : {ω | ∃ t ≥ 1, 1 / δ ≤ W t ω / W 0 ω} ⊆
      {ω | ENNReal.ofReal (1 / δ) ≤
        ⨆ t : {t : ℕ // 1 ≤ t}, ENNReal.ofReal (W t ω / W 0 ω)} := by
    rintro ω ⟨t, ht, hle⟩
    exact (ENNReal.ofReal_le_ofReal hle).trans
      (le_iSup (fun s : {s : ℕ // 1 ≤ s} ↦ ENNReal.ofReal (W s ω / W 0 ω)) ⟨t, ht⟩)
  exact (measureReal_mono hsub (measure_ne_top P _)).trans (ville_iSup_div_ge hW hW_nonneg hW₀ hδ)

end Ville

/-! ### Multiplicative gambling wealth and causal betting strategies -/

section GamblingDeterministic

variable {K : ℕ}

/-- Pathwise cumulative wealth after `t` rounds of a multiplicative `K`-outcome gambling game for
initial wealth `w₀ : ℝ` and a causal betting strategy
`b : (s : ℕ) → (Fin s → Fin K → ℝ) → StdSimplex ℝ (Fin K)`. -/
def gamblingWealth (b : (s : ℕ) → (Fin s → Fin K → ℝ) → StdSimplex ℝ (Fin K))
    (w₀ : ℝ) (t : ℕ) (x : Fin t → Fin K → ℝ) : ℝ :=
  w₀ * ∏ i : Fin t, ∑ j : Fin K,
    (b i.val (fun r : Fin i.val ↦ x ⟨r.val, r.isLt.trans i.isLt⟩)).weights j * x i j

theorem gamblingWealth_def (b : (s : ℕ) → (Fin s → Fin K → ℝ) → StdSimplex ℝ (Fin K))
    (w₀ : ℝ) (t : ℕ) (x : Fin t → Fin K → ℝ) :
    gamblingWealth b w₀ t x = w₀ * ∏ i : Fin t, ∑ j : Fin K,
      (b i.val (fun r : Fin i.val ↦ x ⟨r.val, r.isLt.trans i.isLt⟩)).weights j * x i j := by rfl

@[simp, grind =]
theorem gamblingWealth_zero (b : (s : ℕ) → (Fin s → Fin K → ℝ) → StdSimplex ℝ (Fin K))
    (w₀ : ℝ) (x : Fin 0 → Fin K → ℝ) :
    gamblingWealth b w₀ 0 x = w₀ := by simp [gamblingWealth]

@[simp, grind =]
theorem gamblingWealth_snoc (b : (s : ℕ) → (Fin s → Fin K → ℝ) → StdSimplex ℝ (Fin K))
    (w₀ : ℝ) (t : ℕ) (x : Fin t → Fin K → ℝ) (v : Fin K → ℝ) :
    gamblingWealth b w₀ (t + 1) (Fin.snoc x v) =
      gamblingWealth b w₀ t x * ∑ j : Fin K, (b t x).weights j * v j := by
  rw [gamblingWealth, gamblingWealth, Fin.prod_univ_castSucc, mul_assoc]
  congr 1; congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp only [Fin.val_castSucc]
    have hpre : (fun r : Fin i.val ↦
        (Fin.snoc x v : Fin (t + 1) → Fin K → ℝ) ⟨r.val, r.isLt.trans (i.castSucc).isLt⟩) =
        fun r : Fin i.val ↦ x ⟨r.val, r.isLt.trans i.isLt⟩ := by
      ext r k
      exact congrFun (Fin.snoc_castSucc (α := fun _ ↦ Fin K → ℝ) v x ⟨r.val, r.isLt.trans i.isLt⟩) k
    simp only [hpre, Fin.snoc_castSucc]
  · dsimp only [Fin.val_last]
    have hlast : (fun r : Fin t ↦
        (Fin.snoc x v : Fin (t + 1) → Fin K → ℝ) ⟨r.val, r.isLt.trans (Fin.last t).isLt⟩) = x := by
      ext r k; exact congrFun (Fin.snoc_castSucc (α := fun _ ↦ Fin K → ℝ) v x r) k
    simp only [hlast, Fin.snoc_last]

/-- Decomposition of `gamblingWealth` at `t + 1` into `Fin.init x` and `x (Fin.last t)`. -/
theorem gamblingWealth_succ_init_last (b : (s : ℕ) → (Fin s → Fin K → ℝ) → StdSimplex ℝ (Fin K))
    (w₀ : ℝ) (t : ℕ) (x : Fin (t + 1) → Fin K → ℝ) :
    gamblingWealth b w₀ (t + 1) x = gamblingWealth b w₀ t (Fin.init x) *
      ∑ j : Fin K, (b t (Fin.init x)).weights j * x (Fin.last t) j := by
  conv_lhs => rw [← Fin.snoc_init_self x, gamblingWealth_snoc]

/-- Scaling initial wealth: `gamblingWealth b w₀ t x = w₀ * gamblingWealth b 1 t x`. -/
theorem gamblingWealth_eq_mul_one (b : (s : ℕ) → (Fin s → Fin K → ℝ) → StdSimplex ℝ (Fin K))
    (w₀ : ℝ) (t : ℕ) (x : Fin t → Fin K → ℝ) :
    gamblingWealth b w₀ t x = w₀ * gamblingWealth b 1 t x := by simp [gamblingWealth]

/-- Nonnegativity of `gamblingWealth` for nonnegative initial capital and nonnegative odds. -/
theorem gamblingWealth_nonneg (b : (s : ℕ) → (Fin s → Fin K → ℝ) → StdSimplex ℝ (Fin K))
    {w₀ : ℝ} (hw₀ : 0 ≤ w₀) {t : ℕ} {x : Fin t → Fin K → ℝ} (hx : ∀ i j, 0 ≤ x i j) :
    0 ≤ gamblingWealth b w₀ t x :=
  mul_nonneg hw₀ (Finset.prod_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg ((b _ _).weights_nonneg j) (hx i j))

/-- Measurability of `gamblingWealth b w₀ t` when each causal step `b s` is measurable. -/
theorem measurable_gamblingWealth {b : (s : ℕ) → (Fin s → Fin K → ℝ) → StdSimplex ℝ (Fin K)}
    (hb : ∀ s, Measurable (b s)) (w₀ : ℝ) (t : ℕ) :
    Measurable (gamblingWealth b w₀ t) := by
  refine measurable_const.mul (Finset.measurable_prod Finset.univ fun i _ ↦ ?_)
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  have hpre : Measurable fun x : Fin t → Fin K → ℝ ↦
      fun r : Fin i.val ↦ x ⟨r.val, r.isLt.trans i.isLt⟩ :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hbj : Measurable fun x : Fin t → Fin K → ℝ ↦
      (b i.val (fun r : Fin i.val ↦ x ⟨r.val, r.isLt.trans i.isLt⟩)).weights j :=
    (measurable_pi_apply j).comp
      (StdSimplex.measurable_toFun_comp_weights.comp ((hb i.val).comp hpre))
  exact hbj.mul ((measurable_pi_apply j).comp (measurable_pi_apply i))

end GamblingDeterministic

section GamblingStochastic

variable {K : ℕ} {Ω : Type*}

/-- Stochastic cumulative wealth process generated by a causal betting strategy `b`, initial wealth
`w₀`, and 0-indexed sequential odds vectors `X : ℕ → Ω → Fin K → ℝ` (where `X 0` is round 1). -/
def gamblingWealthProcess (b : (s : ℕ) → (Fin s → Fin K → ℝ) → StdSimplex ℝ (Fin K))
    (w₀ : ℝ) (X : ℕ → Ω → Fin K → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  gamblingWealth b w₀ t (fun i : Fin t ↦ X i.val ω)

theorem gamblingWealthProcess_def (b : (s : ℕ) → (Fin s → Fin K → ℝ) → StdSimplex ℝ (Fin K))
    (w₀ : ℝ) (X : ℕ → Ω → Fin K → ℝ) (t : ℕ) (ω : Ω) :
    gamblingWealthProcess b w₀ X t ω = gamblingWealth b w₀ t (fun i : Fin t ↦ X i.val ω) := by rfl

@[simp, grind =]
theorem gamblingWealthProcess_zero (b : (s : ℕ) → (Fin s → Fin K → ℝ) → StdSimplex ℝ (Fin K))
    (w₀ : ℝ) (X : ℕ → Ω → Fin K → ℝ) (ω : Ω) :
    gamblingWealthProcess b w₀ X 0 ω = w₀ := by simp [gamblingWealthProcess]

@[simp, grind =]
theorem gamblingWealthProcess_succ (b : (s : ℕ) → (Fin s → Fin K → ℝ) → StdSimplex ℝ (Fin K))
    (w₀ : ℝ) (X : ℕ → Ω → Fin K → ℝ) (t : ℕ) (ω : Ω) :
    gamblingWealthProcess b w₀ X (t + 1) ω = gamblingWealthProcess b w₀ X t ω *
      ∑ j : Fin K, (b t (fun i : Fin t ↦ X i.val ω)).weights j * X t ω j := by
  have hsnoc : (fun i : Fin (t + 1) ↦ X i.val ω) =
      Fin.snoc (fun i : Fin t ↦ X i.val ω) (X t ω) := by
    ext i j; cases i using Fin.lastCases <;> simp
  rw [gamblingWealthProcess, hsnoc, gamblingWealth_snoc, ← gamblingWealthProcess]

/-- Nonnegativity of `gamblingWealthProcess` under nonnegative initial wealth and nonnegative odds.
-/
theorem gamblingWealthProcess_nonneg (b : (s : ℕ) → (Fin s → Fin K → ℝ) → StdSimplex ℝ (Fin K))
    {w₀ : ℝ} (hw₀ : 0 ≤ w₀) {X : ℕ → Ω → Fin K → ℝ} (hX : ∀ t ω j, 0 ≤ X t ω j)
    (t : ℕ) (ω : Ω) :
    0 ≤ gamblingWealthProcess b w₀ X t ω :=
  gamblingWealth_nonneg b hw₀ fun i j ↦ hX i.val ω j

section Filtered

variable {mΩ : MeasurableSpace Ω}

private lemma measurable_prefixTuple {X : ℕ → Ω → Fin K → ℝ} (hX : ∀ t, Measurable (X t))
    (t : ℕ) : Measurable[prefixFiltration X hX t] (fun ω (i : Fin t) ↦ X i.val ω) :=
  @Measurable.of_eval Ω (Fin t) (fun _ ↦ Fin K → ℝ) ((prefixFiltration X hX) t) _ _
    fun i ↦ measurable_prefixFiltration_of_lt X hX i.isLt

/-- Strong adaptedness of `gamblingWealthProcess` to `prefixFiltration X hX`. -/
theorem stronglyAdapted_gamblingWealthProcess
    {b : (s : ℕ) → (Fin s → Fin K → ℝ) → StdSimplex ℝ (Fin K)}
    (hb : ∀ s, Measurable (b s)) (w₀ : ℝ) {X : ℕ → Ω → Fin K → ℝ} (hX : ∀ t, Measurable (X t)) :
    StronglyAdapted (prefixFiltration X hX) (gamblingWealthProcess b w₀ X) := fun t ↦
  (measurable_gamblingWealth hb w₀ t).stronglyMeasurable.comp_measurable
    (measurable_prefixTuple hX t)

/-- An odds vector sequence `X : ℕ → Ω → Fin K → ℝ` is *subfair* under `P` if its coordinates are
everywhere nonnegative, integrable under `P`, and satisfy `P[X t · j | prefixFiltration X hX t] ≤ 1`
almost everywhere for every time `t` and coordinate `j`. -/
def IsSubfairOddsSeq (X : ℕ → Ω → Fin K → ℝ) (hX : ∀ t, Measurable (X t)) (P : Measure Ω) : Prop :=
  (∀ t ω j, 0 ≤ X t ω j) ∧ (∀ t j, Integrable (fun ω ↦ X t ω j) P) ∧
    (∀ t j, P[fun ω ↦ X t ω j | (prefixFiltration X hX) t] ≤ᵐ[P] 1)

theorem isSubfairOddsSeq_def (X : ℕ → Ω → Fin K → ℝ) (hX : ∀ t, Measurable (X t))
    (P : Measure Ω) :
    IsSubfairOddsSeq X hX P = ((∀ t ω j, 0 ≤ X t ω j) ∧ (∀ t j, Integrable (fun ω ↦ X t ω j) P) ∧
      (∀ t j, P[fun ω ↦ X t ω j | (prefixFiltration X hX) t] ≤ᵐ[P] 1)) := by rfl

@[simp, grind =]
theorem isSubfairOddsSeq_iff {X : ℕ → Ω → Fin K → ℝ} {hX : ∀ t, Measurable (X t)} {P : Measure Ω} :
    IsSubfairOddsSeq X hX P ↔ (∀ t ω j, 0 ≤ X t ω j) ∧ (∀ t j, Integrable (fun ω ↦ X t ω j) P) ∧
      (∀ t j, P[fun ω ↦ X t ω j | (prefixFiltration X hX) t] ≤ᵐ[P] 1) := by rfl

/-- An odds vector sequence `X : ℕ → Ω → Fin K → ℝ` is *fair* under `P` if its coordinates are
everywhere nonnegative, integrable under `P`, and satisfy `P[X t · j | prefixFiltration X hX t] = 1`
almost everywhere for every time `t` and coordinate `j`. -/
def IsFairOddsSeq (X : ℕ → Ω → Fin K → ℝ) (hX : ∀ t, Measurable (X t)) (P : Measure Ω) : Prop :=
  (∀ t ω j, 0 ≤ X t ω j) ∧ (∀ t j, Integrable (fun ω ↦ X t ω j) P) ∧
    (∀ t j, P[fun ω ↦ X t ω j | (prefixFiltration X hX) t] =ᵐ[P] 1)

theorem isFairOddsSeq_def (X : ℕ → Ω → Fin K → ℝ) (hX : ∀ t, Measurable (X t)) (P : Measure Ω) :
    IsFairOddsSeq X hX P = ((∀ t ω j, 0 ≤ X t ω j) ∧ (∀ t j, Integrable (fun ω ↦ X t ω j) P) ∧
      (∀ t j, P[fun ω ↦ X t ω j | (prefixFiltration X hX) t] =ᵐ[P] 1)) := by rfl

@[simp, grind =]
theorem isFairOddsSeq_iff {X : ℕ → Ω → Fin K → ℝ} {hX : ∀ t, Measurable (X t)} {P : Measure Ω} :
    IsFairOddsSeq X hX P ↔ (∀ t ω j, 0 ≤ X t ω j) ∧ (∀ t j, Integrable (fun ω ↦ X t ω j) P) ∧
      (∀ t j, P[fun ω ↦ X t ω j | (prefixFiltration X hX) t] =ᵐ[P] 1) := by rfl

/-- Every fair odds sequence is also subfair. -/
theorem IsFairOddsSeq.isSubfairOddsSeq {X : ℕ → Ω → Fin K → ℝ} {hX : ∀ t, Measurable (X t)}
    {P : Measure Ω} (h : IsFairOddsSeq X hX P) : IsSubfairOddsSeq X hX P :=
  ⟨h.1, h.2.1, fun t j ↦ (h.2.2 t j).le⟩

private lemma mul_step_setIntegral_le_and_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {M G : Ω → ℝ}
    (hM_m : StronglyMeasurable[m] M) (hM_int : Integrable M P) (hM_nn : ∀ ω, 0 ≤ M ω)
    (hG_m : StronglyMeasurable[mΩ] G) (hG_int : Integrable G P) (hG_nn : ∀ ω, 0 ≤ G ω)
    (hce_le : P[G | m] ≤ᵐ[P] 1) :
    Integrable (M * G) P ∧
      (∀ s : Set Ω, MeasurableSet[m] s → ∫ ω in s, (M * G) ω ∂P ≤ ∫ ω in s, M ω ∂P) ∧
      (P[G | m] =ᵐ[P] 1 →
        ∀ s : Set Ω, MeasurableSet[m] s → ∫ ω in s, M ω ∂P = ∫ ω in s, (M * G) ω ∂P) := by
  let A : ℕ → Set Ω → Set Ω := fun k s ↦ s ∩ {ω | M ω ≤ k}
  have hA_m (k : ℕ) {s : Set Ω} (hs : MeasurableSet[m] s) : MeasurableSet[m] (A k s) :=
    hs.inter (measurableSet_le hM_m.measurable measurable_const)
  have hsup {F : Ω → ℝ} (hF_m : StronglyMeasurable[mΩ] F) {s : Set Ω} (hs : MeasurableSet[m] s) :
      ∫⁻ ω, ENNReal.ofReal (s.indicator F ω) ∂P =
        ⨆ k : ℕ, ∫⁻ ω, ENNReal.ofReal ((A k s).indicator F ω) ∂P := by
    have hmeas (k : ℕ) : Measurable[mΩ] fun ω ↦ ENNReal.ofReal ((A k s).indicator F ω) :=
      (hF_m.indicator (hm _ (hA_m k hs))).measurable.ennreal_ofReal
    have hmono : Monotone fun (k : ℕ) ω ↦ ENNReal.ofReal ((A k s).indicator F ω) := by
      intro i j hij ω; dsimp only
      have hsub : A i s ⊆ A j s := fun x hx ↦ ⟨hx.1, le_trans (a := M x) hx.2 (Nat.cast_le.2 hij)⟩
      by_cases hxi : ω ∈ A i s
      · rw [Set.indicator_of_mem hxi, Set.indicator_of_mem (hsub hxi)]
      · rw [Set.indicator_of_notMem hxi, ENNReal.ofReal_zero]; exact bot_le
    have hpt : (fun ω ↦ ENNReal.ofReal (s.indicator F ω)) =
        fun ω ↦ ⨆ k : ℕ, ENNReal.ofReal ((A k s).indicator F ω) := by
      ext ω; by_cases hω : ω ∈ s
      · obtain ⟨k₀, hk₀⟩ := exists_nat_ge (M ω)
        have hmem₀ : ω ∈ A k₀ s := ⟨hω, hk₀⟩
        rw [Set.indicator_of_mem hω]
        refine le_antisymm (Set.indicator_of_mem hmem₀ F ▸
          le_iSup (fun k : ℕ ↦ ENNReal.ofReal ((A k s).indicator F ω)) k₀) (iSup_le fun k ↦ ?_)
        by_cases hxk : ω ∈ A k s
        · rw [Set.indicator_of_mem hxk]
        · rw [Set.indicator_of_notMem hxk, ENNReal.ofReal_zero]; exact bot_le
      · simp [hω, show ∀ k, ω ∉ A k s from fun _ hk ↦ hω hk.1]
    rw [hpt, lintegral_iSup hmeas hmono]
  have htrunc (k : ℕ) {s : Set Ω} (hs : MeasurableSet[m] s) :
      Integrable ((A k s).indicator (M * G)) P ∧
        ∫ ω, (A k s).indicator (M * G) ω ∂P = ∫ ω, (A k s).indicator M ω * P[G | m] ω ∂P := by
    let gk : Ω → ℝ := (A k s).indicator M
    have hgk_m : StronglyMeasurable[m] gk := hM_m.indicator (hA_m k hs)
    have hgkG_eq : (A k s).indicator (M * G) = gk * G := by
      ext ω; by_cases hω : ω ∈ A k s <;> simp [gk, hω]
    have hgkG_int : Integrable (gk * G) P := by
      refine (hG_int.norm.const_mul (k : ℝ)).mono'
        ((hgk_m.mono hm).aestronglyMeasurable.mul hG_int.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp only [Pi.mul_apply, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      by_cases hω : ω ∈ A k s
      · simp only [gk, Set.indicator_of_mem hω, Real.norm_eq_abs, abs_of_nonneg (hM_nn ω)]
        exact hω.2
      · simp [gk, hω]
    refine ⟨hgkG_eq ▸ hgkG_int, ?_⟩
    rw [hgkG_eq, ← integral_condExp hm (f := gk * G)]
    exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hgk_m hgkG_int hG_int)
  have hMG_m : StronglyMeasurable[mΩ] (M * G) := (hM_m.mono hm).mul hG_m
  have hMG_nn : ∀ ω, 0 ≤ (M * G) ω := fun ω ↦ mul_nonneg (hM_nn ω) (hG_nn ω)
  have hnn_ind {F : Ω → ℝ} (hF : ∀ ω, 0 ≤ F ω) (S : Set Ω) : 0 ≤ᵐ[P] S.indicator F :=
    Filter.Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun x _ ↦ hF x) ω
  have hbound {s : Set Ω} (hs : MeasurableSet[m] s) :
      ∫⁻ ω, ENNReal.ofReal (s.indicator (M * G) ω) ∂P ≤
        ENNReal.ofReal (∫ ω, s.indicator M ω ∂P) := by
    rw [hsup hMG_m hs]; refine iSup_le fun k ↦ ?_
    obtain ⟨hk_int, hk_eq⟩ := htrunc k hs
    rw [← ofReal_integral_eq_lintegral_ofReal hk_int (hnn_ind hMG_nn _)]
    refine ENNReal.ofReal_le_ofReal (hk_eq.trans_le ?_)
    have hce_int : Integrable (fun ω ↦ (A k s).indicator M ω * P[G | m] ω) P := by
      have hce0 : Integrable (P[G | m]) P := integrable_condExp
      refine (hce0.norm.const_mul (k : ℝ)).mono'
        (((hM_m.indicator (hA_m k hs)).mono hm).aestronglyMeasurable.mul
          hce0.aestronglyMeasurable) (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp only [norm_mul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      by_cases hω : ω ∈ A k s
      · simp only [Set.indicator_of_mem hω, Real.norm_eq_abs, abs_of_nonneg (hM_nn ω)]; exact hω.2
      · simp [hω]
    have hle1 : ∫ ω, (A k s).indicator M ω * P[G | m] ω ∂P ≤ ∫ ω, (A k s).indicator M ω ∂P := by
      refine integral_mono_ae hce_int (hM_int.indicator (hm _ (hA_m k hs))) ?_
      filter_upwards [hce_le] with ω hω
      exact mul_le_of_le_one_right (Set.indicator_nonneg (fun x _ ↦ hM_nn x) ω) hω
    refine hle1.trans (integral_mono (hM_int.indicator (hm _ (hA_m k hs)))
      (hM_int.indicator (hm s hs)) fun ω ↦ ?_)
    by_cases hω : ω ∈ A k s
    · simp [hω, hω.1]
    · rw [Set.indicator_of_notMem hω]; exact Set.indicator_nonneg (fun x _ ↦ hM_nn x) ω
  have hMG_int : Integrable (M * G) P :=
    ⟨hMG_m.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hMG_nn)).mpr <|
        by simpa only [Set.indicator_univ] using
          (hbound MeasurableSet.univ).trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hMG_int, fun s hs ↦ ?_, fun hce_eq s hs ↦ ?_⟩
  · have hof := hbound hs
    rw [← ofReal_integral_eq_lintegral_ofReal (hMG_int.indicator (hm s hs)) (hnn_ind hMG_nn s),
      ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae (hnn_ind hM_nn s)),
      integral_indicator (hm s hs), integral_indicator (hm s hs)] at hof
    exact hof
  · have hl_eq : ∫⁻ ω, ENNReal.ofReal (s.indicator (M * G) ω) ∂P =
        ∫⁻ ω, ENNReal.ofReal (s.indicator M ω) ∂P := by
      rw [hsup hMG_m hs, hsup (hM_m.mono hm) hs]; congr 1 with k
      obtain ⟨hk_int, hk_eq⟩ := htrunc k hs
      rw [← ofReal_integral_eq_lintegral_ofReal hk_int (hnn_ind hMG_nn _),
        ← ofReal_integral_eq_lintegral_ofReal (hM_int.indicator (hm _ (hA_m k hs)))
          (hnn_ind hM_nn _), hk_eq]
      refine congrArg ENNReal.ofReal (integral_congr_ae ?_)
      filter_upwards [hce_eq] with ω hω; simp [hω]
    rw [← ofReal_integral_eq_lintegral_ofReal (hMG_int.indicator (hm s hs)) (hnn_ind hMG_nn s),
      ← ofReal_integral_eq_lintegral_ofReal (hM_int.indicator (hm s hs)) (hnn_ind hM_nn s)] at hl_eq
    have hreal := congrArg ENNReal.toReal hl_eq
    rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae (hnn_ind hMG_nn s)),
      ENNReal.toReal_ofReal (integral_nonneg_of_ae (hnn_ind hM_nn s)),
      integral_indicator (hm s hs), integral_indicator (hm s hs)] at hreal
    exact hreal.symm

private lemma gamblingGainFactor_props {P : Measure Ω}
    {b : (s : ℕ) → (Fin s → Fin K → ℝ) → StdSimplex ℝ (Fin K)} (hb : ∀ s, Measurable (b s))
    {X : ℕ → Ω → Fin K → ℝ} (hX : ∀ t, Measurable (X t))
    (hX_nn : ∀ t ω j, 0 ≤ X t ω j) (hX_int : ∀ t j, Integrable (fun ω ↦ X t ω j) P) :
    let G : ℕ → Ω → ℝ := fun t ω ↦
      ∑ j : Fin K, (b t (fun i : Fin t ↦ X i.val ω)).weights j * X t ω j
    (∀ t, StronglyMeasurable[mΩ] (G t)) ∧ (∀ t, Integrable (G t) P) ∧ (∀ t ω, 0 ≤ G t ω) ∧
      (∀ t, P[G t | (prefixFiltration X hX) t] =ᵐ[P] fun ω ↦
        ∑ j : Fin K, (b t (fun i : Fin t ↦ X i.val ω)).weights j *
          P[fun ω' ↦ X t ω' j | (prefixFiltration X hX) t] ω) := by
  intro G
  let ℱ := prefixFiltration X hX
  have hw_sm (t : ℕ) (j : Fin K) :
      StronglyMeasurable[ℱ t] (fun ω ↦ (b t (fun i : Fin t ↦ X i.val ω)).weights j) :=
    ((measurable_pi_apply j).comp (StdSimplex.measurable_toFun_comp_weights.comp
      ((hb t).comp (measurable_prefixTuple hX t)))).stronglyMeasurable
  have hterm_int (t : ℕ) (j : Fin K) :
      Integrable (fun ω ↦ (b t (fun i : Fin t ↦ X i.val ω)).weights j * X t ω j) P := by
    refine (hX_int t j).norm.mono'
      (((hw_sm t j).mono (ℱ.le t)).aestronglyMeasurable.mul (hX_int t j).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg ((b t _).weights_nonneg j)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((b t _).weights_apply_le_one j)
  have hG_eq (t : ℕ) : G t = ∑ j ∈ Finset.univ,
      fun ω ↦ (b t (fun i : Fin t ↦ X i.val ω)).weights j * X t ω j := by ext ω; simp [G]
  refine ⟨fun t ↦ hG_eq t ▸ Finset.stronglyMeasurable_sum Finset.univ fun (j : Fin K) _ ↦
      ((hw_sm t j).mono (ℱ.le t)).mul ((measurable_pi_apply j).comp (hX t)).stronglyMeasurable,
    fun t ↦ integrable_finsetSum Finset.univ fun j _ ↦ hterm_int t j,
    fun t ω ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg ((b t _).weights_nonneg j) (hX_nn t ω j),
    fun t ↦ ?_⟩
  rw [hG_eq t]
  have hsum := condExp_finsetSum (fun j (_ : j ∈ Finset.univ) ↦ hterm_int t j) (ℱ t)
  have hmul (j : Fin K) :=
    condExp_mul_of_stronglyMeasurable_left (hw_sm t j) (hterm_int t j) (hX_int t j)
  filter_upwards [hsum, Filter.eventually_all.mpr hmul] with ω h1 h2
  rw [h1, Finset.sum_apply]; exact Finset.sum_congr rfl fun j _ ↦ h2 j

/-- Under a subfair odds sequence and nonnegative initial wealth `w₀ ≥ 0`, the cumulative wealth
process of any measurable causal betting strategy is a `P`-supermartingale with respect to
`prefixFiltration X hX` (with no boundedness assumption on `X`). -/
theorem supermartingale_gamblingWealthProcess {P : Measure Ω} [IsProbabilityMeasure P]
    {b : (s : ℕ) → (Fin s → Fin K → ℝ) → StdSimplex ℝ (Fin K)} (hb : ∀ s, Measurable (b s))
    {w₀ : ℝ} (hw₀ : 0 ≤ w₀) {X : ℕ → Ω → Fin K → ℝ} {hX : ∀ t, Measurable (X t)}
    (hSub : IsSubfairOddsSeq X hX P) :
    Supermartingale (gamblingWealthProcess b w₀ X) (prefixFiltration X hX) P := by
  let ℱ := prefixFiltration X hX
  have hadp := stronglyAdapted_gamblingWealthProcess hb w₀ hX
  have hW_nn := gamblingWealthProcess_nonneg b hw₀ hSub.1
  obtain ⟨hG_m, hG_int, hG_nn, hG_ce⟩ :=
    gamblingGainFactor_props (P := P) hb hX hSub.1 hSub.2.1
  have hcond (t : ℕ) :
      P[fun ω ↦ ∑ j : Fin K, (b t (fun i : Fin t ↦ X i.val ω)).weights j * X t ω j | ℱ t] ≤ᵐ[P]
        1 := by
    filter_upwards [hG_ce t, Filter.eventually_all.mpr (hSub.2.2 t)] with ω h1 h2
    rw [h1, Pi.one_apply]
    exact (Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (h2 j) ((b t _).weights_nonneg j)).trans_eq (by simp)
  have hstep (t : ℕ) : gamblingWealthProcess b w₀ X (t + 1) = gamblingWealthProcess b w₀ X t *
      fun ω ↦ ∑ j : Fin K, (b t (fun i : Fin t ↦ X i.val ω)).weights j * X t ω j :=
    funext (gamblingWealthProcess_succ b w₀ X t)
  have hint : ∀ t, Integrable (gamblingWealthProcess b w₀ X t) P := fun t ↦ by
    induction t with
    | zero => exact (funext (gamblingWealthProcess_zero b w₀ X)).symm ▸ integrable_const w₀
    | succ t ih =>
      rw [hstep t]
      exact (mul_step_setIntegral_le_and_eq (mΩ := mΩ) (P := P) (ℱ.le t) (hadp t) ih (hW_nn t)
        (hG_m t) (hG_int t) (hG_nn t) (hcond t)).1
  refine supermartingale_of_setIntegral_succ_le hadp hint fun t s hs ↦ ?_
  rw [hstep t]
  exact (mul_step_setIntegral_le_and_eq (mΩ := mΩ) (P := P) (ℱ.le t) (hadp t) (hint t) (hW_nn t)
    (hG_m t) (hG_int t) (hG_nn t) (hcond t)).2.1 s hs

/-- Under a fair odds sequence, the cumulative wealth process of any measurable causal betting
strategy is a `P`-martingale with respect to `prefixFiltration X hX` (with no boundedness
assumption on `X`). -/
theorem martingale_gamblingWealthProcess {P : Measure Ω} [IsProbabilityMeasure P]
    {b : (s : ℕ) → (Fin s → Fin K → ℝ) → StdSimplex ℝ (Fin K)} (hb : ∀ s, Measurable (b s))
    (w₀ : ℝ) {X : ℕ → Ω → Fin K → ℝ} {hX : ∀ t, Measurable (X t)}
    (hFair : IsFairOddsSeq X hX P) :
    Martingale (gamblingWealthProcess b w₀ X) (prefixFiltration X hX) P := by
  let ℱ := prefixFiltration X hX
  have hadp := stronglyAdapted_gamblingWealthProcess hb 1 hX
  have hint := (supermartingale_gamblingWealthProcess hb zero_le_one hFair.isSubfairOddsSeq).2.2
  obtain ⟨hG_m, hG_int, hG_nn, hG_ce⟩ :=
    gamblingGainFactor_props (P := P) hb hX hFair.1 hFair.2.1
  have hcond (t : ℕ) :
      P[fun ω ↦ ∑ j : Fin K, (b t (fun i : Fin t ↦ X i.val ω)).weights j * X t ω j | ℱ t] =ᵐ[P]
        1 := by
    filter_upwards [hG_ce t, Filter.eventually_all.mpr (hFair.2.2 t)] with ω h1 h2
    rw [h1, Pi.one_apply]
    exact (Finset.sum_congr rfl fun j _ ↦ by rw [h2 j]).trans (by simp)
  have hmart₁ : Martingale (gamblingWealthProcess b 1 X) ℱ P :=
    martingale_of_setIntegral_eq_succ hadp hint fun t s hs ↦ by
      rw [funext (gamblingWealthProcess_succ b 1 X t)]
      exact (mul_step_setIntegral_le_and_eq (mΩ := mΩ) (P := P) (ℱ.le t) (hadp t) (hint t)
        (gamblingWealthProcess_nonneg b zero_le_one hFair.1 t)
        (hG_m t) (hG_int t) (hG_nn t) (hcond t).le).2.2 (hcond t) s hs
  have hscale : gamblingWealthProcess b w₀ X = w₀ • gamblingWealthProcess b 1 X :=
    funext fun t ↦ funext fun ω ↦ gamblingWealth_eq_mul_one b w₀ t (fun i ↦ X i.val ω)
  exact hscale ▸ hmart₁.smul w₀

end Filtered

end GamblingStochastic

end Papers.arxiv_2207_12382
