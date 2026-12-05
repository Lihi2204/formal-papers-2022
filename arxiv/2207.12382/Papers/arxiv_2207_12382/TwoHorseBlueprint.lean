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

public import Papers.arxiv_2207_12382.Gambling

import Mathlib.Probability.Distributions.Bernoulli

/-!
# Continuous Two-Horse Race and Confidence-Sequence Blueprint

This module formalizes the continuous two-horse race reduction and the sequentially valid
confidence-set blueprint for `[0, 1]`-bounded stochastic processes under standard Lean axioms:

- **Continuous two-horse race odds and signed stake reindexing**: odds vectors `twoHorseOddsVec`,
  centered stake `scaledBet`, equivalence between multiplicative horse-race returns and linear
  signed betting factors, and interval bijection `mem_Icc_iff_scaledBet_mem_Icc`.
- **Filtration invariance and martingale/submartingale dichotomy**: equality of generated prefix
  filtrations `prefixFiltration_twoHorseOddsVec`, the true-mean martingale property
  `martingale_twoHorseWealthProcess_of_eq`, and the false-mean strict submartingale converse
  `exists_strictSubmartingale_twoHorseWealthProcess_of_ne`.
- **Sequentially valid confidence sets**: pathwise antitone `blueprintConfidenceSet`, Ville's bound
  `ville_twoHorseWealthProcess_le`, time-uniform `1 - δ` coverage
  `blueprintConfidenceSet_coverage`, and a non-degenerate Bernoulli witness
  `exists_nontrivial_twoHorseBlueprint`.

## Main declarations

- `Papers.arxiv_2207_12382.twoHorse_discrete_gain_eq_rpow`,
  `Papers.arxiv_2207_12382.twoHorseOddsVec`,
  `Papers.arxiv_2207_12382.scaledBet`,
  `Papers.arxiv_2207_12382.twoHorse_gain_eq_one_add_scaledBet_mul`,
  `Papers.arxiv_2207_12382.mem_Icc_iff_scaledBet_mem_Icc`
- `Papers.arxiv_2207_12382.twoHorseWealthProcess`,
  `Papers.arxiv_2207_12382.prefixFiltration_twoHorseOddsVec`,
  `Papers.arxiv_2207_12382.martingale_twoHorseWealthProcess_of_eq`,
  `Papers.arxiv_2207_12382.exists_strictSubmartingale_twoHorseWealthProcess_of_ne`
- `Papers.arxiv_2207_12382.blueprintConfidenceSet`,
  `Papers.arxiv_2207_12382.blueprintConfidenceSet_antitone`,
  `Papers.arxiv_2207_12382.ville_twoHorseWealthProcess_le`,
  `Papers.arxiv_2207_12382.blueprintConfidenceSet_coverage`,
  `Papers.arxiv_2207_12382.exists_nontrivial_twoHorseBlueprint`

## Source correspondence

From `arXiv:2207.12382` (`main_text.tex`):

- `\label{sec:blueprint}`, `\eqref{eq:odds_vector}`,
  `\eqref{eq:apply_ville}`, `\eqref{eq:signed_betting}` (`main_text.tex:123–253`):
  `Papers.arxiv_2207_12382.twoHorse_discrete_gain_eq_rpow`,
  `Papers.arxiv_2207_12382.twoHorseOddsVec`,
  `Papers.arxiv_2207_12382.scaledBet`,
  `Papers.arxiv_2207_12382.twoHorse_gain_eq_one_add_scaledBet_mul`,
  `Papers.arxiv_2207_12382.mem_Icc_iff_scaledBet_mem_Icc`,
  `Papers.arxiv_2207_12382.twoHorseWealthProcess`,
  `Papers.arxiv_2207_12382.prefixFiltration_twoHorseOddsVec`,
  `Papers.arxiv_2207_12382.martingale_twoHorseWealthProcess_of_eq`,
  `Papers.arxiv_2207_12382.exists_strictSubmartingale_twoHorseWealthProcess_of_ne`,
  `Papers.arxiv_2207_12382.blueprintConfidenceSet`,
  `Papers.arxiv_2207_12382.blueprintConfidenceSet_antitone`,
  `Papers.arxiv_2207_12382.ville_twoHorseWealthProcess_le`,
  `Papers.arxiv_2207_12382.blueprintConfidenceSet_coverage`.
-/

public section

namespace Papers.arxiv_2207_12382

open Filter Function Set Topology MeasureTheory ProbabilityTheory Convexity
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

/-! ### Continuous two-horse race and the confidence-sequence blueprint -/

section TwoHorseBlueprint

/-- For binary outcomes `c ∈ ({0, 1} : Set ℝ)`, the additive two-horse multiplicative gain
`o₁ * c * b + o₂ * (1 - c) * (1 - b)` coincides with the product form
`(o₁ * b) ^ c * (o₂ * (1 - b)) ^ (1 - c)`. -/
theorem twoHorse_discrete_gain_eq_rpow {c : ℝ} (hc : c ∈ ({0, 1} : Set ℝ)) (o₁ o₂ b : ℝ) :
    o₁ * c * b + o₂ * (1 - c) * (1 - b) = (o₁ * b) ^ c * (o₂ * (1 - b)) ^ (1 - c) := by
  rcases hc with rfl | rfl <;> simp [mul_comm, mul_left_comm]

/-- Continuous two-horse race odds vector `![y / m, (1 - y) / (1 - m)]` parameterized by candidate
mean `m` and observation `y`. -/
noncomputable def twoHorseOddsVec (y m : ℝ) : Fin 2 → ℝ := ![y / m, (1 - y) / (1 - m)]

theorem twoHorseOddsVec_def (y m : ℝ) :
    twoHorseOddsVec y m = ![y / m, (1 - y) / (1 - m)] := by rfl

@[simp, grind =]
theorem twoHorseOddsVec_zero (y m : ℝ) : twoHorseOddsVec y m 0 = y / m := by rfl

@[simp, grind =]
theorem twoHorseOddsVec_one (y m : ℝ) : twoHorseOddsVec y m 1 = (1 - y) / (1 - m) := by rfl

/-- Measurability of `y ↦ twoHorseOddsVec y m` for fixed `m : ℝ`. -/
theorem measurable_twoHorseOddsVec (m : ℝ) : Measurable fun y : ℝ ↦ twoHorseOddsVec y m := by
  refine Measurable.of_eval fun j ↦ ?_
  fin_cases j
  · simpa using measurable_id.div_const m
  · simpa using (measurable_const.sub measurable_id).div_const (1 - m)

/-- Nonnegativity of `twoHorseOddsVec y m` when `y ∈ [0, 1]` and `m ∈ (0, 1)`. -/
theorem twoHorseOddsVec_nonneg {y m : ℝ} (hy : y ∈ Set.Icc 0 1) (hm : m ∈ Set.Ioo 0 1)
    (j : Fin 2) : 0 ≤ twoHorseOddsVec y m j := by
  fin_cases j
  · exact div_nonneg hy.1 hm.1.le
  · exact div_nonneg (sub_nonneg.mpr hy.2) (sub_pos.mpr hm.2).le

/-- Signed stake reindexing `λ(m) = b / (m * (1 - m)) - 1 / (1 - m)` translating a horse-race bet
`b ∈ [0, 1]` into a centered linear stake against `(y - m)`. -/
noncomputable def scaledBet (b m : ℝ) : ℝ := b / (m * (1 - m)) - 1 / (1 - m)

theorem scaledBet_def :
    scaledBet = fun b m : ℝ ↦ b / (m * (1 - m)) - 1 / (1 - m) := by rfl

@[simp, grind =]
theorem scaledBet_apply (b m : ℝ) :
    scaledBet b m = b / (m * (1 - m)) - 1 / (1 - m) := by rfl

/-- Equivalence between the continuous two-horse multiplicative gain and the centered linear
betting factor `1 + scaledBet b m * (y - m)` for `m ∈ (0, 1)`. -/
theorem twoHorse_gain_eq_one_add_scaledBet_mul {m : ℝ} (hm : m ∈ Set.Ioo 0 1) (y b : ℝ) :
    y / m * b + (1 - y) / (1 - m) * (1 - b) = 1 + scaledBet b m * (y - m) := by
  have hm0 : m ≠ 0 := hm.1.ne'
  have hm1 : 1 - m ≠ 0 := (sub_pos.mpr hm.2).ne'
  rw [scaledBet_apply]; field_simp [hm0, hm1]; ring

/-- Inner product of any simplex bet `p : StdSimplex ℝ (Fin 2)` with `twoHorseOddsVec y m` equals
`1 + scaledBet (p.weights 0) m * (y - m)` when `m ∈ (0, 1)`. -/
theorem sum_weights_mul_twoHorseOddsVec_eq {m : ℝ} (hm : m ∈ Set.Ioo 0 1) (y : ℝ)
    (p : StdSimplex ℝ (Fin 2)) :
    (∑ j : Fin 2, p.weights j * twoHorseOddsVec y m j) =
      1 + scaledBet (p.weights 0) m * (y - m) := by
  have hp1 : p.weights 1 = 1 - p.weights 0 := by linarith [p.total_fin_two]
  rw [Fin.sum_univ_two, twoHorseOddsVec_zero, twoHorseOddsVec_one, hp1,
    mul_comm (p.weights 0), mul_comm (1 - p.weights 0)]
  exact twoHorse_gain_eq_one_add_scaledBet_mul hm y (p.weights 0)

/-- For `m ∈ (0, 1)`, a horse-race bet fraction `b` lies in `[0, 1]` if and only if its scaled bet
`scaledBet b m` lies in `[-(1 / (1 - m)), 1 / m]`. -/
theorem mem_Icc_iff_scaledBet_mem_Icc {m : ℝ} (hm : m ∈ Set.Ioo 0 1) {b : ℝ} :
    b ∈ Set.Icc 0 1 ↔ scaledBet b m ∈ Set.Icc (-(1 / (1 - m))) (1 / m) := by
  have hm0 : 0 < m := hm.1
  have hm1 : 0 < 1 - m := sub_pos.mpr hm.2
  have hprod : 0 < m * (1 - m) := mul_pos hm0 hm1
  have halg : 1 / (m * (1 - m)) - 1 / (1 - m) = 1 / m := by field_simp [hm0.ne', hm1.ne']
  rw [scaledBet_apply]
  constructor
  · rintro ⟨hb0, hb1⟩
    exact ⟨by linarith [div_nonneg hb0 hprod.le],
      by linarith [div_le_div_of_nonneg_right hb1 hprod.le]⟩
  · rintro ⟨hlo, hhi⟩
    have hnn : 0 ≤ b / (m * (1 - m)) := by linarith
    refine ⟨(div_nonneg_iff.mp hnn).elim (fun h ↦ h.1) (fun h ↦ absurd h.2 (not_le.mpr hprod)),
      ?_⟩
    have hle : b / (m * (1 - m)) ≤ 1 / (m * (1 - m)) := by linarith
    rwa [div_le_div_iff_of_pos_right hprod] at hle

section TwoHorseProcess

variable {Ω : Type*}

/-- Cumulative wealth process for the continuous two-horse race with candidate parameter `m` driven
by `[0, 1]`-valued sequential observations `Y : ℕ → Ω → ℝ`. -/
noncomputable def twoHorseWealthProcess
    (b : (s : ℕ) → (Fin s → Fin 2 → ℝ) → StdSimplex ℝ (Fin 2))
    (w₀ : ℝ) (Y : ℕ → Ω → ℝ) (m : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  gamblingWealthProcess b w₀ (fun s ω' ↦ twoHorseOddsVec (Y s ω') m) t ω

theorem twoHorseWealthProcess_def (b : (s : ℕ) → (Fin s → Fin 2 → ℝ) → StdSimplex ℝ (Fin 2))
    (w₀ : ℝ) (Y : ℕ → Ω → ℝ) (m : ℝ) (t : ℕ) (ω : Ω) :
    twoHorseWealthProcess b w₀ Y m t ω =
      gamblingWealthProcess b w₀ (fun s ω' ↦ twoHorseOddsVec (Y s ω') m) t ω := by rfl

@[simp, grind =]
theorem twoHorseWealthProcess_zero (b : (s : ℕ) → (Fin s → Fin 2 → ℝ) → StdSimplex ℝ (Fin 2))
    (w₀ : ℝ) (Y : ℕ → Ω → ℝ) (m : ℝ) (ω : Ω) :
    twoHorseWealthProcess b w₀ Y m 0 ω = w₀ := by simp [twoHorseWealthProcess]

@[simp, grind =]
theorem twoHorseWealthProcess_succ (b : (s : ℕ) → (Fin s → Fin 2 → ℝ) → StdSimplex ℝ (Fin 2))
    (w₀ : ℝ) (Y : ℕ → Ω → ℝ) (m : ℝ) (t : ℕ) (ω : Ω) :
    twoHorseWealthProcess b w₀ Y m (t + 1) ω = twoHorseWealthProcess b w₀ Y m t ω *
      ∑ j : Fin 2, (b t (fun i : Fin t ↦ twoHorseOddsVec (Y i.val ω) m)).weights j *
        twoHorseOddsVec (Y t ω) m j :=
  gamblingWealthProcess_succ b w₀ (fun s ω' ↦ twoHorseOddsVec (Y s ω') m) t ω

/-- Nonnegativity of `twoHorseWealthProcess` when `0 ≤ w₀`, `Y t ω ∈ [0, 1]`, and `m ∈ (0, 1)`. -/
theorem twoHorseWealthProcess_nonneg (b : (s : ℕ) → (Fin s → Fin 2 → ℝ) → StdSimplex ℝ (Fin 2))
    {w₀ : ℝ} (hw₀ : 0 ≤ w₀) {Y : ℕ → Ω → ℝ} (hY_mem : ∀ t ω, Y t ω ∈ Set.Icc 0 1)
    {m : ℝ} (hm : m ∈ Set.Ioo 0 1) (t : ℕ) (ω : Ω) :
    0 ≤ twoHorseWealthProcess b w₀ Y m t ω :=
  gamblingWealthProcess_nonneg b hw₀ (fun s ω' j ↦ twoHorseOddsVec_nonneg (hY_mem s ω') hm j) t ω

end TwoHorseProcess

/-- For `m ∈ (0, 1)`, the prefix filtration generated by `twoHorseOddsVec (Y t ·) m` coincides with
`prefixFiltration Y hY_meas` because `y ↦ ![y / m, (1 - y) / (1 - m)]` admits the measurable left
inverse `v ↦ m * v 0`. -/
theorem prefixFiltration_twoHorseOddsVec {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (Y : ℕ → Ω → ℝ) (hY_meas : ∀ t, Measurable (Y t)) {m : ℝ} (hm : m ∈ Set.Ioo 0 1)
    {hX_meas : ∀ t, Measurable fun ω ↦ twoHorseOddsVec (Y t ω) m} :
    prefixFiltration (fun t ω ↦ twoHorseOddsVec (Y t ω) m) hX_meas =
      prefixFiltration Y hY_meas := by
  refine le_antisymm
    (prefixFiltration_comp_le Y hY_meas (fun _ y ↦ twoHorseOddsVec y m)
      fun _ ↦ measurable_twoHorseOddsVec m) fun n ↦ ?_
  refine iSup₂_le fun k hk ↦ le_iSup₂_of_le k hk ?_
  have hrec : Y k = (fun v : Fin 2 → ℝ ↦ m * v 0) ∘ (fun ω ↦ twoHorseOddsVec (Y k ω) m) := by
    ext ω; simp [mul_div_cancel₀ _ hm.1.ne']
  rw [hrec, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_const.mul (measurable_pi_apply 0)).comap_le

private lemma integrable_of_mem_Icc_zero_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf_meas : Measurable f)
    (hf_mem : ∀ ω, f ω ∈ Set.Icc (0 : ℝ) 1) : Integrable f P := by
  refine Integrable.of_bound hf_meas.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hf_mem ω).1]; exact (hf_mem ω).2

/-- **Martingale characterization of the continuous two-horse race (`m = μ`)**: if `Y t` takes
values in `[0, 1]` and satisfies `P[Y t | prefixFiltration Y hY_meas t] = μ` almost everywhere for
some `μ ∈ (0, 1)`, then `twoHorseWealthProcess b w₀ Y μ` is a `P`-martingale for every measurable
causal betting strategy `b`. -/
theorem martingale_twoHorseWealthProcess_of_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY_meas : ∀ t, Measurable (Y t)) (hY_mem : ∀ t ω, Y t ω ∈ Set.Icc 0 1)
    {μ : ℝ} (hμ : μ ∈ Set.Ioo 0 1)
    (hY_mean : ∀ t, P[Y t | (prefixFiltration Y hY_meas) t] =ᵐ[P] fun _ ↦ μ)
    {b : (s : ℕ) → (Fin s → Fin 2 → ℝ) → StdSimplex ℝ (Fin 2)}
    (hb : ∀ s, Measurable (b s)) (w₀ : ℝ) :
    Martingale (twoHorseWealthProcess b w₀ Y μ) (prefixFiltration Y hY_meas) P := by
  let X : ℕ → Ω → Fin 2 → ℝ := fun t ω ↦ twoHorseOddsVec (Y t ω) μ
  have hX_meas (t : ℕ) : Measurable (X t) := (measurable_twoHorseOddsVec μ).comp (hY_meas t)
  have hfil : prefixFiltration X hX_meas = prefixFiltration Y hY_meas :=
    prefixFiltration_twoHorseOddsVec Y hY_meas hμ
  have hY_int (t : ℕ) : Integrable (Y t) P := integrable_of_mem_Icc_zero_one (hY_meas t) (hY_mem t)
  have hFair : IsFairOddsSeq X hX_meas P := by
    rw [isFairOddsSeq_iff]
    refine ⟨fun t ω j ↦ twoHorseOddsVec_nonneg (hY_mem t ω) hμ j, fun t j ↦ ?_, fun t j ↦ ?_⟩
    · fin_cases j
      · exact (hY_int t).div_const μ
      · exact ((integrable_const 1).sub (hY_int t)).div_const (1 - μ)
    · rw [hfil]
      let ℱ := prefixFiltration Y hY_meas
      fin_cases j
      · change P[fun ω ↦ Y t ω / μ | ℱ t] =ᵐ[P] 1
        have hdiv : (fun ω ↦ Y t ω / μ) = μ⁻¹ • Y t := by ext ω; simp [div_eq_inv_mul]
        rw [hdiv]
        filter_upwards [condExp_smul μ⁻¹ (Y t) (ℱ t), hY_mean t] with ω h1 h2
        rw [h1, Pi.smul_apply, h2, smul_eq_mul, inv_mul_cancel₀ hμ.1.ne', Pi.one_apply]
      · change P[fun ω ↦ (1 - Y t ω) / (1 - μ) | ℱ t] =ᵐ[P] 1
        have hdiv : (fun ω ↦ (1 - Y t ω) / (1 - μ)) =
            (1 - μ)⁻¹ • ((fun _ : Ω ↦ (1 : ℝ)) - Y t) := by ext ω; simp [div_eq_inv_mul]
        rw [hdiv]
        filter_upwards [condExp_smul (1 - μ)⁻¹ ((fun _ : Ω ↦ (1 : ℝ)) - Y t) (ℱ t),
          condExp_sub (integrable_const 1) (hY_int t) (ℱ t), hY_mean t] with ω h1 h2 h3
        rw [h1, Pi.smul_apply, h2, Pi.sub_apply, condExp_const (ℱ.le t) 1, h3, smul_eq_mul,
          inv_mul_cancel₀ (sub_pos.mpr hμ.2).ne', Pi.one_apply]
  rw [← hfil]
  exact martingale_gamblingWealthProcess hb w₀ hFair

private lemma twoHorse_constBet_gain_bounds {β m y : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hm : m ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    0 < β * (y / m) + (1 - β) * ((1 - y) / (1 - m)) ∧
      β * (y / m) + (1 - β) * ((1 - y) / (1 - m)) ≤ β / m + (1 - β) / (1 - m) := by
  have h1m : 0 < 1 - m := sub_pos.mpr hm.2
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  refine ⟨?_, ?_⟩
  · by_cases hy0 : y = 0
    · subst hy0; simp [hm.2, hβ.2]
    · exact add_pos_of_pos_of_nonneg (mul_pos hβ.1 (div_pos (lt_of_le_of_ne hy.1 (Ne.symm hy0))
        hm.1)) (mul_nonneg h1β.le (div_nonneg (sub_nonneg.mpr hy.2) h1m.le))
  · have h1 : β * (y / m) ≤ β / m := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hβ.1.le hy.2) hm.1.le
    have h2 : (1 - β) * ((1 - y) / (1 - m)) ≤ (1 - β) / (1 - m) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right h1β.le (sub_le_self 1 hy.1)) h1m.le
    exact add_le_add h1 h2

/-- **Strict submartingale converse (`m ≠ μ`)**: if `Y t` takes values in `[0, 1]` with conditional
mean `μ ∈ (0, 1)`, `m ∈ (0, 1)` satisfies `m ≠ μ`, and `w₀ > 0`, then there exists a measurable
causal betting strategy `b` such that `twoHorseWealthProcess b w₀ Y m` is a `P`-submartingale whose
conditional and unconditional expectations strictly increase at every step `t`. -/
theorem exists_strictSubmartingale_twoHorseWealthProcess_of_ne {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY_meas : ∀ t, Measurable (Y t)) (hY_mem : ∀ t ω, Y t ω ∈ Set.Icc 0 1)
    {μ m : ℝ} (hμ : μ ∈ Set.Ioo 0 1) (hm : m ∈ Set.Ioo 0 1) (hne : m ≠ μ)
    (hY_mean : ∀ t, P[Y t | (prefixFiltration Y hY_meas) t] =ᵐ[P] fun _ ↦ μ)
    {w₀ : ℝ} (hw₀ : 0 < w₀) :
    ∃ b : (s : ℕ) → (Fin s → Fin 2 → ℝ) → StdSimplex ℝ (Fin 2),
      (∀ s, Measurable (b s)) ∧
        Submartingale (twoHorseWealthProcess b w₀ Y m) (prefixFiltration Y hY_meas) P ∧
        (∀ t, ∀ᵐ ω ∂P, twoHorseWealthProcess b w₀ Y m t ω <
          P[twoHorseWealthProcess b w₀ Y m (t + 1) | (prefixFiltration Y hY_meas) t] ω) ∧
        (∀ t, ∫ ω, twoHorseWealthProcess b w₀ Y m t ω ∂P <
          ∫ ω, twoHorseWealthProcess b w₀ Y m (t + 1) ω ∂P) := by
  let p₀ : StdSimplex ℝ (Fin 2) :=
    { weights := Finsupp.equivFunOnFinite.symm ![μ, 1 - μ]
      nonneg := fun j ↦ by fin_cases j <;> simp [hμ.1.le, (sub_pos.mpr hμ.2).le]
      total := by simp [Finsupp.sum_fintype] }
  let b : (s : ℕ) → (Fin s → Fin 2 → ℝ) → StdSimplex ℝ (Fin 2) := fun _ _ ↦ p₀
  have hb_meas : ∀ s, Measurable (b s) := fun _ ↦ measurable_const
  let ℱ := prefixFiltration Y hY_meas
  let W := twoHorseWealthProcess b w₀ Y m
  have hX_meas (t : ℕ) : Measurable fun ω ↦ twoHorseOddsVec (Y t ω) m :=
    (measurable_twoHorseOddsVec m).comp (hY_meas t)
  have hadp : StronglyAdapted ℱ W := by
    dsimp only [ℱ, W]
    rw [← prefixFiltration_twoHorseOddsVec Y hY_meas hm (hX_meas := hX_meas)]
    exact stronglyAdapted_gamblingWealthProcess hb_meas w₀ hX_meas
  let g : ℝ → ℝ := fun y ↦ ∑ j : Fin 2, p₀.weights j * twoHorseOddsVec y m j
  have hg_eq (y : ℝ) : g y = 1 + scaledBet μ m * (y - m) :=
    sum_weights_mul_twoHorseOddsVec_eq hm y p₀
  let B : ℝ := μ / m + (1 - μ) / (1 - m)
  have hB_pos : 0 < B :=
    add_pos (div_pos hμ.1 hm.1) (div_pos (sub_pos.mpr hμ.2) (sub_pos.mpr hm.2))
  have hg_bds {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) : 0 < g y ∧ g y ≤ B := by
    simpa [g, Fin.sum_univ_two, p₀, B] using twoHorse_constBet_gain_bounds hμ hm hy
  have hW_succ (t : ℕ) (ω : Ω) : W (t + 1) ω = W t ω * g (Y t ω) :=
    twoHorseWealthProcess_succ b w₀ Y m t ω
  have hW_pos_bdd : ∀ t ω, 0 < W t ω ∧ W t ω ≤ w₀ * B ^ t := fun t ↦ by
    induction t with
    | zero => intro ω; simp [W, hw₀]
    | succ t ih =>
      intro ω; rw [hW_succ]
      obtain ⟨hgp, hgle⟩ := hg_bds (hY_mem t ω)
      refine ⟨mul_pos (ih ω).1 hgp, ?_⟩
      exact (mul_le_mul (ih ω).2 hgle hgp.le
        (mul_nonneg hw₀.le (pow_nonneg hB_pos.le t))).trans_eq (by ring)
  have hW_int (t : ℕ) : Integrable (W t) P := by
    refine Integrable.of_bound ((hadp t).mono (ℱ.le t)).aestronglyMeasurable (w₀ * B ^ t)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (hW_pos_bdd t ω).1]; exact (hW_pos_bdd t ω).2
  let γ : ℝ := 1 + scaledBet μ m * (μ - m)
  have hγ_gt_one : 1 < γ := by
    have hm_prod : 0 < m * (1 - m) := mul_pos hm.1 (sub_pos.mpr hm.2)
    have hsbet : scaledBet μ m = (μ - m) / (m * (1 - m)) := by
      rw [scaledBet_apply]; field_simp [hm.1.ne', (sub_pos.mpr hm.2).ne']
    dsimp only [γ]; rw [hsbet, div_mul_eq_mul_div]
    linarith [div_pos (mul_self_pos.mpr (sub_ne_zero.mpr hne.symm)) hm_prod]
  have hce_step (t : ℕ) : P[W (t + 1) | ℱ t] =ᵐ[P] fun ω ↦ W t ω * γ := by
    have hY_int := integrable_of_mem_Icc_zero_one (P := P) (hY_meas t) (hY_mem t)
    have hg_lin : (fun ω' ↦ g (Y t ω')) = (fun _ : Ω ↦ (1 : ℝ)) +
        scaledBet μ m • (Y t - fun _ : Ω ↦ m) := by
      ext ω'; simp only [hg_eq, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have hsub_int : Integrable (Y t - fun _ : Ω ↦ m) P := hY_int.sub (integrable_const m)
    have hgY_int : Integrable (fun ω ↦ g (Y t ω)) P :=
      hg_lin ▸ (integrable_const 1).add (hsub_int.smul (scaledBet μ m))
    have hfun : W (t + 1) = W t * (fun ω ↦ g (Y t ω)) := funext (hW_succ t)
    have hprod_ce := condExp_mul_of_stronglyMeasurable_left (hadp t) (hfun ▸ hW_int (t + 1)) hgY_int
    have hg_ce : P[fun ω' ↦ g (Y t ω') | ℱ t] =ᵐ[P] fun _ ↦ γ := by
      rw [hg_lin]
      filter_upwards [condExp_add (integrable_const 1) (hsub_int.smul (scaledBet μ m)) (ℱ t),
        condExp_smul (scaledBet μ m) (Y t - fun _ : Ω ↦ m) (ℱ t),
        condExp_sub hY_int (integrable_const m) (ℱ t), hY_mean t] with ω ha hb hc hd
      rw [ha, Pi.add_apply, condExp_const (ℱ.le t) 1, hb, Pi.smul_apply, smul_eq_mul,
        hc, Pi.sub_apply, condExp_const (ℱ.le t) m, hd]
    filter_upwards [hfun ▸ hprod_ce, hg_ce] with ω h1 h2; rw [h1, Pi.mul_apply, h2]
  have hstrict_ae (t : ℕ) : ∀ᵐ ω ∂P, W t ω < P[W (t + 1) | ℱ t] ω := by
    filter_upwards [hce_step t] with ω hω
    exact hω ▸ lt_mul_of_one_lt_right (hW_pos_bdd t ω).1 hγ_gt_one
  refine ⟨b, hb_meas, submartingale_nat hadp hW_int fun t ↦ (hstrict_ae t).mono fun _ ↦ le_of_lt,
    hstrict_ae, fun t ↦ ?_⟩
  have hsupp : Function.support (W t) = Set.univ :=
    Set.eq_univ_of_forall fun ω ↦ (hW_pos_bdd t ω).1.ne'
  have hpos_int : 0 < ∫ ω, W t ω ∂P :=
    (integral_pos_iff_support_of_nonneg (fun ω ↦ (hW_pos_bdd t ω).1.le) (hW_int t)).mpr
      (by simp [hsupp])
  rw [← integral_condExp (ℱ.le t) (f := W (t + 1)), integral_congr_ae (hce_step t),
    integral_mul_const]
  exact lt_mul_of_one_lt_right hpos_int hγ_gt_one

/-- Blueprint confidence set `{m ∈ (0, 1) | ∀ i ∈ [1, t], W_i(m) / w₀ < 1 / δ}`. -/
def blueprintConfidenceSet {Ω : Type*}
    (b : ℝ → (s : ℕ) → (Fin s → Fin 2 → ℝ) → StdSimplex ℝ (Fin 2))
    (w₀ : ℝ) (Y : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) (δ : ℝ) : Set ℝ :=
  {m ∈ Set.Ioo (0 : ℝ) 1 | ∀ i ∈ Set.Icc 1 t, twoHorseWealthProcess (b m) w₀ Y m i ω / w₀ < 1 / δ}

theorem blueprintConfidenceSet_def {Ω : Type*}
    (b : ℝ → (s : ℕ) → (Fin s → Fin 2 → ℝ) → StdSimplex ℝ (Fin 2))
    (w₀ : ℝ) (Y : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) (δ : ℝ) :
    blueprintConfidenceSet b w₀ Y t ω δ = {m ∈ Set.Ioo (0 : ℝ) 1 | ∀ i ∈ Set.Icc 1 t,
      twoHorseWealthProcess (b m) w₀ Y m i ω / w₀ < 1 / δ} := by rfl

@[simp, grind =]
theorem mem_blueprintConfidenceSet_iff {Ω : Type*}
    {b : ℝ → (s : ℕ) → (Fin s → Fin 2 → ℝ) → StdSimplex ℝ (Fin 2)}
    {w₀ : ℝ} {Y : ℕ → Ω → ℝ} {t : ℕ} {ω : Ω} {δ m : ℝ} :
    m ∈ blueprintConfidenceSet b w₀ Y t ω δ ↔ m ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ i ∈ Set.Icc 1 t, twoHorseWealthProcess (b m) w₀ Y m i ω / w₀ < 1 / δ := by rfl

@[simp, grind =]
theorem blueprintConfidenceSet_zero {Ω : Type*}
    (b : ℝ → (s : ℕ) → (Fin s → Fin 2 → ℝ) → StdSimplex ℝ (Fin 2))
    (w₀ : ℝ) (Y : ℕ → Ω → ℝ) (ω : Ω) (δ : ℝ) :
    blueprintConfidenceSet b w₀ Y 0 ω δ = Set.Ioo 0 1 := by ext m; simp

/-- Pathwise antitonicity of `blueprintConfidenceSet`: `C_t ⊆ C_s` whenever `s ≤ t`. -/
theorem blueprintConfidenceSet_antitone {Ω : Type*}
    (b : ℝ → (s : ℕ) → (Fin s → Fin 2 → ℝ) → StdSimplex ℝ (Fin 2))
    (w₀ : ℝ) (Y : ℕ → Ω → ℝ) (ω : Ω) (δ : ℝ) :
    Antitone fun t ↦ blueprintConfidenceSet b w₀ Y t ω δ :=
  fun _ _ hst _ hm ↦ ⟨hm.1, fun i hi ↦ hm.2 i ⟨hi.1, hi.2.trans hst⟩⟩

/-- Application of Ville's inequality to the true-mean continuous two-horse wealth process. -/
theorem ville_twoHorseWealthProcess_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY_meas : ∀ t, Measurable (Y t)) (hY_mem : ∀ t ω, Y t ω ∈ Set.Icc 0 1)
    {μ : ℝ} (hμ : μ ∈ Set.Ioo 0 1)
    (hY_mean : ∀ t, P[Y t | (prefixFiltration Y hY_meas) t] =ᵐ[P] fun _ ↦ μ)
    {b : ℝ → (s : ℕ) → (Fin s → Fin 2 → ℝ) → StdSimplex ℝ (Fin 2)}
    (hb : ∀ s, Measurable (b μ s)) {w₀ : ℝ} (hw₀ : 0 < w₀) {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | ENNReal.ofReal (1 / δ) ≤
      ⨆ t : {t : ℕ // 1 ≤ t},
        ENNReal.ofReal (twoHorseWealthProcess (b μ) w₀ Y μ t ω / w₀)} ≤ δ := by
  have hmart := martingale_twoHorseWealthProcess_of_eq hY_meas hY_mem hμ hY_mean hb w₀
  simpa only [twoHorseWealthProcess_zero] using ville_iSup_div_ge hmart.supermartingale
    (twoHorseWealthProcess_nonneg (b μ) hw₀.le hY_mem hμ) (fun _ ↦ by simpa using hw₀) hδ

/-- **Time-uniform `1 - δ` coverage of `blueprintConfidenceSet`**: under `[0, 1]`-valued
observations `Y` with conditional mean `μ ∈ (0, 1)`, initial wealth `w₀ > 0`, and `δ > 0`,
`1 - δ ≤ P.real {ω | ∀ t ≥ 1, μ ∈ blueprintConfidenceSet b w₀ Y t ω δ}`. -/
theorem blueprintConfidenceSet_coverage {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY_meas : ∀ t, Measurable (Y t)) (hY_mem : ∀ t ω, Y t ω ∈ Set.Icc 0 1)
    {μ : ℝ} (hμ : μ ∈ Set.Ioo 0 1)
    (hY_mean : ∀ t, P[Y t | (prefixFiltration Y hY_meas) t] =ᵐ[P] fun _ ↦ μ)
    {b : ℝ → (s : ℕ) → (Fin s → Fin 2 → ℝ) → StdSimplex ℝ (Fin 2)}
    (hb : ∀ s, Measurable (b μ s)) {w₀ : ℝ} (hw₀ : 0 < w₀) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ P.real {ω | ∀ t ≥ 1, μ ∈ blueprintConfidenceSet b w₀ Y t ω δ} := by
  let W := twoHorseWealthProcess (b μ) w₀ Y μ
  let S : Set Ω := {ω | ∀ t ≥ 1, μ ∈ blueprintConfidenceSet b w₀ Y t ω δ}
  have hS_eq : S = ⋂ (i : ℕ) (_ : 1 ≤ i), {ω | W i ω / w₀ < 1 / δ} := by
    ext ω; simp only [S, mem_ofPred_eq, mem_blueprintConfidenceSet_iff, mem_Icc, mem_iInter]
    exact ⟨fun h i hi ↦ (h i hi).2 i ⟨hi, le_rfl⟩, fun h t _ ↦ ⟨hμ, fun i hi ↦ h i hi.1⟩⟩
  have hmart := martingale_twoHorseWealthProcess_of_eq hY_meas hY_mem hμ hY_mean hb w₀
  have hW_meas (i : ℕ) : Measurable (W i) :=
    ((hmart.stronglyAdapted i).mono ((prefixFiltration Y hY_meas).le i)).measurable
  have hS_meas : MeasurableSet S := hS_eq ▸ MeasurableSet.iInter fun i ↦
    MeasurableSet.iInter fun _ ↦ measurableSet_lt ((hW_meas i).div_const w₀) measurable_const
  have hcompl : Sᶜ = {ω | ∃ i ≥ 1, 1 / δ ≤ W i ω / W 0 ω} := by ext ω; simp [hS_eq, W, not_lt]
  have hville : P.real Sᶜ ≤ δ := hcompl ▸ ville_exists_div_ge hmart.supermartingale
    (twoHorseWealthProcess_nonneg (b μ) hw₀.le hY_mem hμ) (fun _ ↦ by simpa [W] using hw₀) hδ
  linarith [probReal_compl_eq_one_sub (μ := P) hS_meas]

/-- Non-degenerate stochastic Bernoulli witness simultaneously satisfying all hypotheses of the
continuous two-horse blueprint theorems with non-constant `Y 0` and strictly growing filtration. -/
theorem exists_nontrivial_twoHorseBlueprint :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (Y : ℕ → Bool → ℝ)
      (hY_meas : ∀ t, Measurable (Y t)), Y 0 true ≠ Y 0 false ∧
      prefixFiltration Y hY_meas 0 ≠ prefixFiltration Y hY_meas 1 ∧
      (∀ t ω, Y t ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ t, P[Y t | (prefixFiltration Y hY_meas) t] =ᵐ[P] fun _ ↦ (2⁻¹ : ℝ)) := by
  let P : Measure Bool := bernoulliMeasure true false ⟨2⁻¹, by constructor <;> norm_num⟩
  let Y : ℕ → Bool → ℝ := fun t ω ↦ match t with | 0 => if ω then 1 else 0 | _ + 1 => 2⁻¹
  have hY_meas : ∀ t, Measurable (Y t) := fun _ ↦ measurable_of_countable _
  have hfil_ne : prefixFiltration Y hY_meas 0 ≠ prefixFiltration Y hY_meas 1 := fun heq ↦ by
    have hm0 := heq.symm ▸ measurable_prefixFiltration_succ Y hY_meas 0
    rw [prefixFiltration_zero] at hm0
    rcases MeasurableSpace.measurableSet_bot_iff.mp (hm0 (measurableSet_Ioi (a := (2⁻¹ : ℝ))))
      with hemp | huniv
    · exact Set.notMem_empty true (hemp ▸ (by simp [Y]; norm_num))
    · exact (show false ∉ Y 0 ⁻¹' Set.Ioi (2⁻¹ : ℝ) by simp [Y]) (huniv ▸ Set.mem_univ false)
  have hY_mem : ∀ t ω, Y t ω ∈ Set.Icc (0 : ℝ) 1 := fun t ω ↦ by
    cases t <;> cases ω <;> simp [Y] <;> norm_num
  have hY_mean : ∀ t, P[Y t | (prefixFiltration Y hY_meas) t] =ᵐ[P] fun _ ↦ (2⁻¹ : ℝ) := fun t ↦ by
    cases t with
    | zero =>
      rw [prefixFiltration_zero]; refine Filter.Eventually.of_forall fun ω ↦ ?_
      rw [condExp_bot]; simp [P, Y, integral_bernoulliMeasure]
    | succ t =>
      exact Filter.Eventually.of_forall fun ω ↦ by
        change P[fun _ : Bool ↦ (2⁻¹ : ℝ) | (prefixFiltration Y hY_meas) (t + 1)] ω = 2⁻¹
        rw [condExp_const ((prefixFiltration Y hY_meas).le (t + 1))]
  exact ⟨P, inferInstance, Y, hY_meas, by simp [Y], hfil_ne, hY_mem, hY_mean⟩

end TwoHorseBlueprint

end Papers.arxiv_2207_12382
