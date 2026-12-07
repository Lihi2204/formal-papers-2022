module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonin Della Noce, Paul-Henry Cournède,
   "Analysis of the dynamics induced by a competition index in a heterogeneous population of
   plants: from an individual-based model to a macroscopic model", arXiv:2207.01748,
   https://arxiv.org/abs/2207.01748. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure
public import Papers.arxiv_2207_01748.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finite-Population ODE Well-Posedness and Empirical Flow

Formalization of Sections 2.3 and 3.1 of Della Noce and Cournède (`arXiv:2207.01748`):

## Main declarations

* `Papers.arxiv_2207_01748.gronwall_linear_le`,
  `Papers.arxiv_2207_01748.gronwall_linear_ge`, and
  `Papers.arxiv_2207_01748.abs_tanh_sub_tanh_le` — linear differential Grönwall comparison
  inequalities on `[0, T)` (and global `[0, ∞)` corollaries `gronwall_linear_le_Ici`,
  `gronwall_linear_ge_Ici`) and global Lipschitz bound for `Real.tanh`.
* `Papers.arxiv_2207_01748.existsUnique_finitePlantSol` and
  `Papers.arxiv_2207_01748.finitePlantSol` — global existence, uniqueness, strict invariance
  `sₘ < s_i(t) < S_i`, competition index bounds `0 ≤ C_i^N(t) ≤ 1`, and variation-of-constants
  representation `finitePlantSol_integral_eq` for the coupled `N`-plant system.
* `Papers.arxiv_2207_01748.populationEmpiricalMeasure` — the empirical probability measure
  `μ̂_N(t, z⁰_{1:N})` of a finite population.
* `Papers.arxiv_2207_01748.empiricalCompetitionIndex`,
  `Papers.arxiv_2207_01748.existsUnique_empiricalFlow`, and
  `Papers.arxiv_2207_01748.empiricalFlow` — global well-posedness, uniform exponential bounds
  `empiricalFlow_bounds`, particle consistency `empiricalFlow_eq_finitePlantSol`, and pushforward
  identity `populationEmpiricalMeasure_eq_map_empiricalFlow` for the empirical flow `ŝ_N`.

## Source correspondence

* Section 2.3, Lemma 1 (Eq. (4)): `gronwall_linear_le`,
  `gronwall_linear_ge`.
* Section 2.3, Proposition 1 (Eqs. (5)–(8)):
  `existsUnique_finitePlantSol`, `finitePlantSol`, `finitePlantSol_mem_Ioo`,
  `finiteCompetitionIndex_finitePlantSol_mem_Icc`, `finitePlantSol_integral_eq`.
* Section 3.1, Definition 1 and Proposition 2 (Eqs. (13)–(19)):
  `populationEmpiricalMeasure`, `empiricalCompetitionIndex`, `existsUnique_empiricalFlow`,
  `empiricalFlow`, `empiricalFlow_bounds`, `empiricalFlow_eq_finitePlantSol`,
  `populationEmpiricalMeasure_eq_map_empiricalFlow`.

## Formalization Notes

* None in Sections 2.3 or 3.1 (the upper bound in Eq. (7) is proved together with the sharp
  Gompertz bound `s_i(t) ≤ S_i (s_i⁰ / S_i)^{e^{-γ_i t}} < S_i`).
-/

public section

open Filter MeasureTheory Set intervalIntegral
open scoped NNReal Topology

namespace Papers.arxiv_2207_01748

noncomputable section

/-! ### Section 2.3: Linear differential Grönwall comparison (Lemma 1) -/

/-- **Lemma 1 (`schneider_article.tex:233-243`), upper bound**: if `y` is continuously
differentiable on `[0, T)` and
satisfies `y'(t) ≤ a - b y(t)` for `b ≠ 0`, then `y(t) ≤ a / b + (y(0) - a / b) e^{-b t}` on
`[0, T)`. -/
theorem gronwall_linear_le {T a b : ℝ} (hb : b ≠ 0) {y y' : ℝ → ℝ}
    (_hy : ContinuousOn y (Ico 0 T)) (hderiv : ∀ t ∈ Ico 0 T, HasDerivAt y (y' t) t)
    (hineq : ∀ t ∈ Ico 0 T, y' t ≤ a - b * y t) {t : ℝ} (ht : t ∈ Ico 0 T) :
    y t ≤ a / b + (y 0 - a / b) * Real.exp (-b * t) := by
  let z : ℝ → ℝ := fun τ ↦ Real.exp (b * τ) * y τ - (a / b) * (Real.exp (b * τ) - 1)
  have hz0 : z 0 = y 0 := by simp [z]
  have hdz : ∀ τ ∈ Icc (0 : ℝ) t, HasDerivAt z (Real.exp (b * τ) * (y' τ + b * y τ - a)) τ := by
    intro τ hτ
    have hτ' : τ ∈ Ico 0 T := ⟨hτ.1, hτ.2.trans_lt ht.2⟩
    have hexp : HasDerivAt (fun u ↦ Real.exp (b * u)) (Real.exp (b * τ) * b) τ :=
      (Real.hasDerivAt_exp (b * τ)).comp τ (by simpa using (hasDerivAt_id τ).const_mul b)
    have h1 := hexp.mul (hderiv τ hτ')
    have h2 := (hexp.sub_const 1).const_mul (a / b)
    convert h1.sub h2 using 1
    field_simp [hb]
    ring
  have hantitone : AntitoneOn z (Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (HasDerivAt.continuousOn fun τ hτ ↦ hdz τ hτ)
      (fun τ hτ ↦ (hdz τ (interior_subset hτ)).hasDerivWithinAt.differentiableWithinAt)
      (fun τ hτ ↦ ?_)
    have hτ' : τ ∈ Ico 0 T := ⟨(interior_subset hτ).1, (interior_subset hτ).2.trans_lt ht.2⟩
    rw [(hdz τ (interior_subset hτ)).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hineq τ hτ'])
  have hzt : z t ≤ y 0 := by
    rw [← hz0]
    exact hantitone ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
  have hmul : Real.exp (-b * t) * z t ≤ Real.exp (-b * t) * y 0 :=
    mul_le_mul_of_nonneg_left hzt (Real.exp_pos _).le
  dsimp [z] at hmul
  have hexp_cancel : Real.exp (-b * t) * Real.exp (b * t) = 1 := by
    rw [← Real.exp_add, show -b * t + b * t = 0 by ring, Real.exp_zero]
  have hrew : Real.exp (-b * t) * (Real.exp (b * t) * y t - a / b * (Real.exp (b * t) - 1)) =
      y t - a / b + (a / b) * Real.exp (-b * t) := by
    calc Real.exp (-b * t) * (Real.exp (b * t) * y t - a / b * (Real.exp (b * t) - 1))
        = (Real.exp (-b * t) * Real.exp (b * t)) * y t -
            (a / b) * (Real.exp (-b * t) * Real.exp (b * t)) +
            (a / b) * Real.exp (-b * t) := by ring
      _ = y t - a / b + (a / b) * Real.exp (-b * t) := by rw [hexp_cancel]; ring
  rw [hrew] at hmul
  linarith

/-- **Lemma 1 (`schneider_article.tex:233-243`), lower bound**: if `y` is continuously
differentiable on `[0, T)` and
satisfies `y'(t) ≥ a - b y(t)` for `b ≠ 0`, then `y(t) ≥ a / b + (y(0) - a / b) e^{-b t}` on
`[0, T)`. -/
theorem gronwall_linear_ge {T a b : ℝ} (hb : b ≠ 0) {y y' : ℝ → ℝ}
    (hy : ContinuousOn y (Ico 0 T)) (hderiv : ∀ t ∈ Ico 0 T, HasDerivAt y (y' t) t)
    (hineq : ∀ t ∈ Ico 0 T, a - b * y t ≤ y' t) {t : ℝ} (ht : t ∈ Ico 0 T) :
    a / b + (y 0 - a / b) * Real.exp (-b * t) ≤ y t := by
  have hneg := gronwall_linear_le (a := -a) hb hy.neg
    (fun τ hτ ↦ (hderiv τ hτ).neg)
    (fun τ hτ ↦ by dsimp; linarith [hineq τ hτ]) ht
  dsimp at hneg
  have hdiv : -a / b = -(a / b) := neg_div b a
  rw [hdiv] at hneg
  linarith

/-- Global `[0, ∞)` form of `gronwall_linear_le`. -/
theorem gronwall_linear_le_Ici {a b : ℝ} (hb : b ≠ 0) {y y' : ℝ → ℝ}
    (hy : ContinuousOn y (Ici 0)) (hderiv : ∀ t ≥ 0, HasDerivAt y (y' t) t)
    (hineq : ∀ t ≥ 0, y' t ≤ a - b * y t) {t : ℝ} (ht : 0 ≤ t) :
    y t ≤ a / b + (y 0 - a / b) * Real.exp (-b * t) :=
  gronwall_linear_le (T := t + 1) hb (hy.mono Ico_subset_Ici_self)
    (fun τ hτ ↦ hderiv τ hτ.1) (fun τ hτ ↦ hineq τ hτ.1) ⟨ht, by linarith⟩

/-- Global `[0, ∞)` form of `gronwall_linear_ge`. -/
theorem gronwall_linear_ge_Ici {a b : ℝ} (hb : b ≠ 0) {y y' : ℝ → ℝ}
    (hy : ContinuousOn y (Ici 0)) (hderiv : ∀ t ≥ 0, HasDerivAt y (y' t) t)
    (hineq : ∀ t ≥ 0, a - b * y t ≤ y' t) {t : ℝ} (ht : 0 ≤ t) :
    a / b + (y 0 - a / b) * Real.exp (-b * t) ≤ y t :=
  gronwall_linear_ge (T := t + 1) hb (hy.mono Ico_subset_Ici_self)
    (fun τ hτ ↦ hderiv τ hτ.1) (fun τ hτ ↦ hineq τ hτ.1) ⟨ht, by linarith⟩

/-! ### Lipschitz helper for `Real.tanh` and `logCompetitionPotential` -/

lemma lipschitzWith_tanh : LipschitzWith 1 Real.tanh := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (Real.hasDerivAt_tanh x).differentiableAt)
    fun x ↦ ?_
  rw [(Real.hasDerivAt_tanh x).deriv, Real.nnNorm_of_nonneg (by positivity)]
  rw [← NNReal.coe_le_coe, NNReal.coe_one]
  change 1 / Real.cosh x ^ 2 ≤ 1
  rw [div_le_one (sq_pos_of_pos (Real.cosh_pos x))]
  have h1 : (1 : ℝ) ≤ Real.cosh x := Real.one_le_cosh x
  nlinarith

lemma abs_tanh_sub_tanh_le (u v : ℝ) : |Real.tanh u - Real.tanh v| ≤ |u - v| := by
  simpa [Real.dist_eq] using lipschitzWith_tanh.dist_le_mul u v

private lemma abs_min_sub_min_le (b u v : ℝ) : |min b u - min b v| ≤ |u - v| := by
  rcases le_total b u with hbu | hub <;> rcases le_total b v with hbv | hvb
  · simp [min_eq_left hbu, min_eq_left hbv]
  · rw [min_eq_left hbu, min_eq_right hvb, abs_of_nonneg (sub_nonneg.mpr hvb),
      abs_of_nonneg (sub_nonneg.mpr (hvb.trans hbu))]
    linarith
  · rw [min_eq_right hub, min_eq_left hbv, abs_of_nonpos (sub_nonpos.mpr hub),
      abs_of_nonpos (sub_nonpos.mpr (hub.trans hbv))]
    linarith
  · simp [min_eq_right hub, min_eq_right hvb]

private lemma abs_max_sub_max_le (a u v : ℝ) : |max a u - max a v| ≤ |u - v| := by
  rcases le_total a u with hau | hua <;> rcases le_total a v with hav | hva
  · simp [max_eq_right hau, max_eq_right hav]
  · rw [max_eq_right hau, max_eq_left hva, abs_of_nonneg (sub_nonneg.mpr hau),
      abs_of_nonneg (sub_nonneg.mpr (hva.trans hau))]
    linarith
  · rw [max_eq_left hua, max_eq_right hav, abs_of_nonpos (sub_nonpos.mpr hav),
      abs_of_nonpos (sub_nonpos.mpr (hua.trans hav))]
    linarith
  · simp [max_eq_left hua, max_eq_left hva]

lemma clampBox_lipschitz (a b : ℝ) :
    LipschitzWith 1 (fun u : ℝ ↦ max a (min b u)) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  exact (abs_max_sub_max_le a (min b u) (min b v)).trans (abs_min_sub_min_le b u v)

lemma logCompetitionPotential_lipschitz_in_box {Rₘ σᵣ σₓ : ℝ}
    (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (d : ℝ)
    {r₁ r₂ r₁' r₂' : ℝ} (_hr₁' : r₁' ∈ Icc 0 Rₘ) (hr₂' : r₂' ∈ Icc 0 Rₘ) :
    |logCompetitionPotential Rₘ σᵣ σₓ r₁ r₁' d - logCompetitionPotential Rₘ σᵣ σₓ r₂ r₂' d| ≤
      (1 / Rₘ + 1 / (2 * σᵣ)) * (|r₁ - r₂| + |r₁' - r₂'|) := by
  let den : ℝ := 2 * Rₘ * (1 + d ^ 2 / σₓ ^ 2)
  have hden : 2 * Rₘ ≤ den := by
    have : 0 ≤ d ^ 2 / σₓ ^ 2 := by positivity
    dsimp [den]
    nlinarith
  have hden_pos : 0 < den := by linarith
  rw [logCompetitionPotential_def, logCompetitionPotential_def]
  change |(r₁' / den) * (1 + Real.tanh ((r₁' - r₁) / σᵣ)) -
      (r₂' / den) * (1 + Real.tanh ((r₂' - r₂) / σᵣ))| ≤ _
  have hsplit : (r₁' / den) * (1 + Real.tanh ((r₁' - r₁) / σᵣ)) -
      (r₂' / den) * (1 + Real.tanh ((r₂' - r₂) / σᵣ)) =
      ((r₁' - r₂') / den) * (1 + Real.tanh ((r₁' - r₁) / σᵣ)) +
      (r₂' / den) * (Real.tanh ((r₁' - r₁) / σᵣ) - Real.tanh ((r₂' - r₂) / σᵣ)) := by
    ring
  rw [hsplit]
  have htan1 : |1 + Real.tanh ((r₁' - r₁) / σᵣ)| ≤ 2 := by
    rw [abs_of_nonneg (one_add_tanh_nonneg _)]
    exact one_add_tanh_le_two _
  have htan2 : |Real.tanh ((r₁' - r₁) / σᵣ) - Real.tanh ((r₂' - r₂) / σᵣ)| ≤
      (|r₁ - r₂| + |r₁' - r₂'|) / σᵣ := by
    calc |Real.tanh ((r₁' - r₁) / σᵣ) - Real.tanh ((r₂' - r₂) / σᵣ)|
        ≤ |(r₁' - r₁) / σᵣ - (r₂' - r₂) / σᵣ| := abs_tanh_sub_tanh_le _ _
      _ = |(r₁' - r₂') - (r₁ - r₂)| / σᵣ := by
          rw [← sub_div, abs_div, abs_of_pos hσᵣ]
          ring_nf
      _ ≤ (|r₁' - r₂'| + |r₁ - r₂|) / σᵣ := by
          gcongr
          exact abs_sub _ _
      _ = (|r₁ - r₂| + |r₁' - r₂'|) / σᵣ := by ring
  have hr₂'_le : |r₂'| / den ≤ 1 / 2 := by
    rw [abs_of_nonneg hr₂'.1, div_le_div_iff₀ hden_pos (by norm_num)]
    nlinarith [hr₂'.2]
  have hterm1 : |((r₁' - r₂') / den) * (1 + Real.tanh ((r₁' - r₁) / σᵣ))| ≤
      (1 / Rₘ) * |r₁' - r₂'| := by
    rw [abs_mul, abs_div, abs_of_pos hden_pos]
    calc (|r₁' - r₂'| / den) * |1 + Real.tanh ((r₁' - r₁) / σᵣ)|
        ≤ (|r₁' - r₂'| / (2 * Rₘ)) * 2 := by gcongr
      _ = (1 / Rₘ) * |r₁' - r₂'| := by field_simp [hRₘ.ne']
  have hterm2 : |(r₂' / den) * (Real.tanh ((r₁' - r₁) / σᵣ) - Real.tanh ((r₂' - r₂) / σᵣ))| ≤
      (1 / (2 * σᵣ)) * (|r₁ - r₂| + |r₁' - r₂'|) := by
    rw [abs_mul, abs_div, abs_of_pos hden_pos]
    calc (|r₂'| / den) * |Real.tanh ((r₁' - r₁) / σᵣ) - Real.tanh ((r₂' - r₂) / σᵣ)|
        ≤ (1 / 2) * ((|r₁ - r₂| + |r₁' - r₂'|) / σᵣ) := by gcongr
      _ = (1 / (2 * σᵣ)) * (|r₁ - r₂| + |r₁' - r₂'|) := by ring
  calc |((r₁' - r₂') / den) * (1 + Real.tanh ((r₁' - r₁) / σᵣ)) +
        (r₂' / den) * (Real.tanh ((r₁' - r₁) / σᵣ) - Real.tanh ((r₂' - r₂) / σᵣ))|
      ≤ |((r₁' - r₂') / den) * (1 + Real.tanh ((r₁' - r₁) / σᵣ))| +
        |(r₂' / den) * (Real.tanh ((r₁' - r₁) / σᵣ) - Real.tanh ((r₂' - r₂) / σᵣ))| :=
        abs_add_le _ _
    _ ≤ (1 / Rₘ) * |r₁' - r₂'| + (1 / (2 * σᵣ)) * (|r₁ - r₂| + |r₁' - r₂'|) :=
        add_le_add hterm1 hterm2
    _ ≤ (1 / Rₘ + 1 / (2 * σᵣ)) * (|r₁ - r₂| + |r₁' - r₂'|) := by
        have : 0 ≤ |r₁ - r₂| := abs_nonneg _
        nlinarith [div_nonneg one_pos.le hRₘ.le]

/-! ### Section 2.3: Global existence and uniqueness for the `N`-plant system (Proposition 1) -/

private def clampedLogFiniteField {N : ℕ} (Rₘ σᵣ σₓ : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (R γ : Fin N → ℝ)
    (r : Fin N → ℝ) (i : Fin N) : ℝ :=
  γ i * (R i * (1 - logFiniteCompetitionIndex Rₘ σᵣ σₓ x
    (fun j ↦ max 0 (min Rₘ (r j))) i) - r i)

private lemma clampedLogFiniteField_lipschitz {N : ℕ} (hN : 2 ≤ N) {Rₘ σᵣ : ℝ} (σₓ : ℝ)
    (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (x : Fin N → EuclideanSpace ℝ (Fin 2))
    {R γ : Fin N → ℝ} (hR : ∀ i, 0 ≤ R i) (hγ : ∀ i, 0 ≤ γ i) :
    ∃ K : ℝ≥0, LipschitzWith K (clampedLogFiniteField Rₘ σᵣ σₓ x R γ) := by
  have hN1 : (0 : ℝ) < N - 1 := by
    have : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
    linarith
  let Kpot : ℝ := 1 / Rₘ + 1 / (2 * σᵣ)
  have hKpot_nonneg : 0 ≤ Kpot := by positivity
  let γmax : ℝ := ∑ i, γ i
  let Rmax : ℝ := ∑ i, R i
  have hγmax : 0 ≤ γmax := Finset.sum_nonneg fun i _ ↦ hγ i
  have hRmax : 0 ≤ Rmax := Finset.sum_nonneg fun i _ ↦ hR i
  let K : ℝ := γmax * (Rmax * (2 * Kpot) + 1)
  have hK_nonneg : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨⟨K, hK_nonneg⟩, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  change dist (clampedLogFiniteField Rₘ σᵣ σₓ x R γ u)
    (clampedLogFiniteField Rₘ σᵣ σₓ x R γ v) ≤ K * dist u v
  rw [dist_pi_le_iff (mul_nonneg hK_nonneg dist_nonneg)]
  intro i
  rw [Real.dist_eq]
  dsimp [clampedLogFiniteField]
  have hγi : γ i ≤ γmax := Finset.single_le_sum (fun j _ ↦ hγ j) (Finset.mem_univ i)
  have hRi : R i ≤ Rmax := Finset.single_le_sum (fun j _ ↦ hR j) (Finset.mem_univ i)
  let cu : Fin N → ℝ := fun j ↦ max 0 (min Rₘ (u j))
  let cv : Fin N → ℝ := fun j ↦ max 0 (min Rₘ (v j))
  have hcu_mem : ∀ j, cu j ∈ Icc 0 Rₘ := fun j ↦ ⟨le_max_left _ _, max_le hRₘ.le (min_le_left _ _)⟩
  have hcv_mem : ∀ j, cv j ∈ Icc 0 Rₘ := fun j ↦ ⟨le_max_left _ _, max_le hRₘ.le (min_le_left _ _)⟩
  have hc_diff : ∀ j, |cu j - cv j| ≤ dist u v := fun j ↦ by
    have h1 : |cu j - cv j| ≤ |u j - v j| := by
      simpa [Real.dist_eq] using (clampBox_lipschitz 0 Rₘ).dist_le_mul (u j) (v j)
    exact h1.trans ((Real.dist_eq (u j) (v j)) ▸ dist_le_pi_dist u v j)
  have hu_i : |u i - v i| ≤ dist u v := (Real.dist_eq (u i) (v i)) ▸ dist_le_pi_dist u v i
  have hidx_diff : |logFiniteCompetitionIndex Rₘ σᵣ σₓ x cu i -
      logFiniteCompetitionIndex Rₘ σᵣ σₓ x cv i| ≤ 2 * Kpot * dist u v := by
    rw [logFiniteCompetitionIndex_def, logFiniteCompetitionIndex_def, ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.mpr hN1)]
    have hcard : ((Finset.univ.erase i).card : ℝ) = (N : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (by omega), Nat.cast_one]
    have hsum : |∑ j ∈ Finset.univ.erase i,
        (logCompetitionPotential Rₘ σᵣ σₓ (cu i) (cu j) ‖x i - x j‖ -
          logCompetitionPotential Rₘ σᵣ σₓ (cv i) (cv j) ‖x i - x j‖)| ≤
        ((N : ℝ) - 1) * (2 * Kpot * dist u v) := by
      calc |∑ j ∈ Finset.univ.erase i,
            (logCompetitionPotential Rₘ σᵣ σₓ (cu i) (cu j) ‖x i - x j‖ -
              logCompetitionPotential Rₘ σᵣ σₓ (cv i) (cv j) ‖x i - x j‖)|
          ≤ ∑ j ∈ Finset.univ.erase i,
              |logCompetitionPotential Rₘ σᵣ σₓ (cu i) (cu j) ‖x i - x j‖ -
                logCompetitionPotential Rₘ σᵣ σₓ (cv i) (cv j) ‖x i - x j‖| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.univ.erase i, (2 * Kpot * dist u v) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hb := logCompetitionPotential_lipschitz_in_box (σₓ := σₓ) (r₁ := cu i) (r₂ := cv i)
              hRₘ hσᵣ ‖x i - x j‖ (hcu_mem j) (hcv_mem j)
            calc |logCompetitionPotential Rₘ σᵣ σₓ (cu i) (cu j) ‖x i - x j‖ -
                  logCompetitionPotential Rₘ σᵣ σₓ (cv i) (cv j) ‖x i - x j‖|
                ≤ Kpot * (|cu i - cv i| + |cu j - cv j|) := hb
              _ ≤ Kpot * (dist u v + dist u v) :=
                  mul_le_mul_of_nonneg_left (add_le_add (hc_diff i) (hc_diff j)) hKpot_nonneg
              _ = 2 * Kpot * dist u v := by ring
        _ = ((Finset.univ.erase i).card : ℝ) * (2 * Kpot * dist u v) := by simp
        _ = ((N : ℝ) - 1) * (2 * Kpot * dist u v) := by rw [hcard]
    rw [← Finset.sum_sub_distrib]
    calc (N - 1 : ℝ)⁻¹ * |∑ j ∈ Finset.univ.erase i, _|
        ≤ (N - 1 : ℝ)⁻¹ * (((N : ℝ) - 1) * (2 * Kpot * dist u v)) := by gcongr
      _ = 2 * Kpot * dist u v := inv_mul_cancel_left₀ hN1.ne' _
  have hbody : |(R i * (1 - logFiniteCompetitionIndex Rₘ σᵣ σₓ x cu i) - u i) -
      (R i * (1 - logFiniteCompetitionIndex Rₘ σᵣ σₓ x cv i) - v i)| ≤
      (Rmax * (2 * Kpot) + 1) * dist u v := by
    have heq : (R i * (1 - logFiniteCompetitionIndex Rₘ σᵣ σₓ x cu i) - u i) -
        (R i * (1 - logFiniteCompetitionIndex Rₘ σᵣ σₓ x cv i) - v i) =
        R i * (logFiniteCompetitionIndex Rₘ σᵣ σₓ x cv i -
          logFiniteCompetitionIndex Rₘ σᵣ σₓ x cu i) - (u i - v i) := by ring
    rw [heq]
    calc |R i * (logFiniteCompetitionIndex Rₘ σᵣ σₓ x cv i -
            logFiniteCompetitionIndex Rₘ σᵣ σₓ x cu i) - (u i - v i)|
        ≤ |R i * (logFiniteCompetitionIndex Rₘ σᵣ σₓ x cv i -
            logFiniteCompetitionIndex Rₘ σᵣ σₓ x cu i)| + |u i - v i| := abs_sub _ _
      _ = R i * |logFiniteCompetitionIndex Rₘ σᵣ σₓ x cu i -
            logFiniteCompetitionIndex Rₘ σᵣ σₓ x cv i| + |u i - v i| := by
          rw [abs_mul, abs_of_nonneg (hR i), abs_sub_comm]
      _ ≤ Rmax * (2 * Kpot * dist u v) + dist u v := by gcongr
      _ = (Rmax * (2 * Kpot) + 1) * dist u v := by ring
  rw [← mul_sub, abs_mul, abs_of_nonneg (hγ i)]
  calc γ i * |(R i * (1 - logFiniteCompetitionIndex Rₘ σᵣ σₓ x cu i) - u i) -
        (R i * (1 - logFiniteCompetitionIndex Rₘ σᵣ σₓ x cv i) - v i)|
      ≤ γmax * ((Rmax * (2 * Kpot) + 1) * dist u v) := by gcongr
    _ = K * dist u v := by dsimp [K]; ring

private lemma clampedLogFinite_bounds {N : ℕ} (hN : 2 ≤ N) {Rₘ : ℝ} (σᵣ σₓ : ℝ)
    (hRₘ : 0 < Rₘ) (x : Fin N → EuclideanSpace ℝ (Fin 2)) (r : Fin N → ℝ) (i : Fin N) :
    0 ≤ logFiniteCompetitionIndex Rₘ σᵣ σₓ x (fun j ↦ max 0 (min Rₘ (r j))) i ∧
      logFiniteCompetitionIndex Rₘ σᵣ σₓ x (fun j ↦ max 0 (min Rₘ (r j))) i ≤ 1 := by
  have h1 := finiteCompetitionIndex_nonneg (sₘ := 1) (σᵣ := σᵣ) (σₓ := σₓ) hN zero_lt_one hRₘ x
    (s := fun j ↦ Real.exp (max 0 (min Rₘ (r j))))
    (fun j ↦ Real.one_le_exp (le_max_left _ _)) i
  have h2 := finiteCompetitionIndex_le_one (sₘ := 1) (σᵣ := σᵣ) (σₓ := σₓ) hN zero_lt_one hRₘ x
    (s := fun j ↦ Real.exp (max 0 (min Rₘ (r j))))
    (fun j ↦ Real.one_le_exp (le_max_left _ _))
    (fun j ↦ by
      rw [one_mul]
      exact Real.exp_le_exp.mpr (max_le hRₘ.le (min_le_left _ _))) i
  have hfun : (fun j ↦ Real.exp (max 0 (min Rₘ (r j)))) =
      (fun j ↦ 1 * Real.exp (max 0 (min Rₘ (r j)))) := by
    ext j; ring
  rw [hfun, finiteCompetitionIndex_eq_logFiniteCompetitionIndex zero_lt_one] at h1 h2
  exact ⟨h1, h2⟩

private lemma exists_local_ode_of_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} {K : ℝ≥0} (hf : LipschitzWith K f) (y₀ : E) :
    ∃ y : ℝ → E, y 0 = y₀ ∧
      ∀ t ∈ Icc (0 : ℝ) (1 / ((K : ℝ) + 1)),
        HasDerivWithinAt y (f (y t)) (Icc 0 (1 / ((K : ℝ) + 1))) t := by
  let δ : ℝ := 1 / ((K : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  let aval : ℝ := ‖f y₀‖ + 1
  let Lval : ℝ := ‖f y₀‖ + (K : ℝ) * aval
  let a : ℝ≥0 := ⟨aval, by positivity⟩
  let L : ℝ≥0 := ⟨Lval, by positivity⟩
  have hpl : IsPicardLindelof (fun _ u ↦ f u)
      (⟨0, ⟨le_rfl, hδ.le⟩⟩ : Icc (0 : ℝ) δ) y₀ a 0 L K := by
    refine IsPicardLindelof.of_time_independent
      (hb := fun u hu ↦ ?_) (hl := hf.lipschitzOnWith.mono (subset_univ _)) ?_
    · have hdist : dist u y₀ ≤ aval := Metric.mem_closedBall.mp hu
      have hstep := hf.dist_le_mul u y₀
      rw [dist_eq_norm] at hstep
      calc ‖f u‖ ≤ ‖f u - f y₀‖ + ‖f y₀‖ := norm_le_norm_sub_add _ _
        _ ≤ (K : ℝ) * dist u y₀ + ‖f y₀‖ := by gcongr
        _ ≤ (K : ℝ) * aval + ‖f y₀‖ := by gcongr
        _ = (L : ℝ) := by change (K : ℝ) * aval + ‖f y₀‖ = Lval; dsimp [Lval]; ring
    · have hbound : (L : ℝ) * max (δ - 0) (0 - 0) ≤ (a : ℝ) - (0 : ℝ≥0) := by
        change Lval * max (δ - 0) (0 - 0) ≤ aval - 0
        dsimp [Lval, aval, δ]
        rw [sub_zero, sub_self, max_eq_left hδ.le, sub_zero]
        have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
        have hnum : ‖f y₀‖ + (K : ℝ) * (‖f y₀‖ + 1) ≤ ((K : ℝ) + 1) * (‖f y₀‖ + 1) := by
          nlinarith [norm_nonneg (f y₀)]
        calc (‖f y₀‖ + (K : ℝ) * (‖f y₀‖ + 1)) * (1 / ((K : ℝ) + 1))
            = (‖f y₀‖ + (K : ℝ) * (‖f y₀‖ + 1)) / ((K : ℝ) + 1) := by ring
          _ ≤ (((K : ℝ) + 1) * (‖f y₀‖ + 1)) / ((K : ℝ) + 1) := by gcongr
          _ = ‖f y₀‖ + 1 := mul_div_cancel_left₀ _ hK1.ne'
      exact hbound
  exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- Global existence of a classical solution on `[0, ∞)` for any globally Lipschitz autonomous
vector field on a Banach space. -/
theorem exists_global_ode_of_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} {K : ℝ≥0} (hf : LipschitzWith K f) (x₀ : E) :
    ∃ x : ℝ → E, x 0 = x₀ ∧ ∀ t ≥ 0, HasDerivAt x (f (x t)) t := by
  classical
  let δ : ℝ := 1 / ((K : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  have hex : ∀ y : E, ∃ seg : ℝ → E, seg 0 = y ∧
      ∀ τ ∈ Icc (0 : ℝ) δ, HasDerivWithinAt seg (f (seg τ)) (Icc 0 δ) τ :=
    exists_local_ode_of_lipschitz hf
  choose seg hseg0 hsegd using hex
  let pt : ℕ → E := Nat.rec x₀ (fun _ y ↦ seg y δ)
  have hpt0 : pt 0 = x₀ := rfl
  have hpt_succ : ∀ n, pt (n + 1) = seg (pt n) δ := fun _ ↦ rfl
  let x : ℝ → E := fun t ↦
    if t < 0 then x₀ + t • f x₀
    else
      let n := Nat.floor (t / δ)
      seg (pt n) (t - (n : ℝ) * δ)
  have hx_nonneg : ∀ t ≥ 0,
      x t = seg (pt (Nat.floor (t / δ))) (t - (Nat.floor (t / δ) : ℝ) * δ) := by
    intro t ht
    simp [x, not_lt.mpr ht]
  have hx_seg : ∀ n : ℕ, ∀ t ∈ Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ),
      x t = seg (pt n) (t - (n : ℝ) * δ) := by
    intro n t ht
    have ht0 : 0 ≤ t := le_trans (by positivity) ht.1
    rw [hx_nonneg t ht0]
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · have hfl : Nat.floor ((((n + 1 : ℕ) : ℝ) * δ) / δ) = n + 1 := by
        rw [mul_div_cancel_right₀ _ hδ.ne', Nat.floor_natCast]
      rw [hfl, hpt_succ, Nat.cast_add, Nat.cast_one]
      have hsub : ((n : ℝ) + 1) * δ - ((n : ℝ) + 1) * δ = 0 := sub_self _
      have hsub' : ((n : ℝ) + 1) * δ - (n : ℝ) * δ = δ := by ring
      rw [hsub, hsub', hseg0]
    · have hge : (n : ℝ) ≤ t / δ := (le_div_iff₀ hδ).mpr ht.1
      have hlt' : t / δ < ((n + 1 : ℕ) : ℝ) := (div_lt_iff₀ hδ).mpr hlt
      have hfl : Nat.floor (t / δ) = n :=
        (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg n) hge)).mpr ⟨hge, by simpa using hlt'⟩
      rw [hfl]
  have hx0 : x 0 = x₀ := by
    have h0 : (0 : ℝ) ∈ Icc ((0 : ℕ) * δ) (((0 + 1 : ℕ) : ℝ) * δ) := by simp [hδ.le]
    rw [hx_seg 0 0 h0]
    simp [hpt0, hseg0]
  have hderiv_seg : ∀ n : ℕ, ∀ t ∈ Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ),
      HasDerivWithinAt x (f (x t)) (Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ)) t := by
    intro n t ht
    have hsub_mem : t - (n : ℝ) * δ ∈ Icc (0 : ℝ) δ := by
      constructor
      · linarith [ht.1]
      · have : ((n + 1 : ℕ) : ℝ) * δ = (n : ℝ) * δ + δ := by push_cast; ring
        linarith [ht.2]
    have hcomp : HasDerivWithinAt (fun u ↦ seg (pt n) (u - (n : ℝ) * δ))
        (f (seg (pt n) (t - (n : ℝ) * δ))) (Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ)) t := by
      have hshift : HasDerivWithinAt (fun u ↦ u - (n : ℝ) * δ) 1
          (Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ)) t :=
        ((hasDerivAt_id t).sub_const _).hasDerivWithinAt
      have hmaps : MapsTo (fun u ↦ u - (n : ℝ) * δ)
          (Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ)) (Icc 0 δ) := by
        intro u hu
        have : ((n + 1 : ℕ) : ℝ) * δ = (n : ℝ) * δ + δ := by push_cast; ring
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hcomp_s := (hsegd (pt n) (t - (n : ℝ) * δ) hsub_mem).scomp t hshift hmaps
      rw [one_smul] at hcomp_s
      exact hcomp_s
    rw [hx_seg n t ht]
    exact hcomp.congr (fun u hu ↦ hx_seg n u hu) (hx_seg n t ht)
  refine ⟨x, hx0, fun t ht ↦ ?_⟩
  let n : ℕ := Nat.floor (t / δ)
  have hge : (n : ℝ) * δ ≤ t := (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg ht hδ.le))
  have hlt : t < ((n + 1 : ℕ) : ℝ) * δ := by
    rw [Nat.cast_add, Nat.cast_one]
    exact (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (t / δ))
  rcases eq_or_lt_of_le hge with h_eq | hgt
  · rw [← h_eq]
    have hd_right : HasDerivWithinAt x (f (x ((n : ℝ) * δ))) (Ici ((n : ℝ) * δ)) ((n : ℝ) * δ) :=
      (hderiv_seg n ((n : ℝ) * δ) ⟨le_rfl, by push_cast; linarith⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE (by push_cast; linarith))
    have hd_left : HasDerivWithinAt x (f (x ((n : ℝ) * δ))) (Iic ((n : ℝ) * δ)) ((n : ℝ) * δ) := by
      rcases eq_or_ne n 0 with hn0 | hn
      · rw [hn0]
        simp only [Nat.cast_zero, zero_mul, hx0]
        have hlin : HasDerivWithinAt (fun u : ℝ ↦ x₀ + u • f x₀) (f x₀) (Iic 0) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (f x₀)).const_add x₀ |>.hasDerivWithinAt
        refine hlin.congr (fun u hu ↦ ?_) (by simp [hx0])
        rcases eq_or_lt_of_le hu with rfl | hneg
        · simp [hx0]
        · simp [x, hneg]
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn
        rw [hm]
        exact (hderiv_seg m (((m + 1 : ℕ) : ℝ) * δ)
          ⟨by push_cast; linarith, le_rfl⟩).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsLE (by push_cast; linarith))
    have hunion := hd_left.union hd_right
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  · exact (hderiv_seg n t ⟨hgt.le, hlt.le⟩).hasDerivAt (Icc_mem_nhds hgt hlt)

/-- **Proposition 1 (`schneider_article.tex:247-264`), global existence, uniqueness, and invariant
bounds**:
for any `N ≥ 2` and initial configuration `(s_i^0, x_i, S_i, γ_i)_{1 ≤ i ≤ N}` satisfying
`sₘ < s_i^0 < S_i`, `sₘ < S_i < sₘ e^{Rₘ}`, and `γ_i > 0`, the coupled `N`-plant differential
system has a unique global solution on `[0, ∞)` (extended constantly to `(-∞, 0)`), and
`sₘ < s_i(t) < S_i` holds for all `t ≥ 0` and all `i`. -/
theorem existsUnique_finitePlantSol {N : ℕ} (hN : 2 ≤ N) (sₘ Rₘ σᵣ σₓ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (s₀ S γ : Fin N → ℝ)
    (hs₀_low : ∀ i, sₘ < s₀ i) (hs₀_high : ∀ i, s₀ i < S i)
    (hS_high : ∀ i, S i < sₘ * Real.exp Rₘ) (hγ : ∀ i, 0 < γ i) :
    ∃! s : ℝ → Fin N → ℝ,
      (∀ t < 0, s t = s₀) ∧
      s 0 = s₀ ∧
      (∀ t ≥ 0, ∀ i,
        HasDerivWithinAt (fun τ ↦ s τ i) (plantSystemRhs sₘ Rₘ σᵣ σₓ x S γ (s t) i) (Ici 0) t) ∧
      (∀ t ≥ 0, ∀ i, sₘ < s t i ∧ s t i < S i) := by
  let R : Fin N → ℝ := fun i ↦ Real.log (S i / sₘ)
  let r₀ : Fin N → ℝ := fun i ↦ Real.log (s₀ i / sₘ)
  have hS_pos : ∀ i, 0 < S i := fun i ↦ hsₘ.trans ((hs₀_low i).trans (hs₀_high i))
  have hs₀_pos : ∀ i, 0 < s₀ i := fun i ↦ hsₘ.trans (hs₀_low i)
  have hR_pos : ∀ i, 0 < R i :=
    fun i ↦ Real.log_pos ((one_lt_div hsₘ).mpr ((hs₀_low i).trans (hs₀_high i)))
  have hR_lt : ∀ i, R i < Rₘ := fun i ↦ by
    dsimp [R]
    rw [← Real.log_exp Rₘ]
    exact Real.log_lt_log (div_pos (hS_pos i) hsₘ)
      ((div_lt_iff₀ hsₘ).mpr (by simpa [mul_comm] using hS_high i))
  have hr₀_pos : ∀ i, 0 < r₀ i := fun i ↦ Real.log_pos ((one_lt_div hsₘ).mpr (hs₀_low i))
  have hr₀_lt : ∀ i, r₀ i < R i := fun i ↦
    Real.log_lt_log (div_pos (hs₀_pos i) hsₘ) (div_lt_div_of_pos_right (hs₀_high i) hsₘ)
  obtain ⟨K, hK⟩ := clampedLogFiniteField_lipschitz hN σₓ hRₘ hσᵣ x
    (fun i ↦ (hR_pos i).le) (fun i ↦ (hγ i).le)
  obtain ⟨r, hr0, hr_deriv⟩ := exists_global_ode_of_lipschitz hK r₀
  have hr_box : ∀ t ≥ 0, ∀ i, 0 < r t i ∧ r t i < R i := by
    intro t ht i
    have hcomp : ∀ τ ≥ 0, HasDerivAt (fun u ↦ r u i)
        (clampedLogFiniteField Rₘ σᵣ σₓ x R γ (r τ) i) τ :=
      fun τ hτ ↦ hasDerivAt_pi.mp (hr_deriv τ hτ) i
    have hcont : ContinuousOn (fun u ↦ r u i) (Ici 0) :=
      fun τ hτ ↦ (hcomp τ hτ).continuousAt.continuousWithinAt
    have hRi_pos := hR_pos i
    have hle_rhs : ∀ τ ≥ 0, clampedLogFiniteField Rₘ σᵣ σₓ x R γ (r τ) i ≤
        γ i * R i - γ i * r τ i := by
      intro τ _
      have hc0 := (clampedLogFinite_bounds hN σᵣ σₓ hRₘ x (r τ) i).1
      dsimp [clampedLogFiniteField]
      have hprod : R i * (1 - logFiniteCompetitionIndex Rₘ σᵣ σₓ x
          (fun j ↦ max 0 (min Rₘ (r τ j))) i) ≤ R i :=
        mul_le_of_le_one_right hRi_pos.le (by linarith)
      have hdiff : R i * (1 - logFiniteCompetitionIndex Rₘ σᵣ σₓ x
          (fun j ↦ max 0 (min Rₘ (r τ j))) i) - r τ i ≤ R i - r τ i := by linarith
      calc γ i * (R i * (1 - logFiniteCompetitionIndex Rₘ σᵣ σₓ x
              (fun j ↦ max 0 (min Rₘ (r τ j))) i) - r τ i)
          ≤ γ i * (R i - r τ i) := mul_le_mul_of_nonneg_left hdiff (hγ i).le
        _ = γ i * R i - γ i * r τ i := by ring
    have hge_rhs : ∀ τ ≥ 0, 0 - γ i * r τ i ≤
        clampedLogFiniteField Rₘ σᵣ σₓ x R γ (r τ) i := by
      intro τ _
      have hc1 := (clampedLogFinite_bounds hN σᵣ σₓ hRₘ x (r τ) i).2
      dsimp [clampedLogFiniteField]
      have hprod : 0 ≤ R i * (1 - logFiniteCompetitionIndex Rₘ σᵣ σₓ x
          (fun j ↦ max 0 (min Rₘ (r τ j))) i) :=
        mul_nonneg hRi_pos.le (by linarith)
      have hdiff : -r τ i ≤ R i * (1 - logFiniteCompetitionIndex Rₘ σᵣ σₓ x
          (fun j ↦ max 0 (min Rₘ (r τ j))) i) - r τ i := by linarith
      calc 0 - γ i * r τ i = γ i * (-r τ i) := by ring
        _ ≤ γ i * (R i * (1 - logFiniteCompetitionIndex Rₘ σᵣ σₓ x
              (fun j ↦ max 0 (min Rₘ (r τ j))) i) - r τ i) :=
            mul_le_mul_of_nonneg_left hdiff (hγ i).le
    have hlow := gronwall_linear_ge_Ici (hγ i).ne' hcont hcomp hge_rhs ht
    have hhigh := gronwall_linear_le_Ici (hγ i).ne' hcont hcomp hle_rhs ht
    rw [hr0] at hlow hhigh
    have hlow' : r₀ i * Real.exp (-γ i * t) ≤ r t i := by
      have h0 : 0 / γ i + (r₀ i - 0 / γ i) * Real.exp (-γ i * t) =
          r₀ i * Real.exp (-γ i * t) := by ring
      linarith
    have hhigh' : r t i ≤ R i + (r₀ i - R i) * Real.exp (-γ i * t) := by
      have : γ i * R i / γ i = R i := mul_div_cancel_left₀ _ (hγ i).ne'
      rw [this] at hhigh
      exact hhigh
    refine ⟨lt_of_lt_of_le (mul_pos (hr₀_pos i) (Real.exp_pos _)) hlow', ?_⟩
    have hsub_neg : (r₀ i - R i) * Real.exp (-γ i * t) < 0 :=
      mul_neg_of_neg_of_pos (sub_neg.mpr (hr₀_lt i)) (Real.exp_pos _)
    linarith
  let s : ℝ → Fin N → ℝ := fun t ↦ if t < 0 then s₀ else fun i ↦ sₘ * Real.exp (r t i)
  have hs_nonneg : ∀ t ≥ 0, s t = fun i ↦ sₘ * Real.exp (r t i) :=
    fun t ht ↦ by simp [s, not_lt.mpr ht]
  refine ⟨s, ⟨fun t ht ↦ by simp [s, ht], ?_, ?_, ?_⟩, ?_⟩
  · ext i
    simp [s, hr0, r₀, Real.exp_log (div_pos (hs₀_pos i) hsₘ), mul_div_cancel₀ _ hsₘ.ne']
  · intro t ht i
    have hri_deriv := hasDerivAt_pi.mp (hr_deriv t ht) i
    have hexp_deriv : HasDerivAt (fun τ ↦ sₘ * Real.exp (r τ i))
        (sₘ * (Real.exp (r t i) * clampedLogFiniteField Rₘ σᵣ σₓ x R γ (r t) i)) t :=
      hri_deriv.exp.const_mul sₘ
    have hclamp : (fun j ↦ max 0 (min Rₘ (r t j))) = r t := by
      ext j
      obtain ⟨hj1, hj2⟩ := hr_box t ht j
      rw [min_eq_right (hj2.trans (hR_lt j)).le, max_eq_right hj1.le]
    have hrhs_eq : sₘ * (Real.exp (r t i) * clampedLogFiniteField Rₘ σᵣ σₓ x R γ (r t) i) =
        plantSystemRhs sₘ Rₘ σᵣ σₓ x S γ (s t) i := by
      rw [hs_nonneg t ht, plantSystemRhs_def]
      dsimp [clampedLogFiniteField]
      rw [hclamp, ← finiteCompetitionIndex_eq_logFiniteCompetitionIndex hsₘ]
      have hlog_s : Real.log (sₘ * Real.exp (r t i) / sₘ) = r t i := by
        rw [mul_div_cancel_left₀ _ hsₘ.ne', Real.log_exp]
      rw [hlog_s]
      dsimp [R]
      ring
    rw [← hrhs_eq]
    exact hexp_deriv.hasDerivWithinAt.congr (fun τ hτ ↦ by simp [s, not_lt.mpr hτ])
      (by simp [s, not_lt.mpr ht])
  · intro t ht i
    rw [hs_nonneg t ht]
    obtain ⟨h1, h2⟩ := hr_box t ht i
    constructor
    · calc sₘ = sₘ * Real.exp 0 := by simp
        _ < sₘ * Real.exp (r t i) := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr h1) hsₘ
    · calc sₘ * Real.exp (r t i) < sₘ * Real.exp (R i) :=
          mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr h2) hsₘ
        _ = S i := by
          dsimp [R]
          rw [Real.exp_log (div_pos (hS_pos i) hsₘ), mul_div_cancel₀ _ hsₘ.ne']
  · rintro s' ⟨hs'_neg, hs'0, hs'_deriv, hs'_box⟩
    ext t i
    rcases lt_or_ge t 0 with hneg | ht
    · rw [hs'_neg t hneg]
      simp [s, hneg]
    · let r' : ℝ → Fin N → ℝ := fun τ j ↦ Real.log (s' τ j / sₘ)
      have hr'0 : r' 0 = r₀ := by
        ext j; simp [r', r₀, hs'0]
      have hr'_deriv : ∀ τ ≥ 0, HasDerivWithinAt r'
          (clampedLogFiniteField Rₘ σᵣ σₓ x R γ (r' τ)) (Ici 0) τ := by
        intro τ hτ
        rw [hasDerivWithinAt_pi]
        intro j
        obtain ⟨hs'1, hs'2⟩ := hs'_box τ hτ j
        have hpos_div : 0 < s' τ j / sₘ := div_pos (hsₘ.trans hs'1) hsₘ
        have hlog_d : HasDerivWithinAt (fun u ↦ r' u j)
            ((plantSystemRhs sₘ Rₘ σᵣ σₓ x S γ (s' τ) j / sₘ) / (s' τ j / sₘ)) (Ici 0) τ :=
          ((hs'_deriv τ hτ j).div_const sₘ).log hpos_div.ne'
        have hr'j1 : 0 ≤ r' τ j := Real.log_nonneg ((one_le_div hsₘ).mpr hs'1.le)
        have hr'j2 : r' τ j ≤ Rₘ := by
          have hlt_R : r' τ j < R j :=
            Real.log_lt_log hpos_div (div_lt_div_of_pos_right hs'2 hsₘ)
          exact (hlt_R.trans (hR_lt j)).le
        have hclamp' : (fun k ↦ max 0 (min Rₘ (r' τ k))) = r' τ := by
          ext k
          obtain ⟨hk1, hk2⟩ := hs'_box τ hτ k
          have hk_pos : 0 ≤ r' τ k := Real.log_nonneg ((one_le_div hsₘ).mpr hk1.le)
          have hk_le : r' τ k ≤ Rₘ :=
            ((Real.log_lt_log (div_pos (hsₘ.trans hk1) hsₘ)
              (div_lt_div_of_pos_right hk2 hsₘ)).trans (hR_lt k)).le
          rw [min_eq_right hk_le, max_eq_right hk_pos]
        have hs'_eq : s' τ = fun k ↦ sₘ * Real.exp (r' τ k) := by
          ext k
          obtain ⟨hk1, _⟩ := hs'_box τ hτ k
          dsimp [r']
          rw [Real.exp_log (div_pos (hsₘ.trans hk1) hsₘ), mul_div_cancel₀ _ hsₘ.ne']
        convert hlog_d using 1
        dsimp [clampedLogFiniteField]
        rw [hclamp', ← finiteCompetitionIndex_eq_logFiniteCompetitionIndex hsₘ, ← hs'_eq,
          plantSystemRhs_def]
        have hne : s' τ j ≠ 0 := (hsₘ.trans hs'1).ne'
        dsimp [r', R]
        field_simp [hne, hsₘ.ne']
      have heq_r : r' t = r t :=
        ODE_solution_unique (fun _ ↦ hK)
          (fun τ hτ ↦ (hr'_deriv τ hτ.1).continuousWithinAt.mono Icc_subset_Ici_self)
          (fun τ hτ ↦ (hr'_deriv τ hτ.1).mono (Ici_subset_Ici.mpr hτ.1))
          (fun τ hτ ↦ (hr_deriv τ hτ.1).continuousAt.continuousWithinAt)
          (fun τ hτ ↦ (hr_deriv τ hτ.1).hasDerivWithinAt)
          (hr'0.trans hr0.symm) ⟨ht, le_rfl⟩
      have heq_ri := congrFun heq_r i
      rw [hs_nonneg t ht]
      obtain ⟨hs'1, _⟩ := hs'_box t ht i
      dsimp [r'] at heq_ri
      dsimp only
      rw [← heq_ri, Real.exp_log (div_pos (hsₘ.trans hs'1) hsₘ), mul_div_cancel₀ _ hsₘ.ne']

/-- Unique global solution `s_{1:N}(t)` of the coupled `N`-plant differential system
(`schneider_article.tex`, Eq. (5)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def finitePlantSol {N : ℕ} (hN : 2 ≤ N) (sₘ Rₘ σᵣ σₓ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (s₀ S γ : Fin N → ℝ)
    (hs₀_low : ∀ i, sₘ < s₀ i) (hs₀_high : ∀ i, s₀ i < S i)
    (hS_high : ∀ i, S i < sₘ * Real.exp Rₘ) (hγ : ∀ i, 0 < γ i) :
    ℝ → Fin N → ℝ :=
  Classical.choose (existsUnique_finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
    hs₀_low hs₀_high hS_high hγ)

private lemma finitePlantSol_spec {N : ℕ} (hN : 2 ≤ N) (sₘ Rₘ σᵣ σₓ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (s₀ S γ : Fin N → ℝ)
    (hs₀_low : ∀ i, sₘ < s₀ i) (hs₀_high : ∀ i, s₀ i < S i)
    (hS_high : ∀ i, S i < sₘ * Real.exp Rₘ) (hγ : ∀ i, 0 < γ i) :
    let s := finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ hs₀_low hs₀_high hS_high hγ
    (∀ t < 0, s t = s₀) ∧
    s 0 = s₀ ∧
    (∀ t ≥ 0, ∀ i,
      HasDerivWithinAt (fun τ ↦ s τ i) (plantSystemRhs sₘ Rₘ σᵣ σₓ x S γ (s t) i) (Ici 0) t) ∧
    (∀ t ≥ 0, ∀ i, sₘ < s t i ∧ s t i < S i) :=
  (Classical.choose_spec (existsUnique_finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
    hs₀_low hs₀_high hS_high hγ)).1

@[simp]
theorem finitePlantSol_zero {N : ℕ} (hN : 2 ≤ N) (sₘ Rₘ σᵣ σₓ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (s₀ S γ : Fin N → ℝ)
    (hs₀_low : ∀ i, sₘ < s₀ i) (hs₀_high : ∀ i, s₀ i < S i)
    (hS_high : ∀ i, S i < sₘ * Real.exp Rₘ) (hγ : ∀ i, 0 < γ i) :
    finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ hs₀_low hs₀_high hS_high hγ 0 = s₀ :=
  (finitePlantSol_spec hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ hs₀_low hs₀_high hS_high hγ).2.1

theorem hasDerivWithinAt_finitePlantSol {N : ℕ} (hN : 2 ≤ N) (sₘ Rₘ σᵣ σₓ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (s₀ S γ : Fin N → ℝ)
    (hs₀_low : ∀ i, sₘ < s₀ i) (hs₀_high : ∀ i, s₀ i < S i)
    (hS_high : ∀ i, S i < sₘ * Real.exp Rₘ) (hγ : ∀ i, 0 < γ i)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    HasDerivWithinAt
      (fun τ ↦ finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ hs₀_low hs₀_high hS_high hγ τ i)
      (plantSystemRhs sₘ Rₘ σᵣ σₓ x S γ
        (finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ hs₀_low hs₀_high hS_high hγ t) i)
      (Ici 0) t :=
  (finitePlantSol_spec hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ hs₀_low hs₀_high hS_high hγ).2.2.1 t ht i

theorem finitePlantSol_mem_Ioo {N : ℕ} (hN : 2 ≤ N) (sₘ Rₘ σᵣ σₓ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (s₀ S γ : Fin N → ℝ)
    (hs₀_low : ∀ i, sₘ < s₀ i) (hs₀_high : ∀ i, s₀ i < S i)
    (hS_high : ∀ i, S i < sₘ * Real.exp Rₘ) (hγ : ∀ i, 0 < γ i)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    sₘ < finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ hs₀_low hs₀_high hS_high hγ t i ∧
      finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ hs₀_low hs₀_high hS_high hγ t i < S i :=
  (finitePlantSol_spec hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ hs₀_low hs₀_high hS_high hγ).2.2.2 t ht i

/-- **Proposition 1 (`schneider_article.tex:261-262`), competition index bounds**:
`0 ≤ C_i^N(t) ≤ 1` for all `t ≥ 0` and all `i`. -/
theorem finiteCompetitionIndex_finitePlantSol_mem_Icc {N : ℕ} (hN : 2 ≤ N) (sₘ Rₘ σᵣ σₓ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (s₀ S γ : Fin N → ℝ)
    (hs₀_low : ∀ i, sₘ < s₀ i) (hs₀_high : ∀ i, s₀ i < S i)
    (hS_high : ∀ i, S i < sₘ * Real.exp Rₘ) (hγ : ∀ i, 0 < γ i)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    let s := finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ hs₀_low hs₀_high hS_high hγ
    0 ≤ finiteCompetitionIndex sₘ Rₘ σᵣ σₓ x (s t) i ∧
      finiteCompetitionIndex sₘ Rₘ σᵣ σₓ x (s t) i ≤ 1 := by
  have hmem := fun j ↦
    finitePlantSol_mem_Ioo hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ hs₀_low hs₀_high hS_high hγ ht j
  exact ⟨finiteCompetitionIndex_nonneg hN hsₘ hRₘ x (fun j ↦ (hmem j).1.le) i,
    finiteCompetitionIndex_le_one hN hsₘ hRₘ x (fun j ↦ (hmem j).1.le)
      (fun j ↦ (hmem j).2.le.trans (hS_high j).le) i⟩

private lemma continuousOn_finitePlantSol_comp {N : ℕ} (hN : 2 ≤ N) (sₘ Rₘ σᵣ σₓ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (s₀ S γ : Fin N → ℝ)
    (hs₀_low : ∀ i, sₘ < s₀ i) (hs₀_high : ∀ i, s₀ i < S i)
    (hS_high : ∀ i, S i < sₘ * Real.exp Rₘ) (hγ : ∀ i, 0 < γ i)
    (t : ℝ) (j : Fin N) :
    ContinuousOn
      (fun τ ↦ finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ hs₀_low hs₀_high hS_high hγ τ j)
      (Icc 0 t) :=
  fun _τ hτ ↦
    (hasDerivWithinAt_finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
      hs₀_low hs₀_high hS_high hγ hτ.1 j).continuousWithinAt.mono Icc_subset_Ici_self

private lemma continuousOn_finiteCompetitionIndex_sol {N : ℕ} (hN : 2 ≤ N) (sₘ Rₘ σᵣ σₓ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (s₀ S γ : Fin N → ℝ)
    (hs₀_low : ∀ i, sₘ < s₀ i) (hs₀_high : ∀ i, s₀ i < S i)
    (hS_high : ∀ i, S i < sₘ * Real.exp Rₘ) (hγ : ∀ i, 0 < γ i)
    (t : ℝ) (i : Fin N) :
    ContinuousOn
      (fun τ ↦ finiteCompetitionIndex sₘ Rₘ σᵣ σₓ x
        (finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ hs₀_low hs₀_high hS_high hγ τ) i)
      (Icc 0 t) := by
  simp_rw [finiteCompetitionIndex_def, competitionPotential_def]
  refine ContinuousOn.mul continuousOn_const ?_
  classical
  refine Finset.induction_on (Finset.univ.erase i) (by simp [continuousOn_const])
    fun j S₀ hj ih ↦ ?_
  simp only [Finset.sum_insert hj]
  refine ContinuousOn.add ?_ ih
  refine ContinuousOn.mul (ContinuousOn.div (ContinuousOn.log ?_ ?_) continuousOn_const
    (by intro _ _; positivity)) ?_
  · exact (continuousOn_finitePlantSol_comp hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
      hs₀_low hs₀_high hS_high hγ t j).div_const sₘ
  · intro τ hτ
    obtain ⟨hs1, _⟩ :=
      finitePlantSol_mem_Ioo hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ hs₀_low hs₀_high hS_high hγ hτ.1 j
    exact (div_pos (hsₘ.trans hs1) hsₘ).ne'
  · refine continuousOn_const.add (Real.continuous_tanh.comp_continuousOn
      ((ContinuousOn.log ?_ ?_).div_const σᵣ))
    · exact (continuousOn_finitePlantSol_comp hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ t j).div
        (continuousOn_finitePlantSol_comp hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
          hs₀_low hs₀_high hS_high hγ t i)
        (fun τ hτ ↦ (hsₘ.trans (finitePlantSol_mem_Ioo hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
          hs₀_low hs₀_high hS_high hγ hτ.1 i).1).ne')
    · intro τ hτ
      have hj' := hsₘ.trans (finitePlantSol_mem_Ioo hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ hτ.1 j).1
      have hi' := hsₘ.trans (finitePlantSol_mem_Ioo hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ hτ.1 i).1
      exact (div_pos hj' hi').ne'

/-- **Equation (8) (`schneider_article.tex:293-295`)**: variation-of-constants integral
representation of `s_i(t)` in terms of its competition index trajectory `C_i^N(τ)`. -/
theorem finitePlantSol_integral_eq {N : ℕ} (hN : 2 ≤ N) (sₘ Rₘ σᵣ σₓ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (s₀ S γ : Fin N → ℝ)
    (hs₀_low : ∀ i, sₘ < s₀ i) (hs₀_high : ∀ i, s₀ i < S i)
    (hS_high : ∀ i, S i < sₘ * Real.exp Rₘ) (hγ : ∀ i, 0 < γ i)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    let s := finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ hs₀_low hs₀_high hS_high hγ
    s t i = sₘ * (s₀ i / sₘ) ^ Real.exp (-γ i * t) *
      Real.exp (Real.log (S i / sₘ) * γ i *
        ∫ τ in (0 : ℝ)..t, (1 - finiteCompetitionIndex sₘ Rₘ σᵣ σₓ x (s τ) i) *
          Real.exp (γ i * (τ - t))) := by
  intro s
  let g : ℝ → ℝ := fun τ ↦ Real.exp (γ i * τ) * Real.log (s τ i / sₘ)
  let rhs : ℝ → ℝ := fun τ ↦
    Real.exp (γ i * τ) * (γ i * Real.log (S i / sₘ) *
      (1 - finiteCompetitionIndex sₘ Rₘ σᵣ σₓ x (s τ) i))
  have hg_cont : ContinuousOn g (Icc 0 t) := by
    dsimp [g]
    refine ContinuousOn.mul (by fun_prop) (ContinuousOn.log ?_ ?_)
    · exact (continuousOn_finitePlantSol_comp hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ t i).div_const sₘ
    · intro τ hτ
      obtain ⟨hs1, _⟩ := finitePlantSol_mem_Ioo hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ hτ.1 i
      exact (div_pos (hsₘ.trans hs1) hsₘ).ne'
  have hg_deriv : ∀ τ ∈ Ioo (0 : ℝ) t, HasDerivWithinAt g (rhs τ) (Ioi τ) τ := by
    intro τ hτ
    obtain ⟨hs1, _⟩ := finitePlantSol_mem_Ioo hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
      hs₀_low hs₀_high hS_high hγ hτ.1.le i
    have hpos : 0 < s τ i / sₘ := div_pos (hsₘ.trans hs1) hsₘ
    have hlog : HasDerivWithinAt (fun u ↦ Real.log (s u i / sₘ))
        ((plantSystemRhs sₘ Rₘ σᵣ σₓ x S γ (s τ) i / sₘ) / (s τ i / sₘ)) (Ioi τ) τ :=
      (((hasDerivWithinAt_finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ hτ.1.le i).mono (Ioi_subset_Ici hτ.1.le)).div_const sₘ).log
        hpos.ne'
    have hexp : HasDerivWithinAt (fun u ↦ Real.exp (γ i * u))
        (Real.exp (γ i * τ) * γ i) (Ioi τ) τ :=
      ((Real.hasDerivAt_exp (γ i * τ)).comp τ
        (by simpa using (hasDerivAt_id τ).const_mul (γ i))).hasDerivWithinAt
    convert hexp.mul hlog using 1
    rw [plantSystemRhs_def]
    have hne : s τ i ≠ 0 := (hsₘ.trans hs1).ne'
    dsimp [rhs]
    field_simp [hne, hsₘ.ne']
    ring
  have hrhs_cont : ContinuousOn rhs (uIcc 0 t) := by
    rw [uIcc_of_le ht]
    dsimp [rhs]
    exact ContinuousOn.mul (by fun_prop) (ContinuousOn.mul continuousOn_const
      (continuousOn_const.sub (continuousOn_finiteCompetitionIndex_sol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ
        x s₀ S γ hs₀_low hs₀_high hS_high hγ t i)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hg_cont hg_deriv
    hrhs_cont.intervalIntegrable
  have hg0 : g 0 = Real.log (s₀ i / sₘ) := by
    simp [g, s, finitePlantSol_zero]
  rw [hg0] at hftc
  have hmul : Real.exp (-γ i * t) * g t = Real.exp (-γ i * t) *
      (Real.log (s₀ i / sₘ) + ∫ τ in (0 : ℝ)..t, rhs τ) := by
    congr 1; linarith
  have hgt_eq : Real.log (s t i / sₘ) =
      Real.log (s₀ i / sₘ) * Real.exp (-γ i * t) +
      Real.log (S i / sₘ) * γ i *
        ∫ τ in (0 : ℝ)..t, (1 - finiteCompetitionIndex sₘ Rₘ σᵣ σₓ x (s τ) i) *
          Real.exp (γ i * (τ - t)) := by
    have h1 : Real.exp (-γ i * t) * g t = Real.log (s t i / sₘ) := by
      dsimp [g]
      rw [← mul_assoc, ← Real.exp_add, show -γ i * t + γ i * t = 0 by ring, Real.exp_zero, one_mul]
    rw [h1] at hmul
    have hint_pull : Real.exp (-γ i * t) * ∫ τ in (0 : ℝ)..t, rhs τ =
        Real.log (S i / sₘ) * γ i *
          ∫ τ in (0 : ℝ)..t, (1 - finiteCompetitionIndex sₘ Rₘ σᵣ σₓ x (s τ) i) *
            Real.exp (γ i * (τ - t)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      dsimp [rhs]
      rw [← mul_assoc, ← mul_assoc, ← Real.exp_add]
      have hexp_eq : -γ i * t + γ i * τ = γ i * (τ - t) := by ring
      rw [hexp_eq]
      ring
    rw [hmul, mul_add, hint_pull]
    ring
  obtain ⟨hs1, _⟩ :=
    finitePlantSol_mem_Ioo hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ hs₀_low hs₀_high hS_high hγ ht i
  have hs0_pos : 0 < s₀ i / sₘ := div_pos (hsₘ.trans (hs₀_low i)) hsₘ
  rw [Real.rpow_def_of_pos hs0_pos]
  have hexp := congrArg Real.exp hgt_eq
  rw [Real.exp_log (div_pos (hsₘ.trans hs1) hsₘ), Real.exp_add] at hexp
  have := (div_eq_iff hsₘ.ne').mp hexp
  dsimp [s]
  rw [this, mul_comm _ sₘ, ← mul_assoc]

/-- **Equation (7) (`schneider_article.tex:278-279`)**: Gompertz comparison lower and upper
bounds `sₘ (s_i^0 / sₘ)^{e^{-γ_i t}} ≤ s_i(t) ≤ S_i (s_i^0 / S_i)^{e^{-γ_i t}} ≤
S_i (s_i^0 / sₘ)^{e^{-γ_i t}}` for all `t ≥ 0`. -/
theorem finitePlantSol_gompertz_bounds {N : ℕ} (hN : 2 ≤ N) (sₘ Rₘ σᵣ σₓ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (s₀ S γ : Fin N → ℝ)
    (hs₀_low : ∀ i, sₘ < s₀ i) (hs₀_high : ∀ i, s₀ i < S i)
    (hS_high : ∀ i, S i < sₘ * Real.exp Rₘ) (hγ : ∀ i, 0 < γ i)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    let s := finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ hs₀_low hs₀_high hS_high hγ
    sₘ * (s₀ i / sₘ) ^ Real.exp (-γ i * t) ≤ s t i ∧
      s t i ≤ S i * (s₀ i / S i) ^ Real.exp (-γ i * t) ∧
      s t i ≤ S i * (s₀ i / sₘ) ^ Real.exp (-γ i * t) := by
  intro s
  have hS_pos : 0 < S i := hsₘ.trans ((hs₀_low i).trans (hs₀_high i))
  have hs₀_pos : 0 < s₀ i := hsₘ.trans (hs₀_low i)
  have hlogR_pos : 0 ≤ Real.log (S i / sₘ) :=
    Real.log_nonneg ((one_le_div hsₘ).mpr ((hs₀_low i).trans (hs₀_high i)).le)
  have hint_nonneg : 0 ≤ ∫ τ in (0 : ℝ)..t,
      (1 - finiteCompetitionIndex sₘ Rₘ σᵣ σₓ x (s τ) i) * Real.exp (γ i * (τ - t)) := by
    refine intervalIntegral.integral_nonneg ht fun τ hτ ↦ ?_
    have hc1 :=
      (finiteCompetitionIndex_finitePlantSol_mem_Icc hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ
        x s₀ S γ hs₀_low hs₀_high hS_high hγ hτ.1 i).2
    exact mul_nonneg (sub_nonneg.mpr hc1) (Real.exp_pos _).le
  have hint_le : γ i * ∫ τ in (0 : ℝ)..t,
      (1 - finiteCompetitionIndex sₘ Rₘ σᵣ σₓ x (s τ) i) * Real.exp (γ i * (τ - t)) ≤
      1 - Real.exp (-γ i * t) := by
    have hcomp_cont : ContinuousOn
        (fun τ ↦ (1 - finiteCompetitionIndex sₘ Rₘ σᵣ σₓ x (s τ) i) * Real.exp (γ i * (τ - t)))
        (uIcc 0 t) := by
      rw [uIcc_of_le ht]
      exact ContinuousOn.mul
        (continuousOn_const.sub (continuousOn_finiteCompetitionIndex_sol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ
          x s₀ S γ hs₀_low hs₀_high hS_high hγ t i))
        (by fun_prop)
    have h1 : γ i * ∫ τ in (0 : ℝ)..t,
        (1 - finiteCompetitionIndex sₘ Rₘ σᵣ σₓ x (s τ) i) * Real.exp (γ i * (τ - t)) ≤
        γ i * ∫ τ in (0 : ℝ)..t, Real.exp (γ i * (τ - t)) := by
      refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on ht
        hcomp_cont.intervalIntegrable
        ((by fun_prop : Continuous fun τ ↦ Real.exp (γ i * (τ - t))).intervalIntegrable 0 t)
        fun τ hτ ↦ ?_) (hγ i).le
      have hc0 :=
        (finiteCompetitionIndex_finitePlantSol_mem_Icc hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ
          x s₀ S γ hs₀_low hs₀_high hS_high hγ hτ.1 i).1
      exact mul_le_of_le_one_left (Real.exp_pos _).le (by linarith)
    have hftc : ∫ τ in (0 : ℝ)..t, γ i * Real.exp (γ i * (τ - t)) =
        1 - Real.exp (-γ i * t) := by
      have hd : ∀ τ ∈ uIcc (0 : ℝ) t,
          HasDerivAt (fun u ↦ Real.exp (γ i * (u - t))) (γ i * Real.exp (γ i * (τ - t))) τ := by
        intro τ _
        have hlin : HasDerivAt (fun u ↦ γ i * (u - t)) (γ i) τ := by
          simpa using ((hasDerivAt_id τ).sub_const t).const_mul (γ i)
        have hmul_comm : Real.exp (γ i * (τ - t)) * γ i = γ i * Real.exp (γ i * (τ - t)) :=
          mul_comm _ _
        rw [← hmul_comm]
        exact (Real.hasDerivAt_exp (γ i * (τ - t))).comp τ hlin
      have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun τ ↦ γ i * Real.exp (γ i * (τ - t))).intervalIntegrable 0 t)
      simpa [sub_self, zero_sub] using hres
    rw [intervalIntegral.integral_const_mul] at hftc
    exact h1.trans hftc.le
  have heq : s t i = sₘ * (s₀ i / sₘ) ^ Real.exp (-γ i * t) *
      Real.exp (Real.log (S i / sₘ) * γ i *
        ∫ τ in (0 : ℝ)..t, (1 - finiteCompetitionIndex sₘ Rₘ σᵣ σₓ x (s τ) i) *
          Real.exp (γ i * (τ - t))) :=
    finitePlantSol_integral_eq hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ hs₀_low hs₀_high hS_high hγ ht i
  have hlow : sₘ * (s₀ i / sₘ) ^ Real.exp (-γ i * t) ≤ s t i := by
    rw [heq]
    have harg : 0 ≤ Real.log (S i / sₘ) * γ i *
        ∫ τ in (0 : ℝ)..t, (1 - finiteCompetitionIndex sₘ Rₘ σᵣ σₓ x (s τ) i) *
          Real.exp (γ i * (τ - t)) :=
      mul_nonneg (mul_nonneg hlogR_pos (hγ i).le) hint_nonneg
    have hexp1 : 1 ≤ Real.exp (Real.log (S i / sₘ) * γ i *
        ∫ τ in (0 : ℝ)..t, (1 - finiteCompetitionIndex sₘ Rₘ σᵣ σₓ x (s τ) i) *
          Real.exp (γ i * (τ - t))) := Real.one_le_exp harg
    have hbase : 0 ≤ sₘ * (s₀ i / sₘ) ^ Real.exp (-γ i * t) :=
      mul_nonneg hsₘ.le (Real.rpow_nonneg (div_nonneg hs₀_pos.le hsₘ.le) _)
    nlinarith
  have hmid : s t i ≤ S i * (s₀ i / S i) ^ Real.exp (-γ i * t) := by
    rw [heq, ← gompertzSol_eq_rpow hsₘ hS_pos hs₀_pos t, gompertzSol_def]
    have harg : Real.log (S i / sₘ) * γ i *
        ∫ τ in (0 : ℝ)..t, (1 - finiteCompetitionIndex sₘ Rₘ σᵣ σₓ x (s τ) i) *
          Real.exp (γ i * (τ - t)) ≤ Real.log (S i / sₘ) * (1 - Real.exp (-γ i * t)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hint_le hlogR_pos
    rw [Real.rpow_def_of_pos (div_pos hS_pos hsₘ)]
    have hexp_le := Real.exp_le_exp.mpr harg
    have hbase : 0 ≤ sₘ * (s₀ i / sₘ) ^ Real.exp (-γ i * t) :=
      mul_nonneg hsₘ.le (Real.rpow_nonneg (div_nonneg hs₀_pos.le hsₘ.le) _)
    exact mul_le_mul_of_nonneg_left hexp_le hbase
  have htop : S i * (s₀ i / S i) ^ Real.exp (-γ i * t) ≤
      S i * (s₀ i / sₘ) ^ Real.exp (-γ i * t) := by
    gcongr
    exact (hs₀_low i).trans (hs₀_high i) |>.le
  exact ⟨hlow, hmid, hmid.trans htop⟩

end

end Papers.arxiv_2207_01748
