module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Rosenthal, Jeffrey S. Rosenthal,
   "Optimal Strategies and Rules for the Game of Horse", arXiv:2201.06560,
   https://arxiv.org/abs/2201.06560. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_06560.GameModel
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Equal-Player Optimization and Rule Comparison in Horse

This module formalizes the equal-player (`p₁ = p₂ = p`) optimization analysis and rule comparison
between Traditional Rules (TR) and Pops Rules (PR) in the game of Horse.

## Main declarations

- `Papers.arxiv_2201_06560.hasDerivAt_trScoreProbEqual`: derivative `A'(p) = 1 / (1 + p)^2` on
  `(-1, 1)`.
- `Papers.arxiv_2201_06560.strictMonoOn_trScoreProbEqual`: `A(p)` is strictly increasing on
  `(0, 1)`.
- `Papers.arxiv_2201_06560.trScoreProbEqual_lt_half`,
  `Papers.arxiv_2201_06560.no_maxOn_trScoreProbEqual`: `A(p) < 1 / 2` on `(0, 1)` and `A`
  attains no maximum on `(0, 1)`.
- `Papers.arxiv_2201_06560.tendsto_trScoreProbEqual_nhdsWithin_one`,
  `Papers.arxiv_2201_06560.isLUB_trScoreProbEqual_Ioo`: `lim_{p → 1⁻} A(p) = 1 / 2` and
  `sup_{p ∈ (0, 1)} A(p) = 1 / 2`.
- `Papers.arxiv_2201_06560.hasDerivAt_prScoreProbEqual`: derivative `B'(p) = 1 - 2 p`.
- `Papers.arxiv_2201_06560.prScoreProbEqual_half`,
  `Papers.arxiv_2201_06560.isMaxOn_prScoreProbEqual`,
  `Papers.arxiv_2201_06560.isMaxOn_prScoreProbEqual_Icc`,
  `Papers.arxiv_2201_06560.prScoreProbEqual_lt_half_of_ne`: `B(1 / 2) = 1 / 4` is the unique
  global maximum of `B(p)`.
- `Papers.arxiv_2201_06560.pr_opt_lt_tr_near_one`: rule comparison showing PR's optimal shot
  probability `1 / 2` is strictly smaller than every near-`1` shot probability favored under TR,
  while TR's limiting scoring probability `1 / 2` exceeds PR's maximum `1 / 4`.

## Source correspondence

- `horse.tex` (`arXiv:2201.06560`), Section
  "Q1: The Probability of Scoring a Point" (lines 128–173): equal-player formulas `A(p)` and `B(p)`.
- `horse.tex`, Section "Q2: The Optimal Success Probability p"
  (lines 185–204): unique maximizer `p = 1 / 2` of `B(p)`, strict monotonicity of `A(p)`, and
  limiting scoring probability `1 / 2` as `p → 1⁻`.
- `horse.tex`, Section "Discussion: The Optimal Rule Choice"
  (lines 205–222) and Summary Table Row 1 (lines 406–407): comparison of optimal shot
  probabilities and resulting scoring probabilities under TR and PR.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2201_06560

open Filter Topology

public section

/-- Derivative of the equal-player Traditional Rules scoring probability `A(p) = p / (1 + p)`
on `(-1, 1)` (`horse.tex`, lines 192–194). -/
theorem hasDerivAt_trScoreProbEqual {p : ℝ} (hp₀ : -1 < p) (hp₁ : p < 1) :
    HasDerivAt trScoreProbEqual (1 / (1 + p) ^ 2) p := by
  have hden : 1 + p ≠ 0 := by linarith
  have hquot : HasDerivAt (fun x : ℝ ↦ x / (1 + x))
      ((1 * (1 + p) - p * (0 + 1)) / (1 + p) ^ 2) p :=
    (hasDerivAt_id p).div ((hasDerivAt_const p (1 : ℝ)).add (hasDerivAt_id p)) hden
  have hquot' : HasDerivAt (fun x : ℝ ↦ x / (1 + x)) (1 / (1 + p) ^ 2) p := by
    convert hquot using 1
    ring
  refine hquot'.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hp₁] with x hx
  exact trScoreProbEqual_eq (ne_of_lt hx)

/-- On `(0, 1)`, the equal-player Traditional Rules scoring probability `A(p)` is strictly
increasing (`horse.tex`, lines 192–194). -/
theorem strictMonoOn_trScoreProbEqual : StrictMonoOn trScoreProbEqual (Set.Ioo (0 : ℝ) 1) := by
  intro a ha b hb hab
  rw [trScoreProbEqual_eq ha.2.ne, trScoreProbEqual_eq hb.2.ne]
  have ha' : 0 < 1 + a := by linarith [ha.1]
  have hb' : 0 < 1 + b := by linarith [hb.1]
  rw [div_lt_div_iff₀ ha' hb']
  nlinarith

/-- For every `p ∈ (0, 1)`, `A(p) < 1 / 2` (`horse.tex`, lines 194, 202). -/
theorem trScoreProbEqual_lt_half {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    trScoreProbEqual p < 1 / 2 := by
  rw [trScoreProbEqual_eq hp.2.ne, div_lt_div_iff₀ (by linarith [hp.1]) zero_lt_two]
  linarith [hp.2]

/-- On `(0, 1)`, `A(p)` attains no maximum (`horse.tex`, lines 194–198). -/
theorem no_maxOn_trScoreProbEqual :
    ¬ ∃ p ∈ Set.Ioo (0 : ℝ) 1, IsMaxOn trScoreProbEqual (Set.Ioo 0 1) p := by
  rintro ⟨p, hp, hmax⟩
  have hmid : (p + 1) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hlt : p < (p + 1) / 2 := by linarith [hp.2]
  exact not_lt.mpr (hmax hmid) (strictMonoOn_trScoreProbEqual hp hmid hlt)

/-- As `p → 1⁻`, `A(p) → 1 / 2` (`horse.tex`, lines 194, 202). -/
theorem tendsto_trScoreProbEqual_nhdsWithin_one :
    Filter.Tendsto trScoreProbEqual (nhdsWithin 1 (Set.Iio 1)) (nhds (1 / 2)) := by
  have heq : trScoreProbEqual =ᶠ[nhdsWithin 1 (Set.Iio 1)] fun p : ℝ ↦ p / (1 + p) :=
    eventuallyEq_nhdsWithin_of_eqOn fun p hp ↦ trScoreProbEqual_eq (ne_of_lt hp)
  rw [Filter.tendsto_congr' heq]
  have hcont : ContinuousAt (fun p : ℝ ↦ p / (1 + p)) 1 :=
    continuousAt_id.div (continuousAt_const.add continuousAt_id) (by norm_num)
  have hlim : Filter.Tendsto (fun p : ℝ ↦ p / (1 + p)) (nhds 1) (nhds (1 / 2)) := by
    convert hcont.tendsto using 2
    norm_num
  exact hlim.mono_left nhdsWithin_le_nhds

/-- The supremum of `A(p)` over `p ∈ (0, 1)` is `1 / 2` (`horse.tex`, lines 194, 202). -/
theorem isLUB_trScoreProbEqual_Ioo :
    IsLUB (trScoreProbEqual '' Set.Ioo 0 1) (1 / 2) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (trScoreProbEqual_lt_half hp).le
  · intro u hu
    by_contra hlt
    push Not at hlt
    let v : ℝ := max 0 u
    have hv0 : 0 ≤ v := le_max_left 0 u
    have hv1 : v < 1 / 2 := max_lt (by norm_num) hlt
    let p : ℝ := (1 + 2 * v) / 2
    have hp : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [p]; linarith, by dsimp [p]; linarith⟩
    have hpu : u < trScoreProbEqual p := by
      rw [trScoreProbEqual_eq hp.2.ne, lt_div_iff₀ (by linarith [hp.1])]
      have huv : u ≤ v := le_max_right 0 u
      have hpos : 0 < (1 - 2 * v) * (1 + v) := mul_pos (by linarith) (by linarith)
      have hvp : v < p - v * p := by
        dsimp [p]
        nlinarith
      nlinarith
    exact not_lt.mpr (hu ⟨p, hp, rfl⟩) hpu

/-- Derivative of the equal-player Pops Rules scoring probability `B(p) = p(1 - p)`
(`horse.tex`, lines 187–189). -/
theorem hasDerivAt_prScoreProbEqual (p : ℝ) :
    HasDerivAt prScoreProbEqual (1 - 2 * p) p := by
  have hfn : prScoreProbEqual = fun x : ℝ ↦ x * (1 - x) := funext prScoreProbEqual_eq
  rw [hfn]
  have hprod : HasDerivAt (fun x : ℝ ↦ x * (1 - x)) (1 * (1 - p) + p * (0 - 1)) p :=
    (hasDerivAt_id p).mul ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p))
  convert hprod using 1
  ring

/-- At `p = 1 / 2`, the equal-player Pops Rules scoring probability equals `1 / 4`
(`horse.tex`, lines 187–190). -/
theorem prScoreProbEqual_half : prScoreProbEqual (1 / 2) = 1 / 4 := by
  rw [prScoreProbEqual_eq]
  norm_num

/-- Strict global maximality of `p = 1 / 2` for `B(p) = p(1 - p)`: for every `p ≠ 1 / 2`,
`B(p) < B(1 / 2)` (`horse.tex`, lines 187–190). -/
theorem prScoreProbEqual_lt_half_of_ne {p : ℝ} (hp : p ≠ 1 / 2) :
    prScoreProbEqual p < prScoreProbEqual (1 / 2) := by
  rw [prScoreProbEqual_eq, prScoreProbEqual_half]
  have hsq : 0 < (p - 1 / 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hp)
  nlinarith

/-- On `(0, 1)`, `B(p)` attains its maximum at `p = 1 / 2` (`horse.tex`, lines 187–190). -/
theorem isMaxOn_prScoreProbEqual :
    IsMaxOn prScoreProbEqual (Set.Ioo (0 : ℝ) 1) (1 / 2) := by
  intro p _
  rcases eq_or_ne p (1 / 2) with rfl | hp
  · exact le_rfl
  · exact (prScoreProbEqual_lt_half_of_ne hp).le

/-- On `[0, 1]`, `B(p)` attains its maximum at `p = 1 / 2` (`horse.tex`, lines 187–190). -/
theorem isMaxOn_prScoreProbEqual_Icc :
    IsMaxOn prScoreProbEqual (Set.Icc (0 : ℝ) 1) (1 / 2) := by
  intro p _
  rcases eq_or_ne p (1 / 2) with rfl | hp
  · exact le_rfl
  · exact (prScoreProbEqual_lt_half_of_ne hp).le

/-- Rule comparison for equal players (`horse.tex`, lines 200–221): PR's optimal shot probability
`1 / 2` is strictly smaller than every near-`1` shot probability `p ∈ (1 / 2, 1)` favored under
TR, while TR's limiting scoring probability `1 / 2` (and `A(p)` for every `p ∈ (1 / 2, 1)`)
strictly exceeds PR's maximum scoring probability `B(1 / 2) = 1 / 4`. -/
theorem pr_opt_lt_tr_near_one {p : ℝ} (hp : p ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    (1 / 2 : ℝ) < p ∧ prScoreProbEqual (1 / 2) < trScoreProbEqual p ∧
      trScoreProbEqual p < 1 / 2 ∧ prScoreProbEqual (1 / 2) < 1 / 2 := by
  have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hp_mem : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hp.1], hp.2⟩
  have hpr_lt_tr_half : prScoreProbEqual (1 / 2) < trScoreProbEqual (1 / 2) :=
    prScoreProbEqual_lt_trScoreProbEqual hhalf_mem
  have htr_mono : trScoreProbEqual (1 / 2) < trScoreProbEqual p :=
    strictMonoOn_trScoreProbEqual hhalf_mem hp_mem hp.1
  exact ⟨hp.1, hpr_lt_tr_half.trans htr_mono, trScoreProbEqual_lt_half hp_mem,
    by rw [prScoreProbEqual_half]; norm_num⟩

end

end Papers.arxiv_2201_06560
