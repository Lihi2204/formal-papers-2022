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
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Linear Difference Case (`p₂ = p₁ - d`) in the Game of Horse

This module formalizes the "Linear Difference case" and Rows 2–3 of the summary table in
Rosenthal and Rosenthal (`arXiv:2201.06560`), where Player Two's shot success probability satisfies
`p₂ = p₁ - d` for a fixed skill difference `d ∈ (-1, 1)`.

## Main declarations

- `Papers.arxiv_2201_06560.linearDiffDomain`: the exact open interval
  `(\max(0, d), \min(1, 1 + d))` of values `p₁` for which both `p₁ ∈ (0, 1)` and
  `p₂ = p₁ - d ∈ (0, 1)`.
- `Papers.arxiv_2201_06560.prScoreProb_linearDiff`,
  `Papers.arxiv_2201_06560.trScoreProb_linearDiff`: closed-form scoring probabilities
  `B(p₁, p₁ - d) = (1 + d) p₁ - p₁^2` and
  `A(p₁, p₁ - d) = (p₁ - p₁^2 + p₁ d) / (1 - p₁^2 + p₁ d)`.
- `Papers.arxiv_2201_06560.hasDerivAt_trScoreProb_linearDiff`: derivative
  `((1 - p₁)^2 + d) / (1 + d p₁ - p₁^2)^2` of `A(p₁, p₁ - d)` with respect to `p₁`.
- `Papers.arxiv_2201_06560.isMaxOn_prScoreProb_linearDiff`,
  `Papers.arxiv_2201_06560.prScoreProb_linearDiff_lt_of_ne`: under Pops Rules (PR),
  `B(p₁, p₁ - d)` is uniquely maximized at `p₁ = (1 + d) / 2` for every `d ∈ (-1, 1)`.
- `Papers.arxiv_2201_06560.strictMonoOn_trScoreProb_linearDiff_nonneg`,
  `Papers.arxiv_2201_06560.no_maxOn_trScoreProb_linearDiff_nonneg`,
  `Papers.arxiv_2201_06560.tendsto_trScoreProb_linearDiff_nhdsWithin_one`: under Traditional Rules
  (TR) with `d ∈ [0, 1)`, `A(p₁, p₁ - d)` is strictly increasing on `(d, 1)` with no interior
  maximum and approaches `1/2` (for `d = 0`) or `1` (for `d > 0`) as `p₁ ↗ 1`.
- `Papers.arxiv_2201_06560.isMaxOn_trScoreProb_linearDiff_neg`,
  `Papers.arxiv_2201_06560.trScoreProb_linearDiff_neg_lt_of_ne`: under Traditional Rules (TR)
  with `d ∈ (-1, 0)`, `A(p₁, p₁ - d)` is uniquely maximized at `p₁ = 1 - \sqrt{-d}`.
- `Papers.arxiv_2201_06560.pr_opt_lt_tr_opt_linearDiff_neg`,
  `Papers.arxiv_2201_06560.pr_opt_lt_one_linearDiff`: PR always yields a strictly smaller
  optimal `p₁` (more difficult shots) than TR.
- `Papers.arxiv_2201_06560.example_linearDiff_pos`,
  `Papers.arxiv_2201_06560.example_linearDiff_neg`: numerical examples for `d = 0.2` and
  `d = -0.2`.

## Source correspondence

- `horse.tex` (`arXiv:2201.06560`), Section "Unequal Players",
  subsection "Linear Difference case" (lines 282–336).
- `horse.tex`, summary table Rows 2–3 (lines 409–415).

## Formalization Notes

See `README.md#formalization-notes` for the lower-endpoint repair of `linearDiffDomain`
(`(max(0, d), min(1, 1 + d))` vs. `(0, min(1, 1 + d))` in `horse.tex`, line 286), witnessed by
`Papers.arxiv_2201_06560.linearDiff_upper_only_counterexample`.
-/

namespace Papers.arxiv_2201_06560

open Filter Topology

public section

/-- Exact parameter domain `(max 0 d, min 1 (1 + d))` of `p₁` ensuring that both `p₁ ∈ (0, 1)`
and `p₂ = p₁ - d ∈ (0, 1)` (`horse.tex`, lines 284–286). -/
@[nolint defsWithUnderscore]
def linearDiffDomain (d : ℝ) : Set ℝ :=
  Set.Ioo (max 0 d) (min 1 (1 + d))

theorem linearDiffDomain_def (d : ℝ) :
    linearDiffDomain d = Set.Ioo (max 0 d) (min 1 (1 + d)) := by rfl

/-- Membership in `linearDiffDomain d` characterizes `p₁ ∈ (0, 1)` and `p₁ - d ∈ (0, 1)`. -/
theorem mem_linearDiffDomain_iff {d p₁ : ℝ} :
    p₁ ∈ linearDiffDomain d ↔ p₁ ∈ Set.Ioo 0 1 ∧ p₁ - d ∈ Set.Ioo 0 1 := by
  simp only [linearDiffDomain_def, Set.mem_Ioo, max_lt_iff, lt_min_iff]
  constructor
  · rintro ⟨⟨h0, hd⟩, ⟨h1, h1d⟩⟩
    exact ⟨⟨h0, h1⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨h0, h1⟩, ⟨hd, h1d⟩⟩
    exact ⟨⟨h0, by linarith⟩, ⟨h1, by linarith⟩⟩

/-- For `d ≥ 0`, `linearDiffDomain d` simplifies to `(d, 1)`. -/
theorem linearDiffDomain_eq_of_nonneg {d : ℝ} (hd : 0 ≤ d) :
    linearDiffDomain d = Set.Ioo d 1 := by
  rw [linearDiffDomain_def, max_eq_right hd, min_eq_left (by linarith)]

/-- For `d < 0`, `linearDiffDomain d` simplifies to `(0, 1 + d)`. -/
theorem linearDiffDomain_eq_of_neg {d : ℝ} (hd : d < 0) :
    linearDiffDomain d = Set.Ioo 0 (1 + d) := by
  rw [linearDiffDomain_def, max_eq_left hd.le, min_eq_right (by linarith)]

/-- `linearDiffDomain d` is a subset of `(0, 1)`. -/
theorem linearDiffDomain_subset_Ioo_zero_one (d : ℝ) :
    linearDiffDomain d ⊆ Set.Ioo 0 1 :=
  fun _ hx ↦ (mem_linearDiffDomain_iff.mp hx).1

/-- `linearDiffDomain d` is convex. -/
theorem convex_linearDiffDomain (d : ℝ) : Convex ℝ (linearDiffDomain d) := by
  rw [linearDiffDomain_def]
  exact convex_Ioo _ _

/-- For `d ∈ (-1, 1)`, the midpoint `(1 + d) / 2` lies in `linearDiffDomain d`. -/
theorem half_one_add_mem_linearDiffDomain {d : ℝ} (hd : d ∈ Set.Ioo (-1 : ℝ) 1) :
    (1 + d) / 2 ∈ linearDiffDomain d := by
  rw [mem_linearDiffDomain_iff]
  have hd0 : -1 < d := hd.1
  have hd1 : d < 1 := hd.2
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- For `d ∈ (-1, 1)`, `linearDiffDomain d` is nonempty. -/
theorem linearDiffDomain_nonempty {d : ℝ} (hd : d ∈ Set.Ioo (-1 : ℝ) 1) :
    (linearDiffDomain d).Nonempty :=
  ⟨(1 + d) / 2, half_one_add_mem_linearDiffDomain hd⟩

/-- Closed-form scoring probability `B(p₁, p₁ - d) = (1 + d) p₁ - p₁^2` under Pops Rules
(`horse.tex`, lines 289–292). -/
theorem prScoreProb_linearDiff (d p₁ : ℝ) :
    prScoreProb p₁ (p₁ - d) = (1 + d) * p₁ - p₁ ^ 2 := by
  rw [prScoreProb_def]
  ring

/-- Closed-form scoring probability `A(p₁, p₁ - d) = (p₁ - p₁^2 + p₁ d) / (1 - p₁^2 + p₁ d)`
under Traditional Rules (`horse.tex`, lines 300–303). -/
theorem trScoreProb_linearDiff (d p₁ : ℝ) :
    trScoreProb p₁ (p₁ - d) = (p₁ - p₁ ^ 2 + p₁ * d) / (1 - p₁ ^ 2 + p₁ * d) := by
  rw [trScoreProb_def]
  congr 1 <;> ring

/-- On `linearDiffDomain d`, the denominator `1 + d p₁ - p₁^2` of `A(p₁, p₁ - d)` is strictly
positive. -/
theorem linearDiff_denom_pos {d p₁ : ℝ} (hp₁ : p₁ ∈ linearDiffDomain d) :
    0 < 1 + d * p₁ - p₁ ^ 2 := by
  rcases mem_linearDiffDomain_iff.mp hp₁ with ⟨⟨h0, h1⟩, ⟨_, h2⟩⟩
  nlinarith

/-- Derivative of `p₁ ↦ A(p₁, p₁ - d)` under Traditional Rules (`horse.tex`, lines 307–309):
`(d / dp₁) A(p₁, p₁ - d) = ((1 - p₁)^2 + d) / (1 + d p₁ - p₁^2)^2`. -/
theorem hasDerivAt_trScoreProb_linearDiff {d p₁ : ℝ} (hden : 1 + d * p₁ - p₁ ^ 2 ≠ 0) :
    HasDerivAt (fun x ↦ trScoreProb x (x - d))
      (((1 - p₁) ^ 2 + d) / (1 + d * p₁ - p₁ ^ 2) ^ 2) p₁ := by
  have hfn : (fun x ↦ trScoreProb x (x - d)) =
      fun x ↦ (x - x ^ 2 + x * d) / (1 - x ^ 2 + x * d) :=
    funext (trScoreProb_linearDiff d)
  rw [hfn]
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * p₁) p₁ := by
    simpa using hasDerivAt_pow 2 p₁
  have hmuld : HasDerivAt (fun x : ℝ ↦ x * d) d p₁ := by
    simpa using (hasDerivAt_id p₁).mul_const d
  have hnum : HasDerivAt (fun x : ℝ ↦ x - x ^ 2 + x * d) (1 - 2 * p₁ + d) p₁ :=
    ((hasDerivAt_id p₁).fun_sub hsq).fun_add hmuld
  have hden' : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2 + x * d) (-2 * p₁ + d) p₁ := by
    simpa using ((hasDerivAt_const p₁ (1 : ℝ)).fun_sub hsq).fun_add hmuld
  have hne : 1 - p₁ ^ 2 + p₁ * d ≠ 0 := by
    convert hden using 1
    ring
  have hdiv := hnum.div hden' hne
  convert hdiv using 1
  congr 1 <;> ring

private lemma prScoreProb_linearDiff_sub_opt (d p₁ : ℝ) :
    prScoreProb p₁ (p₁ - d) - prScoreProb ((1 + d) / 2) ((1 + d) / 2 - d) =
      -(p₁ - (1 + d) / 2) ^ 2 := by
  rw [prScoreProb_linearDiff, prScoreProb_linearDiff]
  ring

/-- Under Pops Rules (PR), `B(p₁, p₁ - d)` is maximized at `p₁ = (1 + d) / 2` for every
`d ∈ (-1, 1)` (`horse.tex`, lines 294–296 and Table Rows 2–3). -/
theorem isMaxOn_prScoreProb_linearDiff {d : ℝ} (_hd : d ∈ Set.Ioo (-1 : ℝ) 1) :
    IsMaxOn (fun p₁ ↦ prScoreProb p₁ (p₁ - d)) (linearDiffDomain d) ((1 + d) / 2) := by
  intro p₁ _
  change prScoreProb p₁ (p₁ - d) ≤ prScoreProb ((1 + d) / 2) ((1 + d) / 2 - d)
  have hsub := prScoreProb_linearDiff_sub_opt d p₁
  have hsq : 0 ≤ (p₁ - (1 + d) / 2) ^ 2 := sq_nonneg _
  linarith

/-- Strict uniqueness of the PR maximizer `p₁ = (1 + d) / 2`: any `p₁ ≠ (1 + d) / 2` yields
strictly smaller scoring probability under PR. -/
theorem prScoreProb_linearDiff_lt_of_ne {d p₁ : ℝ} (hne : p₁ ≠ (1 + d) / 2) :
    prScoreProb p₁ (p₁ - d) < prScoreProb ((1 + d) / 2) ((1 + d) / 2 - d) := by
  have hsub := prScoreProb_linearDiff_sub_opt d p₁
  have hpos : 0 < (p₁ - (1 + d) / 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  linarith

/-- Maximum scoring probability under Pops Rules in the linear difference case:
`B((1 + d) / 2, (1 - d) / 2) = (1 + d)^2 / 4`. -/
theorem prScoreProb_linearDiff_opt_val (d : ℝ) :
    prScoreProb ((1 + d) / 2) ((1 + d) / 2 - d) = (1 + d) ^ 2 / 4 := by
  rw [prScoreProb_linearDiff]
  ring

/-- Under Traditional Rules (TR), when `d ∈ [0, 1)`, `A(p₁, p₁ - d)` is strictly increasing on
`linearDiffDomain d = (d, 1)` (`horse.tex`, lines 311–314 and Table Row 2). -/
theorem strictMonoOn_trScoreProb_linearDiff_nonneg {d : ℝ} (hd₀ : 0 ≤ d) (_hd₁ : d < 1) :
    StrictMonoOn (fun p₁ ↦ trScoreProb p₁ (p₁ - d)) (linearDiffDomain d) := by
  refine strictMonoOn_of_deriv_pos (convex_linearDiffDomain d) ?_ ?_
  · intro p₁ hp₁
    exact (hasDerivAt_trScoreProb_linearDiff
      (linearDiff_denom_pos hp₁).ne').continuousAt.continuousWithinAt
  · intro p₁ hp₁
    have hp₁' : p₁ ∈ linearDiffDomain d := interior_subset hp₁
    have hden_pos : 0 < 1 + d * p₁ - p₁ ^ 2 := linearDiff_denom_pos hp₁'
    have hderiv := hasDerivAt_trScoreProb_linearDiff hden_pos.ne'
    rw [hderiv.deriv]
    have hp1_lt : p₁ < 1 := (mem_linearDiffDomain_iff.mp hp₁').1.2
    have hnum_pos : 0 < (1 - p₁) ^ 2 + d := by
      have : 0 < (1 - p₁) ^ 2 := sq_pos_of_pos (sub_pos.mpr hp1_lt)
      linarith
    exact div_pos hnum_pos (sq_pos_of_pos hden_pos)

/-- Because `A(p₁, p₁ - d)` is strictly increasing on `(d, 1)` for `d ∈ [0, 1)`, it attains no
maximum on `linearDiffDomain d`. -/
theorem no_maxOn_trScoreProb_linearDiff_nonneg {d : ℝ} (hd₀ : 0 ≤ d) (hd₁ : d < 1) :
    ¬ ∃ p₁ ∈ linearDiffDomain d,
      IsMaxOn (fun x ↦ trScoreProb x (x - d)) (linearDiffDomain d) p₁ := by
  rintro ⟨p₁, hp₁, hmax⟩
  have hdom := linearDiffDomain_eq_of_nonneg hd₀
  have hp₁_ioo : p₁ ∈ Set.Ioo d 1 := hdom ▸ hp₁
  set q : ℝ := (p₁ + 1) / 2
  have hq : q ∈ linearDiffDomain d := by
    rw [hdom, Set.mem_Ioo]
    dsimp [q]
    exact ⟨by linarith [hp₁_ioo.1, hp₁_ioo.2], by linarith [hp₁_ioo.2]⟩
  have hp₁_lt_q : p₁ < q := by
    dsimp [q]
    linarith [hp₁_ioo.2]
  have hlt : trScoreProb p₁ (p₁ - d) < trScoreProb q (q - d) :=
    strictMonoOn_trScoreProb_linearDiff_nonneg hd₀ hd₁ hp₁ hq hp₁_lt_q
  exact not_lt_of_ge (hmax hq) hlt

/-- Left-hand limit of `A(p₁, p₁ - d)` as `p₁ ↗ 1` for `d ∈ [0, 1)` (`horse.tex`, line 314 and
Table Row 2): `1 / 2` when `d = 0` and `1` when `d > 0`. -/
theorem tendsto_trScoreProb_linearDiff_nhdsWithin_one {d : ℝ} (hd₀ : 0 ≤ d) (_hd₁ : d < 1) :
    Tendsto (fun p₁ ↦ trScoreProb p₁ (p₁ - d)) (nhdsWithin 1 (Set.Iio 1))
      (nhds (if d = 0 then 1 / 2 else 1)) := by
  by_cases hd : d = 0
  · subst hd
    simp only [↓reduceIte]
    have heq : (fun p₁ ↦ trScoreProb p₁ (p₁ - 0)) =ᶠ[nhdsWithin 1 (Set.Iio 1)]
        fun p₁ ↦ p₁ / (1 + p₁) := by
      filter_upwards [self_mem_nhdsWithin] with p₁ (hp₁ : p₁ < 1)
      rw [trScoreProb_linearDiff]
      have h1 : 1 - p₁ ≠ 0 := sub_ne_zero.mpr hp₁.ne'
      have hnum : p₁ - p₁ ^ 2 + p₁ * 0 = (1 - p₁) * p₁ := by ring
      have hden : 1 - p₁ ^ 2 + p₁ * 0 = (1 - p₁) * (1 + p₁) := by ring
      rw [hnum, hden, mul_div_mul_left _ _ h1]
    have hcont : ContinuousAt (fun p₁ : ℝ ↦ p₁ / (1 + p₁)) 1 :=
      continuousAt_id.div (continuousAt_const.add continuousAt_id) (by norm_num)
    have htend : Tendsto (fun p₁ : ℝ ↦ p₁ / (1 + p₁)) (nhdsWithin 1 (Set.Iio 1))
        (nhds ((1 : ℝ) / (1 + 1))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    norm_num at htend
    exact htend.congr' heq.symm
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd]
    have hfn : (fun p₁ ↦ trScoreProb p₁ (p₁ - d)) =
        fun p₁ ↦ (p₁ - p₁ ^ 2 + p₁ * d) / (1 - p₁ ^ 2 + p₁ * d) :=
      funext (trScoreProb_linearDiff d)
    rw [hfn]
    have hnum_cont : ContinuousAt (fun p₁ : ℝ ↦ p₁ - p₁ ^ 2 + p₁ * d) 1 :=
      (continuousAt_id.sub (continuousAt_id.pow 2)).add (continuousAt_id.mul continuousAt_const)
    have hden_cont : ContinuousAt (fun p₁ : ℝ ↦ 1 - p₁ ^ 2 + p₁ * d) 1 :=
      (continuousAt_const.sub (continuousAt_id.pow 2)).add (continuousAt_id.mul continuousAt_const)
    have hden_ne : (1 : ℝ) - 1 ^ 2 + 1 * d ≠ 0 := by
      simpa using hd
    have hcont : ContinuousAt (fun p₁ : ℝ ↦ (p₁ - p₁ ^ 2 + p₁ * d) / (1 - p₁ ^ 2 + p₁ * d)) 1 :=
      hnum_cont.div hden_cont hden_ne
    have hval : ((1 : ℝ) - 1 ^ 2 + 1 * d) / (1 - 1 ^ 2 + 1 * d) = 1 :=
      div_self hden_ne
    convert hcont.tendsto.mono_left nhdsWithin_le_nhds using 2
    exact hval.symm

/-- For `d ∈ (-1, 0)`, the critical point `p₁ = 1 - \sqrt{-d}` lies in `linearDiffDomain d =
(0, 1 + d)` (`horse.tex`, line 320). -/
theorem one_sub_sqrt_neg_mem_linearDiffDomain {d : ℝ} (hd₀ : -1 < d) (hd₁ : d < 0) :
    1 - Real.sqrt (-d) ∈ linearDiffDomain d := by
  rw [linearDiffDomain_eq_of_neg hd₁, Set.mem_Ioo]
  have hneg_pos : 0 < -d := neg_pos.mpr hd₁
  have hneg_lt_one : -d < 1 := by linarith
  have hsqrt_lt_one : Real.sqrt (-d) < 1 := by
    simpa using Real.sqrt_lt_sqrt hneg_pos.le hneg_lt_one
  have hneg_lt_sqrt : -d < Real.sqrt (-d) := by
    have hsq_lt : (-d) ^ 2 < -d := by nlinarith
    have h := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
    rwa [Real.sqrt_sq hneg_pos.le] at h
  exact ⟨by linarith, by linarith⟩

private lemma trScoreProb_linearDiff_neg_opt_val_aux {d : ℝ} (hd₁ : d < 0) :
    trScoreProb (1 - Real.sqrt (-d)) ((1 - Real.sqrt (-d)) - d) =
      (1 - Real.sqrt (-d)) ^ 2 / ((1 - Real.sqrt (-d)) ^ 2 + 1) := by
  set s : ℝ := Real.sqrt (-d)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (neg_pos.mpr hd₁)
  have hs_sq : s ^ 2 = -d := Real.sq_sqrt (neg_pos.mpr hd₁).le
  have hd_eq : d = -s ^ 2 := by linarith
  rw [trScoreProb_linearDiff, hd_eq]
  have hden1 : 1 - (1 - s) ^ 2 + (1 - s) * -s ^ 2 = s * ((1 - s) ^ 2 + 1) := by ring
  have hnum1 : (1 - s) - (1 - s) ^ 2 + (1 - s) * -s ^ 2 = s * (1 - s) ^ 2 := by ring
  rw [hnum1, hden1, mul_div_mul_left _ _ hs_pos.ne']

private lemma trScoreProb_linearDiff_neg_sub_opt {d p₁ : ℝ} (hd₁ : d < 0)
    (hp₁ : p₁ ∈ linearDiffDomain d) :
    trScoreProb (1 - Real.sqrt (-d)) ((1 - Real.sqrt (-d)) - d) - trScoreProb p₁ (p₁ - d) =
      (p₁ - (1 - Real.sqrt (-d))) ^ 2 /
        (((1 - Real.sqrt (-d)) ^ 2 + 1) * (1 + d * p₁ - p₁ ^ 2)) := by
  rw [trScoreProb_linearDiff_neg_opt_val_aux hd₁, trScoreProb_linearDiff]
  set s : ℝ := Real.sqrt (-d)
  have hs_sq : s ^ 2 = -d := Real.sq_sqrt (neg_pos.mpr hd₁).le
  have hd_eq : d = -s ^ 2 := by linarith
  have hden_pos : 0 < 1 + d * p₁ - p₁ ^ 2 := linearDiff_denom_pos hp₁
  have hden1 : 1 - p₁ ^ 2 + p₁ * d = 1 - s ^ 2 * p₁ - p₁ ^ 2 := by
    rw [hd_eq]
    ring
  have hden2 : 1 + d * p₁ - p₁ ^ 2 = 1 - s ^ 2 * p₁ - p₁ ^ 2 := by
    rw [hd_eq]
    ring
  have hden_pos' : 0 < 1 - s ^ 2 * p₁ - p₁ ^ 2 := hden2 ▸ hden_pos
  rw [hden1, hden2]
  have hpos1 : 0 < (1 - s) ^ 2 + 1 := by positivity
  field_simp [hpos1.ne', hden_pos'.ne']
  rw [hd_eq]
  ring

/-- Optimal scoring probability under Traditional Rules for `d ∈ (-1, 0)`:
`A(1 - \sqrt{-d}, 1 - \sqrt{-d} - d) = (1 - \sqrt{-d})^2 / ((1 - \sqrt{-d})^2 + 1)`. -/
theorem trScoreProb_linearDiff_neg_opt_val {d : ℝ} (hd₁ : d < 0) :
    trScoreProb (1 - Real.sqrt (-d)) ((1 - Real.sqrt (-d)) - d) =
      (1 - Real.sqrt (-d)) ^ 2 / ((1 - Real.sqrt (-d)) ^ 2 + 1) :=
  trScoreProb_linearDiff_neg_opt_val_aux hd₁

/-- Under Traditional Rules (TR), when `d ∈ (-1, 0)`, `A(p₁, p₁ - d)` is maximized at
`p₁ = 1 - \sqrt{-d}` (`horse.tex`, lines 315–321 and Table Row 3). -/
theorem isMaxOn_trScoreProb_linearDiff_neg {d : ℝ} (_hd₀ : -1 < d) (hd₁ : d < 0) :
    IsMaxOn (fun p₁ ↦ trScoreProb p₁ (p₁ - d)) (linearDiffDomain d) (1 - Real.sqrt (-d)) := by
  intro p₁ hp₁
  change trScoreProb p₁ (p₁ - d) ≤ trScoreProb (1 - Real.sqrt (-d)) ((1 - Real.sqrt (-d)) - d)
  have hsub := trScoreProb_linearDiff_neg_sub_opt hd₁ hp₁
  have hden_pos : 0 < ((1 - Real.sqrt (-d)) ^ 2 + 1) * (1 + d * p₁ - p₁ ^ 2) :=
    mul_pos (by positivity) (linearDiff_denom_pos hp₁)
  have hnonneg : 0 ≤ (p₁ - (1 - Real.sqrt (-d))) ^ 2 /
      (((1 - Real.sqrt (-d)) ^ 2 + 1) * (1 + d * p₁ - p₁ ^ 2)) :=
    div_nonneg (sq_nonneg _) hden_pos.le
  linarith

/-- Strict uniqueness of the TR maximizer `p₁ = 1 - \sqrt{-d}` for `d ∈ (-1, 0)`: any other
`p₁ ∈ linearDiffDomain d` gives strictly smaller scoring probability under TR. -/
theorem trScoreProb_linearDiff_neg_lt_of_ne {d p₁ : ℝ} (hd₁ : d < 0)
    (hp₁ : p₁ ∈ linearDiffDomain d) (hne : p₁ ≠ 1 - Real.sqrt (-d)) :
    trScoreProb p₁ (p₁ - d) < trScoreProb (1 - Real.sqrt (-d)) ((1 - Real.sqrt (-d)) - d) := by
  have hsub := trScoreProb_linearDiff_neg_sub_opt hd₁ hp₁
  have hden_pos : 0 < ((1 - Real.sqrt (-d)) ^ 2 + 1) * (1 + d * p₁ - p₁ ^ 2) :=
    mul_pos (by positivity) (linearDiff_denom_pos hp₁)
  have hpos : 0 < (p₁ - (1 - Real.sqrt (-d))) ^ 2 /
      (((1 - Real.sqrt (-d)) ^ 2 + 1) * (1 + d * p₁ - p₁ ^ 2)) :=
    div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) hden_pos
  linarith

/-- Comparison for `d ∈ (-1, 0)`: `(1 + d) / 2 < 1 - \sqrt{-d}`, so Pops Rules strictly encourage
more difficult shots than Traditional Rules (`horse.tex`, lines 323–327). -/
theorem pr_opt_lt_tr_opt_linearDiff_neg {d : ℝ} (hd₀ : -1 < d) (hd₁ : d < 0) :
    (1 + d) / 2 < 1 - Real.sqrt (-d) := by
  have hsq : -d < ((1 - d) / 2) ^ 2 := by nlinarith
  have hsqrt : Real.sqrt (-d) < (1 - d) / 2 := by
    rw [Real.sqrt_lt' (by linarith)]
    exact hsq
  linarith

/-- Comparison for all `d ∈ (-1, 1)`: `(1 + d) / 2 < 1` (`horse.tex`, lines 325–327). -/
theorem pr_opt_lt_one_linearDiff {d : ℝ} (hd : d ∈ Set.Ioo (-1 : ℝ) 1) :
    (1 + d) / 2 < 1 := by
  linarith [hd.2]

/-- Numerical example for `d = 0.2 = 1/5` (`horse.tex`, lines 329–331): under PR the optimal
`p₁` is `3/5 = 0.60`, while under TR `A(p₁, p₁ - 1/5)` is strictly increasing on `(1/5, 1)` and
tends to `1` as `p₁ ↗ 1`. -/
theorem example_linearDiff_pos :
    linearDiffDomain (1 / 5) = Set.Ioo (1 / 5) 1 ∧
      (1 + (1 / 5 : ℝ)) / 2 = 3 / 5 ∧
      StrictMonoOn (fun p₁ ↦ trScoreProb p₁ (p₁ - 1 / 5)) (linearDiffDomain (1 / 5)) ∧
      Tendsto (fun p₁ ↦ trScoreProb p₁ (p₁ - 1 / 5)) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
  refine ⟨linearDiffDomain_eq_of_nonneg (by norm_num), by norm_num,
    strictMonoOn_trScoreProb_linearDiff_nonneg (by norm_num) (by norm_num), ?_⟩
  have h := tendsto_trScoreProb_linearDiff_nhdsWithin_one (d := 1 / 5) (by norm_num) (by norm_num)
  simpa using h

/-- Numerical example for `d = -0.2 = -1/5` (`horse.tex`, lines 332–335): under PR the optimal
`p₁` is `2/5 = 0.40`, while under TR the optimal `p₁` is `1 - \sqrt{1/5} \doteq 0.55`
(within `1/200` of `11/20`). -/
theorem example_linearDiff_neg :
    linearDiffDomain (-(1 / 5)) = Set.Ioo 0 (4 / 5) ∧
      (1 + -(1 / 5 : ℝ)) / 2 = 2 / 5 ∧
      1 - Real.sqrt (-(-(1 / 5 : ℝ))) ∈ linearDiffDomain (-(1 / 5)) ∧
      IsMaxOn (fun p₁ ↦ trScoreProb p₁ (p₁ - -(1 / 5))) (linearDiffDomain (-(1 / 5)))
        (1 - Real.sqrt (-(-(1 / 5 : ℝ)))) ∧
      |1 - Real.sqrt (-(-(1 / 5 : ℝ))) - 11 / 20| < 1 / 200 := by
  have hd₀ : (-1 : ℝ) < -(1 / 5) := by norm_num
  have hd₁ : (-(1 / 5 : ℝ)) < 0 := by norm_num
  have hdom : linearDiffDomain (-(1 / 5)) = Set.Ioo 0 (4 / 5) := by
    rw [linearDiffDomain_eq_of_neg hd₁]
    norm_num
  refine ⟨hdom, by norm_num, one_sub_sqrt_neg_mem_linearDiffDomain hd₀ hd₁,
    isMaxOn_trScoreProb_linearDiff_neg hd₀ hd₁, ?_⟩
  have hlo : (89 / 200 : ℝ) < Real.sqrt (-(-(1 / 5 : ℝ))) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hhi : Real.sqrt (-(-(1 / 5 : ℝ))) < 91 / 200 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  rw [abs_lt]
  constructor <;> linarith

end

end Papers.arxiv_2201_06560
