module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Dmitriev, "Feynman Checkers with
   Absorption", arXiv:2204.07861 (v1), https://arxiv.org/abs/2204.07861. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2204_07861.Defs

/-!
# Amplitudes, Absorption Probabilities, and Small-Time Evaluations

This module defines the complex probability amplitudes ("arrows") and detection probabilities of
Feynman checkers both without absorption (`amplitude`, `prob`) and with absorption on a vertical
line `x = x₀` (`IsBypassPath`, `bypassPaths`, `bypassAmplitude`, `bypassProb`), establishes parity
and non-positive-time vanishing laws, and evaluates the concrete worked examples and base cases
used throughout the paper.

## Main declarations

* `Papers.arxiv_2204_07861.pathAmplitude`: complex amplitude
  `2^((1 - steps(s)) / 2) * i * (-i)^turns(s)` of a single checker path `s`.
* `Papers.arxiv_2204_07861.IsAdmissiblePath`, `Papers.arxiv_2204_07861.admissiblePaths`,
  `Papers.arxiv_2204_07861.amplitude`, `Papers.arxiv_2204_07861.prob`: unrestricted Feynman
  checker paths, amplitude `a(x, t)`, and detection probability `P(x, t)`.
* `Papers.arxiv_2204_07861.IsBypassPath`, `Papers.arxiv_2204_07861.bypassPaths`,
  `Papers.arxiv_2204_07861.bypassAmplitude`, `Papers.arxiv_2204_07861.bypassProb`:
  absorption-avoiding paths, finite path set, amplitude `a(x, t bypass x₀)`, and detection
  probability `P(x, t bypass x₀)`.
* `Papers.arxiv_2204_07861.amplitude_one_three`,
  `Papers.arxiv_2204_07861.bypassAmplitude_one_three_zero`,
  `Papers.arxiv_2204_07861.bypassAmplitude_zero_two`,
  `Papers.arxiv_2204_07861.bypassAmplitude_zero_four`,
  `Papers.arxiv_2204_07861.bypassAmplitude_three_three`: worked examples and base-case values.

## Source correspondence

* `article.tex` (`arXiv:2204.07861v1`), L95–145 (
  at L124–134) and small-`t` values used at L101, L118, L153, L292, and L346.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_07861

/-! ### Single-path and unrestricted amplitudes -/

/-- Complex probability amplitude (arrow) of a single checker path `s`:
`a(s) = 2^((1 - steps(s)) / 2) * i * (-i)^turns(s)`. -/
noncomputable def pathAmplitude (s : CheckerPath) : ℂ :=
  (((2 : ℝ) ^ (((1 : ℝ) - (s.stepsCount : ℝ)) / 2) : ℝ) : ℂ) * Complex.I *
    (-Complex.I) ^ s.turns

theorem pathAmplitude_def (s : CheckerPath) :
    pathAmplitude s =
      (((2 : ℝ) ^ (((1 : ℝ) - (s.stepsCount : ℝ)) / 2) : ℝ) : ℂ) * Complex.I *
        (-Complex.I) ^ s.turns := by
  rfl

/-- A checker path contributes to the unrestricted amplitude `a(x, t)` if it starts at `(0, 0)`,
ends at `(x, t)`, and passes through `(1, 1)`. -/
def IsAdmissiblePath (x t : ℤ) (s : CheckerPath) : Prop :=
  s.startPt = (0, 0) ∧ s.endPt = (x, t) ∧ ((1 : ℤ), (1 : ℤ)) ∈ s.pts

theorem isAdmissiblePath_def (x t : ℤ) (s : CheckerPath) :
    IsAdmissiblePath x t s ↔
      s.startPt = (0, 0) ∧ s.endPt = (x, t) ∧ ((1 : ℤ), (1 : ℤ)) ∈ s.pts := by
  rfl

/-- Decidability of `IsAdmissiblePath`. -/
instance instDecidablePredIsAdmissiblePath (x t : ℤ) : DecidablePred (IsAdmissiblePath x t) :=
  fun s ↦ decidable_of_iff
    (s.startPt = (0, 0) ∧ s.endPt = (x, t) ∧ ((1 : ℤ), (1 : ℤ)) ∈ s.pts)
    (by rw [isAdmissiblePath_def])

/-- Finite set of checker paths contributing to `a(x, t)`. -/
def admissiblePaths (x t : ℤ) : Finset CheckerPath :=
  if t ≤ 0 then ∅ else (pathsFrom (0, 0) t.toNat).filter (IsAdmissiblePath x t)

@[simp]
theorem mem_admissiblePaths (x t : ℤ) (s : CheckerPath) :
    s ∈ admissiblePaths x t ↔ IsAdmissiblePath x t s := by
  by_cases ht : t ≤ 0
  · simp only [admissiblePaths, ht, ↓reduceIte, Finset.notMem_empty, false_iff,
      isAdmissiblePath_def]
    rintro ⟨h0, hend, h11⟩
    rcases (s.mem_one_one_iff h0).mp h11 with ⟨hk1, _⟩
    have h2 := s.endPt_snd_eq
    rw [h0, hend] at h2
    have hlen := s.length_pts_eq
    omega
  · push Not at ht
    simp only [admissiblePaths, not_le.mpr ht, ↓reduceIte, Finset.mem_filter, mem_pathsFrom]
    constructor
    · exact fun ⟨_, h⟩ ↦ h
    · intro h
      rw [isAdmissiblePath_def] at h
      refine ⟨⟨h.1, ?_⟩, (isAdmissiblePath_def x t s).mpr h⟩
      have h2 := s.endPt_snd_eq
      rw [h.1, h.2.1] at h2
      omega

/-- Unrestricted Feynman checker amplitude `a(x, t)` starting at `(0, 0)` through `(1, 1)`. -/
noncomputable def amplitude (x t : ℤ) : ℂ :=
  (((2 : ℝ) ^ (((1 : ℝ) - (t : ℝ)) / 2) : ℝ) : ℂ) * Complex.I *
    ∑ s ∈ admissiblePaths x t, (-Complex.I) ^ s.turns

theorem amplitude_def (x t : ℤ) :
    amplitude x t =
      (((2 : ℝ) ^ (((1 : ℝ) - (t : ℝ)) / 2) : ℝ) : ℂ) * Complex.I *
        ∑ s ∈ admissiblePaths x t, (-Complex.I) ^ s.turns := by
  rfl

theorem amplitude_eq_sum_pathAmplitude (x t : ℤ) :
    amplitude x t = ∑ s ∈ admissiblePaths x t, pathAmplitude s := by
  rw [amplitude_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hadm := (mem_admissiblePaths x t s).mp hs
  rw [isAdmissiblePath_def] at hadm
  rcases hadm with ⟨h0, hend, _⟩
  have h2 := s.endPt_snd_eq
  rw [h0, hend] at h2
  have hsc_int : (s.stepsCount : ℤ) = t := by omega
  have hsc : (s.stepsCount : ℝ) = (t : ℝ) := by exact_mod_cast hsc_int
  simp [pathAmplitude_def, hsc]

/-- Unrestricted Feynman checker detection probability `P(x, t) = |a(x, t)|^2`. -/
noncomputable def prob (x t : ℤ) : ℝ :=
  ‖amplitude x t‖ ^ 2

theorem prob_def (x t : ℤ) : prob x t = ‖amplitude x t‖ ^ 2 := by
  rfl

/-! ### Absorption model (`bypass`) -/

/-- A checker path `s` contributes to `a(x, t bypass x₀)` if it starts at `(0, 0)`, ends at
`(x, t)`, passes through `(1, 1)`, and visits no lattice point on the line `x = x₀` other than
possibly its initial and final points. -/
def IsBypassPath (x t x₀ : ℤ) (s : CheckerPath) : Prop :=
  s.startPt = (0, 0) ∧
    s.endPt = (x, t) ∧
    ((1 : ℤ), (1 : ℤ)) ∈ s.pts ∧
    ∀ p ∈ s.pts, p ≠ s.startPt → p ≠ s.endPt → p.1 ≠ x₀

theorem isBypassPath_def (x t x₀ : ℤ) (s : CheckerPath) :
    IsBypassPath x t x₀ s ↔
      s.startPt = (0, 0) ∧
        s.endPt = (x, t) ∧
        ((1 : ℤ), (1 : ℤ)) ∈ s.pts ∧
        ∀ p ∈ s.pts, p ≠ s.startPt → p ≠ s.endPt → p.1 ≠ x₀ := by
  rfl

/-- Decidability of `IsBypassPath`. -/
instance instDecidablePredIsBypassPath (x t x₀ : ℤ) : DecidablePred (IsBypassPath x t x₀) :=
  fun s ↦ decidable_of_iff
    (s.startPt = (0, 0) ∧
      s.endPt = (x, t) ∧
      ((1 : ℤ), (1 : ℤ)) ∈ s.pts ∧
      ∀ p ∈ s.pts, p ≠ s.startPt → p ≠ s.endPt → p.1 ≠ x₀)
    (by rw [isBypassPath_def])

theorem IsBypassPath.stepsCount_eq {x t x₀ : ℤ} {s : CheckerPath}
    (hs : IsBypassPath x t x₀ s) : (s.stepsCount : ℤ) = t := by
  rw [isBypassPath_def] at hs
  have h2 := s.endPt_snd_eq
  rw [hs.1, hs.2.1] at h2
  omega

theorem IsBypassPath.t_pos {x t x₀ : ℤ} {s : CheckerPath}
    (hs : IsBypassPath x t x₀ s) : 0 < t := by
  have hsc := hs.stepsCount_eq
  rw [isBypassPath_def] at hs
  rcases (s.mem_one_one_iff hs.1).mp hs.2.2.1 with ⟨hk1, _⟩
  have hlen := s.length_pts_eq
  omega

/-- Index characterization of `IsBypassPath`: interior vertices are precisely indices `k` with
`0 < k` and `k < s.stepsCount`. -/
theorem isBypassPath_iff_getElem (x t x₀ : ℤ) (s : CheckerPath) :
    IsBypassPath x t x₀ s ↔
      s.startPt = (0, 0) ∧
        s.endPt = (x, t) ∧
        (∃ hk1 : 1 < s.pts.length, s.pts[1]'hk1 = (1, 1)) ∧
        ∀ k (hk : k < s.pts.length), 0 < k → k < s.stepsCount → (s.pts[k]'hk).1 ≠ x₀ := by
  rw [isBypassPath_def]
  constructor
  · rintro ⟨h0, hend, h11, hbypass⟩
    refine ⟨h0, hend, (s.mem_one_one_iff h0).mp h11, fun k hk hk0 hk_lt ↦ ?_⟩
    apply hbypass (s.pts[k]'hk) (List.getElem_mem hk)
    · intro heq
      have h2 := s.pts_snd_eq k hk
      rw [heq] at h2
      omega
    · intro heq
      have h2 := s.pts_snd_eq k hk
      have hend2 := s.endPt_snd_eq
      rw [heq] at h2
      omega
  · rintro ⟨h0, hend, h11, hbypass⟩
    refine ⟨h0, hend, (s.mem_one_one_iff h0).mpr h11, fun p hp hp0 hpend ↦ ?_⟩
    rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
    have hk0 : 0 < k := by
      by_contra hk0
      have hkz : k = 0 := by omega
      subst hkz
      exact hp0 s.startPt_def.symm
    have hk_lt : k < s.stepsCount := by
      have hlen := s.length_pts_eq
      by_contra hk_ge
      have hkeq : k = s.stepsCount := by omega
      subst hkeq
      exact hpend s.endPt_eq_getElem_stepsCount.symm
    exact hbypass k hk hk0 hk_lt

/-- Finite set of checker paths contributing to `a(x, t bypass x₀)`. -/
def bypassPaths (x t x₀ : ℤ) : Finset CheckerPath :=
  if t ≤ 0 then ∅ else (pathsFrom (0, 0) t.toNat).filter (IsBypassPath x t x₀)

@[simp]
theorem mem_bypassPaths (x t x₀ : ℤ) (s : CheckerPath) :
    s ∈ bypassPaths x t x₀ ↔ IsBypassPath x t x₀ s := by
  by_cases ht : t ≤ 0
  · simp only [bypassPaths, ht, ↓reduceIte, Finset.notMem_empty, false_iff]
    exact fun hs ↦ by linarith [hs.t_pos]
  · push Not at ht
    simp only [bypassPaths, not_le.mpr ht, ↓reduceIte, Finset.mem_filter, mem_pathsFrom]
    constructor
    · exact fun ⟨_, hs⟩ ↦ hs
    · intro hs
      have hsc := hs.stepsCount_eq
      have hstart : s.startPt = (0, 0) := ((isBypassPath_def x t x₀ s).mp hs).1
      exact ⟨⟨hstart, by omega⟩, hs⟩

@[simp]
theorem bypassPaths_of_nonpos {x t x₀ : ℤ} (ht : t ≤ 0) : bypassPaths x t x₀ = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro s hs
  linarith [((mem_bypassPaths x t x₀ s).mp hs).t_pos]

/-- Probability amplitude ("arrow") `a(x, t bypass x₀)` of Feynman checkers with absorption on the
vertical line `x = x₀`. -/
noncomputable def bypassAmplitude (x t x₀ : ℤ) : ℂ :=
  (((2 : ℝ) ^ (((1 : ℝ) - (t : ℝ)) / 2) : ℝ) : ℂ) * Complex.I *
    ∑ s ∈ bypassPaths x t x₀, (-Complex.I) ^ s.turns

theorem bypassAmplitude_def (x t x₀ : ℤ) :
    bypassAmplitude x t x₀ =
      (((2 : ℝ) ^ (((1 : ℝ) - (t : ℝ)) / 2) : ℝ) : ℂ) * Complex.I *
        ∑ s ∈ bypassPaths x t x₀, (-Complex.I) ^ s.turns := by
  rfl

theorem bypassAmplitude_eq_sum_pathAmplitude (x t x₀ : ℤ) :
    bypassAmplitude x t x₀ = ∑ s ∈ bypassPaths x t x₀, pathAmplitude s := by
  rw [bypassAmplitude_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsc : (s.stepsCount : ℝ) = (t : ℝ) := by
    exact_mod_cast ((mem_bypassPaths x t x₀ s).mp hs).stepsCount_eq
  simp [pathAmplitude_def, hsc]

@[simp]
theorem bypassAmplitude_of_nonpos {x t x₀ : ℤ} (ht : t ≤ 0) : bypassAmplitude x t x₀ = 0 := by
  simp [bypassAmplitude_def, ht]

/-- Parity vanishing: if `x + t` is odd, no checker path from `(0, 0)` can reach `(x, t)`, so
`bypassAmplitude x t x₀ = 0`. -/
theorem bypassPaths_eq_empty_of_not_even {x t x₀ : ℤ} (h : ¬ Even (x + t)) :
    bypassPaths x t x₀ = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro s hs
  have hs' := (mem_bypassPaths x t x₀ s).mp hs
  rw [isBypassPath_def] at hs'
  rcases hs' with ⟨h0, hend, _, _⟩
  have hev := s.endPt_coord_sum_even_sub
  rw [h0, hend] at hev
  exact h (by simpa using hev)

theorem bypassAmplitude_eq_zero_of_not_even {x t x₀ : ℤ} (h : ¬ Even (x + t)) :
    bypassAmplitude x t x₀ = 0 := by
  simp [bypassAmplitude_def, bypassPaths_eq_empty_of_not_even h]

/-- Detection probability `P(x, t bypass x₀) = |a(x, t bypass x₀)|^2`. -/
noncomputable def bypassProb (x t x₀ : ℤ) : ℝ :=
  ‖bypassAmplitude x t x₀‖ ^ 2

theorem bypassProb_def (x t x₀ : ℤ) : bypassProb x t x₀ = ‖bypassAmplitude x t x₀‖ ^ 2 := by
  rfl

@[simp]
theorem bypassProb_nonneg (x t x₀ : ℤ) : 0 ≤ bypassProb x t x₀ :=
  sq_nonneg _

@[simp]
theorem bypassProb_of_nonpos {x t x₀ : ℤ} (ht : t ≤ 0) : bypassProb x t x₀ = 0 := by
  simp [bypassProb_def, ht]

theorem bypassProb_eq_zero_of_not_even {x t x₀ : ℤ} (h : ¬ Even (x + t)) :
    bypassProb x t x₀ = 0 := by
  simp [bypassProb_def, bypassAmplitude_eq_zero_of_not_even h]

/-! ### Small-time evaluations and worked examples from the paper -/

theorem bypassPaths_one_eq_empty_of_ne_one {x x₀ : ℤ} (hx : x ≠ 1) :
    bypassPaths x 1 x₀ = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro s hs
  have hs' := (mem_bypassPaths x 1 x₀ s).mp hs
  rcases (isBypassPath_iff_getElem x 1 x₀ s).mp hs' with ⟨_, hend, ⟨hk1, hp1⟩, _⟩
  have hsc : s.stepsCount = 1 := by
    have := hs'.stepsCount_eq
    omega
  have hend1 : s.endPt = s.pts[1]'hk1 := by
    simpa [hsc] using s.endPt_eq_getElem_stepsCount
  rw [hp1, hend] at hend1
  exact hx (by simpa using congrArg Prod.fst hend1)

theorem bypassAmplitude_one_eq_zero_of_ne_one {x x₀ : ℤ} (hx : x ≠ 1) :
    bypassAmplitude x 1 x₀ = 0 := by
  simp [bypassAmplitude_def, bypassPaths_one_eq_empty_of_ne_one hx]

@[simp]
theorem bypassAmplitude_zero_one : bypassAmplitude 0 1 0 = 0 :=
  bypassAmplitude_one_eq_zero_of_ne_one (by decide)

@[simp]
theorem bypassProb_zero_one : bypassProb 0 1 0 = 0 := by
  simp [bypassProb_def]

@[simp]
theorem bypassAmplitude_neg_one_one : bypassAmplitude (-1) 1 (-1) = 0 :=
  bypassAmplitude_one_eq_zero_of_ne_one (by decide)

@[simp]
theorem bypassProb_neg_one_one : bypassProb (-1) 1 (-1) = 0 := by
  simp [bypassProb_def]

@[simp]
theorem bypassAmplitude_three_one : bypassAmplitude 3 1 3 = 0 :=
  bypassAmplitude_one_eq_zero_of_ne_one (by decide)

@[simp]
theorem bypassProb_three_one : bypassProb 3 1 3 = 0 := by
  simp [bypassProb_def]

@[simp]
theorem bypassAmplitude_neg_one_two : bypassAmplitude (-1) 2 (-1) = 0 :=
  bypassAmplitude_eq_zero_of_not_even (by decide)

@[simp]
theorem bypassProb_neg_one_two : bypassProb (-1) 2 (-1) = 0 := by
  simp [bypassProb_def]

@[simp]
theorem bypassAmplitude_three_two : bypassAmplitude 3 2 3 = 0 :=
  bypassAmplitude_eq_zero_of_not_even (by decide)

@[simp]
theorem bypassProb_three_two : bypassProb 3 2 3 = 0 := by
  simp [bypassProb_def]

@[simp]
theorem bypassAmplitude_zero_three : bypassAmplitude 0 3 0 = 0 :=
  bypassAmplitude_eq_zero_of_not_even (by decide)

@[simp]
theorem bypassProb_zero_three : bypassProb 0 3 0 = 0 := by
  simp [bypassProb_def]

private theorem two_rpow_neg_half : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt 2)⁻¹ := by
  rw [Real.rpow_neg zero_le_two, ← Real.sqrt_eq_rpow]

private theorem two_rpow_neg_three_halves :
    (2 : ℝ) ^ (-(3 / 2 : ℝ)) = (2 * Real.sqrt 2)⁻¹ := by
  have h : (-(3 / 2 : ℝ)) = -1 + -(1 / 2 : ℝ) := by norm_num
  rw [h, Real.rpow_add two_pos, Real.rpow_neg_one, two_rpow_neg_half, mul_inv]

private theorem step_split {s : CheckerPath} {p₀ : ℤ × ℤ} {n : ℕ}
    (h0 : s.startPt = p₀) (hsc : s.stepsCount = n + 1) :
    ∃ s' : CheckerPath, s'.startPt = p₀ ∧ s'.stepsCount = n ∧
      (s = s'.snocStep (1, 1) isCheckerStep_one_one ∨
        s = s'.snocStep (-1, 1) isCheckerStep_neg_one_one) := by
  have hm : s ∈ pathsFrom p₀ (n + 1) := (mem_pathsFrom p₀ (n + 1) s).mpr ⟨h0, hsc⟩
  rw [pathsFrom_succ, Finset.mem_biUnion] at hm
  rcases hm with ⟨s', hs', hstep⟩
  rcases (mem_pathsFrom p₀ n s').mp hs' with ⟨hs'0, hs'sc⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hstep
  exact ⟨s', hs'0, hs'sc, hstep⟩

private theorem eq_first_right_of_stepsCount_one {s : CheckerPath}
    (h0 : s.startPt = (0, 0)) (hsc : s.stepsCount = 1)
    (h11 : ((1 : ℤ), (1 : ℤ)) ∈ s.pts) :
    s = (singletonPath (0, 0)).snocStep (1, 1) isCheckerStep_one_one := by
  rcases step_split h0 hsc with ⟨s₀, hs₀0, hs₀sc, rfl | rfl⟩
  · have hs₀ : s₀ = singletonPath (0, 0) := by
      have hm : s₀ ∈ pathsFrom (0, 0) 0 := (mem_pathsFrom (0, 0) 0 s₀).mpr ⟨hs₀0, hs₀sc⟩
      simpa using hm
    rw [hs₀]
  · have hs₀ : s₀ = singletonPath (0, 0) := by
      have hm : s₀ ∈ pathsFrom (0, 0) 0 := (mem_pathsFrom (0, 0) 0 s₀).mpr ⟨hs₀0, hs₀sc⟩
      simpa using hm
    rw [hs₀] at h11
    simp at h11

private theorem mem_one_one_of_snocStep {s : CheckerPath} {v : ℤ × ℤ} {hv : IsCheckerStep v}
    (h0 : s.startPt = (0, 0)) (hsc : 1 ≤ s.stepsCount)
    (h11 : ((1 : ℤ), (1 : ℤ)) ∈ (s.snocStep v hv).pts) :
    ((1 : ℤ), (1 : ℤ)) ∈ s.pts := by
  rw [CheckerPath.mem_snocStep_pts] at h11
  rcases h11 with h | h
  · exact h
  · exfalso
    have h2 := congrArg Prod.snd h
    have hend2 := s.endPt_snd_eq
    rw [h0] at hend2
    have hv2 := hv.snd_eq_one
    simp only [Prod.snd_add, hv2] at h2
    omega

/-- Exact evaluation `a(0, 2 bypass 0) = 1 / √2` (, base case `t = 2`). -/
theorem bypassAmplitude_zero_two : bypassAmplitude 0 2 0 = 1 / (Real.sqrt 2 : ℂ) := by
  let p := ((singletonPath (0, 0)).snocStep (1, 1) isCheckerStep_one_one).snocStep
    (-1, 1) isCheckerStep_neg_one_one
  have hp : bypassPaths 0 2 0 = {p} := by
    ext s
    simp only [mem_bypassPaths, Finset.mem_singleton]
    constructor
    · intro hs
      have hsc : s.stepsCount = 2 := by have := hs.stepsCount_eq; omega
      rw [isBypassPath_def] at hs
      rcases hs with ⟨h0, hend, h11, _⟩
      rcases step_split h0 hsc with ⟨s₁, hs₁0, hs₁sc, rfl | rfl⟩
      · have hs₁ := eq_first_right_of_stepsCount_one hs₁0 hs₁sc
          (mem_one_one_of_snocStep hs₁0 (by omega) h11)
        rw [hs₁] at hend
        simp at hend
      · have hs₁ := eq_first_right_of_stepsCount_one hs₁0 hs₁sc
          (mem_one_one_of_snocStep hs₁0 (by omega) h11)
        rw [hs₁]
    · rintro rfl
      rw [isBypassPath_def]
      refine ⟨by simp [p], by simp [p], by simp [p], ?_⟩
      rintro ⟨a, b⟩ hab ha0 ha2
      simp [p] at hab ha0 ha2
      omega
  have ht : p.turns = 1 := by simp [p]
  rw [bypassAmplitude_def, hp, Finset.sum_singleton, ht]
  have hr : ((1 : ℝ) - (2 : ℤ)) / 2 = -(1 / 2 : ℝ) := by norm_num
  rw [hr, two_rpow_neg_half]
  push_cast
  have hI : Complex.I * (-Complex.I) ^ 1 = 1 := by simp [Complex.I_mul_I]
  rw [mul_assoc, hI, mul_one, one_div]

/-- Exact evaluation `P(0, 2 bypass 0) = 1 / 2`. -/
theorem bypassProb_zero_two : bypassProb 0 2 0 = 1 / 2 := by
  rw [bypassProb_def, bypassAmplitude_zero_two]
  have hnorm : ‖(1 : ℂ) / (Real.sqrt 2 : ℂ)‖ = 1 / Real.sqrt 2 := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg 2)]
  rw [hnorm, div_pow, one_pow, Real.sq_sqrt zero_le_two]

/-- Exact evaluation `a(2, 2 bypass 2) = i / √2` (witnessing sharpness of `t > 2` in Lemma 2). -/
theorem bypassAmplitude_two_two : bypassAmplitude 2 2 2 = Complex.I / (Real.sqrt 2 : ℂ) := by
  let p := ((singletonPath (0, 0)).snocStep (1, 1) isCheckerStep_one_one).snocStep
    (1, 1) isCheckerStep_one_one
  have hp : bypassPaths 2 2 2 = {p} := by
    ext s
    simp only [mem_bypassPaths, Finset.mem_singleton]
    constructor
    · intro hs
      have hsc : s.stepsCount = 2 := by have := hs.stepsCount_eq; omega
      rw [isBypassPath_def] at hs
      rcases hs with ⟨h0, hend, h11, _⟩
      rcases step_split h0 hsc with ⟨s₁, hs₁0, hs₁sc, rfl | rfl⟩
      · have hs₁ := eq_first_right_of_stepsCount_one hs₁0 hs₁sc
          (mem_one_one_of_snocStep hs₁0 (by omega) h11)
        rw [hs₁]
      · have hs₁ := eq_first_right_of_stepsCount_one hs₁0 hs₁sc
          (mem_one_one_of_snocStep hs₁0 (by omega) h11)
        rw [hs₁] at hend
        simp at hend
    · rintro rfl
      rw [isBypassPath_def]
      refine ⟨by simp [p], by simp [p], by simp [p], ?_⟩
      rintro ⟨a, b⟩ hab ha0 ha2
      simp [p] at hab ha0 ha2
      omega
  have ht : p.turns = 0 := by simp [p]
  rw [bypassAmplitude_def, hp, Finset.sum_singleton, ht]
  have hr : ((1 : ℝ) - (2 : ℤ)) / 2 = -(1 / 2 : ℝ) := by norm_num
  rw [hr, two_rpow_neg_half]
  push_cast
  ring

/-- Worked paper example (L101): unrestricted amplitude `a(1, 3) = 1 / 2 - i / 2`. -/
theorem amplitude_one_three : amplitude 1 3 = 1 / 2 - Complex.I / 2 := by
  let p₁ := (((singletonPath (0, 0)).snocStep (1, 1) isCheckerStep_one_one).snocStep
    (1, 1) isCheckerStep_one_one).snocStep (-1, 1) isCheckerStep_neg_one_one
  let p₂ := (((singletonPath (0, 0)).snocStep (1, 1) isCheckerStep_one_one).snocStep
    (-1, 1) isCheckerStep_neg_one_one).snocStep (1, 1) isCheckerStep_one_one
  have hp : admissiblePaths 1 3 = {p₁, p₂} := by
    ext s
    simp only [mem_admissiblePaths, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hs
      rw [isAdmissiblePath_def] at hs
      rcases hs with ⟨h0, hend, h11⟩
      have hsc : s.stepsCount = 3 := by
        have h2 := s.endPt_snd_eq
        rw [h0, hend] at h2
        omega
      rcases step_split h0 hsc with ⟨s₂, hs₂0, hs₂sc, rfl | rfl⟩ <;>
        rcases step_split hs₂0 hs₂sc with ⟨s₁, hs₁0, hs₁sc, rfl | rfl⟩
      · have h1 := mem_one_one_of_snocStep (by simp [hs₁0]) (by simp [hs₁sc]) h11
        have hs₁ := eq_first_right_of_stepsCount_one hs₁0 hs₁sc
          (mem_one_one_of_snocStep hs₁0 (by omega) h1)
        rw [hs₁] at hend
        simp at hend
      · have h1 := mem_one_one_of_snocStep (by simp [hs₁0]) (by simp [hs₁sc]) h11
        have hs₁ := eq_first_right_of_stepsCount_one hs₁0 hs₁sc
          (mem_one_one_of_snocStep hs₁0 (by omega) h1)
        right; rw [hs₁]
      · have h1 := mem_one_one_of_snocStep (by simp [hs₁0]) (by simp [hs₁sc]) h11
        have hs₁ := eq_first_right_of_stepsCount_one hs₁0 hs₁sc
          (mem_one_one_of_snocStep hs₁0 (by omega) h1)
        left; rw [hs₁]
      · have h1 := mem_one_one_of_snocStep (by simp [hs₁0]) (by simp [hs₁sc]) h11
        have hs₁ := eq_first_right_of_stepsCount_one hs₁0 hs₁sc
          (mem_one_one_of_snocStep hs₁0 (by omega) h1)
        rw [hs₁] at hend
        simp at hend
    · rintro (rfl | rfl) <;> simp [p₁, p₂, isAdmissiblePath_def]
  have hne : p₁ ≠ p₂ := by
    intro h
    have hpts := congrArg CheckerPath.pts h
    simp [p₁, p₂, singletonPath_pts, CheckerPath.snocStep_pts] at hpts
  have ht₁ : p₁.turns = 1 := by simp [p₁]
  have ht₂ : p₂.turns = 2 := by simp [p₂]
  rw [amplitude_def, hp, Finset.sum_pair hne, ht₁, ht₂]
  have hr : ((1 : ℝ) - (3 : ℤ)) / 2 = -1 := by norm_num
  rw [hr, Real.rpow_neg_one]
  push_cast
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (-(1 / 2 : ℂ) + Complex.I / 2) * hI2

/-- Worked paper example (L118): absorbed amplitude `a(1, 3 bypass 0) = 1 / 2`. -/
theorem bypassAmplitude_one_three_zero : bypassAmplitude 1 3 0 = 1 / 2 := by
  let p₁ := (((singletonPath (0, 0)).snocStep (1, 1) isCheckerStep_one_one).snocStep
    (1, 1) isCheckerStep_one_one).snocStep (-1, 1) isCheckerStep_neg_one_one
  have hp : bypassPaths 1 3 0 = {p₁} := by
    ext s
    simp only [mem_bypassPaths, Finset.mem_singleton]
    constructor
    · intro hs
      have hsc : s.stepsCount = 3 := by have := hs.stepsCount_eq; omega
      rw [isBypassPath_def] at hs
      rcases hs with ⟨h0, hend, h11, hbyp⟩
      rcases step_split h0 hsc with ⟨s₂, hs₂0, hs₂sc, rfl | rfl⟩ <;>
        rcases step_split hs₂0 hs₂sc with ⟨s₁, hs₁0, hs₁sc, rfl | rfl⟩
      · have h1 := mem_one_one_of_snocStep (by simp [hs₁0]) (by simp [hs₁sc]) h11
        have hs₁ := eq_first_right_of_stepsCount_one hs₁0 hs₁sc
          (mem_one_one_of_snocStep hs₁0 (by omega) h1)
        rw [hs₁] at hend; simp at hend
      · have h1 := mem_one_one_of_snocStep (by simp [hs₁0]) (by simp [hs₁sc]) h11
        have hs₁ := eq_first_right_of_stepsCount_one hs₁0 hs₁sc
          (mem_one_one_of_snocStep hs₁0 (by omega) h1)
        rw [hs₁] at hbyp
        have h02 := hbyp (0, 2) (by simp) (by simp) (by simp)
        simp at h02
      · have h1 := mem_one_one_of_snocStep (by simp [hs₁0]) (by simp [hs₁sc]) h11
        have hs₁ := eq_first_right_of_stepsCount_one hs₁0 hs₁sc
          (mem_one_one_of_snocStep hs₁0 (by omega) h1)
        rw [hs₁]
      · have h1 := mem_one_one_of_snocStep (by simp [hs₁0]) (by simp [hs₁sc]) h11
        have hs₁ := eq_first_right_of_stepsCount_one hs₁0 hs₁sc
          (mem_one_one_of_snocStep hs₁0 (by omega) h1)
        rw [hs₁] at hend; simp at hend
    · rintro rfl
      rw [isBypassPath_def]
      refine ⟨by simp [p₁], by simp [p₁], by simp [p₁], ?_⟩
      rintro ⟨a, b⟩ hab ha0 ha3
      simp [p₁] at hab ha0 ha3
      omega
  have ht₁ : p₁.turns = 1 := by simp [p₁]
  rw [bypassAmplitude_def, hp, Finset.sum_singleton, ht₁]
  have hr : ((1 : ℝ) - (3 : ℤ)) / 2 = -1 := by norm_num
  rw [hr, Real.rpow_neg_one]
  push_cast
  have hI : Complex.I * (-Complex.I) ^ 1 = 1 := by simp [Complex.I_mul_I]
  rw [mul_assoc, hI]
  ring

/-- Exact evaluation `a(3, 3 bypass 3) = i / 2` (L292). -/
theorem bypassAmplitude_three_three : bypassAmplitude 3 3 3 = Complex.I / 2 := by
  let p := (((singletonPath (0, 0)).snocStep (1, 1) isCheckerStep_one_one).snocStep
    (1, 1) isCheckerStep_one_one).snocStep (1, 1) isCheckerStep_one_one
  have hp : bypassPaths 3 3 3 = {p} := by
    ext s
    simp only [mem_bypassPaths, Finset.mem_singleton]
    constructor
    · intro hs
      have hsc : s.stepsCount = 3 := by have := hs.stepsCount_eq; omega
      rw [isBypassPath_def] at hs
      rcases hs with ⟨h0, hend, h11, _⟩
      rcases step_split h0 hsc with ⟨s₂, hs₂0, hs₂sc, rfl | rfl⟩ <;>
        rcases step_split hs₂0 hs₂sc with ⟨s₁, hs₁0, hs₁sc, rfl | rfl⟩
      · have h1 := mem_one_one_of_snocStep (by simp [hs₁0]) (by simp [hs₁sc]) h11
        have hs₁ := eq_first_right_of_stepsCount_one hs₁0 hs₁sc
          (mem_one_one_of_snocStep hs₁0 (by omega) h1)
        rw [hs₁]
      · have h1 := mem_one_one_of_snocStep (by simp [hs₁0]) (by simp [hs₁sc]) h11
        have hs₁ := eq_first_right_of_stepsCount_one hs₁0 hs₁sc
          (mem_one_one_of_snocStep hs₁0 (by omega) h1)
        rw [hs₁] at hend; simp at hend
      · have h1 := mem_one_one_of_snocStep (by simp [hs₁0]) (by simp [hs₁sc]) h11
        have hs₁ := eq_first_right_of_stepsCount_one hs₁0 hs₁sc
          (mem_one_one_of_snocStep hs₁0 (by omega) h1)
        rw [hs₁] at hend; simp at hend
      · have h1 := mem_one_one_of_snocStep (by simp [hs₁0]) (by simp [hs₁sc]) h11
        have hs₁ := eq_first_right_of_stepsCount_one hs₁0 hs₁sc
          (mem_one_one_of_snocStep hs₁0 (by omega) h1)
        rw [hs₁] at hend; simp at hend
    · rintro rfl
      rw [isBypassPath_def]
      refine ⟨by simp [p], by simp [p], by simp [p], ?_⟩
      rintro ⟨a, b⟩ hab ha0 ha3
      simp [p] at hab ha0 ha3
      omega
  have ht : p.turns = 0 := by simp [p]
  rw [bypassAmplitude_def, hp, Finset.sum_singleton, ht]
  have hr : ((1 : ℝ) - (3 : ℤ)) / 2 = -1 := by norm_num
  rw [hr, Real.rpow_neg_one]
  push_cast
  ring

/-- Exact evaluation `P(3, 3 bypass 3) = 1 / 4` used in the proof of the main theorem (L292). -/
theorem bypassProb_three_three : bypassProb 3 3 3 = 1 / 4 := by
  rw [bypassProb_def, bypassAmplitude_three_three]
  simp
  norm_num

/-- Exact evaluation `a(0, 4 bypass 0) = 1 / (2 * √2)` (, `k = 0`). -/
theorem bypassAmplitude_zero_four :
    bypassAmplitude 0 4 0 = 1 / (2 * (Real.sqrt 2 : ℂ)) := by
  let p := ((((singletonPath (0, 0)).snocStep (1, 1) isCheckerStep_one_one).snocStep
    (1, 1) isCheckerStep_one_one).snocStep (-1, 1) isCheckerStep_neg_one_one).snocStep
    (-1, 1) isCheckerStep_neg_one_one
  have hp : bypassPaths 0 4 0 = {p} := by
    ext s
    simp only [mem_bypassPaths, Finset.mem_singleton]
    constructor
    · intro hs
      have hsc : s.stepsCount = 4 := by have := hs.stepsCount_eq; omega
      rw [isBypassPath_def] at hs
      rcases hs with ⟨h0, hend, h11, hbyp⟩
      rcases step_split h0 hsc with ⟨s₃, hs₃0, hs₃sc, rfl | rfl⟩ <;>
        rcases step_split hs₃0 hs₃sc with ⟨s₂, hs₂0, hs₂sc, rfl | rfl⟩ <;>
        rcases step_split hs₂0 hs₂sc with ⟨s₁, hs₁0, hs₁sc, rfl | rfl⟩
      all_goals
        have h2 := mem_one_one_of_snocStep (by simp [hs₁0]) (by simp [hs₁sc]) h11
        have h1 := mem_one_one_of_snocStep (by simp [hs₁0]) (by simp [hs₁sc]) h2
        have hs₁ := eq_first_right_of_stepsCount_one hs₁0 hs₁sc
          (mem_one_one_of_snocStep hs₁0 (by omega) h1)
      · rw [hs₁] at hend; simp at hend
      · rw [hs₁] at hend; simp at hend
      · rw [hs₁] at hend; simp at hend
      · rw [hs₁] at hbyp
        have h02 := hbyp (0, 2) (by simp) (by simp) (by simp)
        simp at h02
      · rw [hs₁] at hend; simp at hend
      · rw [hs₁] at hbyp
        have h02 := hbyp (0, 2) (by simp) (by simp) (by simp)
        simp at h02
      · rw [hs₁]
      · rw [hs₁] at hend; simp at hend
    · rintro rfl
      rw [isBypassPath_def]
      refine ⟨by simp [p], by simp [p], by simp [p], ?_⟩
      rintro ⟨a, b⟩ hab ha0 ha4
      simp [p] at hab ha0 ha4
      omega
  have ht : p.turns = 1 := by simp [p]
  rw [bypassAmplitude_def, hp, Finset.sum_singleton, ht]
  have hr : ((1 : ℝ) - (4 : ℤ)) / 2 = -(3 / 2 : ℝ) := by norm_num
  rw [hr, two_rpow_neg_three_halves]
  push_cast
  have hI : Complex.I * (-Complex.I) ^ 1 = 1 := by simp [Complex.I_mul_I]
  rw [mul_assoc, hI, mul_one, one_div]

/-- Exact evaluation `P(0, 4 bypass 0) = 1 / 8` used in the proof of the main theorem (L292). -/
theorem bypassProb_zero_four : bypassProb 0 4 0 = 1 / 8 := by
  rw [bypassProb_def, bypassAmplitude_zero_four]
  have hnorm : ‖(1 : ℂ) / (2 * (Real.sqrt 2 : ℂ))‖ = 1 / (2 * Real.sqrt 2) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2)]
  rw [hnorm, div_pow, one_pow, mul_pow, Real.sq_sqrt zero_le_two]
  norm_num

end Papers.arxiv_2204_07861
