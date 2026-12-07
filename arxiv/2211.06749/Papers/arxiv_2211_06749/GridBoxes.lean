module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Klazar, "Bertrand's paradox on a
   monitor", arXiv:2211.06749, https://arxiv.org/abs/2211.06749. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.NumberTheory.QuadraticForm.BinaryRepresentation.DivisorSum
import PaperLib.NumberTheory.Zsqrtd.GaussianCounting
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds
import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol

/-!
# Grid Box Approximations, Exceptional Boxes, Full Chords, and Abel's Summation

Formalization of the Section 2 geometric setup, grid box approximations, exceptional-box bound,
discrete and full chords, and Abel's summation formula from Martin Klazar, "Bertrand's paradox on
a monitor" (`arXiv:2211.06749v2`), under standard Lean axioms.

## Main declarations

* `unitCircle`, `unitOpenDisc`, `unitClosedDisc`, `circlePoint`, `openCircleArc`, `rot90`,
  `swapCoords`: planar circle/discs, angular parametrization, circular arcs, and symmetries.
* `gridBox`, `gridBoxes`, `gridBoxEmb`, `boxApprox`, `circleBoxes`, `discBoxes`,
  `innerDiscBoxes`, `arcBoxes`, `gridBox_mem_circleBoxes_iff`, `gridBox_mem_discBoxes_iff`:
  $\frac{1}{n} \times \frac{1}{n}$ grid boxes, arithmetic shell characterizations, and finite
  approximations $C(n)$, $D(n)$, $U(n)$, and $C_{\alpha,\beta}(n)$.
* `boxCorners`, `IsExceptionalBox`, `exceptionalBoxes`,
  `card_exceptionalBoxes_le_sixteen_mul_divisors`, `exists_card_exceptionalBoxes_le_rpow`,
  `card_exceptionalBoxes_isBigO`: exceptional grid boxes and the $O_\varepsilon(n^\varepsilon)$
  bound.
* `discreteChords`, `fullChord`, `physicalOffsetCircleBoxes`, `exists_fullChord_eq_of_pair_ne`,
  `gridBox_natCast_notMem_circleBoxes`: discrete chords $T(n)$, full chords $T_{B,B'}(n)$,
  offset approximations $C[n]$, non-injectivity witness for full chords, and boundary check at
  horizontal index $n$.
* `seqPartialSum`, `sum_Ioc_mul_eq_sub_integral_derivWithin`, `sum_Ioc_mul_eq_sub_integral_deriv`,
  `sum_Ioc_mul_eq_sub_integral_hasDerivAt`: Abel's summation formula.

## Source correspondence

* `main.tex`, Section 2 (lines 220–327, 410–415):
  * Lines 225–240, 317–327, 410–415: `gridBox`, `gridBoxes`, `boxApprox`, `circleBoxes`,
    `discBoxes`, `innerDiscBoxes`, `openCircleArc`, `arcBoxes`, `physicalOffsetCircleBoxes`.
  * Lines 241–258: `boxCorners`, `IsExceptionalBox`,
    `exceptionalBoxes`, `card_exceptionalBoxes_le_sixteen_mul_divisors`,
    `exists_card_exceptionalBoxes_le_rpow`, `card_exceptionalBoxes_isBigO`.
  * Lines 260–280: `discreteChords`, `fullChord`, `exists_fullChord_eq_of_pair_ne`,
    `gridBox_natCast_notMem_circleBoxes`.
  * Lines 282–316: `seqPartialSum`,
    `sum_Ioc_mul_eq_sub_integral_derivWithin`, `sum_Ioc_mul_eq_sub_integral_deriv`,
    `sum_Ioc_mul_eq_sub_integral_hasDerivAt`.

## Formalization Notes

* On `main.tex` line 273 (`arXiv:2211.06749v2`), the inline
  full-chord example writes $A' = B_{n,-1}(n)$ and $B' = B_{n,0}(n)$. For $n \ge 1$, the interior
  of $B_{n,j}(n)$ lies in $(1, 1 + 1/n) \times \mathbb{R}$ outside `unitCircle`
  (`gridBox_natCast_notMem_circleBoxes`), so those boxes do not lie in $C(n)$. Shifting the
  right-hand horizontal index to $n - 1$ (`exists_fullChord_eq_of_pair_ne`) places all four boxes
  in $C(n)$ with the stated two-layer horizontal full chord.
-/

public section

open Filter MeasureTheory Metric Real Set
open scoped Asymptotics Topology

namespace Papers.arxiv_2211_06749

/-! ### Planar Euclidean space, unit circle, discs, symmetries, and circular arcs -/

private theorem dist_sq_eq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp

private theorem dist_eq_sqrt (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q = √((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rw [← Real.sqrt_sq dist_nonneg, dist_sq_eq]

private theorem norm_sq_eq (p : EuclideanSpace ℝ (Fin 2)) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- The origin-centered geometric unit circle $C = \{p \in \mathbb{R}^2 \mid p_0^2 + p_1^2 = 1\}$.
-/
noncomputable def unitCircle : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere 0 1

/-- Definitional characterization of `unitCircle`. -/
theorem unitCircle_def : unitCircle = Metric.sphere 0 1 := by rfl

/-- Coordinate characterization of membership in `unitCircle`. -/
@[simp, grind =]
theorem mem_unitCircle_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ unitCircle ↔ p 0 ^ 2 + p 1 ^ 2 = 1 := by
  rw [unitCircle_def, mem_sphere_zero_iff_norm, ← norm_sq_eq]
  exact ⟨fun h ↦ by rw [h, one_pow], fun h ↦ by nlinarith [norm_nonneg p]⟩

/-- The origin-centered open unit disc $D = \{p \in \mathbb{R}^2 \mid p_0^2 + p_1^2 < 1\}$. -/
noncomputable def unitOpenDisc : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1

/-- Definitional characterization of `unitOpenDisc`. -/
theorem unitOpenDisc_def : unitOpenDisc = Metric.ball 0 1 := by rfl

/-- Coordinate characterization of membership in `unitOpenDisc`. -/
@[simp, grind =]
theorem mem_unitOpenDisc_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ unitOpenDisc ↔ p 0 ^ 2 + p 1 ^ 2 < 1 := by
  rw [unitOpenDisc_def, mem_ball_zero_iff, ← norm_sq_eq]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg p], fun h ↦ by nlinarith [norm_nonneg p]⟩

/-- The origin-centered closed unit disc $\{p \in \mathbb{R}^2 \mid p_0^2 + p_1^2 \le 1\}$. -/
noncomputable def unitClosedDisc : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1

/-- Definitional characterization of `unitClosedDisc`. -/
theorem unitClosedDisc_def : unitClosedDisc = Metric.closedBall 0 1 := by rfl

/-- Coordinate characterization of membership in `unitClosedDisc`. -/
@[simp, grind =]
theorem mem_unitClosedDisc_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ unitClosedDisc ↔ p 0 ^ 2 + p 1 ^ 2 ≤ 1 := by
  rw [unitClosedDisc_def, mem_closedBall_zero_iff, ← norm_sq_eq]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg p], fun h ↦ by nlinarith [norm_nonneg p]⟩

/-- Angular parametrization $t \mapsto (\cos t, \sin t)$ of the planar unit circle. -/
noncomputable def circlePoint (t : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[Real.cos t, Real.sin t]

/-- Definitional formula for `circlePoint` and its coordinates. -/
theorem circlePoint_def (t : ℝ) : circlePoint t = !₂[Real.cos t, Real.sin t] := by rfl
@[simp, grind =]
theorem circlePoint_apply_zero (t : ℝ) : circlePoint t 0 = Real.cos t := by rfl
@[simp, grind =]
theorem circlePoint_apply_one (t : ℝ) : circlePoint t 1 = Real.sin t := by rfl

/-- Every `circlePoint t` lies on `unitCircle`. -/
theorem circlePoint_mem_unitCircle (t : ℝ) : circlePoint t ∈ unitCircle := by
  simp [Real.cos_sq_add_sin_sq]

/-- Continuity of `circlePoint`. -/
theorem continuous_circlePoint : Continuous circlePoint := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i <;> [exact Real.continuous_cos; exact Real.continuous_sin]

/-- Periodicity of `circlePoint` by integer multiples of $2\pi$. -/
theorem circlePoint_add_two_pi_mul_int (t : ℝ) (k : ℤ) :
    circlePoint (t + 2 * π * k) = circlePoint t := by
  ext i; fin_cases i
  · change Real.cos (t + 2 * π * k) = Real.cos t
    rw [show t + 2 * π * (k : ℝ) = t + k * (2 * π) by ring, Real.cos_add_int_mul_two_pi]
  · change Real.sin (t + 2 * π * k) = Real.sin t
    rw [show t + 2 * π * (k : ℝ) = t + k * (2 * π) by ring, Real.sin_add_int_mul_two_pi]

/-- Squared chord length between `circlePoint s` and `circlePoint t`. -/
theorem dist_circlePoint_sq (s t : ℝ) :
    dist (circlePoint s) (circlePoint t) ^ 2 = 2 - 2 * Real.cos (s - t) := by
  rw [dist_sq_eq, circlePoint_apply_zero, circlePoint_apply_zero, circlePoint_apply_one,
    circlePoint_apply_one, Real.cos_sub]
  linear_combination Real.cos_sq_add_sin_sq s + Real.cos_sq_add_sin_sq t

/-- Chord length between `circlePoint s` and `circlePoint t`. -/
theorem dist_circlePoint_eq (s t : ℝ) :
    dist (circlePoint s) (circlePoint t) = 2 * |Real.sin ((s - t) / 2)| := by
  have hsq : dist (circlePoint s) (circlePoint t) ^ 2 = (2 * |Real.sin ((s - t) / 2)|) ^ 2 := by
    rw [dist_circlePoint_sq, mul_pow, sq_abs, Real.sin_sq,
      show s - t = 2 * ((s - t) / 2) by ring, Real.cos_two_mul]
    have : 2 * ((s - t) / 2) / 2 = (s - t) / 2 := by ring
    rw [this]; ring
  nlinarith [sq_eq_sq_iff_eq_or_eq_neg.mp hsq,
    dist_nonneg (x := circlePoint s) (y := circlePoint t), abs_nonneg (Real.sin ((s - t) / 2))]

/-- Two angles define the same `circlePoint` iff they differ by an integer multiple of $2\pi$. -/
theorem circlePoint_eq_iff {s t : ℝ} :
    circlePoint s = circlePoint t ↔ ∃ k : ℤ, s = t + 2 * π * k := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ circlePoint_add_two_pi_mul_int t k⟩
  have hcos : Real.cos s = Real.cos t := congrArg (· 0) h
  have hsin : Real.sin s = Real.sin t := congrArg (· 1) h
  rcases Real.cos_eq_cos_iff.mp hcos with ⟨k, rfl | hs⟩
  · exact ⟨-k, by push_cast; ring⟩
  · subst hs
    have hsin' : Real.sin (2 * k * π - s) = -Real.sin s := by
      rw [show 2 * (k : ℝ) * π - s = -s + k * (2 * π) by ring, Real.sin_add_int_mul_two_pi,
        Real.sin_neg]
    obtain ⟨m, rfl⟩ := Real.sin_eq_zero_iff.mp (by linarith [hsin, hsin'] : Real.sin s = 0)
    rcases Int.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨2 * r - k, by push_cast; ring⟩
    · exact ⟨2 * r + 1 - k, by push_cast; ring⟩

/-- Every point on `unitCircle` has a unique angle in $[0, 2\pi)$. -/
theorem existsUnique_angle_Ico_two_pi {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ unitCircle) :
    ∃! θ : ℝ, θ ∈ Ico 0 (2 * π) ∧ circlePoint θ = p := by
  have hp1 := mem_unitCircle_iff.mp hp
  have hx : -1 ≤ p 0 ∧ p 0 ≤ 1 := ⟨by nlinarith [sq_nonneg (p 1)], by nlinarith [sq_nonneg (p 1)]⟩
  have hsq_p1 : p 1 ^ 2 = 1 - p 0 ^ 2 := by linarith
  have hex : ∃ θ ∈ Ico 0 (2 * π), circlePoint θ = p := by
    by_cases hp1_nn : 0 ≤ p 1
    · refine ⟨Real.arccos (p 0), ⟨Real.arccos_nonneg _,
        by linarith [Real.arccos_le_pi (p 0), Real.pi_pos]⟩, ?_⟩
      ext i; fin_cases i
      · exact Real.cos_arccos hx.1 hx.2
      · change Real.sin (Real.arccos (p 0)) = p 1
        rw [Real.sin_arccos, ← hsq_p1, Real.sqrt_sq hp1_nn]
    · push Not at hp1_nn
      have harc_pos : 0 < Real.arccos (p 0) :=
        Real.arccos_pos.mpr (lt_of_le_of_ne hx.2 fun h1 ↦ by nlinarith)
      refine ⟨2 * π - Real.arccos (p 0), ⟨by linarith [Real.arccos_le_pi (p 0), Real.pi_pos],
        by linarith⟩, ?_⟩
      ext i; fin_cases i
      · change Real.cos (2 * π - Real.arccos (p 0)) = p 0
        rw [Real.cos_two_pi_sub, Real.cos_arccos hx.1 hx.2]
      · change Real.sin (2 * π - Real.arccos (p 0)) = p 1
        rw [Real.sin_two_pi_sub, Real.sin_arccos, ← hsq_p1, Real.sqrt_sq_eq_abs,
          abs_of_neg hp1_nn, neg_neg]
  obtain ⟨θ, hθ⟩ := hex
  refine ⟨θ, hθ, fun θ' hθ' ↦ ?_⟩
  obtain ⟨k, hk⟩ := circlePoint_eq_iff.mp (hθ'.2.trans hθ.2.symm)
  have hk0 : k = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hkneg | hkpos
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hkneg
      nlinarith [hθ.1.2, hθ'.1.1, Real.pi_pos]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hkpos
      nlinarith [hθ.1.1, hθ'.1.2, Real.pi_pos]
  simp [hk, hk0]

/-- Surjectivity of `circlePoint` onto `unitCircle`. -/
theorem range_circlePoint : range circlePoint = unitCircle := by
  ext p
  exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ circlePoint_mem_unitCircle t,
    fun hp ↦ let ⟨θ, ⟨_, hθ⟩, _⟩ := existsUnique_angle_Ico_two_pi hp; ⟨θ, hθ⟩⟩

/-- Counterclockwise quarter-turn linear isometry $(x, y) \mapsto (-y, x)$ on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def rot90 : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := !₂[-p 1, p 0]
  map_add' p q := by ext i; fin_cases i <;> simp [add_comm, neg_add_rev]
  map_smul' c p := by ext i; fin_cases i <;> simp
  invFun p := !₂[p 1, -p 0]
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, norm_sq_eq]
    change (-p 1) ^ 2 + p 0 ^ 2 = p 0 ^ 2 + p 1 ^ 2; ring

@[simp, grind =]
theorem rot90_apply_zero (p : EuclideanSpace ℝ (Fin 2)) : rot90 p 0 = -p 1 := by rfl
@[simp, grind =]
theorem rot90_apply_one (p : EuclideanSpace ℝ (Fin 2)) : rot90 p 1 = p 0 := by rfl
@[simp, grind =]
theorem rot90_symm_apply_zero (p : EuclideanSpace ℝ (Fin 2)) : rot90.symm p 0 = p 1 := by rfl
@[simp, grind =]
theorem rot90_symm_apply_one (p : EuclideanSpace ℝ (Fin 2)) : rot90.symm p 1 = -p 0 := by rfl

/-- `rot90` advances `circlePoint` by $\pi / 2$. -/
@[simp]
theorem rot90_circlePoint (t : ℝ) : rot90 (circlePoint t) = circlePoint (t + π / 2) := by
  ext i; fin_cases i <;> simp [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

/-- Coordinate-swap linear isometry $(x, y) \mapsto (y, x)$ on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def swapCoords : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := !₂[p 1, p 0]
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' c p := by ext i; fin_cases i <;> simp
  invFun p := !₂[p 1, p 0]
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, norm_sq_eq]
    change p 1 ^ 2 + p 0 ^ 2 = p 0 ^ 2 + p 1 ^ 2; ring

@[simp, grind =]
theorem swapCoords_apply_zero (p : EuclideanSpace ℝ (Fin 2)) : swapCoords p 0 = p 1 := by rfl
@[simp, grind =]
theorem swapCoords_apply_one (p : EuclideanSpace ℝ (Fin 2)) : swapCoords p 1 = p 0 := by rfl
@[simp]
theorem swapCoords_swapCoords (p : EuclideanSpace ℝ (Fin 2)) : swapCoords (swapCoords p) = p :=
  swapCoords.left_inv p

/-- `swapCoords` reflects angles across $\pi / 4$, sending $t$ to $\pi / 2 - t$. -/
@[simp]
theorem swapCoords_circlePoint (t : ℝ) : swapCoords (circlePoint t) = circlePoint (π / 2 - t) := by
  ext i; fin_cases i <;> simp [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]

/-- The open circular arc $C_{\alpha,\beta} = \{(\cos t, \sin t) \mid \alpha < t < \beta\}$. -/
noncomputable def openCircleArc (α β : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  circlePoint '' Ioo α β

/-- Definitional formula for `openCircleArc`. -/
theorem openCircleArc_def (α β : ℝ) : openCircleArc α β = circlePoint '' Ioo α β := by rfl

/-- Every open circular arc is a subset of `unitCircle`. -/
theorem openCircleArc_subset_unitCircle (α β : ℝ) : openCircleArc α β ⊆ unitCircle := by
  rw [openCircleArc_def]; rintro _ ⟨t, _, rfl⟩; exact circlePoint_mem_unitCircle t

/-- `openCircleArc α β` is empty when $\beta \le \alpha$. -/
theorem openCircleArc_empty_of_ge {α β : ℝ} (h : β ≤ α) : openCircleArc α β = ∅ := by
  rw [openCircleArc_def, Ioo_eq_empty (not_lt.mpr h), image_empty]

/-- Monotonicity of `openCircleArc` with respect to interval inclusion. -/
theorem openCircleArc_mono {α α' β β' : ℝ} (hα : α' ≤ α) (hβ : β ≤ β') :
    openCircleArc α β ⊆ openCircleArc α' β' := by
  rw [openCircleArc_def, openCircleArc_def]; exact image_mono (Ioo_subset_Ioo hα hβ)

/-- $2\pi$-shift invariance of `openCircleArc`. -/
theorem openCircleArc_add_two_pi_mul_int (α β : ℝ) (k : ℤ) :
    openCircleArc (α + 2 * π * k) (β + 2 * π * k) = openCircleArc α β := by
  ext p; simp only [openCircleArc_def, mem_image, mem_Ioo]
  refine ⟨fun ⟨t, ht, hp⟩ ↦ ⟨t - 2 * π * k, ⟨by linarith, by linarith⟩, ?_⟩,
    fun ⟨t, ht, hp⟩ ↦ ⟨t + 2 * π * k, ⟨by linarith, by linarith⟩, ?_⟩⟩
  · rw [← hp, ← circlePoint_add_two_pi_mul_int (t - 2 * π * k) k, sub_add_cancel]
  · rw [circlePoint_add_two_pi_mul_int, hp]

/-- `rot90` shifts `openCircleArc` by $\pi / 2$. -/
theorem rot90_image_openCircleArc (α β : ℝ) :
    rot90 '' openCircleArc α β = openCircleArc (α + π / 2) (β + π / 2) := by
  ext p; simp only [openCircleArc_def, mem_image, mem_Ioo]
  refine ⟨fun ⟨_, ⟨t, ht, rfl⟩, hp⟩ ↦ ⟨t + π / 2, ⟨by linarith, by linarith⟩,
      by rwa [← rot90_circlePoint]⟩,
    fun ⟨t, ht, hp⟩ ↦ ⟨circlePoint (t - π / 2), ⟨t - π / 2, ⟨by linarith, by linarith⟩, rfl⟩,
      by rw [rot90_circlePoint, sub_add_cancel, hp]⟩⟩

/-- `swapCoords` maps `openCircleArc α β` to `openCircleArc (π / 2 - β) (π / 2 - α)`. -/
theorem swapCoords_image_openCircleArc (α β : ℝ) :
    swapCoords '' openCircleArc α β = openCircleArc (π / 2 - β) (π / 2 - α) := by
  ext p; simp only [openCircleArc_def, mem_image, mem_Ioo]
  refine ⟨fun ⟨_, ⟨t, ht, rfl⟩, hp⟩ ↦ ⟨π / 2 - t, ⟨by linarith, by linarith⟩,
      by rwa [← swapCoords_circlePoint]⟩,
    fun ⟨t, ht, hp⟩ ↦ ⟨circlePoint (π / 2 - t), ⟨π / 2 - t, ⟨by linarith, by linarith⟩, rfl⟩,
      by rw [swapCoords_circlePoint, sub_sub_cancel, hp]⟩⟩

/-- Equivalence of `openCircleArc α β` with the counterclockwise arc-length characterization modulo
$2\pi$ from $P_0 = (1, 0)$. -/
theorem mem_openCircleArc_iff_mod_two_pi {α β : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ openCircleArc α β ↔ p ∈ unitCircle ∧
      ∃ θ ∈ Ico 0 (2 * π), circlePoint θ = p ∧ ∃ k : ℤ, θ + 2 * π * k ∈ Ioo α β := by
  rw [openCircleArc_def]
  refine ⟨fun ⟨t, ht, hp⟩ ↦ ?_, fun ⟨_, _, _, hθp, k, hk⟩ ↦
    ⟨_, hk, by rw [circlePoint_add_two_pi_mul_int, hθp]⟩⟩
  have hpC : p ∈ unitCircle := hp ▸ circlePoint_mem_unitCircle t
  obtain ⟨θ, ⟨hθ, hθp⟩, _⟩ := existsUnique_angle_Ico_two_pi hpC
  obtain ⟨k, hk⟩ := circlePoint_eq_iff.mp (hp.trans hθp.symm)
  exact ⟨hpC, θ, hθ, hθp, k, hk ▸ ht⟩

/-! ### Grid boxes, interiors, box approximations, chords, and full chords -/

/-- The $\frac{1}{n} \times \frac{1}{n}$ closed square box
$B_{i,j}(n) = [i/n, (i+1)/n] \times [j/n, (j+1)/n] \subseteq \mathbb{R}^2$. -/
def gridBox (n : ℕ) (i j : ℤ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | (i : ℝ) / n ≤ p 0 ∧ p 0 ≤ ((i : ℝ) + 1) / n ∧
    (j : ℝ) / n ≤ p 1 ∧ p 1 ≤ ((j : ℝ) + 1) / n}

/-- Definitional formula and membership characterization for `gridBox`. -/
theorem gridBox_def (n : ℕ) (i j : ℤ) :
    gridBox n i j = {p | (i : ℝ) / n ≤ p 0 ∧ p 0 ≤ ((i : ℝ) + 1) / n ∧
      (j : ℝ) / n ≤ p 1 ∧ p 1 ≤ ((j : ℝ) + 1) / n} := by rfl

@[simp, grind =]
theorem mem_gridBox_iff {n : ℕ} {i j : ℤ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ gridBox n i j ↔ (i : ℝ) / n ≤ p 0 ∧ p 0 ≤ ((i : ℝ) + 1) / n ∧
      (j : ℝ) / n ≤ p 1 ∧ p 1 ≤ ((j : ℝ) + 1) / n := by rfl

private theorem continuous_coord (k : Fin 2) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p k) :=
  (continuous_apply k).comp (PiLp.continuous_ofLp 2 _)

/-- Every `gridBox` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_gridBox (n : ℕ) (i j : ℤ) : IsClosed (gridBox n i j) := by
  have heq : gridBox n i j = ({p | (i : ℝ) / n ≤ p 0} ∩ {p | p 0 ≤ ((i : ℝ) + 1) / n}) ∩
      ({p | (j : ℝ) / n ≤ p 1} ∩ {p | p 1 ≤ ((j : ℝ) + 1) / n}) := by
    ext p; simp [mem_gridBox_iff, and_assoc]
  rw [heq]
  exact ((isClosed_le continuous_const (continuous_coord 0)).inter
    (isClosed_le (continuous_coord 0) continuous_const)).inter
    ((isClosed_le continuous_const (continuous_coord 1)).inter
      (isClosed_le (continuous_coord 1) continuous_const))

/-- Every `gridBox` is convex. -/
theorem convex_gridBox (n : ℕ) (i j : ℤ) : Convex ℝ (gridBox n i j) := by
  intro p hp q hq a b ha hb hab
  simp only [mem_gridBox_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination a * hp.1 + b * hq.1 - ((i : ℝ) / n) * hab
  · linear_combination a * hp.2.1 + b * hq.2.1 + (((i : ℝ) + 1) / n) * hab
  · linear_combination a * hp.2.2.1 + b * hq.2.2.1 - ((j : ℝ) / n) * hab
  · linear_combination a * hp.2.2.2 + b * hq.2.2.2 + (((j : ℝ) + 1) / n) * hab

/-- Exact open-rectangle formula for `interior (gridBox n i j)` when $n > 0$. -/
theorem interior_gridBox {n : ℕ} (hn : 0 < n) (i j : ℤ) :
    interior (gridBox n i j) =
      {p | (i : ℝ) / n < p 0 ∧ p 0 < ((i : ℝ) + 1) / n ∧
        (j : ℝ) / n < p 1 ∧ p 1 < ((j : ℝ) + 1) / n} := by
  set U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | (i : ℝ) / n < p 0 ∧ p 0 < ((i : ℝ) + 1) / n ∧
      (j : ℝ) / n < p 1 ∧ p 1 < ((j : ℝ) + 1) / n}
  have hU_open : IsOpen U := by
    have heq : U = ({p | (i : ℝ) / n < p 0} ∩ {p | p 0 < ((i : ℝ) + 1) / n}) ∩
        ({p | (j : ℝ) / n < p 1} ∩ {p | p 1 < ((j : ℝ) + 1) / n}) := by
      ext p; simp [U, and_assoc]
    rw [heq]
    exact ((isOpen_lt continuous_const (continuous_coord 0)).inter
      (isOpen_lt (continuous_coord 0) continuous_const)).inter
      ((isOpen_lt continuous_const (continuous_coord 1)).inter
        (isOpen_lt (continuous_coord 1) continuous_const))
  refine Subset.antisymm (fun p hp ↦ ?_)
    (interior_maximal (fun p hp ↦ ⟨hp.1.le, hp.2.1.le, hp.2.2.1.le, hp.2.2.2.le⟩) hU_open)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  have hpB := mem_gridBox_iff.mp (interior_subset hp)
  have hr2 : 0 < r / 2 := half_pos hr
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpt (dx dy : ℝ) (hsq : dx ^ 2 + dy ^ 2 = (r / 2) ^ 2) :
      !₂[p 0 + dx, p 1 + dy] ∈ gridBox n i j := by
    refine hball ?_
    rw [mem_ball, dist_eq_sqrt]
    have hdx : ((!₂[p 0 + dx, p 1 + dy] : EuclideanSpace ℝ (Fin 2)) 0 - p 0) ^ 2 +
        ((!₂[p 0 + dx, p 1 + dy] : EuclideanSpace ℝ (Fin 2)) 1 - p 1) ^ 2 = (r / 2) ^ 2 := by
      change (p 0 + dx - p 0) ^ 2 + (p 1 + dy - p 1) ^ 2 = (r / 2) ^ 2
      linear_combination hsq
    rw [hdx, Real.sqrt_sq hr2.le]
    exact half_lt_self hr
  refine ⟨lt_of_le_of_ne hpB.1 fun h ↦ ?_, lt_of_le_of_ne hpB.2.1 fun h ↦ ?_,
    lt_of_le_of_ne hpB.2.2.1 fun h ↦ ?_, lt_of_le_of_ne hpB.2.2.2 fun h ↦ ?_⟩
  · have hq := (div_le_iff₀ hnR).mp (mem_gridBox_iff.mp (hpt (-(r / 2)) 0 (by ring))).1
    have h' := (div_eq_iff hnR.ne').mp h
    change (i : ℝ) ≤ (p 0 + -(r / 2)) * n at hq; nlinarith
  · have hq := (le_div_iff₀ hnR).mp (mem_gridBox_iff.mp (hpt (r / 2) 0 (by ring))).2.1
    have h' := (div_eq_iff hnR.ne').mp h.symm
    change (p 0 + r / 2) * n ≤ (i : ℝ) + 1 at hq; nlinarith
  · have hq := (div_le_iff₀ hnR).mp (mem_gridBox_iff.mp (hpt 0 (-(r / 2)) (by ring))).2.2.1
    have h' := (div_eq_iff hnR.ne').mp h
    change (j : ℝ) ≤ (p 1 + -(r / 2)) * n at hq; nlinarith
  · have hq := (le_div_iff₀ hnR).mp (mem_gridBox_iff.mp (hpt 0 (r / 2) (by ring))).2.2.2
    have h' := (div_eq_iff hnR.ne').mp h.symm
    change (p 1 + r / 2) * n ≤ (j : ℝ) + 1 at hq; nlinarith

/-- Membership characterization for `interior (gridBox n i j)` when $n > 0$. -/
theorem mem_interior_gridBox_iff {n : ℕ} (hn : 0 < n) {i j : ℤ}
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ interior (gridBox n i j) ↔ (i : ℝ) / n < p 0 ∧ p 0 < ((i : ℝ) + 1) / n ∧
      (j : ℝ) / n < p 1 ∧ p 1 < ((j : ℝ) + 1) / n := by
  rw [interior_gridBox hn]; rfl

/-- The center of `gridBox n i j` lies in `interior (gridBox n i j)` when $n > 0$. -/
theorem nonempty_interior_gridBox {n : ℕ} (hn : 0 < n) (i j : ℤ) :
    (interior (gridBox n i j)).Nonempty := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact ⟨!₂[((i : ℝ) + 1 / 2) / n, ((j : ℝ) + 1 / 2) / n], (mem_interior_gridBox_iff hn).mpr
    ⟨div_lt_div_of_pos_right (by linarith) hnR, div_lt_div_of_pos_right (by linarith) hnR,
     div_lt_div_of_pos_right (by linarith) hnR, div_lt_div_of_pos_right (by linarith) hnR⟩⟩

/-- Convexity of `interior (gridBox n i j)`. -/
theorem convex_interior_gridBox (n : ℕ) (i j : ℤ) : Convex ℝ (interior (gridBox n i j)) :=
  (convex_gridBox n i j).interior

/-- If $p \in \mathrm{interior}(B_{i,j}(n))$ ($n > 0$), then $(i, j) = (\lfloor n p_0 \rfloor,
\lfloor n p_1 \rfloor)$. -/
theorem floor_eq_of_mem_interior_gridBox {n : ℕ} (hn : 0 < n) {i j : ℤ}
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ interior (gridBox n i j)) :
    ⌊(n : ℝ) * p 0⌋ = i ∧ ⌊(n : ℝ) * p 1⌋ = j := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨h1, h2, h3, h4⟩ := (mem_interior_gridBox_iff hn).mp hp
  exact ⟨Int.floor_eq_iff.mpr ⟨by linarith [(div_lt_iff₀ hnR).mp h1],
      by linarith [(lt_div_iff₀ hnR).mp h2]⟩,
    Int.floor_eq_iff.mpr ⟨by linarith [(div_lt_iff₀ hnR).mp h3],
      by linarith [(lt_div_iff₀ hnR).mp h4]⟩⟩

/-- Distinct index pairs $(i, j)$ give distinct grid boxes when $n > 0$. -/
theorem gridBox_inj {n : ℕ} (hn : 0 < n) {i₁ j₁ i₂ j₂ : ℤ} :
    gridBox n i₁ j₁ = gridBox n i₂ j₂ ↔ i₁ = i₂ ∧ j₁ = j₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨rfl, rfl⟩ ↦ rfl⟩
  obtain ⟨p, hp⟩ := nonempty_interior_gridBox hn i₁ j₁
  have hf1 := floor_eq_of_mem_interior_gridBox hn hp
  have hf2 := floor_eq_of_mem_interior_gridBox hn (h ▸ hp)
  exact ⟨hf1.1.symm.trans hf2.1, hf1.2.symm.trans hf2.2⟩

/-- Open interiors of grid boxes with distinct indices are disjoint. -/
theorem disjoint_interior_gridBox {n : ℕ} (hn : 0 < n) {i₁ j₁ i₂ j₂ : ℤ}
    (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    Disjoint (interior (gridBox n i₁ j₁)) (interior (gridBox n i₂ j₂)) := by
  rw [Set.disjoint_left]; intro p hp1 hp2
  have hf1 := floor_eq_of_mem_interior_gridBox hn hp1
  have hf2 := floor_eq_of_mem_interior_gridBox hn hp2
  exact hne (Prod.ext (hf1.1.symm.trans hf2.1) (hf1.2.symm.trans hf2.2))

/-- No point in `interior (gridBox n i j)` ($n > 0$) lies on either coordinate axis. -/
theorem coord_ne_zero_of_mem_interior_gridBox {n : ℕ} (hn : 0 < n) {i j : ℤ}
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ interior (gridBox n i j)) :
    p 0 ≠ 0 ∧ p 1 ≠ 0 := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨h1, h2, h3, h4⟩ := (mem_interior_gridBox_iff hn).mp hp
  refine ⟨fun h0 ↦ ?_, fun h1' ↦ ?_⟩
  · rw [h0, div_lt_iff₀ hnR, zero_mul] at h1; rw [h0, lt_div_iff₀ hnR, zero_mul] at h2
    have : i < 0 := by exact_mod_cast h1
    have : 0 < i + 1 := by exact_mod_cast h2
    omega
  · rw [h1', div_lt_iff₀ hnR, zero_mul] at h3; rw [h1', lt_div_iff₀ hnR, zero_mul] at h4
    have : j < 0 := by exact_mod_cast h3
    have : 0 < j + 1 := by exact_mod_cast h4
    omega

/-- Every `gridBox n i j` ($n > 0$) has Euclidean diameter at most $\sqrt{2} / n$. -/
theorem dist_le_sqrt_two_div_of_mem_gridBox {n : ℕ} (hn : 0 < n) {i j : ℤ}
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ gridBox n i j) (hq : q ∈ gridBox n i j) :
    dist p q ≤ √2 / n := by
  rw [mem_gridBox_iff] at hp hq
  have hx : |p 0 - q 0| ≤ 1 / n := abs_sub_le_iff.mpr
    ⟨by linarith [hp.2.1, hq.1, add_div (i : ℝ) 1 (n : ℝ)],
     by linarith [hq.2.1, hp.1, add_div (i : ℝ) 1 (n : ℝ)]⟩
  have hy : |p 1 - q 1| ≤ 1 / n := abs_sub_le_iff.mpr
    ⟨by linarith [hp.2.2.2, hq.2.2.1, add_div (j : ℝ) 1 (n : ℝ)],
     by linarith [hq.2.2.2, hp.2.2.1, add_div (j : ℝ) 1 (n : ℝ)]⟩
  have hx2 : (p 0 - q 0) ^ 2 ≤ (1 / (n : ℝ)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hy2 : (p 1 - q 1) ^ 2 ≤ (1 / (n : ℝ)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hsq : dist p q ^ 2 ≤ (√2 / n) ^ 2 := by
    rw [dist_sq_eq, div_pow, Real.sq_sqrt zero_le_two]
    linarith [show 2 * (1 / (n : ℝ)) ^ 2 = 2 / (n : ℝ) ^ 2 by ring]
  exact le_of_sq_le_sq hsq (by positivity)

/-- Action of `rot90` on `gridBox n i j`. -/
theorem rot90_image_gridBox (n : ℕ) (i j : ℤ) :
    rot90 '' gridBox n i j = gridBox n (-j - 1) i := by
  ext p
  have h1 : ((-(j : ℝ) - 1) / n) = -(((j : ℝ) + 1) / n) := by ring
  have h2 : ((-(j : ℝ) - 1 + 1) / n) = -((j : ℝ) / n) := by ring
  refine ⟨fun ⟨q, hq, hp⟩ ↦ ?_, fun hp ↦ ⟨rot90.symm p, ?_, rot90.apply_symm_apply p⟩⟩
  · subst hp
    simp only [mem_gridBox_iff, rot90_apply_zero, rot90_apply_one, Int.cast_sub, Int.cast_neg,
      Int.cast_one] at hq ⊢
    exact ⟨by linarith, by linarith, hq.1, hq.2.1⟩
  · simp only [mem_gridBox_iff, rot90_symm_apply_zero, rot90_symm_apply_one, Int.cast_sub,
      Int.cast_neg, Int.cast_one] at hp ⊢
    exact ⟨hp.2.2.1, hp.2.2.2, by linarith, by linarith⟩

/-- Action of `swapCoords` on `gridBox n i j`. -/
theorem swapCoords_image_gridBox (n : ℕ) (i j : ℤ) :
    swapCoords '' gridBox n i j = gridBox n j i := by
  ext p
  refine ⟨fun ⟨q, hq, hp⟩ ↦ ?_, fun hp ↦ ⟨swapCoords p, ?_, swapCoords_swapCoords p⟩⟩
  · subst hp; rw [mem_gridBox_iff] at hq ⊢; exact ⟨hq.2.2.1, hq.2.2.2, hq.1, hq.2.1⟩
  · rw [mem_gridBox_iff] at hp ⊢; exact ⟨hp.2.2.1, hp.2.2.2, hp.1, hp.2.1⟩

/-- The family of all $\frac{1}{n} \times \frac{1}{n}$ grid boxes in $\mathbb{R}^2$. -/
def gridBoxes (n : ℕ) : Set (Set (EuclideanSpace ℝ (Fin 2))) :=
  {B | ∃ i j : ℤ, B = gridBox n i j}

@[simp, grind =]
theorem mem_gridBoxes_iff {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin 2))} :
    B ∈ gridBoxes n ↔ ∃ i j : ℤ, B = gridBox n i j := by rfl

/-- Open interiors of distinct grid boxes in `gridBoxes n` ($n > 0$) are pairwise disjoint. -/
theorem disjoint_interior_of_mem_gridBoxes {n : ℕ} (hn : 0 < n)
    {B₁ B₂ : Set (EuclideanSpace ℝ (Fin 2))} (hB₁ : B₁ ∈ gridBoxes n) (hB₂ : B₂ ∈ gridBoxes n)
    (hne : B₁ ≠ B₂) : Disjoint (interior B₁) (interior B₂) := by
  obtain ⟨i₁, j₁, rfl⟩ := mem_gridBoxes_iff.mp hB₁
  obtain ⟨i₂, j₂, rfl⟩ := mem_gridBoxes_iff.mp hB₂
  exact disjoint_interior_gridBox hn fun h ↦ hne (by rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2])

/-- Symmetry of `gridBoxes n` under `rot90`. -/
theorem rot90_image_mem_gridBoxes {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin 2))}
    (hB : B ∈ gridBoxes n) : rot90 '' B ∈ gridBoxes n := by
  obtain ⟨i, j, rfl⟩ := mem_gridBoxes_iff.mp hB
  exact mem_gridBoxes_iff.mpr ⟨-j - 1, i, rot90_image_gridBox n i j⟩

/-- Symmetry of `gridBoxes n` under `swapCoords`. -/
theorem swapCoords_image_mem_gridBoxes {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin 2))}
    (hB : B ∈ gridBoxes n) : swapCoords '' B ∈ gridBoxes n := by
  obtain ⟨i, j, rfl⟩ := mem_gridBoxes_iff.mp hB
  exact mem_gridBoxes_iff.mpr ⟨j, i, swapCoords_image_gridBox n i j⟩

/-- The box approximation $X(n) = \{B \in \mathrm{gridBoxes}(n) \mid B^o \cap X \ne \emptyset\}$
of an arbitrary planar set $X \subseteq \mathbb{R}^2$. -/
def boxApprox (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin 2))) :
    Set (Set (EuclideanSpace ℝ (Fin 2))) :=
  {B ∈ gridBoxes n | (interior B ∩ X).Nonempty}

theorem boxApprox_def (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin 2))) :
    boxApprox n X = {B ∈ gridBoxes n | (interior B ∩ X).Nonempty} := by rfl

@[simp, grind =]
theorem mem_boxApprox_iff {n : ℕ} {X B : Set (EuclideanSpace ℝ (Fin 2))} :
    B ∈ boxApprox n X ↔ B ∈ gridBoxes n ∧ (interior B ∩ X).Nonempty := by rfl

/-- Every box approximation is a subset of `gridBoxes n`. -/
theorem boxApprox_subset_gridBoxes (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin 2))) :
    boxApprox n X ⊆ gridBoxes n := fun _ h ↦ (mem_boxApprox_iff.mp h).1

/-- Monotonicity of `boxApprox n` with respect to set inclusion. -/
theorem boxApprox_mono {n : ℕ} {X Y : Set (EuclideanSpace ℝ (Fin 2))} (hXY : X ⊆ Y) :
    boxApprox n X ⊆ boxApprox n Y := fun _ h ↦
  let ⟨hB, p, hpB, hpX⟩ := mem_boxApprox_iff.mp h
  mem_boxApprox_iff.mpr ⟨hB, p, hpB, hXY hpX⟩

@[simp]
theorem boxApprox_empty (n : ℕ) : boxApprox n ∅ = ∅ := by ext B; simp

/-- Additivity of `boxApprox n` over binary unions. -/
theorem boxApprox_union (n : ℕ) (X Y : Set (EuclideanSpace ℝ (Fin 2))) :
    boxApprox n (X ∪ Y) = boxApprox n X ∪ boxApprox n Y := by
  ext B; simp only [mem_boxApprox_iff, mem_union, inter_union_distrib_left, Set.union_nonempty]
  tauto

/-- Additivity of `boxApprox n` over indexed unions. -/
theorem boxApprox_iUnion {ι : Sort*} (n : ℕ) (f : ι → Set (EuclideanSpace ℝ (Fin 2))) :
    boxApprox n (⋃ i, f i) = ⋃ i, boxApprox n (f i) := by
  ext B; simp only [mem_boxApprox_iff, mem_iUnion, inter_iUnion, nonempty_iUnion]
  exact ⟨fun ⟨hB, i, hi⟩ ↦ ⟨i, hB, hi⟩, fun ⟨i, hB, hi⟩ ↦ ⟨hB, i, hi⟩⟩

/-- Topological closure invariance: `boxApprox n (closure X) = boxApprox n X`. -/
theorem boxApprox_closure_eq (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin 2))) :
    boxApprox n (closure X) = boxApprox n X := by
  ext B; simp only [mem_boxApprox_iff]; refine and_congr_right' ⟨?_, fun h ↦
    h.mono (inter_subset_inter_right _ subset_closure)⟩
  rintro ⟨p, hpB, hpcl⟩
  obtain ⟨q, hqB, hqX⟩ := mem_closure_iff.mp hpcl (interior B) isOpen_interior hpB
  exact ⟨q, hqB, hqX⟩

/-! ### Arithmetic shell characterizations and Finset carriers -/

private def minSq (i : ℤ) : ℤ := min (i ^ 2) ((i + 1) ^ 2)
private def maxSq (i : ℤ) : ℤ := max (i ^ 2) ((i + 1) ^ 2)

private theorem minSq_eq (i : ℤ) : minSq i = if 0 ≤ i then i ^ 2 else (i + 1) ^ 2 := by
  dsimp [minSq]; split_ifs <;> [exact min_eq_left (by nlinarith); exact min_eq_right (by nlinarith)]

private theorem maxSq_eq (i : ℤ) : maxSq i = if 0 ≤ i then (i + 1) ^ 2 else i ^ 2 := by
  dsimp [maxSq]; split_ifs <;> [exact max_eq_right (by nlinarith); exact max_eq_left (by nlinarith)]

private theorem minSq_nonneg (i : ℤ) : 0 ≤ minSq i := by rw [minSq_eq]; split_ifs <;> positivity
private theorem minSq_lt_maxSq (i : ℤ) : minSq i < maxSq i := by
  rw [minSq_eq, maxSq_eq]; split_ifs <;> nlinarith

private theorem image_sq_Ioo_grid {n : ℕ} (hn : 0 < n) (i : ℤ) :
    (fun x : ℝ ↦ x ^ 2) '' Ioo ((i : ℝ) / n) (((i : ℝ) + 1) / n) =
      Ioo ((minSq i : ℝ) / (n : ℝ) ^ 2) ((maxSq i : ℝ) / (n : ℝ) ^ 2) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  ext u; simp only [mem_image, mem_Ioo, minSq_eq, maxSq_eq]
  split_ifs with hi
  · have hiR : (0 : ℝ) ≤ i := by exact_mod_cast hi
    refine ⟨fun ⟨x, ⟨hx1, hx2⟩, hxu⟩ ↦ ?_, fun ⟨hu1, hu2⟩ ↦ ?_⟩
    · subst hxu; have hx0 : 0 ≤ (i : ℝ) / n := div_nonneg hiR hnR.le
      exact ⟨by rw [Int.cast_pow, ← div_pow]; nlinarith,
        by rw [Int.cast_pow, Int.cast_add, Int.cast_one, ← div_pow]; nlinarith⟩
    · rw [Int.cast_pow, ← div_pow] at hu1
      rw [Int.cast_pow, Int.cast_add, Int.cast_one, ← div_pow] at hu2
      have hu0 : 0 < u := lt_of_le_of_lt (sq_nonneg _) hu1
      refine ⟨√u, ⟨?_, ?_⟩, Real.sq_sqrt hu0.le⟩
      · rw [← Real.sqrt_sq (div_nonneg hiR hnR.le)]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hu1
      · rw [← Real.sqrt_sq (by positivity : 0 ≤ ((i : ℝ) + 1) / n)]
        exact Real.sqrt_lt_sqrt hu0.le hu2
  · have hi1 : (i : ℝ) + 1 ≤ 0 := by exact_mod_cast (by omega : i + 1 ≤ 0)
    have hc_np : ((i : ℝ) + 1) / n ≤ 0 := div_nonpos_of_nonpos_of_nonneg hi1 hnR.le
    refine ⟨fun ⟨x, ⟨hx1, hx2⟩, hxu⟩ ↦ ?_, fun ⟨hu1, hu2⟩ ↦ ?_⟩
    · subst hxu; refine ⟨?_, ?_⟩
      · rw [Int.cast_pow, Int.cast_add, Int.cast_one, ← div_pow]
        nlinarith [mul_lt_mul_of_neg_left hx2 (lt_of_lt_of_le hx2 hc_np)]
      · rw [Int.cast_pow, ← div_pow]; nlinarith
    · rw [Int.cast_pow, Int.cast_add, Int.cast_one, ← div_pow] at hu1
      rw [Int.cast_pow, ← div_pow] at hu2
      have hu0 : 0 < u := lt_of_le_of_lt (sq_nonneg _) hu1
      refine ⟨-√u, ⟨?_, ?_⟩, by rw [neg_sq, Real.sq_sqrt hu0.le]⟩
      · have hneg : 0 ≤ -((i : ℝ) / n) := by
          linarith [hc_np, add_div (i : ℝ) 1 (n : ℝ), div_pos one_pos hnR]
        have hlt : √u < -((i : ℝ) / n) := by
          rw [← Real.sqrt_sq hneg]; exact Real.sqrt_lt_sqrt hu0.le (by rwa [neg_sq])
        linarith
      · have hneg : 0 ≤ -(((i : ℝ) + 1) / n) := neg_nonneg.mpr hc_np
        have hlt : -(((i : ℝ) + 1) / n) < √u := by
          rw [← Real.sqrt_sq hneg]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by rwa [neg_sq])
        linarith

private theorem image_norm_sq_interior_gridBox {n : ℕ} (hn : 0 < n) (i j : ℤ) :
    (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 ^ 2 + p 1 ^ 2) '' interior (gridBox n i j) =
      Ioo (((minSq i + minSq j : ℤ) : ℝ) / (n : ℝ) ^ 2)
        (((maxSq i + maxSq j : ℤ) : ℝ) / (n : ℝ) ^ 2) := by
  ext s
  simp only [mem_image, mem_interior_gridBox_iff hn, mem_Ioo, Int.cast_add]
  have hI := image_sq_Ioo_grid hn i; have hJ := image_sq_Ioo_grid hn j
  refine ⟨fun ⟨p, ⟨hp1, hp2, hp3, hp4⟩, hps⟩ ↦ ?_, fun ⟨hs1, hs2⟩ ↦ ?_⟩
  · have hu : p 0 ^ 2 ∈ Ioo ((minSq i : ℝ) / (n : ℝ) ^ 2) ((maxSq i : ℝ) / (n : ℝ) ^ 2) :=
      hI ▸ ⟨p 0, ⟨hp1, hp2⟩, rfl⟩
    have hv : p 1 ^ 2 ∈ Ioo ((minSq j : ℝ) / (n : ℝ) ^ 2) ((maxSq j : ℝ) / (n : ℝ) ^ 2) :=
      hJ ▸ ⟨p 1, ⟨hp3, hp4⟩, rfl⟩
    exact ⟨by linarith [hu.1, hv.1, add_div (minSq i : ℝ) (minSq j : ℝ) ((n : ℝ) ^ 2)],
      by linarith [hu.2, hv.2, add_div (maxSq i : ℝ) (maxSq j : ℝ) ((n : ℝ) ^ 2)]⟩
  · set a₁ := (minSq i : ℝ) / (n : ℝ) ^ 2; set b₁ := (maxSq i : ℝ) / (n : ℝ) ^ 2
    set a₂ := (minSq j : ℝ) / (n : ℝ) ^ 2; set b₂ := (maxSq j : ℝ) / (n : ℝ) ^ 2
    have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have hab1 : a₁ < b₁ := div_lt_div_of_pos_right (by exact_mod_cast minSq_lt_maxSq i) hn2
    have hab2 : a₂ < b₂ := div_lt_div_of_pos_right (by exact_mod_cast minSq_lt_maxSq j) hn2
    have hs1' : a₁ + a₂ < s := by simpa [a₁, a₂, add_div] using hs1
    have hs2' : s < b₁ + b₂ := by simpa [b₁, b₂, add_div] using hs2
    set t := (s - (a₁ + a₂)) / ((b₁ + b₂) - (a₁ + a₂))
    have ht0 : 0 < t := div_pos (by linarith) (by linarith)
    have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hu_mem : (1 - t) * a₁ + t * b₁ ∈ (fun x : ℝ ↦ x ^ 2) ''
        Ioo ((i : ℝ) / n) (((i : ℝ) + 1) / n) := by rw [hI]; exact ⟨by nlinarith, by nlinarith⟩
    have hv_mem : (1 - t) * a₂ + t * b₂ ∈ (fun x : ℝ ↦ x ^ 2) ''
        Ioo ((j : ℝ) / n) (((j : ℝ) + 1) / n) := by rw [hJ]; exact ⟨by nlinarith, by nlinarith⟩
    obtain ⟨x, ⟨hx1, hx2⟩, hxu⟩ := hu_mem
    obtain ⟨y, ⟨hy1, hy2⟩, hyv⟩ := hv_mem
    dsimp only at hxu hyv
    refine ⟨!₂[x, y], ⟨hx1, hx2, hy1, hy2⟩, ?_⟩
    change x ^ 2 + y ^ 2 = s
    rw [hxu, hyv]
    have hden : (b₁ + b₂) - (a₁ + a₂) ≠ 0 := by linarith
    dsimp [t]; field_simp; ring

private theorem gridBox_mem_boxApprox_unitCircle_iff {n : ℕ} (hn : 0 < n) {i j : ℤ} :
    gridBox n i j ∈ boxApprox n unitCircle ↔
      minSq i + minSq j < (n : ℤ) ^ 2 ∧ (n : ℤ) ^ 2 < maxSq i + maxSq j := by
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  rw [mem_boxApprox_iff, and_iff_right (mem_gridBoxes_iff.mpr ⟨i, j, rfl⟩)]
  have himg := Set.ext_iff.mp (image_norm_sq_interior_gridBox hn i j) 1
  simp only [mem_image, mem_Ioo] at himg
  refine ⟨fun ⟨p, hpB, hpC⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · obtain ⟨hl, hr⟩ := himg.mp ⟨p, hpB, mem_unitCircle_iff.mp hpC⟩
    exact ⟨by exact_mod_cast (div_lt_one hn2).mp hl, by exact_mod_cast (one_lt_div hn2).mp hr⟩
  · obtain ⟨p, hpB, hp1⟩ := himg.mpr
      ⟨(div_lt_one hn2).mpr (by exact_mod_cast h1), (one_lt_div hn2).mpr (by exact_mod_cast h2)⟩
    exact ⟨p, hpB, mem_unitCircle_iff.mpr hp1⟩

private theorem gridBox_mem_boxApprox_unitOpenDisc_iff {n : ℕ} (hn : 0 < n) {i j : ℤ} :
    gridBox n i j ∈ boxApprox n unitOpenDisc ↔ minSq i + minSq j < (n : ℤ) ^ 2 := by
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  rw [mem_boxApprox_iff, and_iff_right (mem_gridBoxes_iff.mpr ⟨i, j, rfl⟩)]
  have himg := image_norm_sq_interior_gridBox hn i j
  refine ⟨fun ⟨p, hpB, hpD⟩ ↦ ?_, fun h1 ↦ ?_⟩
  · have hmem : p 0 ^ 2 + p 1 ^ 2 ∈ Ioo (((minSq i + minSq j : ℤ) : ℝ) / (n : ℝ) ^ 2)
        (((maxSq i + maxSq j : ℤ) : ℝ) / (n : ℝ) ^ 2) := himg ▸ ⟨p, hpB, rfl⟩
    exact_mod_cast (div_lt_one hn2).mp (hmem.1.trans (mem_unitOpenDisc_iff.mp hpD))
  · set a := ((minSq i + minSq j : ℤ) : ℝ) / (n : ℝ) ^ 2
    set b := ((maxSq i + maxSq j : ℤ) : ℝ) / (n : ℝ) ^ 2
    have ha1 : a < 1 := (div_lt_one hn2).mpr (by exact_mod_cast h1)
    have hab : a < b := div_lt_div_of_pos_right
      (by exact_mod_cast add_lt_add (minSq_lt_maxSq i) (minSq_lt_maxSq j)) hn2
    set s := (a + min b 1) / 2
    have hs_mem : s ∈ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 ^ 2 + p 1 ^ 2) ''
        interior (gridBox n i j) := by
      rw [himg]; exact ⟨by dsimp [s]; linarith [lt_min hab ha1],
        by dsimp [s]; linarith [min_le_left b 1]⟩
    obtain ⟨p, hpB, hps⟩ := hs_mem; dsimp only at hps
    exact ⟨p, hpB, mem_unitOpenDisc_iff.mpr
      (by rw [hps]; dsimp [s]; linarith [min_le_right b 1])⟩

private theorem index_bounds_of_minSq_lt {n : ℕ} {i : ℤ} (h : minSq i < (n : ℤ) ^ 2) :
    -(n : ℤ) ≤ i ∧ i ≤ (n : ℤ) - 1 := by
  rw [minSq_eq] at h; split_ifs at h with hi
  · refine ⟨by omega, ?_⟩; by_contra! hgt; have : (n : ℤ) ≤ i := by omega
    nlinarith
  · refine ⟨?_, by omega⟩; by_contra! hlt; have : (n : ℤ) ≤ -(i + 1) := by omega
    nlinarith

/-- Injective embedding sending an index pair $(i, j)$ to `gridBox n i j` for $n > 0$. -/
noncomputable def gridBoxEmb {n : ℕ} (hn : 0 < n) :
    (ℤ × ℤ) ↪ Set (EuclideanSpace ℝ (Fin 2)) :=
  ⟨fun p ↦ gridBox n p.1 p.2, fun p q h ↦ by
    obtain ⟨h1, h2⟩ := (gridBox_inj hn).mp h; exact Prod.ext h1 h2⟩

@[simp, grind =]
theorem gridBoxEmb_apply {n : ℕ} (hn : 0 < n) (p : ℤ × ℤ) :
    gridBoxEmb hn p = gridBox n p.1 p.2 := by rfl

/-- The finite set $D(n)$ of grid boxes whose interiors intersect $D$ (`∅` at $n = 0$). -/
noncomputable def discBoxes (n : ℕ) : Finset (Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact if hn : 0 < n then
    ((Finset.Icc (-(n : ℤ)) ((n : ℤ) - 1) ×ˢ Finset.Icc (-(n : ℤ)) ((n : ℤ) - 1)).filter
      fun v ↦ (interior (gridBox n v.1 v.2) ∩ unitOpenDisc).Nonempty).map (gridBoxEmb hn)
  else ∅

@[simp]
theorem coe_discBoxes {n : ℕ} (hn : 0 < n) :
    (discBoxes n : Set (Set (EuclideanSpace ℝ (Fin 2)))) = boxApprox n unitOpenDisc := by
  classical
  ext B
  simp only [discBoxes, dite_eq_left hn, Finset.mem_coe, Finset.mem_map, Finset.mem_filter,
    Finset.mem_product, Finset.mem_Icc, gridBoxEmb, Prod.exists, mem_boxApprox_iff,
    mem_gridBoxes_iff]
  refine ⟨fun ⟨i, j, ⟨_, hne⟩, hB⟩ ↦ ⟨⟨i, j, hB.symm⟩, hB ▸ hne⟩, fun ⟨⟨i, j, hB⟩, hne⟩ ↦ ?_⟩
  subst hB
  have hsq : minSq i + minSq j < (n : ℤ) ^ 2 :=
    (gridBox_mem_boxApprox_unitOpenDisc_iff hn).mp (mem_boxApprox_iff.mpr
      ⟨mem_gridBoxes_iff.mpr ⟨i, j, rfl⟩, hne⟩)
  exact ⟨i, j, ⟨⟨index_bounds_of_minSq_lt (by linarith [minSq_nonneg j]),
    index_bounds_of_minSq_lt (by linarith [minSq_nonneg i])⟩, hne⟩, rfl⟩

theorem mem_discBoxes_iff {n : ℕ} (hn : 0 < n) {B : Set (EuclideanSpace ℝ (Fin 2))} :
    B ∈ discBoxes n ↔ B ∈ boxApprox n unitOpenDisc := by
  rw [← Finset.mem_coe, coe_discBoxes hn]

/-- Arithmetic characterization of membership of `gridBox n i j` in `discBoxes n` for $n > 0$. -/
theorem gridBox_mem_discBoxes_iff {n : ℕ} (hn : 0 < n) {i j : ℤ} :
    gridBox n i j ∈ discBoxes n ↔
      min (i ^ 2) ((i + 1) ^ 2) + min (j ^ 2) ((j + 1) ^ 2) < (n : ℤ) ^ 2 :=
  (mem_discBoxes_iff hn).trans (gridBox_mem_boxApprox_unitOpenDisc_iff hn)

/-- The finite set $U(n)$ of grid boxes whose open interiors are contained in $D$. -/
noncomputable def innerDiscBoxes (n : ℕ) : Finset (Set (EuclideanSpace ℝ (Fin 2))) := by
  classical exact (discBoxes n).filter fun B ↦ interior B ⊆ unitOpenDisc

theorem mem_innerDiscBoxes_iff {n : ℕ} (hn : 0 < n) {B : Set (EuclideanSpace ℝ (Fin 2))} :
    B ∈ innerDiscBoxes n ↔ B ∈ gridBoxes n ∧ interior B ⊆ unitOpenDisc := by
  classical
  simp only [innerDiscBoxes, Finset.mem_filter, mem_discBoxes_iff hn, mem_boxApprox_iff]
  refine ⟨fun ⟨⟨hB, _⟩, hsub⟩ ↦ ⟨hB, hsub⟩, fun ⟨hB, hsub⟩ ↦ ⟨⟨hB, ?_⟩, hsub⟩⟩
  obtain ⟨i, j, rfl⟩ := mem_gridBoxes_iff.mp hB
  obtain ⟨p, hp⟩ := nonempty_interior_gridBox hn i j
  exact ⟨p, hp, hsub hp⟩

/-- The finite set $C(n)$ of grid boxes whose interiors intersect the unit circle $C$. -/
noncomputable def circleBoxes (n : ℕ) : Finset (Set (EuclideanSpace ℝ (Fin 2))) := by
  classical exact (discBoxes n).filter fun B ↦ (interior B ∩ unitCircle).Nonempty

@[simp]
theorem coe_circleBoxes {n : ℕ} (hn : 0 < n) :
    (circleBoxes n : Set (Set (EuclideanSpace ℝ (Fin 2)))) = boxApprox n unitCircle := by
  classical
  ext B
  simp only [circleBoxes, Finset.mem_coe, Finset.mem_filter, mem_discBoxes_iff hn,
    mem_boxApprox_iff]
  refine ⟨fun ⟨⟨hB, _⟩, hC⟩ ↦ ⟨hB, hC⟩, fun ⟨hB, hC⟩ ↦ ⟨⟨hB, ?_⟩, hC⟩⟩
  obtain ⟨i, j, rfl⟩ := mem_gridBoxes_iff.mp hB
  exact (mem_boxApprox_iff.mp ((gridBox_mem_boxApprox_unitOpenDisc_iff hn).mpr
    (((gridBox_mem_boxApprox_unitCircle_iff hn).mp (mem_boxApprox_iff.mpr ⟨hB, hC⟩)).1))).2

theorem mem_circleBoxes_iff {n : ℕ} (hn : 0 < n) {B : Set (EuclideanSpace ℝ (Fin 2))} :
    B ∈ circleBoxes n ↔ B ∈ boxApprox n unitCircle := by
  rw [← Finset.mem_coe, coe_circleBoxes hn]

/-- Arithmetic shell characterization of membership of `gridBox n i j` in `circleBoxes n` for
$n > 0$. -/
theorem gridBox_mem_circleBoxes_iff {n : ℕ} (hn : 0 < n) {i j : ℤ} :
    gridBox n i j ∈ circleBoxes n ↔
      min (i ^ 2) ((i + 1) ^ 2) + min (j ^ 2) ((j + 1) ^ 2) < (n : ℤ) ^ 2 ∧
        (n : ℤ) ^ 2 < max (i ^ 2) ((i + 1) ^ 2) + max (j ^ 2) ((j + 1) ^ 2) :=
  (mem_circleBoxes_iff hn).trans (gridBox_mem_boxApprox_unitCircle_iff hn)

/-- Partition $D(n) \setminus U(n) = C(n)$ for $n > 0$. -/
theorem discBoxes_sdiff_innerDiscBoxes {n : ℕ} (hn : 0 < n) :
    discBoxes n \ innerDiscBoxes n = circleBoxes n := by
  classical
  ext B
  simp only [Finset.mem_sdiff, mem_discBoxes_iff hn, mem_innerDiscBoxes_iff hn,
    mem_circleBoxes_iff hn, mem_boxApprox_iff]
  refine ⟨fun ⟨⟨hB, p, hpB, hpD⟩, hnot⟩ ↦ ⟨hB, ?_⟩,
    fun ⟨hB, p, hpB, hpC⟩ ↦ ⟨⟨hB, ?_⟩, fun ⟨_, hsub⟩ ↦ ?_⟩⟩
  · obtain ⟨i, j, rfl⟩ := mem_gridBoxes_iff.mp hB
    obtain ⟨q, hqB, hqD⟩ := Set.not_subset.mp (fun h ↦ hnot ⟨hB, h⟩)
    have himg := image_norm_sq_interior_gridBox hn i j
    have hp_ioo := himg ▸ Set.mem_image_of_mem _ hpB
    have hq_ioo := himg ▸ Set.mem_image_of_mem _ hqB
    have h1 : (1 : ℝ) ∈ (fun r : EuclideanSpace ℝ (Fin 2) ↦ r 0 ^ 2 + r 1 ^ 2) ''
        interior (gridBox n i j) := by
      rw [himg]; exact ⟨hp_ioo.1.trans (mem_unitOpenDisc_iff.mp hpD),
        lt_of_le_of_lt (not_lt.mp (mt mem_unitOpenDisc_iff.mpr hqD)) hq_ioo.2⟩
    obtain ⟨r, hrB, hr1⟩ := h1
    exact ⟨r, hrB, mem_unitCircle_iff.mpr hr1⟩
  · obtain ⟨i, j, rfl⟩ := mem_gridBoxes_iff.mp hB
    exact (mem_boxApprox_iff.mp ((gridBox_mem_boxApprox_unitOpenDisc_iff hn).mpr
      (((gridBox_mem_boxApprox_unitCircle_iff hn).mp
        (mem_boxApprox_iff.mpr ⟨hB, p, hpB, hpC⟩)).1))).2
  · exact (mem_unitOpenDisc_iff.mp (hsub hpB)).ne (mem_unitCircle_iff.mp hpC)

/-- Every interior disc box belongs to `discBoxes n`. -/
theorem innerDiscBoxes_subset_discBoxes (n : ℕ) : innerDiscBoxes n ⊆ discBoxes n := by
  classical exact Finset.filter_subset _ _

/-- Grid boxes in `circleBoxes n` whose interiors intersect $C_{\alpha,\beta}$. -/
noncomputable def arcBoxes (n : ℕ) (α β : ℝ) : Finset (Set (EuclideanSpace ℝ (Fin 2))) := by
  classical exact (circleBoxes n).filter fun B ↦ (interior B ∩ openCircleArc α β).Nonempty

@[simp]
theorem coe_arcBoxes {n : ℕ} (hn : 0 < n) (α β : ℝ) :
    (arcBoxes n α β : Set (Set (EuclideanSpace ℝ (Fin 2)))) = boxApprox n (openCircleArc α β) := by
  classical
  ext B
  simp only [arcBoxes, Finset.mem_coe, Finset.mem_filter, mem_circleBoxes_iff hn, mem_boxApprox_iff]
  exact ⟨fun ⟨⟨hB, _⟩, hA⟩ ↦ ⟨hB, hA⟩, fun ⟨hB, hA⟩ ↦
    ⟨⟨hB, hA.mono (inter_subset_inter_right _ (openCircleArc_subset_unitCircle α β))⟩, hA⟩⟩

theorem mem_arcBoxes_iff {n : ℕ} (hn : 0 < n) {α β : ℝ} {B : Set (EuclideanSpace ℝ (Fin 2))} :
    B ∈ arcBoxes n α β ↔ B ∈ boxApprox n (openCircleArc α β) := by
  rw [← Finset.mem_coe, coe_arcBoxes hn]

/-- Every arc box belongs to `circleBoxes n`. -/
theorem arcBoxes_subset_circleBoxes (n : ℕ) (α β : ℝ) : arcBoxes n α β ⊆ circleBoxes n := by
  classical exact Finset.filter_subset _ _

/-- `arcBoxes n α β` is empty when $\beta \le \alpha$. -/
theorem arcBoxes_empty_of_ge (n : ℕ) {α β : ℝ} (h : β ≤ α) : arcBoxes n α β = ∅ := by
  classical rw [arcBoxes, openCircleArc_empty_of_ge h]; simp

/-- Monotonicity of `arcBoxes n` with respect to arc endpoints. -/
theorem arcBoxes_mono (n : ℕ) {α α' β β' : ℝ} (hα : α' ≤ α) (hβ : β ≤ β') :
    arcBoxes n α β ⊆ arcBoxes n α' β' := by
  classical
  intro B hB; simp only [arcBoxes, Finset.mem_filter] at hB ⊢
  exact ⟨hB.1, hB.2.mono (inter_subset_inter_right _ (openCircleArc_mono hα hβ))⟩

/-- $2\pi$-shift invariance of `arcBoxes`. -/
theorem arcBoxes_add_two_pi_mul_int (n : ℕ) (α β : ℝ) (k : ℤ) :
    arcBoxes n (α + 2 * π * k) (β + 2 * π * k) = arcBoxes n α β := by
  classical simp only [arcBoxes, openCircleArc_add_two_pi_mul_int]

/-- Union compatibility of `arcBoxes` with open circular arcs. -/
theorem arcBoxes_union_of_openCircleArc_union {n : ℕ} (hn : 0 < n) {α₁ β₁ α₂ β₂ α β : ℝ}
    (h : openCircleArc α₁ β₁ ∪ openCircleArc α₂ β₂ = openCircleArc α β) :
    arcBoxes n α₁ β₁ ∪ arcBoxes n α₂ β₂ = arcBoxes n α β := by
  classical
  apply Finset.coe_inj.mp
  rw [Finset.coe_union, coe_arcBoxes hn, coe_arcBoxes hn, coe_arcBoxes hn, ← boxApprox_union, h]

/-- Action of `rot90` on `arcBoxes`. -/
theorem rot90_image_arcBoxes {n : ℕ} (hn : 0 < n) (α β : ℝ) :
    (arcBoxes n α β).map ⟨fun B ↦ rot90 '' B, Set.image_injective.mpr rot90.injective⟩ =
      arcBoxes n (α + π / 2) (β + π / 2) := by
  ext B; simp only [Finset.mem_map, mem_arcBoxes_iff hn, mem_boxApprox_iff]
  refine ⟨fun ⟨A, ⟨hA, p, hpA, hpArc⟩, hAB⟩ ↦ ?_, fun ⟨hB, p, hpB, hpArc⟩ ↦ ?_⟩
  · subst hAB; refine ⟨rot90_image_mem_gridBoxes hA, rot90 p, ?_, ?_⟩
    · change rot90 p ∈ interior (rot90.toHomeomorph '' A)
      rw [← rot90.toHomeomorph.image_interior A]; exact ⟨p, hpA, rfl⟩
    · rw [← rot90_image_openCircleArc]; exact ⟨p, hpArc, rfl⟩
  · obtain ⟨i, j, rfl⟩ := mem_gridBoxes_iff.mp hB
    have hB_eq : rot90 '' gridBox n j (-i - 1) = gridBox n i j := by
      rw [rot90_image_gridBox]; congr 1; omega
    refine ⟨gridBox n j (-i - 1), ⟨mem_gridBoxes_iff.mpr ⟨j, -i - 1, rfl⟩, rot90.symm p, ?_, ?_⟩,
      hB_eq⟩
    · have : rot90 (rot90.symm p) ∈ rot90.toHomeomorph '' interior (gridBox n j (-i - 1)) := by
        rw [rot90.apply_symm_apply, rot90.toHomeomorph.image_interior]; exact hB_eq.symm ▸ hpB
      obtain ⟨q, hq, hqp⟩ := this; exact rot90.injective hqp ▸ hq
    · rw [← rot90_image_openCircleArc] at hpArc
      obtain ⟨q, hq, hqp⟩ := hpArc; rwa [← hqp, rot90.symm_apply_apply]

/-- Action of `swapCoords` on `arcBoxes`. -/
theorem swapCoords_image_arcBoxes {n : ℕ} (hn : 0 < n) (α β : ℝ) :
    (arcBoxes n α β).map ⟨fun B ↦ swapCoords '' B, Set.image_injective.mpr swapCoords.injective⟩ =
      arcBoxes n (π / 2 - β) (π / 2 - α) := by
  ext B; simp only [Finset.mem_map, mem_arcBoxes_iff hn, mem_boxApprox_iff]
  refine ⟨fun ⟨A, ⟨hA, p, hpA, hpArc⟩, hAB⟩ ↦ ?_, fun ⟨hB, p, hpB, hpArc⟩ ↦ ?_⟩
  · subst hAB; refine ⟨swapCoords_image_mem_gridBoxes hA, swapCoords p, ?_, ?_⟩
    · change swapCoords p ∈ interior (swapCoords.toHomeomorph '' A)
      rw [← swapCoords.toHomeomorph.image_interior A]; exact ⟨p, hpA, rfl⟩
    · rw [← swapCoords_image_openCircleArc]; exact ⟨p, hpArc, rfl⟩
  · obtain ⟨i, j, rfl⟩ := mem_gridBoxes_iff.mp hB
    refine ⟨gridBox n j i, ⟨mem_gridBoxes_iff.mpr ⟨j, i, rfl⟩, swapCoords p, ?_, ?_⟩,
      swapCoords_image_gridBox n j i⟩
    · have : swapCoords (swapCoords p) ∈ swapCoords.toHomeomorph '' interior (gridBox n j i) := by
        rw [swapCoords_swapCoords, swapCoords.toHomeomorph.image_interior]
        exact (swapCoords_image_gridBox n j i).symm ▸ hpB
      obtain ⟨q, hq, hqp⟩ := this; exact swapCoords.injective hqp ▸ hq
    · rw [← swapCoords_image_openCircleArc] at hpArc
      obtain ⟨q, hq, hqp⟩ := hpArc; rwa [← hqp, swapCoords_swapCoords]

/-- Cardinality invariance of `arcBoxes` under $\pi / 2$ rotation. -/
theorem card_arcBoxes_add_pi_div_two {n : ℕ} (hn : 0 < n) (α β : ℝ) :
    (arcBoxes n (α + π / 2) (β + π / 2)).card = (arcBoxes n α β).card := by
  rw [← rot90_image_arcBoxes hn, Finset.card_map]

/-- Cardinality invariance of `arcBoxes` under coordinate reflection. -/
theorem card_arcBoxes_pi_div_two_sub {n : ℕ} (hn : 0 < n) (α β : ℝ) :
    (arcBoxes n (π / 2 - β) (π / 2 - α)).card = (arcBoxes n α β).card := by
  rw [← swapCoords_image_arcBoxes hn, Finset.card_map]

/-- The four corners of `gridBox n i j` as a `Finset` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def boxCorners (n : ℕ) (i j : ℤ) : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact {!₂[(i : ℝ) / n, (j : ℝ) / n], !₂[((i : ℝ) + 1) / n, (j : ℝ) / n],
    !₂[(i : ℝ) / n, ((j : ℝ) + 1) / n], !₂[((i : ℝ) + 1) / n, ((j : ℝ) + 1) / n]}

/-- A box $B \in \mathrm{gridBoxes}(n)$ is *exceptional* if one of its four corners lies on
`unitCircle`. -/
def IsExceptionalBox (n : ℕ) (B : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ i j : ℤ, B = gridBox n i j ∧ ∃ p ∈ boxCorners n i j, p ∈ unitCircle

theorem isExceptionalBox_gridBox_iff {n : ℕ} (hn : 0 < n) {i j : ℤ} :
    IsExceptionalBox n (gridBox n i j) ↔
      i ^ 2 + j ^ 2 = (n : ℤ) ^ 2 ∨ (i + 1) ^ 2 + j ^ 2 = (n : ℤ) ^ 2 ∨
        i ^ 2 + (j + 1) ^ 2 = (n : ℤ) ^ 2 ∨ (i + 1) ^ 2 + (j + 1) ^ 2 = (n : ℤ) ^ 2 := by
  classical
  have hn2 : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hn.ne')
  have hcorner (a b : ℤ) : !₂[(a : ℝ) / n, (b : ℝ) / n] ∈ unitCircle ↔
      a ^ 2 + b ^ 2 = (n : ℤ) ^ 2 := by
    rw [mem_unitCircle_iff]
    change ((a : ℝ) / n) ^ 2 + ((b : ℝ) / n) ^ 2 = 1 ↔ a ^ 2 + b ^ 2 = (n : ℤ) ^ 2
    rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq hn2]; exact_mod_cast Iff.rfl
  simp only [IsExceptionalBox, gridBox_inj hn]
  refine ⟨?_, fun h ↦ ⟨i, j, ⟨rfl, rfl⟩, ?_⟩⟩
  · rintro ⟨i', j', ⟨rfl, rfl⟩, p, hp, hpC⟩
    simp only [boxCorners, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact Or.inl ((hcorner i j).mp hpC)
    · exact Or.inr (Or.inl ((hcorner (i + 1) j).mp (by simpa [Int.cast_add] using hpC)))
    · exact Or.inr (Or.inr (Or.inl ((hcorner i (j + 1)).mp (by simpa [Int.cast_add] using hpC))))
    · exact Or.inr (Or.inr (Or.inr
        ((hcorner (i + 1) (j + 1)).mp (by simpa [Int.cast_add] using hpC))))
  · simp only [boxCorners, Finset.mem_insert, Finset.mem_singleton]
    rcases h with h1 | h2 | h3 | h4
    · exact ⟨_, Or.inl rfl, (hcorner i j).mpr h1⟩
    · exact ⟨_, Or.inr (Or.inl rfl), by simpa [Int.cast_add] using (hcorner (i + 1) j).mpr h2⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)),
        by simpa [Int.cast_add] using (hcorner i (j + 1)).mpr h3⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)),
        by simpa [Int.cast_add] using (hcorner (i + 1) (j + 1)).mpr h4⟩

/-- The finite set of all exceptional boxes in `gridBoxes n` (`∅` at $n = 0$). -/
noncomputable def exceptionalBoxes (n : ℕ) : Finset (Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact if hn : 0 < n then
    ((Finset.Icc (-(n : ℤ) - 1) n ×ˢ Finset.Icc (-(n : ℤ) - 1) n).filter
      fun v ↦ IsExceptionalBox n (gridBox n v.1 v.2)).map (gridBoxEmb hn)
  else ∅

@[simp]
theorem coe_exceptionalBoxes {n : ℕ} (hn : 0 < n) :
    (exceptionalBoxes n : Set (Set (EuclideanSpace ℝ (Fin 2)))) =
      {B ∈ gridBoxes n | IsExceptionalBox n B} := by
  classical
  ext B
  simp only [exceptionalBoxes, dite_eq_left hn, Finset.mem_coe, Finset.mem_map, Finset.mem_filter,
    Finset.mem_product, Finset.mem_Icc, gridBoxEmb, Prod.exists, Set.mem_ofPred_eq,
    mem_gridBoxes_iff]
  refine ⟨fun ⟨i, j, ⟨_, hex⟩, hB⟩ ↦ ⟨⟨i, j, hB.symm⟩, hB ▸ hex⟩,
    fun ⟨⟨i, j, hB⟩, hex⟩ ↦ ?_⟩
  subst hB; refine ⟨i, j, ⟨?_, hex⟩, rfl⟩
  have hbd {a b : ℤ} (hab : a ^ 2 + b ^ 2 = (n : ℤ) ^ 2) :
      -(n : ℤ) ≤ a ∧ a ≤ n ∧ -(n : ℤ) ≤ b ∧ b ≤ n := by
    have ha : |a| ≤ (n : ℤ) := by
      have h := sq_le_sq.mp (by linarith [sq_nonneg b] : a ^ 2 ≤ (n : ℤ) ^ 2)
      rwa [abs_of_nonneg (Int.natCast_nonneg n)] at h
    have hb : |b| ≤ (n : ℤ) := by
      have h := sq_le_sq.mp (by linarith [sq_nonneg a] : b ^ 2 ≤ (n : ℤ) ^ 2)
      rwa [abs_of_nonneg (Int.natCast_nonneg n)] at h
    exact ⟨(abs_le.mp ha).1, (abs_le.mp ha).2, (abs_le.mp hb).1, (abs_le.mp hb).2⟩
  rcases (isExceptionalBox_gridBox_iff hn).mp hex with h | h | h | h <;>
    { obtain ⟨_, _, _, _⟩ := hbd h; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩ }

theorem mem_exceptionalBoxes_iff {n : ℕ} (hn : 0 < n) {B : Set (EuclideanSpace ℝ (Fin 2))} :
    B ∈ exceptionalBoxes n ↔ IsExceptionalBox n B := by
  rw [← Finset.mem_coe, coe_exceptionalBoxes hn]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨let ⟨i, j, hB, _⟩ := h; mem_gridBoxes_iff.mpr ⟨i, j, hB⟩, h⟩⟩

/-- The finite set $T(n) = \{(B, B') \in C(n) \times C(n) \mid B \ne B'\}$ of discrete chords. -/
noncomputable def discreteChords (n : ℕ) :
    Finset (Set (EuclideanSpace ℝ (Fin 2)) × Set (EuclideanSpace ℝ (Fin 2))) := by
  classical exact (circleBoxes n ×ˢ circleBoxes n).filter fun p ↦ p.1 ≠ p.2

theorem mem_discreteChords_iff {n : ℕ}
    {p : Set (EuclideanSpace ℝ (Fin 2)) × Set (EuclideanSpace ℝ (Fin 2))} :
    p ∈ discreteChords n ↔ p.1 ∈ circleBoxes n ∧ p.2 ∈ circleBoxes n ∧ p.1 ≠ p.2 := by
  classical simp [discreteChords, and_assoc]

/-- Exact cardinality $|T(n)| = |C(n)|(|C(n)| - 1)$ of discrete chords. -/
theorem card_discreteChords (n : ℕ) :
    (discreteChords n).card = (circleBoxes n).card * ((circleBoxes n).card - 1) := by
  classical
  have h : discreteChords n = (circleBoxes n).offDiag := by
    ext ⟨A, B⟩; simp [discreteChords, Finset.mem_offDiag, and_assoc]
  rw [h, Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]

/-- The full chord $T_{B,B'}(n)$ generated by $(B, B')$. -/
def fullChord (n : ℕ) (B B' : Set (EuclideanSpace ℝ (Fin 2))) :
    Set (Set (EuclideanSpace ℝ (Fin 2))) :=
  {A ∈ gridBoxes n | ∃ a ∈ interior B, ∃ b ∈ interior B',
    (segment ℝ a b ∩ interior A).Nonempty}

/-- The offset physical unit circle approximation $C[n]$ relative to an origin box $B^*$. -/
def physicalOffsetCircleBoxes (n : ℕ) (Bstar : Set (EuclideanSpace ℝ (Fin 2))) :
    Set (Set (EuclideanSpace ℝ (Fin 2))) :=
  {B ∈ gridBoxes n | ∃ a ∈ interior Bstar, ∃ b ∈ interior B, dist a b = 1}

private theorem exists_y_interp {n : ℕ} (hnR : (0 : ℝ) < n) {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    (∃ u ∈ Ioo (0 : ℝ) (1 / n), ∃ v ∈ Ioo (-1 / (n : ℝ)) 0,
      (1 - w) * u + w * v ∈ Ioo (-1 / (n : ℝ)) 0) ∧
    (∃ u ∈ Ioo (0 : ℝ) (1 / n), ∃ v ∈ Ioo (-1 / (n : ℝ)) 0,
      (1 - w) * u + w * v ∈ Ioo (0 : ℝ) (1 / n)) := by
  set c := min (1 / 2) (w / (4 * (1 - w)))
  have hc0 : 0 < c := lt_min (by norm_num) (div_pos hw0 (by linarith))
  have hcle : (1 - w) * c ≤ w / 4 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)).trans_eq
      (by field_simp [show 1 - w ≠ 0 by linarith])
  set d := min (1 / 2) ((1 - w) / (4 * w))
  have hd0 : 0 < d := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hdle : w * d ≤ (1 - w) / 4 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hw0.le).trans_eq
      (by field_simp [hw0.ne'])
  refine ⟨⟨c / n, ⟨div_pos hc0 hnR, div_lt_div_of_pos_right
      (lt_of_le_of_lt (min_le_left _ _) (by norm_num)) hnR⟩, (-1 / 2) / n,
      ⟨div_lt_div_of_pos_right (by norm_num) hnR, div_neg_of_neg_of_pos (by norm_num) hnR⟩,
      ?_, ?_⟩,
    ⟨(1 / 2) / n, ⟨div_pos (by norm_num) hnR, div_lt_div_of_pos_right (by norm_num) hnR⟩,
      -d / n, ⟨div_lt_div_of_pos_right (by linarith [min_le_left (1 / 2) ((1 - w) / (4 * w))]) hnR,
      div_neg_of_neg_of_pos (by linarith) hnR⟩, ?_, ?_⟩⟩
  · rw [show (1 - w) * (c / n) + w * ((-1 / 2) / n) = ((1 - w) * c - w / 2) / n by ring]
    exact div_lt_div_of_pos_right (by nlinarith) hnR
  · rw [show (1 - w) * (c / n) + w * ((-1 / 2) / n) = ((1 - w) * c - w / 2) / n by ring]
    exact div_neg_of_neg_of_pos (by linarith) hnR
  · rw [show (1 - w) * ((1 / 2) / n) + w * (-d / n) = ((1 - w) / 2 - w * d) / n by ring]
    exact div_pos (by linarith) hnR
  · rw [show (1 - w) * ((1 / 2) / n) + w * (-d / n) = ((1 - w) / 2 - w * d) / n by ring]
    exact div_lt_div_of_pos_right (by nlinarith) hnR

private theorem fullChord_horizontal_two_layers {n : ℕ} (hn0 : 0 < n) {s : ℤ}
    (hs : s = 0 ∨ s = -1) :
    fullChord n (gridBox n (-(n : ℤ)) s) (gridBox n ((n : ℤ) - 1) (-1 - s)) =
      {M | ∃ i j : ℤ, -(n : ℤ) ≤ i ∧ i ≤ (n : ℤ) - 1 ∧
        (j = -1 ∨ j = 0) ∧ M = gridBox n i j} := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  ext M; simp only [fullChord, Set.mem_ofPred_eq, mem_gridBoxes_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨i, j, rfl⟩, a, ha, b, hb, p, ⟨⟨u, v, hu, hv, huv, rfl⟩, hpM⟩⟩
    rw [mem_interior_gridBox_iff hn0] at ha hb hpM
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Int.cast_neg, Int.cast_natCast,
      Int.cast_sub, Int.cast_one] at ha hb hpM
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    have ha0 : -1 < a 0 := by have h := ha.1; rwa [neg_div, div_self hnR.ne'] at h
    have hb_lo : -1 < b 0 := lt_trans ((lt_div_iff₀ hnR).mpr (by linarith)) hb.1
    have ha_hi : a 0 < 1 := lt_of_lt_of_le ha.2.1 ((div_le_iff₀ hnR).mpr (by linarith))
    have hb0' : b 0 < 1 := by have h := hb.2.1; rwa [sub_add_cancel, div_self hnR.ne'] at h
    have hp0_lo : -1 < u * a 0 + v * b 0 := by
      rcases eq_or_lt_of_le hu with rfl | hu'
      · simp only [zero_add] at huv; subst huv; simpa using hb_lo
      · nlinarith [mul_lt_mul_of_pos_left ha0 hu', mul_le_mul_of_nonneg_left hb_lo.le hv]
    have hp0_hi : u * a 0 + v * b 0 < 1 := by
      rcases eq_or_lt_of_le hu with rfl | hu'
      · simp only [zero_add] at huv; subst huv; simpa using hb0'
      · nlinarith [mul_lt_mul_of_pos_left ha_hi hu', mul_le_mul_of_nonneg_left hb0'.le hv]
    have hp1_lo : -1 / (n : ℝ) < u * a 1 + v * b 1 := by
      rcases hs with rfl | rfl <;> simp only [Int.cast_zero, Int.cast_neg, Int.cast_one,
        sub_zero, sub_neg_eq_add] at ha hb <;> nlinarith [ha.2.2.1, hb.2.2.1, div_pos one_pos hnR]
    have hp1_hi : u * a 1 + v * b 1 < 1 / (n : ℝ) := by
      rcases hs with rfl | rfl <;> simp only [Int.cast_zero, Int.cast_neg, Int.cast_one,
        sub_zero, sub_neg_eq_add] at ha hb <;> nlinarith [ha.2.2.2, hb.2.2.2, div_pos one_pos hnR]
    have hi_lo : -(n : ℤ) < i + 1 := by
      have h' := (lt_div_iff₀ hnR).mp (hp0_lo.trans hpM.2.1)
      exact_mod_cast (by linarith : -(n : ℝ) < (i : ℝ) + 1)
    have hi_hi : i < (n : ℤ) := by
      have h' := (div_lt_iff₀ hnR).mp (hpM.1.trans hp0_hi)
      exact_mod_cast (by linarith : (i : ℝ) < n)
    have hj_lo : (-1 : ℤ) < j + 1 := by
      have h' := (lt_div_iff₀ hnR).mp (hp1_lo.trans hpM.2.2.2)
      exact_mod_cast (by nlinarith [div_mul_cancel₀ (-1 : ℝ) hnR.ne'] : (-1 : ℝ) < (j : ℝ) + 1)
    have hj_hi : j < (1 : ℤ) := by
      have h' := (div_lt_iff₀ hnR).mp (hpM.2.2.1.trans hp1_hi)
      exact_mod_cast (by nlinarith [div_mul_cancel₀ (1 : ℝ) hnR.ne'] : (j : ℝ) < 1)
    exact ⟨i, j, by omega, by omega, by omega, rfl⟩
  · rintro ⟨i, j, hi1, hi2, hj, rfl⟩
    refine ⟨⟨i, j, rfl⟩, ?_⟩
    set a₀ : ℝ := (-(n : ℝ) + 1 / 4) / n
    set b₀ : ℝ := ((n : ℝ) - 1 / 4) / n
    set x₀ : ℝ := ((i : ℝ) + 1 / 2) / n
    have hi1R : -(n : ℝ) ≤ i := by exact_mod_cast hi1
    have hi2R : (i : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast hi2
    have hax : a₀ < x₀ := div_lt_div_of_pos_right (by linarith) hnR
    have hxb : x₀ < b₀ := div_lt_div_of_pos_right (by linarith) hnR
    set t : ℝ := (x₀ - a₀) / (b₀ - a₀)
    have ht0 : 0 < t := div_pos (by linarith) (by linarith)
    have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hx_comb : (1 - t) * a₀ + t * b₀ = x₀ := by
      have : b₀ - a₀ ≠ 0 := by linarith
      dsimp [t]; field_simp; ring
    have hex_y : ∃ a₁ ∈ Ioo ((s : ℝ) / n) (((s : ℝ) + 1) / n),
        ∃ b₁ ∈ Ioo ((((-1 - s : ℤ) : ℝ)) / n) ((((-1 - s : ℤ) : ℝ) + 1) / n),
          (1 - t) * a₁ + t * b₁ ∈ Ioo ((j : ℝ) / n) (((j : ℝ) + 1) / n) := by
      rcases hs with rfl | rfl
      · obtain ⟨h1, h2⟩ := exists_y_interp hnR ht0 ht1
        rcases hj with rfl | rfl <;> simp only [Int.cast_zero, Int.cast_neg, Int.cast_one,
          sub_zero, zero_div, zero_add, neg_add_cancel]
        · exact h1
        · exact h2
      · obtain ⟨⟨u, hu, v, hv, huv⟩, ⟨u', hu', v', hv', huv'⟩⟩ :=
          exists_y_interp hnR (by linarith : 0 < 1 - t) (by linarith : 1 - t < 1)
        rcases hj with rfl | rfl <;> simp only [Int.cast_zero, Int.cast_neg, Int.cast_one,
          sub_neg_eq_add, zero_div, zero_add, neg_add_cancel]
        · exact ⟨v, hv, u, hu, by rw [show (1 - t) * v + t * u =
            (1 - (1 - t)) * u + (1 - t) * v by ring]; exact huv⟩
        · exact ⟨v', hv', u', hu', by rw [show (1 - t) * v' + t * u' =
            (1 - (1 - t)) * u' + (1 - t) * v' by ring]; exact huv'⟩
    obtain ⟨a₁, ha₁, b₁, hb₁, hy_comb⟩ := hex_y
    refine ⟨!₂[a₀, a₁], (mem_interior_gridBox_iff hn0).mpr ?_,
      !₂[b₀, b₁], (mem_interior_gridBox_iff hn0).mpr ?_,
      (1 - t) • !₂[a₀, a₁] + t • !₂[b₀, b₁],
      ⟨⟨1 - t, t, by linarith, ht0.le, by ring, rfl⟩, (mem_interior_gridBox_iff hn0).mpr ?_⟩⟩
    · exact ⟨div_lt_div_of_pos_right (by push_cast; linarith) hnR,
        div_lt_div_of_pos_right (by push_cast; linarith) hnR, ha₁.1, ha₁.2⟩
    · exact ⟨div_lt_div_of_pos_right (by push_cast; linarith) hnR,
        div_lt_div_of_pos_right (by push_cast; linarith) hnR, hb₁.1, hb₁.2⟩
    · change (i : ℝ) / n < (1 - t) * a₀ + t * b₀ ∧ (1 - t) * a₀ + t * b₀ < ((i : ℝ) + 1) / n ∧
        (j : ℝ) / n < (1 - t) * a₁ + t * b₁ ∧ (1 - t) * a₁ + t * b₁ < ((j : ℝ) + 1) / n
      rw [hx_comb]
      exact ⟨div_lt_div_of_pos_right (by linarith) hnR,
        div_lt_div_of_pos_right (by linarith) hnR, hy_comb.1, hy_comb.2⟩

/-- Explicit non-injectivity of full chords: for every $n \ge 1$, the four distinct boxes
$A = B_{-n,0}(n)$, $A' = B_{n-1,-1}(n)$, $B = B_{-n,-1}(n)$, and $B' = B_{n-1,0}(n)$ in $C(n)$
satisfy $\{A, A'\} \ne \{B, B'\}$ yet satisfy $T_{A,A'}(n) = T_{B,B'}(n)$. -/
theorem exists_fullChord_eq_of_pair_ne {n : ℕ} (hn : 1 ≤ n) :
    let A := gridBox n (-(n : ℤ)) 0
    let A' := gridBox n ((n : ℤ) - 1) (-1)
    let B := gridBox n (-(n : ℤ)) (-1)
    let B' := gridBox n ((n : ℤ) - 1) 0
    (A, A') ∈ discreteChords n ∧ (B, B') ∈ discreteChords n ∧
      ({A, A'} : Set (Set (EuclideanSpace ℝ (Fin 2)))) ≠ {B, B'} ∧
      fullChord n A A' = fullChord n B B' := by
  have hn0 : 0 < n := hn
  intro A A' B B'
  have hmemC {i j : ℤ} (hi : i = -(n : ℤ) ∨ i = (n : ℤ) - 1) (hj : j = 0 ∨ j = -1) :
      gridBox n i j ∈ circleBoxes n :=
    (mem_circleBoxes_iff hn0).mpr ((gridBox_mem_boxApprox_unitCircle_iff hn0).mpr
      ⟨by rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
          { rw [minSq_eq, minSq_eq]; split_ifs <;> nlinarith },
        by rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
          { rw [maxSq_eq, maxSq_eq]; split_ifs <;> nlinarith }⟩)
  have hAA' : A ≠ A' := fun h ↦ by have := (gridBox_inj hn0).mp h; omega
  have hBB' : B ≠ B' := fun h ↦ by have := (gridBox_inj hn0).mp h; omega
  have hset_ne : ({A, A'} : Set _) ≠ {B, B'} := fun h ↦ by
    rcases (h ▸ Or.inl rfl : A ∈ ({B, B'} : Set _)) with h1 | h1 <;>
      { have := (gridBox_inj hn0).mp h1; omega }
  refine ⟨mem_discreteChords_iff.mpr ⟨hmemC (Or.inl rfl) (Or.inl rfl),
      hmemC (Or.inr rfl) (Or.inr rfl), hAA'⟩,
    mem_discreteChords_iff.mpr ⟨hmemC (Or.inl rfl) (Or.inr rfl),
      hmemC (Or.inr rfl) (Or.inl rfl), hBB'⟩, hset_ne, ?_⟩
  have h0 := fullChord_horizontal_two_layers hn0 (Or.inl rfl : (0 : ℤ) = 0 ∨ (0 : ℤ) = -1)
  have h1 := fullChord_horizontal_two_layers hn0 (Or.inr rfl : (-1 : ℤ) = 0 ∨ (-1 : ℤ) = -1)
  simpa using h0.trans h1.symm

/-- For $n \ge 1$ and every $j \in \mathbb{Z}$, the box $B_{n,j}(n)$ does not lie in
`circleBoxes n`, because its interior lies strictly to the right of `unitCircle`. -/
theorem gridBox_natCast_notMem_circleBoxes {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    gridBox n (n : ℤ) j ∉ circleBoxes n := by
  rw [gridBox_mem_circleBoxes_iff hn]
  have hmin : (n : ℤ) ^ 2 ≤ min ((n : ℤ) ^ 2) (((n : ℤ) + 1) ^ 2) :=
    le_min le_rfl (by nlinarith)
  have hj : 0 ≤ min (j ^ 2) ((j + 1) ^ 2) := le_min (sq_nonneg _) (sq_nonneg _)
  exact fun h ↦ by linarith [h.1]

/-! ### Bound on exceptional boxes -/

/-- Every integer lattice point on $x^2 + y^2 = n^2$ is a corner of at most $4$ grid boxes, so
$|C_{\mathrm{e}}(n)| \le 16 \tau(n^2)$ for $n \ge 1$. -/
theorem card_exceptionalBoxes_le_sixteen_mul_divisors {n : ℕ} (hn : 1 ≤ n) :
    (exceptionalBoxes n).card ≤ 16 * ((n ^ 2).divisors).card := by
  classical
  have hn0 : 0 < n := hn
  let S := GaussianInt.normShellFinset (n ^ 2)
  let shifts : Finset (ℤ × ℤ) := {(0, 0), (-1, 0), (0, -1), (-1, -1)}
  have hsub : exceptionalBoxes n ⊆
      (S ×ˢ shifts).image (fun p ↦ gridBox n (p.1.re + p.2.1) (p.1.im + p.2.2)) := by
    intro B hB
    have hmem : B ∈ {B ∈ gridBoxes n | IsExceptionalBox n B} :=
      coe_exceptionalBoxes hn0 ▸ Finset.mem_coe.mpr hB
    obtain ⟨hBg, hex⟩ := hmem
    obtain ⟨i, j, rfl⟩ := mem_gridBoxes_iff.mp hBg
    rw [Finset.mem_image]
    have hmk (a b dx dy : ℤ) (hab : a ^ 2 + b ^ 2 = (n : ℤ) ^ 2)
        (hdx : a + dx = i) (hdy : b + dy = j) (hsh : (dx, dy) ∈ shifts) :
        ∃ p ∈ S ×ˢ shifts, gridBox n (p.1.re + p.2.1) (p.1.im + p.2.2) = gridBox n i j :=
      ⟨(⟨a, b⟩, (dx, dy)), Finset.mem_product.mpr ⟨GaussianInt.mem_normShellFinset.mpr
        (by rw [Zsqrtd.norm_def, Nat.cast_pow]; linarith), hsh⟩,
        by simp [hdx, hdy]⟩
    rcases (isExceptionalBox_gridBox_iff hn0).mp hex with h | h | h | h
    · exact hmk i j 0 0 h (by omega) (by omega) (by simp [shifts])
    · exact hmk (i + 1) j (-1) 0 h (by omega) (by omega) (by simp [shifts])
    · exact hmk i (j + 1) 0 (-1) h (by omega) (by omega) (by simp [shifts])
    · exact hmk (i + 1) (j + 1) (-1) (-1) h (by omega) (by omega) (by simp [shifts])
  have hsh_card : shifts.card ≤ 4 := by decide
  have hS_le := GaussianInt.card_normShellFinset_le_four_mul_divisors
    (pow_ne_zero 2 (Nat.pos_iff_ne_zero.mp hn0))
  calc (exceptionalBoxes n).card
      ≤ ((S ×ˢ shifts).image _).card := Finset.card_le_card hsub
    _ ≤ (S ×ˢ shifts).card := Finset.card_image_le
    _ = S.card * shifts.card := Finset.card_product S shifts
    _ ≤ (4 * ((n ^ 2).divisors).card) * 4 := Nat.mul_le_mul hS_le hsh_card
    _ = 16 * ((n ^ 2).divisors).card := by ring

/-- For every $\varepsilon > 0$, there exists $C > 0$ such that for all $n \ge 1$, the number of
exceptional boxes in `gridBoxes n` is at most $C n^\varepsilon$. -/
theorem exists_card_exceptionalBoxes_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ((exceptionalBoxes n).card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨C₁, hC₁, hdiv⟩ := TauCeti.exists_pos_card_divisors_le_rpow (half_pos hε)
  refine ⟨16 * C₁, by positivity, fun n hn ↦ ?_⟩
  have h1 : ((exceptionalBoxes n).card : ℝ) ≤ 16 * (((n ^ 2).divisors).card : ℝ) := by
    exact_mod_cast card_exceptionalBoxes_le_sixteen_mul_divisors hn
  have h2 := hdiv (n ^ 2)
  have hrpow : (((n ^ 2 : ℕ) : ℝ)) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) 2,
      ← Real.rpow_mul (Nat.cast_nonneg n), Nat.cast_ofNat, mul_div_cancel₀ ε two_ne_zero]
  rw [hrpow] at h2
  linarith [mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 16)]

/-- Asymptotic $O_\varepsilon(n^\varepsilon)$ bound on the number of exceptional grid boxes. -/
theorem card_exceptionalBoxes_isBigO {ε : ℝ} (hε : 0 < ε) :
    (fun n : ℕ ↦ ((exceptionalBoxes n).card : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ ε) := by
  obtain ⟨C, _, hbound⟩ := exists_card_exceptionalBoxes_le_rpow hε
  refine Asymptotics.IsBigO.of_bound C (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact hbound n hn

/-! ### Abel's summation formula -/

/-- Partial sum $A(x) = \sum_{1 \le n \le x} a_n$ of a sequence $a : \mathbb{N} \to \mathbb{R}$
indexed over $\mathbb{N} = \{1, 2, \dots\}$, with empty sum $0$ for $x < 1$. -/
noncomputable def seqPartialSum (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n

theorem seqPartialSum_def (a : ℕ → ℝ) (x : ℝ) :
    seqPartialSum a x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n := by rfl

@[simp]
theorem seqPartialSum_of_lt_one (a : ℕ → ℝ) {x : ℝ} (hx : x < 1) :
    seqPartialSum a x = 0 := by
  rw [seqPartialSum_def, Nat.floor_eq_zero.mpr hx, Finset.Icc_eq_empty_of_lt zero_lt_one,
    Finset.sum_empty]

@[simp]
theorem seqPartialSum_natCast (a : ℕ → ℝ) (m : ℕ) :
    seqPartialSum a m = ∑ n ∈ Finset.Icc 1 m, a n := by
  rw [seqPartialSum_def, Nat.floor_natCast]

/-- Successive integer difference $A(k + 1) - A(k) = a_{k+1}$. -/
theorem seqPartialSum_succ_sub (a : ℕ → ℝ) (k : ℕ) :
    seqPartialSum a ((k + 1 : ℕ) : ℝ) - seqPartialSum a k = a (k + 1) := by
  rw [seqPartialSum_natCast, seqPartialSum_natCast,
    Finset.sum_Icc_succ_top (Nat.succ_pos k), add_sub_cancel_left]

/-- Stepwise constancy of `seqPartialSum a t` on $[k, k + 1)$. -/
theorem seqPartialSum_eq_of_mem_Ico (a : ℕ → ℝ) {k : ℕ} {t : ℝ}
    (ht : t ∈ Ico (k : ℝ) ((k + 1 : ℕ) : ℝ)) :
    seqPartialSum a t = seqPartialSum a k := by
  rw [seqPartialSum_def, seqPartialSum_natCast,
    (Nat.floor_eq_iff (Nat.cast_nonneg k |>.trans ht.1)).mpr ⟨ht.1, by simpa using ht.2⟩]

private theorem intervalIntegrable_seqPartialSum_mul_step (a : ℕ → ℝ) {g : ℝ → ℝ}
    {l m : ℕ} (hlm : l ≤ m) (hg : ContinuousOn g (Icc (l : ℝ) m)) :
    IntervalIntegrable (fun t ↦ seqPartialSum a t * g t) volume (l : ℝ) m := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = l + d := ⟨m - l, by omega⟩
  induction d with
  | zero => simp
  | succ d ih =>
    have hle2 : ((l + d : ℕ) : ℝ) ≤ ((l + (d + 1) : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    have hstep : IntervalIntegrable (fun t ↦ seqPartialSum a t * g t) volume
        ((l + d : ℕ) : ℝ) ((l + (d + 1) : ℕ) : ℝ) := by
      refine (((hg.mono (Icc_subset_Icc (Nat.cast_le.mpr (by omega))
        le_rfl)).intervalIntegrable_of_Icc hle2).const_mul
          (seqPartialSum a ((l + d : ℕ) : ℝ))).congr_ae ?_
      rw [Set.uIoc_of_le hle2, ← restrict_Ioo_eq_restrict_Ioc]
      filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
      rw [seqPartialSum_eq_of_mem_Ico a ⟨ht.1.le, by simpa [add_assoc] using ht.2⟩]
    exact (ih (by omega)
      (hg.mono (Icc_subset_Icc le_rfl (Nat.cast_le.mpr (by omega))))).trans hstep

/-- **Abel's summation formula**: for $l < m$ in $\mathbb{N}$, a sequence $a : \mathbb{N} \to
\mathbb{R}$, and $f : \mathbb{R} \to \mathbb{R}$ continuously differentiable on $[l, m]$,
$\sum_{l < n \le m} a_n f(n) = (A(m) f(m) - A(l) f(l)) - \int_l^m A(t) f'(t)\,dt$. -/
theorem sum_Ioc_mul_eq_sub_integral_derivWithin (a : ℕ → ℝ) {f : ℝ → ℝ} {l m : ℕ} (hlm : l < m)
    (hf : ContDiffOn ℝ 1 f (Icc (l : ℝ) m)) :
    ∑ n ∈ Finset.Ioc l m, a n * f n =
      (seqPartialSum a m * f m - seqPartialSum a l * f l) -
        ∫ t in (l : ℝ)..m, seqPartialSum a t * derivWithin f (Icc (l : ℝ) m) t := by
  have hunit (N : ℕ) (hfN : ContDiffOn ℝ 1 f (Icc (l : ℝ) N)) (k : ℕ) (hlk : l ≤ k)
      (hkN : k + 1 ≤ N) :
      a (k + 1) * f ((k + 1 : ℕ) : ℝ) =
        (seqPartialSum a ((k + 1 : ℕ) : ℝ) * f ((k + 1 : ℕ) : ℝ) - seqPartialSum a k * f k) -
          ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ),
            seqPartialSum a t * derivWithin f (Icc (l : ℝ) N) t := by
    have hkk1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ k)
    have hsub_Icc : Icc (k : ℝ) ((k + 1 : ℕ) : ℝ) ⊆ Icc (l : ℝ) N :=
      Icc_subset_Icc (Nat.cast_le.mpr hlk) (Nat.cast_le.mpr hkN)
    have hint_eq : (∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ),
          seqPartialSum a t * derivWithin f (Icc (l : ℝ) N) t) =
        seqPartialSum a k * (f ((k + 1 : ℕ) : ℝ) - f k) := by
      rw [← intervalIntegral.integral_deriv_of_contDiffOn_Icc (hfN.mono hsub_Icc) hkk1,
        ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hkk1,
        intervalIntegral.integral_of_le hkk1, ← restrict_Ioo_eq_restrict_Ioc]
      refine integral_congr_ae ?_
      filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
      have ht_Ioo : t ∈ Ioo (l : ℝ) N := ⟨lt_of_le_of_lt (Nat.cast_le.mpr hlk) ht.1,
        lt_of_lt_of_le ht.2 (Nat.cast_le.mpr hkN)⟩
      rw [seqPartialSum_eq_of_mem_Ico a ⟨ht.1.le, ht.2⟩,
        derivWithin_of_mem_nhds (Icc_mem_nhds ht_Ioo.1 ht_Ioo.2)]
    rw [hint_eq]; linear_combination f ((k + 1 : ℕ) : ℝ) * (seqPartialSum_succ_sub a k).symm
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = l + d + 1 := ⟨m - l - 1, by omega⟩
  induction d with
  | zero =>
    rw [show Finset.Ioc l (l + 0 + 1) = {l + 1} by ext x; simp, Finset.sum_singleton]
    simpa using hunit (l + 0 + 1) hf l le_rfl (by omega)
  | succ d ih =>
    have hlt1 : l < l + d + 1 := by omega
    have hltR : (l : ℝ) < ((l + (d + 1) + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr hlm
    have hcont_dw : ContinuousOn (derivWithin f (Icc (l : ℝ) ((l + (d + 1) + 1 : ℕ) : ℝ)))
        (Icc (l : ℝ) ((l + (d + 1) + 1 : ℕ) : ℝ)) :=
      (hf.derivWithin (m := 0) (uniqueDiffOn_Icc hltR) (by simp)).continuousOn
    have hsub1 : Icc (l : ℝ) ((l + d + 1 : ℕ) : ℝ) ⊆
        Icc (l : ℝ) ((l + (d + 1) + 1 : ℕ) : ℝ) :=
      Icc_subset_Icc le_rfl (Nat.cast_le.mpr (by omega))
    have hint1 := intervalIntegrable_seqPartialSum_mul_step a hlt1.le (hcont_dw.mono hsub1)
    have hint2 : IntervalIntegrable
        (fun t ↦ seqPartialSum a t * derivWithin f (Icc (l : ℝ) ((l + (d + 1) + 1 : ℕ) : ℝ)) t)
        volume ((l + d + 1 : ℕ) : ℝ) ((l + (d + 1) + 1 : ℕ) : ℝ) := by
      have hle2 : ((l + d + 1 : ℕ) : ℝ) ≤ ((l + (d + 1) + 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by omega)
      refine (((hcont_dw.mono (Icc_subset_Icc (Nat.cast_le.mpr hlt1.le)
        le_rfl)).intervalIntegrable_of_Icc hle2).const_mul
          (seqPartialSum a ((l + d + 1 : ℕ) : ℝ))).congr_ae ?_
      rw [Set.uIoc_of_le hle2, ← restrict_Ioo_eq_restrict_Ioc]
      filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
      rw [seqPartialSum_eq_of_mem_Ico a ⟨ht.1.le, by simpa [add_assoc] using ht.2⟩]
    have hdw_congr : (∫ t in (l : ℝ)..((l + d + 1 : ℕ) : ℝ),
          seqPartialSum a t * derivWithin f (Icc (l : ℝ) ((l + d + 1 : ℕ) : ℝ)) t) =
        ∫ t in (l : ℝ)..((l + d + 1 : ℕ) : ℝ),
          seqPartialSum a t * derivWithin f (Icc (l : ℝ) ((l + (d + 1) + 1 : ℕ) : ℝ)) t := by
      have hle1 : (l : ℝ) ≤ ((l + d + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hlt1.le
      rw [intervalIntegral.integral_of_le hle1, intervalIntegral.integral_of_le hle1,
        ← restrict_Ioo_eq_restrict_Ioc]
      refine integral_congr_ae ?_
      filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2), derivWithin_of_mem_nhds
        (Icc_mem_nhds ht.1 (ht.2.trans_le (Nat.cast_le.mpr (by omega))))]
    have ih' := ih hlt1 (hf.mono hsub1); rw [hdw_congr] at ih'
    have hstep_eq : l + (d + 1) + 1 = (l + d + 1) + 1 := by omega
    have hunit_step := hunit (l + (d + 1) + 1) hf (l + d + 1) (by omega) (by omega)
    rw [← hstep_eq] at hunit_step
    rw [hstep_eq, Finset.sum_Ioc_succ_top (by omega : l ≤ l + d + 1), ih', ← hstep_eq,
      hunit_step, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    ring

/-- Abel's summation formula with ordinary `deriv f` for $l \le m$ and `ContDiffOn ℝ 1 f`. -/
theorem sum_Ioc_mul_eq_sub_integral_deriv (a : ℕ → ℝ) {f : ℝ → ℝ} {l m : ℕ} (hlm : l ≤ m)
    (hf : ContDiffOn ℝ 1 f (Icc (l : ℝ) m)) :
    ∑ n ∈ Finset.Ioc l m, a n * f n =
      (seqPartialSum a m * f m - seqPartialSum a l * f l) -
        ∫ t in (l : ℝ)..m, seqPartialSum a t * deriv f t := by
  rcases hlm.eq_or_lt with rfl | hlt
  · simp
  · rw [sum_Ioc_mul_eq_sub_integral_derivWithin a hlt hf]; congr 1
    have hle : (l : ℝ) ≤ m := Nat.cast_le.mpr hlm
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
      ← restrict_Ioo_eq_restrict_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]

/-- Abel's summation formula for an explicit continuous derivative `f'` satisfying `HasDerivAt`. -/
theorem sum_Ioc_mul_eq_sub_integral_hasDerivAt (a : ℕ → ℝ) {f f' : ℝ → ℝ} {l m : ℕ} (hlm : l ≤ m)
    (hf : ∀ t ∈ Icc (l : ℝ) m, HasDerivAt f (f' t) t) (hf' : ContinuousOn f' (Icc (l : ℝ) m)) :
    ∑ n ∈ Finset.Ioc l m, a n * f n =
      (seqPartialSum a m * f m - seqPartialSum a l * f l) -
        ∫ t in (l : ℝ)..m, seqPartialSum a t * f' t := by
  rcases hlm.eq_or_lt with rfl | hlt
  · simp
  · have hltR : (l : ℝ) < m := Nat.cast_lt.mpr hlt
    have hud : UniqueDiffOn ℝ (Icc (l : ℝ) m) := uniqueDiffOn_Icc hltR
    have hdw_eq : EqOn (derivWithin f (Icc (l : ℝ) m)) f' (Icc (l : ℝ) m) :=
      fun t ht ↦ (hf t ht).hasDerivWithinAt.derivWithin (hud t ht)
    have hc1 : ContDiffOn ℝ 1 f (Icc (l : ℝ) m) := by
      rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl, contDiffOn_succ_iff_derivWithin hud]
      exact ⟨fun t ht ↦ (hf t ht).differentiableAt.differentiableWithinAt,
        by simp [contDiffOn_zero, hf'.congr hdw_eq]⟩
    rw [sum_Ioc_mul_eq_sub_integral_deriv a hlm hc1]; congr 1
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
    rw [Set.uIoc_of_le hltR.le] at ht
    rw [(hf t ⟨ht.1.le, ht.2⟩).deriv]

end Papers.arxiv_2211_06749
