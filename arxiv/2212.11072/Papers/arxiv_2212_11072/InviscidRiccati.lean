module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuusuke Sugiyama, "Global existence and
   Blow-up for the 1D damped compressible Euler equations with time and space dependent
   perturbation", arXiv:2212.11072v2, https://arxiv.org/abs/2212.11072, DOI:
   https://doi.org/10.1016/j.na.2024.113658. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_11072.RiccatiBlowUp

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth Test Profiles and Inviscid $\gamma = 3$ Riccati Bounds (`arXiv:2212.11072v2`)

Smooth compact-transition step and bump profiles in $C^1_b(\mathbb{R})$ together with exact
characteristic conservation, vacuum-separation bootstrap upgrades, slab lifespan upper bounds, and
uniform global/exterior derivative bounds in the decoupled inviscid $\gamma = 3$, $a = 0$ regime
for `arXiv:2212.11072v2` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2212_11072.quinticStep`, `Papers.arxiv_2212_11072.scaledQuinticStep`,
  `Papers.arxiv_2212_11072.quarticBump`: smooth $C^1_b(\mathbb{R})$ transition step and
  compactly supported bump profiles with quantitative norm and slope bounds.
- `Papers.arxiv_2212_11072.riemannR_inviscid_eq`,
  `Papers.arxiv_2212_11072.riemannS_inviscid_eq`,
  `Papers.arxiv_2212_11072.isSeparatedVacuumEulerSolOn_of_inviscid_riemann_bounds`,
  `Papers.arxiv_2212_11072.inviscid_three_state_bounds_of_small_riemann`: exact inviscid
  Riemann invariant transport, classical-to-vacuum-separated bootstrap upgrade, and state bounds.
- `Papers.arxiv_2212_11072.initRiccatiY`, `Papers.arxiv_2212_11072.initRiccatiQ`,
  `Papers.arxiv_2212_11072.one_add_mul_riccatiQ_three_zero_pos`,
  `Papers.arxiv_2212_11072.one_add_mul_riccatiY_three_zero_pos`,
  `Papers.arxiv_2212_11072.deriv_riemannR_three_zero_eq_riccatiY`,
  `Papers.arxiv_2212_11072.deriv_riemannS_three_zero_eq_riccatiQ`,
  `Papers.arxiv_2212_11072.inviscid_three_slab_deriv_bounds`,
  `Papers.arxiv_2212_11072.inviscid_three_exteriorDomainPlus_deriv_bounds`,
  `Papers.arxiv_2212_11072.inviscid_three_exteriorDomainMinus_deriv_bounds`,
  `Papers.arxiv_2212_11072.inviscid_three_exteriorDomain_deriv_bounds`: inviscid $\gamma = 3$
  horizon bounds and uniform slab/exterior $C^1$ estimates.

## Source correspondence

`main.tex` (`arXiv:2212.11072v2`), lines 156–203, 564–625, and
1417–1492.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_11072

open Filter Function intervalIntegral MeasureTheory Set
open scoped ContDiff Topology

/-! ### 1. Smooth Polynomial Step and Compact Bump Profiles in $C^1_b(\mathbb{R})$ -/

section SmoothTestProfiles

/-- Smooth monotone quintic transition profile on $\mathbb{R}$, equal to $-8/15$ on
$(-\infty, -1]$, $y - \frac{2}{3} y^3 + \frac{1}{5} y^5$ on $[-1, 1]$, and $+8/15$ on
$[1, \infty)$. -/
def quinticStep (y : ℝ) : ℝ :=
  if y ≤ -1 then -(8 / 15)
  else if 1 ≤ y then 8 / 15
  else y - (2 / 3) * y ^ 3 + (1 / 5) * y ^ 5

/-- Defining equation for `quinticStep`. -/
theorem quinticStep_def (y : ℝ) :
    quinticStep y =
      if y ≤ -1 then -(8 / 15)
      else if 1 ≤ y then 8 / 15
      else y - (2 / 3) * y ^ 3 + (1 / 5) * y ^ 5 := by rfl

/-- Left constant plateau of `quinticStep` on $(-\infty, -1]$. -/
theorem quinticStep_of_le_neg_one {y : ℝ} (hy : y ≤ -1) : quinticStep y = -(8 / 15) := by
  rw [quinticStep_def, ite_eq_left_iff.mpr fun h ↦ absurd hy h]

/-- Right constant plateau of `quinticStep` on $[1, \infty)$. -/
theorem quinticStep_of_one_le {y : ℝ} (hy : 1 ≤ y) : quinticStep y = 8 / 15 := by
  rw [quinticStep_def]
  split_ifs with h1
  · linarith
  · rfl

/-- Polynomial formula for `quinticStep` on $[-1, 1]$. -/
theorem quinticStep_of_abs_le_one {y : ℝ} (hy : |y| ≤ 1) :
    quinticStep y = y - (2 / 3) * y ^ 3 + (1 / 5) * y ^ 5 := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hy
  rw [quinticStep_def]
  split_ifs with h1 h2
  · have hy_eq : y = -1 := le_antisymm h1 hlo; subst hy_eq; norm_num
  · have hy_eq : y = 1 := le_antisymm hhi h2; subst hy_eq; norm_num
  · rfl

@[simp, grind =]
theorem quinticStep_zero : quinticStep 0 = 0 := by
  rw [quinticStep_of_abs_le_one (by norm_num)]; norm_num

/-- Odd symmetry `quinticStep (-y) = -quinticStep y`. -/
theorem quinticStep_neg (y : ℝ) : quinticStep (-y) = -quinticStep y := by
  rcases le_or_gt y (-1) with hle | hgt
  · rw [quinticStep_of_one_le (by linarith), quinticStep_of_le_neg_one hle]; ring
  · rcases le_or_gt 1 y with hge | hlt
    · rw [quinticStep_of_le_neg_one (by linarith), quinticStep_of_one_le hge]
    · have habs : |y| ≤ 1 := abs_le.mpr ⟨hgt.le, hlt.le⟩
      have habs_neg : |-y| ≤ 1 := by rwa [abs_neg]
      rw [quinticStep_of_abs_le_one habs_neg, quinticStep_of_abs_le_one habs]; ring

private lemma hasDerivAt_quinticPoly (y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ z - (2 / 3) * z ^ 3 + (1 / 5) * z ^ 5) ((1 - y ^ 2) ^ 2) y := by
  have hd := ((hasDerivAt_id y).sub (((hasDerivAt_pow 3 y).const_mul (2 / 3 : ℝ)))).add
    ((hasDerivAt_pow 5 y).const_mul (1 / 5 : ℝ))
  exact hd.congr_deriv (by ring)

/-- Exact derivative of `quinticStep`: $(1 - y^2)^2$ for $|y| \le 1$ and $0$ for $|y| > 1$. -/
theorem hasDerivAt_quinticStep (y : ℝ) :
    HasDerivAt quinticStep (if |y| ≤ 1 then (1 - y ^ 2) ^ 2 else 0) y := by
  rcases lt_trichotomy y (-1) with hlt | rfl | hgt
  · have hnot : ¬ |y| ≤ 1 := by rw [not_le]; linarith [neg_le_abs y]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    exact (hasDerivAt_const y (-(8 / 15 : ℝ))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun z hz ↦ quinticStep_of_le_neg_one hz.le)
  · simp only [abs_neg, abs_one, le_rfl, ↓reduceIte]
    have hzero : (1 - (-1 : ℝ) ^ 2) ^ 2 = 0 := by norm_num
    rw [hzero, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (-1 : ℝ))]
    refine HasDerivWithinAt.union ?_ ?_
    · exact ((hasDerivAt_const (-1 : ℝ) (-(8 / 15 : ℝ))).hasDerivWithinAt).congr
        (fun z hz ↦ quinticStep_of_le_neg_one hz) (quinticStep_of_le_neg_one le_rfl)
    · have hd := (hasDerivAt_quinticPoly (-1)).hasDerivWithinAt (s := Ici (-1))
      rw [hzero] at hd
      refine hd.congr_of_eventuallyEq ?_ (by rw [quinticStep_of_abs_le_one (by norm_num)])
      exact Filter.eventually_of_mem (mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, by norm_num,
        fun z hz ↦ hz⟩) fun z hz ↦ quinticStep_of_abs_le_one (abs_le.mpr ⟨hz.2, hz.1.le⟩)
  · rcases lt_trichotomy y 1 with hlt1 | rfl | hgt1
    · have habs : |y| ≤ 1 := abs_le.mpr ⟨hgt.le, hlt1.le⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd habs h]
      exact (hasDerivAt_quinticPoly y).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hgt hlt1)
          fun z hz ↦ quinticStep_of_abs_le_one (abs_le.mpr ⟨hz.1.le, hz.2.le⟩))
    · simp only [abs_one, le_rfl, ↓reduceIte]
      have hzero : (1 - (1 : ℝ) ^ 2) ^ 2 = 0 := by norm_num
      rw [hzero, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (1 : ℝ))]
      refine HasDerivWithinAt.union ?_ ?_
      · have hd := (hasDerivAt_quinticPoly 1).hasDerivWithinAt (s := Iic 1)
        rw [hzero] at hd
        refine hd.congr_of_eventuallyEq ?_ (by rw [quinticStep_of_abs_le_one (by norm_num)])
        exact Filter.eventually_of_mem (mem_nhdsWithin.mpr ⟨Ioi (-1), isOpen_Ioi, by norm_num,
          fun z hz ↦ hz⟩) fun z hz ↦ quinticStep_of_abs_le_one (abs_le.mpr ⟨hz.1.le, hz.2⟩)
      · exact ((hasDerivAt_const (1 : ℝ) (8 / 15 : ℝ)).hasDerivWithinAt).congr
          (fun z hz ↦ quinticStep_of_one_le hz) (quinticStep_of_one_le le_rfl)
    · have hnot : ¬ |y| ≤ 1 := by rw [not_le]; exact hgt1.trans_le (le_abs_self y)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      exact (hasDerivAt_const y (8 / 15 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hgt1) fun z hz ↦ quinticStep_of_one_le hz.le)

/-- Pointwise `deriv` formula for `quinticStep`. -/
theorem deriv_quinticStep (y : ℝ) :
    deriv quinticStep y = if |y| ≤ 1 then (1 - y ^ 2) ^ 2 else 0 :=
  (hasDerivAt_quinticStep y).deriv

/-- Formula `deriv quinticStep y = (1 - y ^ 2) ^ 2` for `|y| ≤ 1`. -/
theorem deriv_quinticStep_of_abs_le_one {y : ℝ} (hy : |y| ≤ 1) :
    deriv quinticStep y = (1 - y ^ 2) ^ 2 := by
  rw [deriv_quinticStep, ite_eq_left_iff.mpr fun h ↦ absurd hy h]

/-- Vanishing of `deriv quinticStep y` for `1 ≤ |y|`. -/
theorem deriv_quinticStep_of_one_le_abs {y : ℝ} (hy : 1 ≤ |y|) :
    deriv quinticStep y = 0 := by
  rw [deriv_quinticStep]
  split_ifs with h
  · have hsq : y ^ 2 = 1 := by
      have habs : |y| = 1 := le_antisymm h hy
      rw [← sq_abs, habs, one_pow]
    rw [hsq]; norm_num
  · rfl

@[simp, grind =]
theorem deriv_quinticStep_zero : deriv quinticStep 0 = 1 := by
  rw [deriv_quinticStep_of_abs_le_one (by norm_num)]; norm_num

/-- Nonnegativity of `deriv quinticStep`. -/
theorem deriv_quinticStep_nonneg (y : ℝ) : 0 ≤ deriv quinticStep y := by
  rw [deriv_quinticStep]; split_ifs <;> positivity

/-- Global $C^1$ regularity of `quinticStep`. -/
theorem contDiff_quinticStep : ContDiff ℝ 1 quinticStep := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun y ↦ (hasDerivAt_quinticStep y).differentiableAt, ?_⟩
  rw [funext deriv_quinticStep]
  refine continuous_if_le continuous_abs continuous_const
    ((continuous_const.sub (continuous_pow 2)).pow 2).continuousOn continuousOn_const ?_
  intro y hy
  have hsq : y ^ 2 = 1 := by rw [← sq_abs, hy, one_pow]
  rw [hsq]; norm_num

/-- Global monotonicity of `quinticStep`. -/
theorem monotone_quinticStep : Monotone quinticStep :=
  monotone_of_deriv_nonneg (fun y ↦ (hasDerivAt_quinticStep y).differentiableAt)
    deriv_quinticStep_nonneg

/-- Enclosure `quinticStep y ∈ [-8/15, 8/15]` for all `y : ℝ`. -/
theorem quinticStep_mem_Icc (y : ℝ) : quinticStep y ∈ Icc (-(8 / 15 : ℝ)) (8 / 15) := by
  refine ⟨?_, ?_⟩
  · rcases le_or_gt y (-1) with hy | hy
    · rw [quinticStep_of_le_neg_one hy]
    · exact (quinticStep_of_le_neg_one le_rfl).symm.trans_le (monotone_quinticStep hy.le)
  · rcases le_or_gt 1 y with hy | hy
    · rw [quinticStep_of_one_le hy]
    · exact (monotone_quinticStep hy.le).trans_eq (quinticStep_of_one_le le_rfl)

/-- Uniform amplitude bound `|quinticStep y| ≤ 8 / 15`. -/
theorem abs_quinticStep_le (y : ℝ) : |quinticStep y| ≤ 8 / 15 :=
  abs_le.mpr (quinticStep_mem_Icc y)

/-- Uniform derivative bound `|deriv quinticStep y| ≤ 1`. -/
theorem abs_deriv_quinticStep_le (y : ℝ) : |deriv quinticStep y| ≤ 1 := by
  rw [abs_of_nonneg (deriv_quinticStep_nonneg y), deriv_quinticStep]
  split_ifs with hy
  · have hsq_le : y ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg y]
    nlinarith [sq_nonneg y]
  · norm_num

/-- `quinticStep` belongs to $C^1_b(\mathbb{R})$. -/
theorem isBoundedC1Real_quinticStep : IsBoundedC1Real quinticStep :=
  isBoundedC1Real_iff.mpr ⟨contDiff_quinticStep, 1, zero_le_one, fun y ↦
    ⟨(abs_quinticStep_le y).trans (by norm_num), abs_deriv_quinticStep_le y⟩⟩

/-- Exact $L^\infty(\mathbb{R})$ norm `linfRealNorm quinticStep = 8 / 15`. -/
theorem linfRealNorm_quinticStep : linfRealNorm quinticStep = 8 / 15 := by
  rw [linfRealNorm_def]
  refine le_antisymm (csSup_le (range_nonempty _) ?_) ?_
  · rintro _ ⟨y, rfl⟩; exact abs_quinticStep_le y
  · have h1 : |(quinticStep 1)| = 8 / 15 := by rw [quinticStep_of_one_le le_rfl]; norm_num
    exact h1 ▸ le_csSup isBoundedC1Real_quinticStep.bddAbove_range_abs (mem_range_self 1)

/-- Scaled and translated quintic transition profile $c \, H(L (x - x_0))$. -/
def scaledQuinticStep (c L x₀ x : ℝ) : ℝ := c * quinticStep (L * (x - x₀))

/-- Defining equation for `scaledQuinticStep`. -/
theorem scaledQuinticStep_def (c L x₀ x : ℝ) :
    scaledQuinticStep c L x₀ x = c * quinticStep (L * (x - x₀)) := by rfl

@[simp, grind =]
theorem scaledQuinticStep_self (c L x₀ : ℝ) : scaledQuinticStep c L x₀ x₀ = 0 := by
  simp [scaledQuinticStep_def]

/-- Global $C^1$ regularity of `scaledQuinticStep c L x₀`. -/
theorem contDiff_scaledQuinticStep (c L x₀ : ℝ) : ContDiff ℝ 1 (scaledQuinticStep c L x₀) :=
  contDiff_const.mul (contDiff_quinticStep.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const)))

/-- `HasDerivAt` formula for `scaledQuinticStep c L x₀`. -/
theorem hasDerivAt_scaledQuinticStep (c L x₀ x : ℝ) :
    HasDerivAt (scaledQuinticStep c L x₀) (c * L * deriv quinticStep (L * (x - x₀))) x := by
  have hin : HasDerivAt (fun z : ℝ ↦ L * (z - x₀)) L x := by
    simpa using ((hasDerivAt_id x).sub_const x₀).const_mul L
  have hd := (((hasDerivAt_quinticStep (L * (x - x₀))).comp x hin).const_mul c)
  rw [← deriv_quinticStep] at hd
  exact hd.congr_deriv (by ring)

/-- Exact `deriv` formula for `scaledQuinticStep c L x₀`. -/
theorem deriv_scaledQuinticStep (c L x₀ x : ℝ) :
    deriv (scaledQuinticStep c L x₀) x = c * L * deriv quinticStep (L * (x - x₀)) :=
  (hasDerivAt_scaledQuinticStep c L x₀ x).deriv

@[simp, grind =]
theorem deriv_scaledQuinticStep_self (c L x₀ : ℝ) :
    deriv (scaledQuinticStep c L x₀) x₀ = c * L := by
  simp [deriv_scaledQuinticStep]

/-- Pointwise amplitude bound `|scaledQuinticStep c L x₀ x| ≤ |c| * (8 / 15)`, independent of
`L` and `x₀`. -/
theorem abs_scaledQuinticStep_le (c L x₀ x : ℝ) :
    |scaledQuinticStep c L x₀ x| ≤ |c| * (8 / 15) := by
  rw [scaledQuinticStep_def, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_quinticStep_le _) (abs_nonneg c)

/-- Pointwise derivative bound `|deriv (scaledQuinticStep c L x₀) x| ≤ |c| * |L|`. -/
theorem abs_deriv_scaledQuinticStep_le (c L x₀ x : ℝ) :
    |deriv (scaledQuinticStep c L x₀) x| ≤ |c| * |L| := by
  rw [deriv_scaledQuinticStep, abs_mul, abs_mul]
  exact (mul_le_mul_of_nonneg_left (abs_deriv_quinticStep_le _) (by positivity)).trans_eq
    (mul_one _)

/-- `scaledQuinticStep c L x₀` belongs to $C^1_b(\mathbb{R})$. -/
theorem isBoundedC1Real_scaledQuinticStep (c L x₀ : ℝ) :
    IsBoundedC1Real (scaledQuinticStep c L x₀) :=
  isBoundedC1Real_iff.mpr ⟨contDiff_scaledQuinticStep c L x₀, max (|c| * (8 / 15)) (|c| * |L|),
    by positivity, fun x ↦
      ⟨(abs_scaledQuinticStep_le c L x₀ x).trans (le_max_left _ _),
        (abs_deriv_scaledQuinticStep_le c L x₀ x).trans (le_max_right _ _)⟩⟩

/-- Uniform $L^\infty(\mathbb{R})$ bound
`linfRealNorm (scaledQuinticStep c L x₀) ≤ |c| * (8 / 15)` independent of `L`. -/
theorem linfRealNorm_scaledQuinticStep_le (c L x₀ : ℝ) :
    linfRealNorm (scaledQuinticStep c L x₀) ≤ |c| * (8 / 15) := by
  rw [linfRealNorm_def]
  refine csSup_le (range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  exact abs_scaledQuinticStep_le c L x₀ x

/-- Nonpositivity of `scaledQuinticStep c L x₀ x` for `c ≤ 0`, `0 ≤ L`, and `x₀ ≤ x`. -/
theorem scaledQuinticStep_nonpos_of_nonpos {c L x₀ x : ℝ} (hc : c ≤ 0) (hL : 0 ≤ L)
    (hx : x₀ ≤ x) : scaledQuinticStep c L x₀ x ≤ 0 := by
  rw [scaledQuinticStep_def]
  have hq : 0 ≤ quinticStep (L * (x - x₀)) := by
    rw [← quinticStep_zero]
    exact monotone_quinticStep (mul_nonneg hL (sub_nonneg.mpr hx))
  exact mul_nonpos_of_nonpos_of_nonneg hc hq

/-- Nonpositivity of `deriv (scaledQuinticStep c L x₀) x` when `c ≤ 0` and `0 ≤ L`. -/
theorem deriv_scaledQuinticStep_nonpos_of_nonpos {c L : ℝ} (hc : c ≤ 0) (hL : 0 ≤ L)
    (x₀ x : ℝ) : deriv (scaledQuinticStep c L x₀) x ≤ 0 := by
  rw [deriv_scaledQuinticStep]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc hL)
    (deriv_quinticStep_nonneg _)

/-- Vanishing of `deriv (scaledQuinticStep c L x₀) x` outside `(x₀ - |L|⁻¹, x₀ + |L|⁻¹)`. -/
theorem deriv_scaledQuinticStep_eq_zero_of_inv_le_abs {c L x₀ x : ℝ} (hL : L ≠ 0)
    (hx : |L|⁻¹ ≤ |x - x₀|) : deriv (scaledQuinticStep c L x₀) x = 0 := by
  have hL_pos : 0 < |L| := abs_pos.mpr hL
  have h1 : 1 ≤ |L * (x - x₀)| := by
    rw [abs_mul]
    exact (mul_inv_cancel₀ hL_pos.ne').symm.trans_le (mul_le_mul_of_nonneg_left hx hL_pos.le)
  rw [deriv_scaledQuinticStep, deriv_quinticStep_of_one_le_abs h1, mul_zero]

/-- Support enclosure of `deriv (scaledQuinticStep c L x₀)` inside `[x₀ - |L|⁻¹, x₀ + |L|⁻¹]`. -/
theorem support_deriv_scaledQuinticStep_subset {c L x₀ : ℝ} (hL : L ≠ 0) :
    Function.support (deriv (scaledQuinticStep c L x₀)) ⊆ Icc (x₀ - |L|⁻¹) (x₀ + |L|⁻¹) := by
  intro x hx
  rw [Function.mem_support] at hx
  have hlt : |x - x₀| < |L|⁻¹ := by
    by_contra hge
    exact hx (deriv_scaledQuinticStep_eq_zero_of_inv_le_abs hL (not_lt.mp hge))
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hlt
  exact ⟨by linarith, by linarith⟩

/-- Support enclosure of `deriv (scaledQuinticStep c L x₀)` inside `[x₀ - L⁻¹, x₀ + L⁻¹]` for
`0 < L`. -/
theorem support_deriv_scaledQuinticStep_subset_of_pos {c L x₀ : ℝ} (hL : 0 < L) :
    Function.support (deriv (scaledQuinticStep c L x₀)) ⊆ Icc (x₀ - L⁻¹) (x₀ + L⁻¹) := by
  simpa [abs_of_pos hL] using support_deriv_scaledQuinticStep_subset (c := c) (x₀ := x₀) hL.ne'

/-- Smooth compactly supported bump profile on $[-2, -1/2]$:
$(x + 2)^2 (x + 1/2)^2 (x + 1)$ on $[-2, -1/2]$ and $0$ elsewhere. -/
def quarticBump (x : ℝ) : ℝ :=
  if x ∈ Icc (-2 : ℝ) (-1 / 2) then (x + 2) ^ 2 * (x + 1 / 2) ^ 2 * (x + 1) else 0

/-- Defining equation for `quarticBump`. -/
theorem quarticBump_def (x : ℝ) :
    quarticBump x =
      if x ∈ Icc (-2 : ℝ) (-1 / 2) then (x + 2) ^ 2 * (x + 1 / 2) ^ 2 * (x + 1) else 0 := by rfl

/-- Polynomial formula for `quarticBump` on `[-2, -1/2]`. -/
theorem quarticBump_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (-2 : ℝ) (-1 / 2)) :
    quarticBump x = (x + 2) ^ 2 * (x + 1 / 2) ^ 2 * (x + 1) := by
  rw [quarticBump_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- Vanishing of `quarticBump` outside `(-2, -1/2)`. -/
theorem quarticBump_eq_zero_of_notMem_Ioo {x : ℝ} (hx : x ∉ Ioo (-2 : ℝ) (-1 / 2)) :
    quarticBump x = 0 := by
  rw [quarticBump_def]
  split_ifs with hmem
  · rcases eq_or_lt_of_le hmem.1 with rfl | hgt
    · norm_num
    · rcases eq_or_lt_of_le hmem.2 with rfl | hlt
      · norm_num
      · exact absurd ⟨hgt, hlt⟩ hx
  · rfl

/-- Vanishing of `quarticBump x` for `x ≤ -2`. -/
theorem quarticBump_eq_zero_of_le_neg_two {x : ℝ} (hx : x ≤ -2) : quarticBump x = 0 :=
  quarticBump_eq_zero_of_notMem_Ioo fun h ↦ by linarith [h.1]

/-- Vanishing of `quarticBump x` for `-1 / 2 ≤ x`. -/
theorem quarticBump_eq_zero_of_neg_half_le {x : ℝ} (hx : -1 / 2 ≤ x) : quarticBump x = 0 :=
  quarticBump_eq_zero_of_notMem_Ioo fun h ↦ by linarith [h.2]

@[simp, grind =]
theorem quarticBump_neg_one : quarticBump (-1) = 0 := by
  rw [quarticBump_of_mem_Icc (by constructor <;> norm_num)]; norm_num

private lemma hasDerivAt_quarticBumpPoly (x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ (z + 2) ^ 2 * (z + 1 / 2) ^ 2 * (z + 1))
      (2 * (x + 2) * (x + 1 / 2) ^ 2 * (x + 1) +
        (x + 2) ^ 2 * (2 * (x + 1 / 2)) * (x + 1) +
        (x + 2) ^ 2 * (x + 1 / 2) ^ 2) x := by
  have hd := ((((hasDerivAt_id' x).add_const (2 : ℝ)).pow 2).mul
    (((hasDerivAt_id' x).add_const (1 / 2 : ℝ)).pow 2)).mul
    ((hasDerivAt_id' x).add_const (1 : ℝ))
  exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (by dsimp; ring)

/-- Exact `HasDerivAt` formula for `quarticBump` across $\mathbb{R}$. -/
theorem hasDerivAt_quarticBump (x : ℝ) :
    HasDerivAt quarticBump
      (if x ∈ Icc (-2 : ℝ) (-1 / 2) then
        2 * (x + 2) * (x + 1 / 2) ^ 2 * (x + 1) +
          (x + 2) ^ 2 * (2 * (x + 1 / 2)) * (x + 1) +
          (x + 2) ^ 2 * (x + 1 / 2) ^ 2
      else 0) x := by
  rcases lt_trichotomy x (-2) with hlt | rfl | hgt
  · have hnot : x ∉ Icc (-2 : ℝ) (-1 / 2) := fun h ↦ by linarith [h.1]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hlt)
        fun z hz ↦ quarticBump_eq_zero_of_le_neg_two hz.le)
  · have hmem : (-2 : ℝ) ∈ Icc (-2 : ℝ) (-1 / 2) := by constructor <;> norm_num
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
    have hzero : 2 * ((-2 : ℝ) + 2) * ((-2 : ℝ) + 1 / 2) ^ 2 * ((-2 : ℝ) + 1) +
        ((-2 : ℝ) + 2) ^ 2 * (2 * ((-2 : ℝ) + 1 / 2)) * ((-2 : ℝ) + 1) +
        ((-2 : ℝ) + 2) ^ 2 * ((-2 : ℝ) + 1 / 2) ^ 2 = 0 := by norm_num
    rw [hzero, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (-2 : ℝ))]
    refine HasDerivWithinAt.union ?_ ?_
    · exact ((hasDerivAt_const (-2 : ℝ) (0 : ℝ)).hasDerivWithinAt).congr
        (fun z hz ↦ quarticBump_eq_zero_of_le_neg_two hz)
        (quarticBump_eq_zero_of_le_neg_two le_rfl)
    · have hd := (hasDerivAt_quarticBumpPoly (-2)).hasDerivWithinAt (s := Ici (-2))
      rw [hzero] at hd
      refine hd.congr_of_eventuallyEq ?_ (by rw [quarticBump_of_mem_Icc hmem])
      exact Filter.eventually_of_mem (mem_nhdsWithin.mpr ⟨Iio (-1 / 2), isOpen_Iio, by norm_num,
        fun z hz ↦ hz⟩) fun z hz ↦ quarticBump_of_mem_Icc ⟨hz.2, hz.1.le⟩
  · rcases lt_trichotomy x (-1 / 2) with hlt2 | rfl | hgt2
    · have hmem : x ∈ Icc (-2 : ℝ) (-1 / 2) := ⟨hgt.le, hlt2.le⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
      exact (hasDerivAt_quarticBumpPoly x).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hgt hlt2)
          fun z hz ↦ quarticBump_of_mem_Icc ⟨hz.1.le, hz.2.le⟩)
    · have hmem : (-1 / 2 : ℝ) ∈ Icc (-2 : ℝ) (-1 / 2) := by constructor <;> norm_num
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
      have hzero : 2 * ((-1 / 2 : ℝ) + 2) * ((-1 / 2 : ℝ) + 1 / 2) ^ 2 * ((-1 / 2 : ℝ) + 1) +
          ((-1 / 2 : ℝ) + 2) ^ 2 * (2 * ((-1 / 2 : ℝ) + 1 / 2)) * ((-1 / 2 : ℝ) + 1) +
          ((-1 / 2 : ℝ) + 2) ^ 2 * ((-1 / 2 : ℝ) + 1 / 2) ^ 2 = 0 := by norm_num
      rw [hzero, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (-1 / 2 : ℝ))]
      refine HasDerivWithinAt.union ?_ ?_
      · have hd := (hasDerivAt_quarticBumpPoly (-1 / 2)).hasDerivWithinAt (s := Iic (-1 / 2))
        rw [hzero] at hd
        refine hd.congr_of_eventuallyEq ?_ (by rw [quarticBump_of_mem_Icc hmem])
        exact Filter.eventually_of_mem (mem_nhdsWithin.mpr ⟨Ioi (-2), isOpen_Ioi, by norm_num,
          fun z hz ↦ hz⟩) fun z hz ↦ quarticBump_of_mem_Icc ⟨hz.1.le, hz.2⟩
      · exact ((hasDerivAt_const (-1 / 2 : ℝ) (0 : ℝ)).hasDerivWithinAt).congr
          (fun z hz ↦ quarticBump_eq_zero_of_neg_half_le hz)
          (quarticBump_eq_zero_of_neg_half_le le_rfl)
    · have hnot : x ∉ Icc (-2 : ℝ) (-1 / 2) := fun h ↦ by linarith [h.2]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hgt2)
          fun z hz ↦ quarticBump_eq_zero_of_neg_half_le hz.le)

/-- Pointwise `deriv` formula for `quarticBump`. -/
theorem deriv_quarticBump (x : ℝ) :
    deriv quarticBump x =
      if x ∈ Icc (-2 : ℝ) (-1 / 2) then
        2 * (x + 2) * (x + 1 / 2) ^ 2 * (x + 1) +
          (x + 2) ^ 2 * (2 * (x + 1 / 2)) * (x + 1) +
          (x + 2) ^ 2 * (x + 1 / 2) ^ 2
      else 0 :=
  (hasDerivAt_quarticBump x).deriv

/-- Vanishing of `deriv quarticBump` outside `(-2, -1/2)`. -/
theorem deriv_quarticBump_eq_zero_of_notMem_Ioo {x : ℝ} (hx : x ∉ Ioo (-2 : ℝ) (-1 / 2)) :
    deriv quarticBump x = 0 := by
  rw [deriv_quarticBump]
  split_ifs with hmem
  · rcases eq_or_lt_of_le hmem.1 with rfl | hgt
    · norm_num
    · rcases eq_or_lt_of_le hmem.2 with rfl | hlt
      · norm_num
      · exact absurd ⟨hgt, hlt⟩ hx
  · rfl

/-- Vanishing of `deriv quarticBump x` for `x ≤ -2`. -/
theorem deriv_quarticBump_eq_zero_of_le_neg_two {x : ℝ} (hx : x ≤ -2) : deriv quarticBump x = 0 :=
  deriv_quarticBump_eq_zero_of_notMem_Ioo fun h ↦ by linarith [h.1]

/-- Vanishing of `deriv quarticBump x` for `-1 / 2 ≤ x`. -/
theorem deriv_quarticBump_eq_zero_of_neg_half_le {x : ℝ} (hx : -1 / 2 ≤ x) :
    deriv quarticBump x = 0 :=
  deriv_quarticBump_eq_zero_of_notMem_Ioo fun h ↦ by linarith [h.2]

@[simp, grind =]
theorem deriv_quarticBump_neg_one : deriv quarticBump (-1) = 1 / 4 := by
  rw [deriv_quarticBump, ite_eq_left_iff.mpr fun h ↦ absurd (by constructor <;> norm_num) h]
  norm_num

/-- Global $C^1$ regularity of `quarticBump`. -/
theorem contDiff_quarticBump : ContDiff ℝ 1 quarticBump := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_quarticBump x).differentiableAt, ?_⟩
  let P' : ℝ → ℝ := fun x ↦
    2 * (x + 2) * (x + 1 / 2) ^ 2 * (x + 1) +
      (x + 2) ^ 2 * (2 * (x + 1 / 2)) * (x + 1) +
      (x + 2) ^ 2 * (x + 1 / 2) ^ 2
  have hP'_cont : Continuous P' := by fun_prop
  have heq : deriv quarticBump = fun x ↦
      if -2 ≤ x then (if x ≤ -1 / 2 then P' x else 0) else 0 := by
    ext x; rw [deriv_quarticBump]
    by_cases h1 : -2 ≤ x <;> by_cases h2 : x ≤ -1 / 2 <;> simp [mem_Icc, h1, h2, P']
  rw [heq]
  have hinner : Continuous (fun x : ℝ ↦ if x ≤ -1 / 2 then P' x else 0) :=
    continuous_if_le continuous_id continuous_const hP'_cont.continuousOn continuousOn_const
      fun x hx ↦ by subst hx; norm_num [P']
  exact continuous_if_le continuous_const continuous_id hinner.continuousOn continuousOn_const
    fun x hx ↦ by subst hx; norm_num [P']

/-- `quarticBump` belongs to $C^1_b(\mathbb{R})$. -/
theorem isBoundedC1Real_quarticBump : IsBoundedC1Real quarticBump := by
  refine isBoundedC1Real_iff.mpr ⟨contDiff_quarticBump, 20, by norm_num, fun x ↦ ?_⟩
  by_cases hmem : x ∈ Icc (-2 : ℝ) (-1 / 2)
  · obtain ⟨hlo, hhi⟩ := hmem
    have hb1 : |x + 2| ≤ 3 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hb2 : |x + 1 / 2| ≤ 3 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hb3 : |x + 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hsq1 : (x + 2) ^ 2 ≤ 9 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg (x + 2)]
    have hsq2 : (x + 1 / 2) ^ 2 ≤ 9 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg (x + 1 / 2)]
    have hsq12 : (x + 2) ^ 2 * (x + 1 / 2) ^ 2 ≤ 81 / 16 :=
      (mul_le_mul hsq1 hsq2 (sq_nonneg _) (by norm_num)).trans_eq (by norm_num)
    refine ⟨?_, ?_⟩
    · rw [quarticBump_of_mem_Icc ⟨hlo, hhi⟩, abs_mul, abs_mul,
        abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
      nlinarith [abs_nonneg (x + 1)]
    · rw [deriv_quarticBump, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hlo, hhi⟩ h]
      have ht1 : |2 * (x + 2) * (x + 1 / 2) ^ 2 * (x + 1)| ≤ 27 / 4 := by
        rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg (sq_nonneg (x + 1 / 2))]
        have hp : 2 * |x + 2| * (x + 1 / 2) ^ 2 ≤ 27 / 4 := by
          nlinarith [abs_nonneg (x + 2), sq_nonneg (x + 1 / 2)]
        nlinarith [abs_nonneg (x + 1), mul_nonneg (mul_nonneg zero_le_two (abs_nonneg (x + 2)))
          (sq_nonneg (x + 1 / 2))]
      have ht2 : |(x + 2) ^ 2 * (2 * (x + 1 / 2)) * (x + 1)| ≤ 27 / 4 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (x + 2)), abs_mul, abs_two]
        have hp : (x + 2) ^ 2 * (2 * |x + 1 / 2|) ≤ 27 / 4 := by
          nlinarith [sq_nonneg (x + 2), abs_nonneg (x + 1 / 2)]
        nlinarith [abs_nonneg (x + 1),
          mul_nonneg (sq_nonneg (x + 2)) (mul_nonneg zero_le_two (abs_nonneg (x + 1 / 2)))]
      have ht3 : |(x + 2) ^ 2 * (x + 1 / 2) ^ 2| ≤ 81 / 16 := by
        rwa [abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      have htri := (abs_add_le
        (2 * (x + 2) * (x + 1 / 2) ^ 2 * (x + 1) + (x + 2) ^ 2 * (2 * (x + 1 / 2)) * (x + 1))
        ((x + 2) ^ 2 * (x + 1 / 2) ^ 2)).trans (add_le_add (abs_add_le _ _) le_rfl)
      linarith
  · have hno : x ∉ Ioo (-2 : ℝ) (-1 / 2) := fun h ↦ hmem ⟨h.1.le, h.2.le⟩
    rw [quarticBump_eq_zero_of_notMem_Ioo hno, deriv_quarticBump_eq_zero_of_notMem_Ioo hno,
      abs_zero]
    constructor <;> norm_num

/-- Quantitative smallness `|quarticBump x| ≤ 1 / 32` near `x = -1` (`|x + 1| ≤ 1 / 16`). -/
theorem abs_quarticBump_le_of_abs_add_one_le {x : ℝ} (hx : |x + 1| ≤ 1 / 16) :
    |quarticBump x| ≤ 1 / 32 := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hx
  have hmem : x ∈ Icc (-2 : ℝ) (-1 / 2) := ⟨by linarith, by linarith⟩
  rw [quarticBump_of_mem_Icc hmem, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (sq_nonneg _)]
  have hs1 : (x + 2) ^ 2 ≤ (17 / 16 : ℝ) ^ 2 := by nlinarith
  have hs2 : (x + 1 / 2) ^ 2 ≤ (9 / 16 : ℝ) ^ 2 := by nlinarith
  have hs12 : (x + 2) ^ 2 * (x + 1 / 2) ^ 2 ≤ (17 / 16 : ℝ) ^ 2 * (9 / 16 : ℝ) ^ 2 :=
    mul_le_mul hs1 hs2 (sq_nonneg _) (by norm_num)
  nlinarith [abs_nonneg (x + 1)]

/-- Quantitative positive slope `1 / 8 ≤ deriv quarticBump x` for `|x + 1| ≤ 1 / 16`. -/
theorem one_eighth_le_deriv_quarticBump_of_abs_add_one_le {x : ℝ} (hx : |x + 1| ≤ 1 / 16) :
    1 / 8 ≤ deriv quarticBump x := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hx
  have hmem : x ∈ Icc (-2 : ℝ) (-1 / 2) := ⟨by linarith, by linarith⟩
  rw [deriv_quarticBump, ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
  set h : ℝ := x + 1
  have hx_eq : x = h - 1 := by dsimp [h]; ring
  have hpoly : 2 * (x + 2) * (x + 1 / 2) ^ 2 * (x + 1) +
      (x + 2) ^ 2 * (2 * (x + 1 / 2)) * (x + 1) + (x + 2) ^ 2 * (x + 1 / 2) ^ 2 =
      1 / 4 - h - (9 / 4) * h ^ 2 + 4 * h ^ 3 + 5 * h ^ 4 := by rw [hx_eq]; ring
  rw [hpoly]
  have hh2 : h ^ 2 ≤ 1 / 256 := by nlinarith
  have hh3 : -1 / 4096 ≤ h ^ 3 := by nlinarith [sq_nonneg h]
  have hh4 : 0 ≤ h ^ 4 := by positivity
  linarith

end SmoothTestProfiles

/-! ### 2. Inviscid Riemann Conservation, Vacuum-Separation Upgrade, and State Bounds -/

section InviscidConservationAndUpgrade

private lemma dampingFactorMinus_zero_damping (γ : ℝ) (u : ℝ → ℝ → ℝ) (τ t x : ℝ) :
    dampingFactorMinus γ 0 u τ t x = 1 := by
  simp [dampingFactorMinus_def]

private lemma dampingFactorPlus_zero_damping (γ : ℝ) (u : ℝ → ℝ → ℝ) (τ t x : ℝ) :
    dampingFactorPlus γ 0 u τ t x = 1 := by
  simp [dampingFactorPlus_def]

/-- Exact transport of the backward Riemann invariant `riemannR` along `charCurveMinus` when
`a = 0` (`1 < γ`). -/
theorem riemannR_inviscid_eq {γ T t : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (hγ : 1 < γ)
    (hsol : IsSeparatedVacuumEulerSolOn γ 0 u₀ v₀ T u v) (ht : t ∈ Icc 0 T) (x : ℝ) :
    riemannR γ (u t x) (v t x) =
      riemannR γ (u₀ (charCurveMinus γ u t x 0)) (v₀ (charCurveMinus γ u t x 0)) := by
  have h := dampingFactorMinus_mul_riemannR_of_boundedC1 hγ hsol
    isSeparatedDampingBound_zero.boundedC1HalfSpace ht x
  simpa [dampingFactorMinus_zero_damping] using h

/-- Exact transport of the forward Riemann invariant `riemannS` along `charCurvePlus` when
`a = 0` (`1 < γ`). -/
theorem riemannS_inviscid_eq {γ T t : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (hγ : 1 < γ)
    (hsol : IsSeparatedVacuumEulerSolOn γ 0 u₀ v₀ T u v) (ht : t ∈ Icc 0 T) (x : ℝ) :
    riemannS γ (u t x) (v t x) =
      riemannS γ (u₀ (charCurvePlus γ u t x 0)) (v₀ (charCurvePlus γ u t x 0)) := by
  have h := dampingFactorPlus_mul_riemannS_of_boundedC1 hγ hsol
    isSeparatedDampingBound_zero.boundedC1HalfSpace ht x
  simpa [dampingFactorPlus_zero_damping] using h

/-- Exact transport of `riemannR` at $\gamma = 3$, $a = 0$. -/
theorem riemannR_three_zero_eq {T t : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn 3 0 u₀ v₀ T u v) (ht : t ∈ Icc 0 T) (x : ℝ) :
    riemannR 3 (u t x) (v t x) =
      riemannR 3 (u₀ (charCurveMinus 3 u t x 0)) (v₀ (charCurveMinus 3 u t x 0)) :=
  riemannR_inviscid_eq (by norm_num) hsol ht x

/-- Exact transport of `riemannS` at $\gamma = 3$, $a = 0$. -/
theorem riemannS_three_zero_eq {T t : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn 3 0 u₀ v₀ T u v) (ht : t ∈ Icc 0 T) (x : ℝ) :
    riemannS 3 (u t x) (v t x) =
      riemannS 3 (u₀ (charCurvePlus 3 u t x 0)) (v₀ (charCurvePlus 3 u t x 0)) :=
  riemannS_inviscid_eq (by norm_num) hsol ht x

/-- Upgrade from `IsClassicalEulerDampedSolOn` to `IsSeparatedVacuumEulerSolOn` under a uniform
positive lower bound on $u$. -/
theorem isSeparatedVacuumEulerSolOn_of_lower_bound {γ T : ℝ} {a : ℝ → ℝ → ℝ} {u₀ v₀ : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} (hcl : IsClassicalEulerDampedSolOn γ a u₀ v₀ T u v)
    (hlo : ∃ δ₀ > 0, ∀ t ∈ Icc 0 T, ∀ x : ℝ, δ₀ ≤ u t x) :
    IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v :=
  isSeparatedVacuumEulerSolOn_iff.mpr ⟨hcl, hlo⟩

/-- Bootstrap upgrade from `IsClassicalEulerDampedSolOn` to `IsSeparatedVacuumEulerSolOn` in the
inviscid (`a = 0`) regime whenever the initial Riemann invariants satisfy
$\frac{\gamma - 1}{4}(B_r + B_s) < 1$ (no a priori lower bound on $u(t, x)$ assumed). -/
theorem isSeparatedVacuumEulerSolOn_of_inviscid_riemann_bounds {γ T Br Bs : ℝ} {u₀ v₀ : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} (hγ : 1 < γ) (hcl : IsClassicalEulerDampedSolOn γ 0 u₀ v₀ T u v)
    (hr₀ : ∀ x : ℝ, |riemannR γ (u₀ x) (v₀ x)| ≤ Br)
    (hs₀ : ∀ x : ℝ, |riemannS γ (u₀ x) (v₀ x)| ≤ Bs)
    (hsum : (γ - 1) / 4 * (Br + Bs) < 1) :
    IsSeparatedVacuumEulerSolOn γ 0 u₀ v₀ T u v := by
  have hBr_nn : 0 ≤ Br := (abs_nonneg _).trans (hr₀ 0)
  have hBs_nn : 0 ≤ Bs := (abs_nonneg _).trans (hs₀ 0)
  let Z : ℝ := 1 + (γ - 1) / 4 * (Br + Bs)
  have hZ_pos : 0 < Z := by dsimp [Z]; positivity
  let δ : ℝ := Z ^ (-2 / (γ - 1))
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hZ_pos _
  have hpoint_lo : ∀ r s u_val v_val : ℝ, 0 < u_val → riemannR γ u_val v_val = r →
      riemannS γ u_val v_val = s → |r| ≤ Br → |s| ≤ Bs → δ ≤ u_val := by
    intro r s u_val v_val hu_pos hr_eq hs_eq hr_b hs_b
    rw [← specificVolumeOfRiemann_riemann hγ hu_pos v_val, hr_eq, hs_eq,
      specificVolumeOfRiemann_def]
    have hsr_hi : 1 + (γ - 1) / 4 * (s - r) ≤ Z := by
      dsimp [Z]
      have hsub_le : s - r ≤ Br + Bs := by linarith [(abs_le.mp hr_b).1, (abs_le.mp hs_b).2]
      exact add_le_add_right
        (mul_le_mul_of_nonneg_left hsub_le
          (div_nonneg (sub_pos.mpr hγ).le (by norm_num : (0 : ℝ) ≤ 4))) 1
    have hsr_pos : 0 < 1 + (γ - 1) / 4 * (s - r) := by
      have hsub_lo : -(Br + Bs) ≤ s - r := by linarith [(abs_le.mp hr_b).2, (abs_le.mp hs_b).1]
      have hmul : -((γ - 1) / 4 * (Br + Bs)) ≤ (γ - 1) / 4 * (s - r) := by
        linarith [mul_le_mul_of_nonneg_left hsub_lo
          (div_nonneg (sub_pos.mpr hγ).le (by norm_num : (0 : ℝ) ≤ 4))]
      linarith
    exact Real.rpow_le_rpow_of_nonpos hsr_pos hsr_hi
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (sub_pos.mpr hγ).le)
  have hu₀_lo : ∀ x : ℝ, δ ≤ u 0 x := fun x ↦ by
    have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hcl.nonneg⟩
    exact hpoint_lo _ _ (u 0 x) (v 0 x) (hcl.u_pos h0 x) rfl rfl
      (by simpa [hcl.init_u x, hcl.init_v x] using hr₀ x)
      (by simpa [hcl.init_u x, hcl.init_v x] using hs₀ x)
  rcases eq_or_lt_of_le hcl.nonneg with rfl | hT_pos
  · refine isSeparatedVacuumEulerSolOn_iff.mpr ⟨hcl, δ, hδ_pos, fun t ht x ↦ ?_⟩
    obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    exact hu₀_lo x
  obtain ⟨M, hM0, hM⟩ := hcl.exists_bound
  have hulip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ∀ x : ℝ, |u t₂ x - u t₁ x| ≤ M * |t₂ - t₁| := by
    intro t₁ ht₁ t₂ ht₂ x
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ hτ ↦ hcl.hasDerivWithinAt_u_time hT_pos hτ x)
      (fun τ hτ ↦ by simpa [Real.norm_eq_abs] using (hM τ hτ x).2.2.1)
      (convex_Icc 0 T) ht₁ ht₂
    simpa [Real.norm_eq_abs] using hmvt
  let Δ : ℝ := δ / (2 * (M + 1))
  have hΔ_pos : 0 < Δ := div_pos hδ_pos (by positivity)
  have hstep : ∀ k : ℕ, ∀ t ∈ Icc 0 (min T (k * Δ)), ∀ x : ℝ, δ ≤ u t x := by
    intro k
    induction k with
    | zero =>
      intro t ht x
      have ht0 : t = 0 := le_antisymm (ht.2.trans (by simp [hcl.nonneg])) ht.1
      subst ht0; exact hu₀_lo x
    | succ k ih =>
      let t₁ : ℝ := min T (k * Δ)
      let t₂ : ℝ := min T ((k + 1 : ℕ) * Δ)
      have ht₁_nn : 0 ≤ t₁ := le_min hcl.nonneg (by positivity)
      have ht₂_nn : 0 ≤ t₂ := le_min hcl.nonneg (by positivity)
      have ht₂_le_add : t₂ ≤ t₁ + Δ := by
        rcases le_total T (k * Δ) with hTk | hTk
        · have h1 : t₁ = T := min_eq_left hTk
          have h2 : t₂ = T := min_eq_left (hTk.trans (by push_cast; linarith))
          linarith
        · rw [show t₁ = k * Δ from min_eq_right hTk]
          exact (min_le_right T _).trans_eq (by push_cast; ring)
      have hhalf : ∀ t ∈ Icc 0 t₂, ∀ x : ℝ, δ / 2 ≤ u t x := by
        intro t ht x
        rcases le_or_gt t t₁ with hle | hgt
        · linarith [ih t ⟨ht.1, hle⟩ x]
        · have ht₁_mem : t₁ ∈ Icc 0 T := ⟨ht₁_nn, min_le_left _ _⟩
          have ht_mem : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
          have hdiff := hulip t₁ ht₁_mem t ht_mem x
          rw [abs_of_nonneg (sub_nonneg.mpr hgt.le)] at hdiff
          have hMΔ : M * (t - t₁) ≤ δ / 2 := by
            calc M * (t - t₁)
              _ ≤ M * Δ := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hM0
              _ ≤ (M + 1) * Δ := mul_le_mul_of_nonneg_right (by linarith) hΔ_pos.le
              _ = δ / 2 := by dsimp [Δ]; field_simp [show M + 1 ≠ 0 by positivity]
          have hlo₁ : δ ≤ u t₁ x := ih t₁ ⟨ht₁_nn, le_rfl⟩ x
          linarith [(abs_le.mp hdiff).1]
      have hsep_t₂ : IsSeparatedVacuumEulerSolOn γ 0 u₀ v₀ t₂ u v :=
        isSeparatedVacuumEulerSolOn_iff.mpr
          ⟨hcl.mono ht₂_nn (min_le_left _ _), δ / 2, half_pos hδ_pos, hhalf⟩
      intro t ht x
      exact hpoint_lo _ _ (u t x) (v t x)
        (hcl.u_pos ⟨ht.1, ht.2.trans (min_le_left _ _)⟩ x)
        (riemannR_inviscid_eq hγ hsep_t₂ ht x) (riemannS_inviscid_eq hγ hsep_t₂ ht x)
        (hr₀ _) (hs₀ _)
  let N : ℕ := ⌈T / Δ⌉₊
  have hTN : T ≤ N * Δ := (div_le_iff₀ hΔ_pos).mp (Nat.le_ceil (T / Δ))
  exact isSeparatedVacuumEulerSolOn_iff.mpr
    ⟨hcl, δ, hδ_pos, fun t ht x ↦ hstep N t ⟨ht.1, ht.2.trans_eq (min_eq_left hTN).symm⟩ x⟩

/-- Bootstrap upgrade from `IsClassicalEulerDampedSolOn` to `IsSeparatedVacuumEulerSolOn` for
`a = 0` under small initial Riemann invariants (`Br + Bs ≤ smallRiemannDelta γ`). -/
theorem isSeparatedVacuumEulerSolOn_of_inviscid_small_riemann {γ T Br Bs : ℝ} {u₀ v₀ : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} (hγ : 1 < γ) (hcl : IsClassicalEulerDampedSolOn γ 0 u₀ v₀ T u v)
    (hr₀ : ∀ x : ℝ, |riemannR γ (u₀ x) (v₀ x)| ≤ Br)
    (hs₀ : ∀ x : ℝ, |riemannS γ (u₀ x) (v₀ x)| ≤ Bs)
    (hsum : Br + Bs ≤ smallRiemannDelta γ) :
    IsSeparatedVacuumEulerSolOn γ 0 u₀ v₀ T u v := by
  refine isSeparatedVacuumEulerSolOn_of_inviscid_riemann_bounds hγ hcl hr₀ hs₀ ?_
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hrpow_pos : 0 < (2 : ℝ) ^ (-(γ - 1) / (γ + 1)) := Real.rpow_pos_of_pos two_pos _
  calc (γ - 1) / 4 * (Br + Bs)
    _ ≤ (γ - 1) / 4 * smallRiemannDelta γ :=
        mul_le_mul_of_nonneg_left hsum (div_nonneg hγ1.le (by norm_num))
    _ = 1 - (2 : ℝ) ^ (-(γ - 1) / (γ + 1)) := by
        rw [smallRiemannDelta_def]; field_simp [hγ1.ne']
    _ < 1 := by linarith

/-- Explicit sound-speed enclosure `lagrangianSoundSpeed 3 u ∈ [1/4, 4]` for `u ∈ [1/2, 2]`. -/
theorem lagrangianSoundSpeed_three_mem_Icc {u : ℝ} (hu : u ∈ Icc (1 / 2 : ℝ) 2) :
    lagrangianSoundSpeed 3 u ∈ Icc (1 / 4 : ℝ) 4 := by
  have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
  have hc_half : lagrangianSoundSpeed 3 (1 / 2) = 4 := by
    rw [lagrangianSoundSpeed_def]; norm_num
  have hc_two : lagrangianSoundSpeed 3 2 = 1 / 4 := by
    rw [lagrangianSoundSpeed_def]; norm_num
  have hanti := (strictAntiOn_lagrangianSoundSpeed (γ := 3) (by norm_num)).antitoneOn
  exact ⟨hc_two ▸ hanti hu_pos (by norm_num : (0 : ℝ) < 2) hu.2,
    hc_half ▸ hanti (by norm_num : (0 : ℝ) < 1 / 2) hu_pos hu.1⟩

/-- Exact formula `Real.sqrt (lagrangianSoundSpeed 3 u) = u⁻¹` for `u > 0`. -/
theorem sqrt_lagrangianSoundSpeed_three {u : ℝ} (hu : 0 < u) :
    Real.sqrt (lagrangianSoundSpeed 3 u) = u⁻¹ := by
  rw [sqrt_lagrangianSoundSpeed hu, show -((3 : ℝ) + 1) / 4 = -1 by norm_num, Real.rpow_neg_one]

/-- Uniform slab state enclosure at $\gamma = 3$, $a = 0$ under small initial Riemann invariants
(`Br + Bs ≤ smallRiemannDelta 3`): $u(t, x) \in [1/2, 2]$,
$|v(t, x)| \le \mathrm{smallRiemannLipConst}\,3 \cdot \mathrm{smallRiemannDelta}\,3$, and
$c(u(t, x)) \in [1/4, 4]$ across $[0, T] \times \mathbb{R}$. -/
theorem inviscid_three_state_bounds_of_small_riemann {T Br Bs : ℝ} {u₀ v₀ : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} (hsol : IsSeparatedVacuumEulerSolOn 3 0 u₀ v₀ T u v)
    (hr₀ : ∀ x : ℝ, |riemannR 3 (u₀ x) (v₀ x)| ≤ Br)
    (hs₀ : ∀ x : ℝ, |riemannS 3 (u₀ x) (v₀ x)| ≤ Bs)
    (hsum : Br + Bs ≤ smallRiemannDelta 3) :
    ∀ t ∈ Icc 0 T, ∀ x : ℝ,
      u t x ∈ Icc (1 / 2 : ℝ) 2 ∧
        |v t x| ≤ smallRiemannLipConst 3 * smallRiemannDelta 3 ∧
        lagrangianSoundSpeed 3 (u t x) ∈ Icc (1 / 4 : ℝ) 4 ∧
        |riemannR 3 (u t x) (v t x)| + |riemannS 3 (u t x) (v t x)| ≤ smallRiemannDelta 3 := by
  intro t ht x
  have hγ : (1 : ℝ) < 3 := by norm_num
  have hrs_le : |riemannR 3 (u t x) (v t x)| + |riemannS 3 (u t x) (v t x)| ≤
      smallRiemannDelta 3 := by
    rw [riemannR_three_zero_eq hsol ht x, riemannS_three_zero_eq hsol ht x]
    exact (add_le_add (hr₀ _) (hs₀ _)).trans hsum
  have hu_mem : u t x ∈ Icc (1 / 2 : ℝ) 2 := by
    rw [← specificVolumeOfRiemann_riemann hγ
      (hsol.isClassicalEulerDampedSolOn.u_pos ht x) (v t x)]
    exact specificVolumeOfRiemann_mem_Icc_of_abs_add_le_smallRiemannDelta hγ hrs_le
  have hv_le : |v t x| ≤ smallRiemannLipConst 3 * smallRiemannDelta 3 := by
    have h2v : |2 * v t x| ≤ smallRiemannDelta 3 := by
      rw [← riemannR_add_riemannS 3 (u t x) (v t x)]
      exact (abs_add_le _ _).trans hrs_le
    rw [abs_mul, abs_two] at h2v
    have hlip3 : smallRiemannLipConst 3 = 2 := by rw [smallRiemannLipConst_def]; norm_num
    have hδ_pos := smallRiemannDelta_pos hγ
    rw [hlip3]; linarith
  exact ⟨hu_mem, hv_le, lagrangianSoundSpeed_three_mem_Icc hu_mem, hrs_le⟩

/-- Symmetric specialization of `inviscid_three_state_bounds_of_small_riemann` when
`|r₀ x| ≤ smallRiemannDelta 3 / 2` and `|s₀ x| ≤ smallRiemannDelta 3 / 2` for all `x : ℝ`. -/
theorem inviscid_three_state_bounds_of_half_delta {T : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn 3 0 u₀ v₀ T u v)
    (hinit : ∀ x : ℝ, |riemannR 3 (u₀ x) (v₀ x)| ≤ smallRiemannDelta 3 / 2 ∧
      |riemannS 3 (u₀ x) (v₀ x)| ≤ smallRiemannDelta 3 / 2) :
    ∀ t ∈ Icc 0 T, ∀ x : ℝ,
      u t x ∈ Icc (1 / 2 : ℝ) 2 ∧
        |v t x| ≤ smallRiemannLipConst 3 * smallRiemannDelta 3 ∧
        lagrangianSoundSpeed 3 (u t x) ∈ Icc (1 / 4 : ℝ) 4 ∧
        |riemannR 3 (u t x) (v t x)| + |riemannS 3 (u t x) (v t x)| ≤ smallRiemannDelta 3 :=
  inviscid_three_state_bounds_of_small_riemann hsol (fun x ↦ (hinit x).1) (fun x ↦ (hinit x).2)
    (by linarith)

end InviscidConservationAndUpgrade

/-! ### 3. Inviscid $\gamma = 3$ Slab Horizon Bounds and Global/Exterior Derivative Estimates -/

section InviscidSlabHorizonAndDerivatives

/-- Initial Riccati quantity $Y_0(x_0) = \sqrt{c(u_0(x_0))} \, r_x(0, x_0)$ expressed directly in
terms of the initial data $(u_0, v_0)$. -/
def initRiccatiY (γ : ℝ) (u₀ v₀ : ℝ → ℝ) (x₀ : ℝ) : ℝ :=
  Real.sqrt (lagrangianSoundSpeed γ (u₀ x₀)) *
    deriv (fun y ↦ riemannR γ (u₀ y) (v₀ y)) x₀

/-- Initial Riccati quantity $Q_0(x_0) = \sqrt{c(u_0(x_0))} \, s_x(0, x_0)$ expressed directly in
terms of the initial data $(u_0, v_0)$. -/
def initRiccatiQ (γ : ℝ) (u₀ v₀ : ℝ → ℝ) (x₀ : ℝ) : ℝ :=
  Real.sqrt (lagrangianSoundSpeed γ (u₀ x₀)) *
    deriv (fun y ↦ riemannS γ (u₀ y) (v₀ y)) x₀

/-- Defining equation for `initRiccatiY`. -/
theorem initRiccatiY_def (γ : ℝ) (u₀ v₀ : ℝ → ℝ) (x₀ : ℝ) :
    initRiccatiY γ u₀ v₀ x₀ =
      Real.sqrt (lagrangianSoundSpeed γ (u₀ x₀)) *
        deriv (fun y ↦ riemannR γ (u₀ y) (v₀ y)) x₀ := by rfl

/-- Defining equation for `initRiccatiQ`. -/
theorem initRiccatiQ_def (γ : ℝ) (u₀ v₀ : ℝ → ℝ) (x₀ : ℝ) :
    initRiccatiQ γ u₀ v₀ x₀ =
      Real.sqrt (lagrangianSoundSpeed γ (u₀ x₀)) *
        deriv (fun y ↦ riemannS γ (u₀ y) (v₀ y)) x₀ := by rfl

/-- Agreement `riccatiY γ a u v x₀ 0 = initRiccatiY γ u₀ v₀ x₀` for any classical Euler solution
with initial data `(u₀, v₀)`. -/
theorem riccatiY_zero_eq_initRiccatiY {γ T : ℝ} {a u v : ℝ → ℝ → ℝ} {u₀ v₀ : ℝ → ℝ}
    (hcl : IsClassicalEulerDampedSolOn γ a u₀ v₀ T u v) (x₀ : ℝ) :
    riccatiY γ a u v x₀ 0 = initRiccatiY γ u₀ v₀ x₀ := by
  rw [riccatiY_zero, initRiccatiY_def, funext hcl.init_u, funext hcl.init_v]

/-- Agreement `riccatiQ γ a u v x₀ 0 = initRiccatiQ γ u₀ v₀ x₀` for any classical Euler solution
with initial data `(u₀, v₀)`. -/
theorem riccatiQ_zero_eq_initRiccatiQ {γ T : ℝ} {a u v : ℝ → ℝ → ℝ} {u₀ v₀ : ℝ → ℝ}
    (hcl : IsClassicalEulerDampedSolOn γ a u₀ v₀ T u v) (x₀ : ℝ) :
    riccatiQ γ a u v x₀ 0 = initRiccatiQ γ u₀ v₀ x₀ := by
  rw [riccatiQ_zero, initRiccatiQ_def, funext hcl.init_u, funext hcl.init_v]

/-- Evaluation of `initRiccatiY` on initial data reconstructed from Riemann-invariant profiles
`(r₀, s₀)`. -/
theorem initRiccatiY_ofRiemann {γ x₀ : ℝ} {r₀ s₀ : ℝ → ℝ} (hγ : 1 < γ)
    (hadm : ∀ y : ℝ, ![r₀ y, s₀ y] ∈ riemannAdmissibleSet γ) :
    initRiccatiY γ (fun y ↦ specificVolumeOfRiemann γ (r₀ y) (s₀ y))
        (fun y ↦ velocityOfRiemann (r₀ y) (s₀ y)) x₀ =
      Real.sqrt (lagrangianSoundSpeed γ (specificVolumeOfRiemann γ (r₀ x₀) (s₀ x₀))) *
        deriv r₀ x₀ := by
  rw [initRiccatiY_def]
  congr 1
  refine congrFun (congrArg deriv (funext fun y ↦ riemannR_ofRiemann hγ ?_)) x₀
  simpa using mem_riemannAdmissibleSet_iff.mp (hadm y)

/-- Evaluation of `initRiccatiQ` on initial data reconstructed from Riemann-invariant profiles
`(r₀, s₀)`. -/
theorem initRiccatiQ_ofRiemann {γ x₀ : ℝ} {r₀ s₀ : ℝ → ℝ} (hγ : 1 < γ)
    (hadm : ∀ y : ℝ, ![r₀ y, s₀ y] ∈ riemannAdmissibleSet γ) :
    initRiccatiQ γ (fun y ↦ specificVolumeOfRiemann γ (r₀ y) (s₀ y))
        (fun y ↦ velocityOfRiemann (r₀ y) (s₀ y)) x₀ =
      Real.sqrt (lagrangianSoundSpeed γ (specificVolumeOfRiemann γ (r₀ x₀) (s₀ x₀))) *
        deriv s₀ x₀ := by
  rw [initRiccatiQ_def]
  congr 1
  refine congrFun (congrArg deriv (funext fun y ↦ riemannS_ofRiemann hγ ?_)) x₀
  simpa using mem_riemannAdmissibleSet_iff.mp (hadm y)

/-- Explicit formulas for `initRiccatiY` and `initRiccatiQ` in terms of `deriv u₀ x₀` and
`deriv v₀ x₀` when `u₀, v₀` are differentiable at `x₀` and `0 < u₀ x₀`. -/
theorem initRiccati_eq_of_differentiableAt {γ x₀ : ℝ} {u₀ v₀ : ℝ → ℝ} (hγ : 1 < γ)
    (hu_pos : 0 < u₀ x₀) (hu : DifferentiableAt ℝ u₀ x₀) (hv : DifferentiableAt ℝ v₀ x₀) :
    initRiccatiY γ u₀ v₀ x₀ =
        Real.sqrt (lagrangianSoundSpeed γ (u₀ x₀)) *
          (deriv v₀ x₀ + lagrangianSoundSpeed γ (u₀ x₀) * deriv u₀ x₀) ∧
      initRiccatiQ γ u₀ v₀ x₀ =
        Real.sqrt (lagrangianSoundSpeed γ (u₀ x₀)) *
          (deriv v₀ x₀ - lagrangianSoundSpeed γ (u₀ x₀) * deriv u₀ x₀) := by
  have hdη := (hasDerivAt_lagrangianEnthalpyAux hγ hu_pos).comp x₀ hu.hasDerivAt
  have hdr := ((hv.hasDerivAt.sub hdη).add_const (2 / (γ - 1))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ riemannR_def γ (u₀ y) (v₀ y))
  have hds := ((hv.hasDerivAt.add hdη).sub_const (2 / (γ - 1))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ riemannS_def γ (u₀ y) (v₀ y))
  rw [initRiccatiY_def, initRiccatiQ_def, hdr.deriv, hds.deriv]
  exact ⟨by ring, by ring⟩

/-- Slab horizon positivity `0 < 1 + T * riccatiQ 3 0 u v z₀ 0` for every `z₀ : ℝ` at
$\gamma = 3$, $a = 0$. -/
theorem one_add_mul_riccatiQ_three_zero_pos {T : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn 3 0 u₀ v₀ T u v) (z₀ : ℝ) :
    0 < 1 + T * riccatiQ 3 0 u v z₀ 0 := by
  have h := (riccatiQ_three_zero_closedForm hsol
    ⟨hsol.isClassicalEulerDampedSolOn.nonneg, le_rfl⟩ z₀).1
  linarith

/-- Slab horizon positivity `0 < 1 + T * riccatiY 3 0 u v z₀ 0` for every `z₀ : ℝ` at
$\gamma = 3$, $a = 0$. -/
theorem one_add_mul_riccatiY_three_zero_pos {T : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn 3 0 u₀ v₀ T u v) (z₀ : ℝ) :
    0 < 1 + T * riccatiY 3 0 u v z₀ 0 := by
  have h := (riccatiY_three_zero_closedForm hsol
    ⟨hsol.isClassicalEulerDampedSolOn.nonneg, le_rfl⟩ z₀).1
  linarith

/-- Exact slab lifespan upper bound `T < (-riccatiQ 3 0 u v z₀ 0)⁻¹` whenever
`riccatiQ 3 0 u v z₀ 0 < 0` at $\gamma = 3$, $a = 0$. -/
theorem slab_horizon_lt_of_riccatiQ_three_zero_neg {T z₀ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn 3 0 u₀ v₀ T u v)
    (hq : riccatiQ 3 0 u v z₀ 0 < 0) :
    T < (-riccatiQ 3 0 u v z₀ 0)⁻¹ := by
  rw [← one_div, lt_div_iff₀ (neg_pos.mpr hq)]
  linarith [one_add_mul_riccatiQ_three_zero_pos hsol z₀]

/-- Exact slab lifespan upper bound `T < (-riccatiY 3 0 u v z₀ 0)⁻¹` whenever
`riccatiY 3 0 u v z₀ 0 < 0` at $\gamma = 3$, $a = 0$. -/
theorem slab_horizon_lt_of_riccatiY_three_zero_neg {T z₀ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn 3 0 u₀ v₀ T u v)
    (hy : riccatiY 3 0 u v z₀ 0 < 0) :
    T < (-riccatiY 3 0 u v z₀ 0)⁻¹ := by
  rw [← one_div, lt_div_iff₀ (neg_pos.mpr hy)]
  linarith [one_add_mul_riccatiY_three_zero_pos hsol z₀]

/-- Initial-data form of `slab_horizon_lt_of_riccatiQ_three_zero_neg` via `initRiccatiQ`. -/
theorem slab_horizon_lt_of_initRiccatiQ_three_neg {T z₀ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn 3 0 u₀ v₀ T u v)
    (hq : initRiccatiQ 3 u₀ v₀ z₀ < 0) :
    T < (-initRiccatiQ 3 u₀ v₀ z₀)⁻¹ := by
  rw [← riccatiQ_zero_eq_initRiccatiQ hsol.isClassicalEulerDampedSolOn z₀] at hq ⊢
  exact slab_horizon_lt_of_riccatiQ_three_zero_neg hsol hq

/-- Initial-data form of `slab_horizon_lt_of_riccatiY_three_zero_neg` via `initRiccatiY`. -/
theorem slab_horizon_lt_of_initRiccatiY_three_neg {T z₀ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn 3 0 u₀ v₀ T u v)
    (hy : initRiccatiY 3 u₀ v₀ z₀ < 0) :
    T < (-initRiccatiY 3 u₀ v₀ z₀)⁻¹ := by
  rw [← riccatiY_zero_eq_initRiccatiY hsol.isClassicalEulerDampedSolOn z₀] at hy ⊢
  exact slab_horizon_lt_of_riccatiY_three_zero_neg hsol hy

/-- Round-trip inversion `charCurvePlus γ u 0 (charCurvePlus γ u t x 0) t = x` on `[0, T]`. -/
theorem charCurvePlus_zero_back_forward {γ T t : ℝ} {a u v : ℝ → ℝ → ℝ} {u₀ v₀ : ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) (ht : t ∈ Icc 0 T) (x : ℝ) :
    charCurvePlus γ u 0 (charCurvePlus γ u t x 0) t = x := by
  rw [charCurvePlus_comp hsol ht ⟨le_rfl, hsol.isClassicalEulerDampedSolOn.nonneg⟩ ht x,
    charCurvePlus_self γ u ht.1 x]

/-- Round-trip inversion `charCurveMinus γ u 0 (charCurveMinus γ u t x 0) t = x` on `[0, T]`. -/
theorem charCurveMinus_zero_back_forward {γ T t : ℝ} {a u v : ℝ → ℝ → ℝ} {u₀ v₀ : ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) (ht : t ∈ Icc 0 T) (x : ℝ) :
    charCurveMinus γ u 0 (charCurveMinus γ u t x 0) t = x := by
  rw [charCurveMinus_comp hsol ht ⟨le_rfl, hsol.isClassicalEulerDampedSolOn.nonneg⟩ ht x,
    charCurveMinus_self γ u ht.1 x]

/-- Pointwise formula expressing `r_x(t, x)` at $\gamma = 3$, $a = 0$ via `riccatiY` along the
backward footpoint `charCurveMinus 3 u t x 0`. -/
theorem deriv_riemannR_three_zero_eq_riccatiY {T t : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn 3 0 u₀ v₀ T u v) (ht : t ∈ Icc 0 T) (x : ℝ) :
    deriv (fun y ↦ riemannR 3 (u t y) (v t y)) x =
      u t x * riccatiY 3 0 u v (charCurveMinus 3 u t x 0) t := by
  have hu_pos : 0 < u t x := hsol.isClassicalEulerDampedSolOn.u_pos ht x
  rw [riccatiY_def, dampingFactorMinus_zero_damping, one_mul,
    charCurveMinus_zero_back_forward hsol ht x, sqrt_lagrangianSoundSpeed_three hu_pos,
    ← mul_assoc, mul_inv_cancel₀ hu_pos.ne', one_mul]

/-- Pointwise formula expressing `s_x(t, x)` at $\gamma = 3$, $a = 0$ via `riccatiQ` along the
backward footpoint `charCurvePlus 3 u t x 0`. -/
theorem deriv_riemannS_three_zero_eq_riccatiQ {T t : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn 3 0 u₀ v₀ T u v) (ht : t ∈ Icc 0 T) (x : ℝ) :
    deriv (fun y ↦ riemannS 3 (u t y) (v t y)) x =
      u t x * riccatiQ 3 0 u v (charCurvePlus 3 u t x 0) t := by
  have hu_pos : 0 < u t x := hsol.isClassicalEulerDampedSolOn.u_pos ht x
  rw [riccatiQ_def, dampingFactorPlus_zero_damping, one_mul,
    charCurvePlus_zero_back_forward hsol ht x, sqrt_lagrangianSoundSpeed_three hu_pos,
    ← mul_assoc, mul_inv_cancel₀ hu_pos.ne', one_mul]

/-- Closed-form pointwise formula for `r_x(t, x)` at $\gamma = 3$, $a = 0$ in terms of
`initRiccatiY 3 u₀ v₀ (charCurveMinus 3 u t x 0)`. -/
theorem deriv_riemannR_three_zero_closedForm {T t : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn 3 0 u₀ v₀ T u v) (ht : t ∈ Icc 0 T) (x : ℝ) :
    deriv (fun y ↦ riemannR 3 (u t y) (v t y)) x =
      u t x * (initRiccatiY 3 u₀ v₀ (charCurveMinus 3 u t x 0) /
        (1 + initRiccatiY 3 u₀ v₀ (charCurveMinus 3 u t x 0) * t)) := by
  rw [deriv_riemannR_three_zero_eq_riccatiY hsol ht x,
    (riccatiY_three_zero_closedForm hsol ht _).2,
    riccatiY_zero_eq_initRiccatiY hsol.isClassicalEulerDampedSolOn]

/-- Closed-form pointwise formula for `s_x(t, x)` at $\gamma = 3$, $a = 0$ in terms of
`initRiccatiQ 3 u₀ v₀ (charCurvePlus 3 u t x 0)`. -/
theorem deriv_riemannS_three_zero_closedForm {T t : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn 3 0 u₀ v₀ T u v) (ht : t ∈ Icc 0 T) (x : ℝ) :
    deriv (fun y ↦ riemannS 3 (u t y) (v t y)) x =
      u t x * (initRiccatiQ 3 u₀ v₀ (charCurvePlus 3 u t x 0) /
        (1 + initRiccatiQ 3 u₀ v₀ (charCurvePlus 3 u t x 0) * t)) := by
  rw [deriv_riemannS_three_zero_eq_riccatiQ hsol ht x,
    (riccatiQ_three_zero_closedForm hsol ht _).2,
    riccatiQ_zero_eq_initRiccatiQ hsol.isClassicalEulerDampedSolOn]

private lemma deriv_u_v_space_all_T {γ T t : ℝ} {a u v : ℝ → ℝ → ℝ} {u₀ v₀ : ℝ → ℝ}
    (hγ : 1 < γ) (hcl : IsClassicalEulerDampedSolOn γ a u₀ v₀ T u v) (ht : t ∈ Icc 0 T)
    (x : ℝ) :
    deriv (fun y ↦ u t y) x =
        (deriv (fun y ↦ riemannR γ (u t y) (v t y)) x -
          deriv (fun y ↦ riemannS γ (u t y) (v t y)) x) /
          (2 * lagrangianSoundSpeed γ (u t x)) ∧
      deriv (fun y ↦ v t y) x =
        (deriv (fun y ↦ riemannR γ (u t y) (v t y)) x +
          deriv (fun y ↦ riemannS γ (u t y) (v t y)) x) / 2 := by
  have hu_pos : 0 < u t x := hcl.u_pos ht x
  have hdu := hcl.hasDerivAt_u_space ht x
  have hdv := hcl.hasDerivAt_v_space ht x
  have hdη := (hasDerivAt_lagrangianEnthalpyAux hγ hu_pos).comp x hdu
  have hdr : HasDerivAt (fun y ↦ riemannR γ (u t y) (v t y))
      (deriv (fun y ↦ v t y) x - (-lagrangianSoundSpeed γ (u t x) * deriv (fun y ↦ u t y) x))
      x :=
    ((hdv.sub hdη).add_const (2 / (γ - 1))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ riemannR_def γ (u t y) (v t y))
  have hds : HasDerivAt (fun y ↦ riemannS γ (u t y) (v t y))
      (deriv (fun y ↦ v t y) x + (-lagrangianSoundSpeed γ (u t x) * deriv (fun y ↦ u t y) x))
      x :=
    ((hdv.add hdη).sub_const (2 / (γ - 1))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ riemannS_def γ (u t y) (v t y))
  have hc_ne : lagrangianSoundSpeed γ (u t x) ≠ 0 := (lagrangianSoundSpeed_pos hu_pos).ne'
  rw [hdr.deriv, hds.deriv]
  exact ⟨by field_simp [hc_ne]; ring, by ring⟩

private lemma derivWithin_Icc_zero_zero (f : ℝ → ℝ) : derivWithin f (Icc (0 : ℝ) 0) 0 = 0 := by
  rw [Icc_self]
  exact derivWithin_zero_of_not_accPt fun h ↦
    (accPt_iff_frequently.mp h) (Filter.Eventually.of_forall fun _ ⟨hne, hy⟩ ↦ hne hy)

private lemma abs_closedForm_le {y₀ T t B₀ η : ℝ} (ht : t ∈ Icc 0 T) (hη0 : 0 < η)
    (hη1 : η ≤ 1) (hb : |y₀| ≤ B₀) (hdenT : η ≤ 1 + T * y₀) :
    |y₀ / (1 + y₀ * t)| ≤ B₀ / η := by
  have hden_t : η ≤ 1 + y₀ * t := by
    rcases le_or_gt 0 y₀ with hy | hy
    · nlinarith [ht.1]
    · nlinarith [ht.2]
  have hden_pos : 0 < 1 + y₀ * t := hη0.trans_le hden_t
  rw [abs_div, abs_of_pos hden_pos]
  exact div_le_div₀ ((abs_nonneg y₀).trans hb) hb hη0 hden_t

/-- Pointwise partial-derivative bound at `(t, x)` in the inviscid $\gamma = 3$, $a = 0$ regime
from initial Riccati bounds at the two backward characteristic footpoints. -/
theorem inviscid_three_pointwise_deriv_bounds {T t x B₀ η : ℝ} {u₀ v₀ : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} (hsol : IsSeparatedVacuumEulerSolOn 3 0 u₀ v₀ T u v) (ht : t ∈ Icc 0 T)
    (hu_mem : u t x ∈ Icc (1 / 2 : ℝ) 2) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hY_b : |initRiccatiY 3 u₀ v₀ (charCurveMinus 3 u t x 0)| ≤ B₀)
    (hY_den : η ≤ 1 + T * initRiccatiY 3 u₀ v₀ (charCurveMinus 3 u t x 0))
    (hQ_b : |initRiccatiQ 3 u₀ v₀ (charCurvePlus 3 u t x 0)| ≤ B₀)
    (hQ_den : η ≤ 1 + T * initRiccatiQ 3 u₀ v₀ (charCurvePlus 3 u t x 0)) :
    |deriv (fun y ↦ u t y) x| ≤ 8 * (B₀ / η) ∧
      |deriv (fun y ↦ v t y) x| ≤ 8 * (B₀ / η) ∧
      |derivWithin (fun τ ↦ u τ x) (Icc 0 T) t| ≤ 8 * (B₀ / η) ∧
      |derivWithin (fun τ ↦ v τ x) (Icc 0 T) t| ≤ 8 * (B₀ / η) := by
  have hcl := hsol.isClassicalEulerDampedSolOn
  have hB₀_nn : 0 ≤ B₀ := (abs_nonneg _).trans hY_b
  have hM_nn : 0 ≤ B₀ / η := div_nonneg hB₀_nn hη0.le
  have hY_t := abs_closedForm_le ht hη0 hη1 hY_b hY_den
  have hQ_t := abs_closedForm_le ht hη0 hη1 hQ_b hQ_den
  have hu_pos : 0 < u t x := lt_of_lt_of_le (by norm_num) hu_mem.1
  have hrx : |deriv (fun y ↦ riemannR 3 (u t y) (v t y)) x| ≤ 2 * (B₀ / η) := by
    rw [deriv_riemannR_three_zero_closedForm hsol ht x, abs_mul, abs_of_pos hu_pos]
    exact mul_le_mul hu_mem.2 hY_t (abs_nonneg _) zero_le_two
  have hsx : |deriv (fun y ↦ riemannS 3 (u t y) (v t y)) x| ≤ 2 * (B₀ / η) := by
    rw [deriv_riemannS_three_zero_closedForm hsol ht x, abs_mul, abs_of_pos hu_pos]
    exact mul_le_mul hu_mem.2 hQ_t (abs_nonneg _) zero_le_two
  have hdiff_le : |deriv (fun y ↦ riemannR 3 (u t y) (v t y)) x -
      deriv (fun y ↦ riemannS 3 (u t y) (v t y)) x| ≤ 4 * (B₀ / η) :=
    (abs_sub _ _).trans (by linarith)
  have hsum_le : |deriv (fun y ↦ riemannR 3 (u t y) (v t y)) x +
      deriv (fun y ↦ riemannS 3 (u t y) (v t y)) x| ≤ 4 * (B₀ / η) :=
    (abs_add_le _ _).trans (by linarith)
  have hc_mem := lagrangianSoundSpeed_three_mem_Icc hu_mem
  obtain ⟨hux_eq, hvx_eq⟩ := deriv_u_v_space_all_T (by norm_num : (1 : ℝ) < 3) hcl ht x
  have h2c_pos : 0 < 2 * lagrangianSoundSpeed 3 (u t x) := by linarith [hc_mem.1]
  have hux_b : |deriv (fun y ↦ u t y) x| ≤ 8 * (B₀ / η) := by
    rw [hux_eq, abs_div, abs_of_pos h2c_pos]
    exact (div_le_div₀ (by positivity) hdiff_le (by norm_num : (0 : ℝ) < 1 / 2)
      (by linarith [hc_mem.1])).trans_eq (by ring)
  have hvx_b : |deriv (fun y ↦ v t y) x| ≤ 8 * (B₀ / η) := by
    rw [hvx_eq, abs_div, abs_two]; linarith
  rcases eq_or_lt_of_le hcl.nonneg with rfl | hT_pos
  · obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    rw [derivWithin_Icc_zero_zero, derivWithin_Icc_zero_zero, abs_zero]
    exact ⟨hux_b, hvx_b, by positivity, by positivity⟩
  · have hut_b : |derivWithin (fun τ ↦ u τ x) (Icc 0 T) t| ≤ 8 * (B₀ / η) := by
      rw [derivWithin_u_time_eq_add_div (by norm_num) hcl hT_pos ht x, abs_div, abs_two]
      linarith
    have hvt_b : |derivWithin (fun τ ↦ v τ x) (Icc 0 T) t| ≤ 8 * (B₀ / η) := by
      rw [derivWithin_v_time_eq_riemann (by norm_num) hcl hT_pos ht x]
      simp only [Pi.zero_apply, zero_mul, sub_zero]
      rw [abs_div, abs_two, abs_mul, abs_of_nonneg (by linarith [hc_mem.1])]
      have hmul : lagrangianSoundSpeed 3 (u t x) *
          |deriv (fun y ↦ riemannR 3 (u t y) (v t y)) x -
            deriv (fun y ↦ riemannS 3 (u t y) (v t y)) x| ≤ 16 * (B₀ / η) :=
        (mul_le_mul hc_mem.2 hdiff_le (abs_nonneg _) (by norm_num)).trans_eq (by ring)
      linarith
    exact ⟨hux_b, hvx_b, hut_b, hvt_b⟩

/-- Global `T`-uniform partial-derivative bound on `[0, T] × ℝ` at $\gamma = 3$, $a = 0$. -/
theorem inviscid_three_slab_deriv_bounds {T B₀ η : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn 3 0 u₀ v₀ T u v)
    (hu_box : ∀ t ∈ Icc 0 T, ∀ x : ℝ, u t x ∈ Icc (1 / 2 : ℝ) 2)
    (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hB : ∀ z : ℝ, |initRiccatiY 3 u₀ v₀ z| ≤ B₀ ∧ |initRiccatiQ 3 u₀ v₀ z| ≤ B₀)
    (hden : ∀ z : ℝ, η ≤ 1 + T * initRiccatiY 3 u₀ v₀ z ∧ η ≤ 1 + T * initRiccatiQ 3 u₀ v₀ z) :
    ∀ t ∈ Icc 0 T, ∀ x : ℝ,
      |deriv (fun y ↦ u t y) x| ≤ 8 * (B₀ / η) ∧
        |deriv (fun y ↦ v t y) x| ≤ 8 * (B₀ / η) ∧
        |derivWithin (fun τ ↦ u τ x) (Icc 0 T) t| ≤ 8 * (B₀ / η) ∧
        |derivWithin (fun τ ↦ v τ x) (Icc 0 T) t| ≤ 8 * (B₀ / η) :=
  fun t ht x ↦ inviscid_three_pointwise_deriv_bounds hsol ht (hu_box t ht x) hη0 hη1
    (hB _).1 (hden _).1 (hB _).2 (hden _).2

/-- Uniform right-exterior partial-derivative bound on `exteriorDomainPlus 3 u x₀ t`
(`t ∈ [0, T]`) at $\gamma = 3$, $a = 0$, requiring Riccati hypotheses only on `z ≥ x₀`. -/
theorem inviscid_three_exteriorDomainPlus_deriv_bounds {T x₀ B₀ η : ℝ} {u₀ v₀ : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} (hsol : IsSeparatedVacuumEulerSolOn 3 0 u₀ v₀ T u v)
    (hu_box : ∀ t ∈ Icc 0 T, ∀ x ∈ exteriorDomainPlus 3 u x₀ t, u t x ∈ Icc (1 / 2 : ℝ) 2)
    (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hric : ∀ z : ℝ, x₀ ≤ z →
      |initRiccatiY 3 u₀ v₀ z| ≤ B₀ ∧ |initRiccatiQ 3 u₀ v₀ z| ≤ B₀ ∧
        η ≤ 1 + T * initRiccatiY 3 u₀ v₀ z ∧ η ≤ 1 + T * initRiccatiQ 3 u₀ v₀ z) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ exteriorDomainPlus 3 u x₀ t,
      |deriv (fun y ↦ u t y) x| ≤ 8 * (B₀ / η) ∧
        |deriv (fun y ↦ v t y) x| ≤ 8 * (B₀ / η) ∧
        |derivWithin (fun τ ↦ u τ x) (Icc 0 T) t| ≤ 8 * (B₀ / η) ∧
        |derivWithin (fun τ ↦ v τ x) (Icc 0 T) t| ≤ 8 * (B₀ / η) := by
  intro t ht x hx
  have hz_minus : x₀ ≤ charCurveMinus 3 u t x 0 := by
    have hm := charCurveMinus_mem_exteriorDomainPlus_of_mem hsol le_rfl ht.1 ht.2 hx
    rwa [exteriorDomainPlus_zero, mem_Ici] at hm
  have hz_plus : x₀ ≤ charCurvePlus 3 u t x 0 := by
    have hp := charCurvePlus_mem_exteriorDomainPlus_of_mem hsol le_rfl ht.1 ht.2 hx
    rwa [exteriorDomainPlus_zero, mem_Ici] at hp
  exact inviscid_three_pointwise_deriv_bounds hsol ht (hu_box t ht x hx) hη0 hη1
    (hric _ hz_minus).1 (hric _ hz_minus).2.2.1 (hric _ hz_plus).2.1 (hric _ hz_plus).2.2.2

/-- Uniform left-exterior partial-derivative bound on `exteriorDomainMinus 3 u x₀ t`
(`t ∈ [0, T]`) at $\gamma = 3$, $a = 0$, requiring Riccati hypotheses only on `z ≤ x₀`. -/
theorem inviscid_three_exteriorDomainMinus_deriv_bounds {T x₀ B₀ η : ℝ} {u₀ v₀ : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} (hsol : IsSeparatedVacuumEulerSolOn 3 0 u₀ v₀ T u v)
    (hu_box : ∀ t ∈ Icc 0 T, ∀ x ∈ exteriorDomainMinus 3 u x₀ t, u t x ∈ Icc (1 / 2 : ℝ) 2)
    (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hric : ∀ z : ℝ, z ≤ x₀ →
      |initRiccatiY 3 u₀ v₀ z| ≤ B₀ ∧ |initRiccatiQ 3 u₀ v₀ z| ≤ B₀ ∧
        η ≤ 1 + T * initRiccatiY 3 u₀ v₀ z ∧ η ≤ 1 + T * initRiccatiQ 3 u₀ v₀ z) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ exteriorDomainMinus 3 u x₀ t,
      |deriv (fun y ↦ u t y) x| ≤ 8 * (B₀ / η) ∧
        |deriv (fun y ↦ v t y) x| ≤ 8 * (B₀ / η) ∧
        |derivWithin (fun τ ↦ u τ x) (Icc 0 T) t| ≤ 8 * (B₀ / η) ∧
        |derivWithin (fun τ ↦ v τ x) (Icc 0 T) t| ≤ 8 * (B₀ / η) := by
  intro t ht x hx
  have hz_minus : charCurveMinus 3 u t x 0 ≤ x₀ := by
    have hm := charCurveMinus_mem_exteriorDomainMinus_of_mem hsol le_rfl ht.1 ht.2 hx
    rwa [exteriorDomainMinus_zero, mem_Iic] at hm
  have hz_plus : charCurvePlus 3 u t x 0 ≤ x₀ := by
    have hp := charCurvePlus_mem_exteriorDomainMinus_of_mem hsol le_rfl ht.1 ht.2 hx
    rwa [exteriorDomainMinus_zero, mem_Iic] at hp
  exact inviscid_three_pointwise_deriv_bounds hsol ht (hu_box t ht x hx) hη0 hη1
    (hric _ hz_minus).1 (hric _ hz_minus).2.2.1 (hric _ hz_plus).2.1 (hric _ hz_plus).2.2.2

private lemma quarter_mul_le_integral_soundSpeed_along {T t : ℝ} {a u v : ℝ → ℝ → ℝ}
    {u₀ v₀ Φ : ℝ → ℝ} (hsol : IsSeparatedVacuumEulerSolOn 3 a u₀ v₀ T u v)
    (hu_box : ∀ τ ∈ Icc 0 T, ∀ y : ℝ, u τ y ∈ Icc (1 / 2 : ℝ) 2)
    (ht : t ∈ Icc 0 T) (hΦ : ContinuousOn Φ (Icc 0 T)) :
    t / 4 ≤ ∫ σ in (0 : ℝ)..t, lagrangianSoundSpeed 3 (u σ (Φ σ)) := by
  have hcl := hsol.isClassicalEulerDampedSolOn
  have hsub : uIcc 0 t ⊆ Icc 0 T := by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  have hu_on : ContinuousOn (fun σ ↦ u σ (Φ σ)) (Icc 0 T) :=
    hcl.contDiffOn_u.continuousOn.comp (continuousOn_id.prodMk hΦ)
      fun _ hσ ↦ DiagonalHyperbolic.mem_spaceTimeSlab.mpr hσ
  have hc_on : ContinuousOn (fun σ ↦ lagrangianSoundSpeed 3 (u σ (Φ σ))) (uIcc 0 t) :=
    ((contDiffOn_lagrangianSoundSpeed 3).continuousOn.comp hu_on
      fun σ hσ ↦ hcl.u_pos hσ (Φ σ)).mono hsub
  have hmono := intervalIntegral.integral_mono_on ht.1
    (intervalIntegrable_const (μ := volume) (c := (1 / 4 : ℝ))) hc_on.intervalIntegrable
    fun σ hσ ↦ (lagrangianSoundSpeed_three_mem_Icc (hu_box σ ⟨hσ.1, hσ.2.trans ht.2⟩ (Φ σ))).1
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  linarith

/-- Backward `charCurvePlus` escape from `[-2, -1/2]` for all `t ∈ [5, T]` and
`x ∈ exteriorDomain 3 u t` when `u ∈ [1/2, 2]` on `[0, T] × ℝ`. -/
theorem charCurvePlus_zero_notMem_Icc_of_mem_exteriorDomain {T t x : ℝ} {a u v : ℝ → ℝ → ℝ}
    {u₀ v₀ : ℝ → ℝ} (hsol : IsSeparatedVacuumEulerSolOn 3 a u₀ v₀ T u v)
    (hu_box : ∀ τ ∈ Icc 0 T, ∀ y : ℝ, u τ y ∈ Icc (1 / 2 : ℝ) 2)
    (ht : t ∈ Icc 5 T) (hx : x ∈ exteriorDomain 3 u t) :
    charCurvePlus 3 u t x 0 ∉ Icc (-2 : ℝ) (-1 / 2) := by
  have ht0 : t ∈ Icc 0 T := ⟨by linarith [ht.1], ht.2⟩
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht0.1.trans ht0.2⟩
  rw [exteriorDomain_eq_union] at hx
  rcases hx with hx_plus | hx_minus
  · have hp := charCurvePlus_mem_exteriorDomainPlus_of_mem hsol le_rfl ht0.1 ht0.2 hx_plus
    rw [exteriorDomainPlus_zero, mem_Ici] at hp
    exact fun hmem ↦ by linarith [hmem.2]
  · have hminus_bound : charCurveMinus 3 u 0 0 t ≤ -(t / 4) := by
      rw [charCurveMinus_eq_integral hsol h0 ht0 0, zero_add, intervalIntegral.integral_neg]
      linarith [quarter_mul_le_integral_soundSpeed_along hsol hu_box ht0
        (continuousOn_charCurveMinus hsol h0 0)]
    have hplus_bound : charCurvePlus 3 u t x 0 ≤ x - t / 4 := by
      rw [charCurvePlus_eq_integral hsol ht0 h0 x, integral_symm]
      linarith [quarter_mul_le_integral_soundSpeed_along hsol hu_box ht0
        (continuousOn_charCurvePlus hsol ht0 x)]
    have hx_le : x ≤ -(t / 4) := (mem_exteriorDomainMinus_iff.mp hx_minus).trans hminus_bound
    exact fun hmem ↦ by linarith [hmem.1, ht.1]

/-- Backward `charCurvePlus` escape from `(-2, -1/2)` for all `t ∈ [5, T]` and
`x ∈ exteriorDomain 3 u t` when `u ∈ [1/2, 2]` on `[0, T] × ℝ`. -/
theorem charCurvePlus_zero_notMem_Ioo_of_mem_exteriorDomain {T t x : ℝ} {a u v : ℝ → ℝ → ℝ}
    {u₀ v₀ : ℝ → ℝ} (hsol : IsSeparatedVacuumEulerSolOn 3 a u₀ v₀ T u v)
    (hu_box : ∀ τ ∈ Icc 0 T, ∀ y : ℝ, u τ y ∈ Icc (1 / 2 : ℝ) 2)
    (ht : t ∈ Icc 5 T) (hx : x ∈ exteriorDomain 3 u t) :
    charCurvePlus 3 u t x 0 ∉ Ioo (-2 : ℝ) (-1 / 2) :=
  fun hmem ↦ charCurvePlus_zero_notMem_Icc_of_mem_exteriorDomain hsol hu_box ht hx
    ⟨hmem.1.le, hmem.2.le⟩

/-- Uniform two-sided origin-exterior partial-derivative bound on `exteriorDomain 3 u t` for all
`t ∈ [5, T]` at $\gamma = 3$, $a = 0$, allowing arbitrary compressive behavior of `initRiccatiQ`
inside `(-2, -1/2)`. -/
theorem inviscid_three_exteriorDomain_deriv_bounds {T B₀ η : ℝ} {u₀ v₀ : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} (hsol : IsSeparatedVacuumEulerSolOn 3 0 u₀ v₀ T u v)
    (hu_box : ∀ τ ∈ Icc 0 T, ∀ y : ℝ, u τ y ∈ Icc (1 / 2 : ℝ) 2)
    (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hY : ∀ z : ℝ, |initRiccatiY 3 u₀ v₀ z| ≤ B₀ ∧ η ≤ 1 + T * initRiccatiY 3 u₀ v₀ z)
    (hQ : ∀ z : ℝ, z ∉ Ioo (-2 : ℝ) (-1 / 2) →
      |initRiccatiQ 3 u₀ v₀ z| ≤ B₀ ∧ η ≤ 1 + T * initRiccatiQ 3 u₀ v₀ z) :
    ∀ t ∈ Icc 5 T, ∀ x ∈ exteriorDomain 3 u t,
      |deriv (fun y ↦ u t y) x| ≤ 8 * (B₀ / η) ∧
        |deriv (fun y ↦ v t y) x| ≤ 8 * (B₀ / η) ∧
        |derivWithin (fun τ ↦ u τ x) (Icc 0 T) t| ≤ 8 * (B₀ / η) ∧
        |derivWithin (fun τ ↦ v τ x) (Icc 0 T) t| ≤ 8 * (B₀ / η) := by
  intro t ht x hx
  have ht0 : t ∈ Icc 0 T := ⟨by linarith [ht.1], ht.2⟩
  have hz_out := charCurvePlus_zero_notMem_Ioo_of_mem_exteriorDomain hsol hu_box ht hx
  exact inviscid_three_pointwise_deriv_bounds hsol ht0 (hu_box t ht0 x) hη0 hη1
    (hY _).1 (hY _).2 (hQ _ hz_out).1 (hQ _ hz_out).2

end InviscidSlabHorizonAndDerivatives

end Papers.arxiv_2212_11072

