module
/- Source paper attribution (adapted work):
   Adapted from: Xavier Buff and Sarah Koch, "Totally real points in the Mandelbrot set",
   arXiv:2211.15725 (v1), https://arxiv.org/abs/2211.15725v1.
   Copyright (c) 2022 Xavier Buff, Sarah Koch, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import PaperLib.Dynamics.Complex.QuadraticArithmetic
public import Papers.arxiv_2211_15725.TotallyReal

import PaperLib.Dynamics.Complex.Multiplier.Invariance
import Papers.arxiv_2211_15725.KroneckerJoukowski

/-!
# Totally Real Parabolic Parameters in the Mandelbrot Set

This module formalizes the parabolic parameter theory and Proposition 2 from
Xavier Buff and Sarah Koch, *"Totally real points in the Mandelbrot set"* (`arXiv:2211.15725v1`),
strictly inside `namespace Papers.arxiv_2211_15725` under standard Lean axioms. Specifically, we
establish:

1. **Parabolic arithmetic, critical-orbit attraction, and Galois invariance**: for any parabolic
   parameter $c \in \mathbb{C}$ of $q_c(z) = z^2 + c$, $4 c$ is an algebraic integer over
   $\mathbb{Z}$, $c \in \overline{\mathbb{Q}}$, the residue of $4 c$ in
   $\overline{\mathbb{Z}} / 2\overline{\mathbb{Z}}$ is a unit, every parabolic cycle attracts
   the critical point $0$ (excluding $c = -2$ and $c = -3 / 2$), and every complex Galois
   conjugate of $c$ is also parabolic.
2. **Explicit real parabolic cycles**: verification of the parabolic cycles of minimal periods
   $1, 1, 2, 3$ and minimal multipliers $1, -1, -1, 1$ at $c = \frac{1}{4}$, $-\frac{3}{4}$,
   $-\frac{5}{4}$ (roots of $4 z^2 + 4 z - 1 = 0$), and $-\frac{7}{4}$ (roots of
   $8 z^3 + 4 z^2 - 18 z - 1 = 0$).
3. **Real interval exclusions and Kronecker--Joukowski candidate eliminations**: exclusion of
   parabolic parameters on $(-\frac{3}{4}, \frac{1}{4}) \subseteq \mathcal{C}_1$,
   $(-\frac{5}{4}, -\frac{3}{4}) \subseteq \mathcal{B}_2$, and
   $(-\infty, -2) \cup (\frac{1}{4}, +\infty) \subseteq \mathbb{C} \setminus \mathcal{M}$;
   concentration of remaining totally real parabolic conjugates in $[-2, -\frac{5}{4})$; and
   elimination of $c = -2$, $c = -\frac{3}{2}$ (via $4 c = -6$ mod-$2$ non-unit),
   $c = \frac{\sqrt{5} - 13}{8}$ (via an explicit real attracting cycle of minimal period $4$), and
   $c = \frac{-\sqrt{5} - 13}{8}$ (via Galois conjugation).
4. **Classification of totally real parabolic parameters**: the unique totally real parameters
   $c \in \overline{\mathbb{Q}}$ for which $z \mapsto z^2 + c$ has a parabolic cycle are
   $\frac{1}{4}$, $-\frac{3}{4}$, $-\frac{5}{4}$, and $-\frac{7}{4}$.

## Main declarations

- `Papers.arxiv_2211_15725.isParabolicQuadratic_isIntegral_four_mul`,
  `Papers.arxiv_2211_15725.isParabolicQuadratic_isAlgebraic_rat`,
  `Papers.arxiv_2211_15725.isParabolicQuadratic_mem_algebraicClosure`,
  `Papers.arxiv_2211_15725.isParabolicQuadratic_isUnit_quotient_two`,
  `Papers.arxiv_2211_15725.isParabolicQuadratic_isUnit_quotient_two_algebraicClosure`,
  `Papers.arxiv_2211_15725.zero_mem_cycleAttractingBasin_quadraticMap_of_isParabolicPeriodicPt`,
  `Papers.arxiv_2211_15725.not_isParabolicQuadratic_neg_two`,
  `Papers.arxiv_2211_15725.not_isParabolicQuadratic_neg_three_halves`,
  `Papers.arxiv_2211_15725.IsParabolicQuadratic.of_mem_rootSet_minpoly`: parabolic
  quarter-integrality, mod-$2$ unit property, Fatou critical-orbit attraction, and Galois
  conjugation invariance.
- `Papers.arxiv_2211_15725.isFixedPt_and_fixedPtMultiplier_quadraticMap_quarter`,
  `Papers.arxiv_2211_15725.isFixedPt_and_fixedPtMultiplier_quadraticMap_neg_three_quarters`,
  `Papers.arxiv_2211_15725.minimalPeriod_and_minimalMultiplier_quadraticMap_neg_five_quarters`,
  `Papers.arxiv_2211_15725.isParabolicQuadratic_neg_five_quarters`,
  `Papers.arxiv_2211_15725.minimalPeriod_and_minimalMultiplier_quadraticMap_neg_seven_quarters`,
  `Papers.arxiv_2211_15725.isParabolicQuadratic_neg_seven_quarters`: explicit parabolic cycles at
  $1/4, -3/4, -5/4, -7/4$.
- `Papers.arxiv_2211_15725.exists_isAttractingPeriodicPt_four_sqrtFiveMinusThirteenDivEight`,
  `Papers.arxiv_2211_15725.not_isParabolicQuadratic_sqrtFiveMinusThirteenDivEight`,
  `Papers.arxiv_2211_15725.not_isParabolicQuadratic_negSqrtFiveMinusThirteenDivEight`: elimination
  of non-parabolic Kronecker--Joukowski candidates.
- `Papers.arxiv_2211_15725.isTotallyRealElem_and_isParabolicQuadratic_iff`,
  `Papers.arxiv_2211_15725.eq_of_isTotallyRealElem_of_isParabolicQuadratic`,
  `Papers.arxiv_2211_15725.setOf_isTotallyRealElem_and_isParabolicQuadratic`,
  `Papers.arxiv_2211_15725.isParabolicQuadratic_and_forall_rootSet_im_eq_zero_iff`: complete
  classification of totally real parabolic parameters.

## Source correspondence

All declarations below reside in `namespace Papers.arxiv_2211_15725`:

- Introduction, Definition 2 and arithmetic summary (`totallyreal.tex:182-186`):
  `IsParabolicQuadratic`, `isParabolicQuadratic_isIntegral_four_mul`,
  `isParabolicQuadratic_isAlgebraic_rat`, `isParabolicQuadratic_mem_algebraicClosure`,
  `isParabolicQuadratic_isUnit_quotient_two`,
  `isParabolicQuadratic_isUnit_quotient_two_algebraicClosure`,
  `IsParabolicQuadratic.of_mem_rootSet_minpoly`.
- Introduction, Proposition 2 (`\label{prop:parabo}`, `totallyreal.tex:202-204`) and Section 2 proof
  (`totallyreal.tex:245-266`):
  `isTotallyRealElem_and_isParabolicQuadratic_iff`,
  `eq_of_isTotallyRealElem_of_isParabolicQuadratic`,
  `setOf_isTotallyRealElem_and_isParabolicQuadratic`,
  `isParabolicQuadratic_and_forall_rootSet_im_eq_zero_iff`.
- Section 2, explicit parabolic cycles (`totallyreal.tex:236-242`):
  `isFixedPt_and_fixedPtMultiplier_quadraticMap_quarter`,
  `isFixedPt_and_fixedPtMultiplier_quadraticMap_neg_three_quarters`,
  `minimalPeriod_and_minimalMultiplier_quadraticMap_neg_five_quarters`,
  `isParabolicQuadratic_neg_five_quarters`,
  `minimalPeriod_and_minimalMultiplier_quadraticMap_neg_seven_quarters`,
  `isParabolicQuadratic_neg_seven_quarters`.
- Section 2, interval exclusions and candidate eliminations (`totallyreal.tex:246-265`):
  `zero_mem_cycleAttractingBasin_quadraticMap_of_isParabolicPeriodicPt`,
  `ofReal_mem_mainCardioid_of_mem_Ioo`,
  `exists_isAttractingFixedPt_and_zero_mem_attractingBasin_of_mem_Ioo`,
  `not_isParabolicQuadratic_ofReal_of_mem_Ioo_neg_three_quarters_quarter`,
  `ofReal_mem_periodTwoBulb_of_mem_Ioo`,
  `exists_isAttractingPeriodicPt_two_and_zero_mem_cycleAttractingBasin_of_mem_Ioo`,
  `not_isParabolicQuadratic_ofReal_of_mem_Ioo_neg_five_quarters_neg_three_quarters`,
  `ofReal_notMem_mandelbrotSet_of_lt_neg_two_or_quarter_lt`,
  `not_isParabolicQuadratic_ofReal_of_lt_neg_two_or_quarter_lt`,
  `eq_or_mem_Ico_of_isParabolicQuadratic_ofReal`,
  `eq_or_forall_rootSet_mem_Ico_of_isTotallyRealElem_of_isParabolicQuadratic`,
  `not_isParabolicQuadratic_neg_two`, `not_isParabolicQuadratic_neg_three_halves`,
  `exists_isAttractingPeriodicPt_four_sqrtFiveMinusThirteenDivEight`,
  `not_isParabolicQuadratic_sqrtFiveMinusThirteenDivEight`,
  `not_isParabolicQuadratic_negSqrtFiveMinusThirteenDivEight`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_15725

open Filter Function Metric Polynomial Set
open scoped Polynomial Topology

/-! ### 1. Parabolic Arithmetic, Critical-Orbit Attraction, and Galois Invariance -/

section ParabolicArithmeticAndGaloisInvariance

/-- Bousch's quarter-integrality theorem: for every parabolic quadratic parameter
$c \in \mathbb{C}$, the scaled parameter $4 c$ is an algebraic integer over $\mathbb{Z}$. -/
theorem isParabolicQuadratic_isIntegral_four_mul {c : ℂ} (hc : IsParabolicQuadratic c) :
    IsIntegral ℤ (4 * c) :=
  Complex.IsParabolicQuadratic.isIntegral_four_mul hc

/-- Every parabolic quadratic parameter $c \in \mathbb{C}$ is algebraic over $\mathbb{Q}$. -/
theorem isParabolicQuadratic_isAlgebraic_rat {c : ℂ} (hc : IsParabolicQuadratic c) :
    IsAlgebraic ℚ c :=
  Complex.IsParabolicQuadratic.isAlgebraic_rat hc

/-- Every parabolic quadratic parameter $c \in \mathbb{C}$ belongs to `algebraicClosure ℚ ℂ`. -/
theorem isParabolicQuadratic_mem_algebraicClosure {c : ℂ} (hc : IsParabolicQuadratic c) :
    c ∈ algebraicClosure ℚ ℂ :=
  Complex.IsParabolicQuadratic.mem_algebraicClosure hc

/-- Every parabolic quadratic parameter $c \in \mathbb{C}$ belongs to `Complex.mandelbrotSet`
(`totallyreal.tex:186`). -/
theorem isParabolicQuadratic_mem_mandelbrotSet {c : ℂ} (hc : IsParabolicQuadratic c) :
    c ∈ Complex.mandelbrotSet :=
  Complex.IsParabolicQuadratic.mem_mandelbrotSet hc

/-- Bousch--Milnor mod-$2$ unit theorem: for every parabolic quadratic parameter $c \in \mathbb{C}$,
the algebraic integer $4 c$ maps to a unit in `(integralClosure ℤ ℂ) ⧸ Ideal.span {2}`. -/
theorem isParabolicQuadratic_isUnit_quotient_two {c : ℂ} (hc : IsParabolicQuadratic c) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {(2 : integralClosure ℤ ℂ)})
      ⟨4 * c, isParabolicQuadratic_isIntegral_four_mul hc⟩) :=
  Complex.IsParabolicQuadratic.isUnit_quotient_two hc

/-- Bousch--Milnor mod-$2$ unit theorem in
`(integralClosure ℤ (algebraicClosure ℚ ℂ)) ⧸ Ideal.span {2}`: for every parabolic quadratic
parameter $c \in \mathbb{C}$, the algebraic integer $4 c$ maps to a unit modulo $2$. -/
theorem isParabolicQuadratic_isUnit_quotient_two_algebraicClosure {c : ℂ}
    (hc : IsParabolicQuadratic c) :
    IsUnit (Ideal.Quotient.mk
      (Ideal.span {(2 : integralClosure ℤ (algebraicClosure ℚ ℂ))})
      ⟨⟨4 * c, mem_algebraicClosure_iff'.mpr
          (isParabolicQuadratic_isIntegral_four_mul hc).tower_top⟩,
        isIntegral_algebraMap_iff.mp (isParabolicQuadratic_isIntegral_four_mul hc)⟩) :=
  Complex.IsParabolicQuadratic.isUnit_quotient_two_algebraicClosure hc

/-- Fatou's parabolic critical-orbit theorem: if $z_0 \in \mathbb{C}$ is a parabolic
$p$-periodic point of $q_c(z) = z^2 + c$, then the critical point $0$ belongs to the cycle
attracting basin $\mathcal{A}_p(q_c, z_0)$. -/
theorem zero_mem_cycleAttractingBasin_quadraticMap_of_isParabolicPeriodicPt {c z₀ : ℂ} {p : ℕ}
    (hper : Dynamics.IsParabolicPeriodicPt (Complex.quadraticMap c) p z₀) :
    (0 : ℂ) ∈ Dynamics.cycleAttractingBasin (Complex.quadraticMap c) p z₀ :=
  Complex.zero_mem_cycleAttractingBasin_quadraticMap_of_isParabolicPeriodicPt hper

/-- The Chebyshev Misiurewicz parameter $c = -2$ is not parabolic. -/
theorem not_isParabolicQuadratic_neg_two : ¬ IsParabolicQuadratic (-2) :=
  Complex.not_isParabolicQuadratic_neg_two

/-- The parameter $c = -3 / 2$ (where $4 c = -6 \in \mathbb{Z}$ is not a unit modulo $2$) is
not parabolic. -/
theorem not_isParabolicQuadratic_neg_three_halves : ¬ IsParabolicQuadratic (-3 / 2) :=
  Complex.not_isParabolicQuadratic_neg_three_halves

/-- Galois conjugation invariance of `IsParabolicQuadratic`: if $c \in \overline{\mathbb{Q}}$ is
parabolic, then every complex root $z$ of `minpoly ℚ c` is also a parabolic quadratic parameter. -/
theorem IsParabolicQuadratic.of_mem_rootSet_minpoly {c : algebraicClosure ℚ ℂ}
    (hc : IsParabolicQuadratic (c : ℂ)) {z : ℂ} (hz : z ∈ (minpoly ℚ c).rootSet ℂ) :
    IsParabolicQuadratic z := by
  obtain ⟨σ, rfl⟩ := exists_ringEquiv_complex_of_mem_rootSet c hz
  exact hc.map_ringEquiv σ

end ParabolicArithmeticAndGaloisInvariance

/-! ### 2. Explicit Parabolic Cycles at $1/4$, $-3/4$, $-5/4$, and $-7/4$ -/

section ExplicitParabolicCycles

/-- At $c = 1 / 4$, $q_{1/4}$ fixes $z = 1 / 2$ with fixed-point multiplier $1$. -/
theorem isFixedPt_and_fixedPtMultiplier_quadraticMap_quarter :
    Function.IsFixedPt (Complex.quadraticMap (1 / 4)) (1 / 2) ∧
      Dynamics.fixedPtMultiplier (Complex.quadraticMap (1 / 4)) (1 / 2) = 1 := by
  refine ⟨by change (1 / 2 : ℂ) ^ 2 + 1 / 4 = 1 / 2; norm_num, ?_⟩
  rw [Dynamics.fixedPtMultiplier_apply, Complex.deriv_quadraticMap]; norm_num

/-- At $c = -3 / 4$, $q_{-3/4}$ fixes $z = -1 / 2$ with fixed-point multiplier $-1$. -/
theorem isFixedPt_and_fixedPtMultiplier_quadraticMap_neg_three_quarters :
    Function.IsFixedPt (Complex.quadraticMap (-3 / 4)) (-1 / 2) ∧
      Dynamics.fixedPtMultiplier (Complex.quadraticMap (-3 / 4)) (-1 / 2) = -1 := by
  refine ⟨by change (-1 / 2 : ℂ) ^ 2 + (-3 / 4) = -1 / 2; norm_num, ?_⟩
  rw [Dynamics.fixedPtMultiplier_apply, Complex.deriv_quadraticMap]; norm_num

/-- At $c = -5 / 4$, every complex root $z$ of $4 z^2 + 4 z - 1 = 0$ has minimal period $2$ under
$q_{-5/4}$, cycle $\{z, q_{-5/4}(z)\} = \{w \in \mathbb{C} \mid 4 w^2 + 4 w - 1 = 0\}$, and minimal
multiplier $-1$. -/
theorem minimalPeriod_and_minimalMultiplier_quadraticMap_neg_five_quarters {z : ℂ}
    (hz : 4 * z ^ 2 + 4 * z - 1 = 0) :
    Function.minimalPeriod (Complex.quadraticMap (-5 / 4)) z = 2 ∧
      ({z, Complex.quadraticMap (-5 / 4) z} : Set ℂ) =
        {w : ℂ | 4 * w ^ 2 + 4 * w - 1 = 0} ∧
      Dynamics.minimalMultiplier (Complex.quadraticMap (-5 / 4)) z = -1 := by
  set q := Complex.quadraticMap (-5 / 4 : ℂ)
  have hz₁ : q z = -z - 1 := by
    change z ^ 2 + (-5 / 4) = -z - 1; linear_combination hz / 4
  have hper2 : Function.IsPeriodicPt q 2 z := by
    change (q z) ^ 2 + (-5 / 4) = z; rw [hz₁]; linear_combination hz / 4
  have hnot_fix : ¬ Function.IsFixedPt q z := fun hfix ↦ by
    have hf : q z = z := hfix.eq
    rw [hz₁] at hf
    have hz_val : z = -1 / 2 := by linear_combination -hf / 2
    rw [hz_val] at hz; norm_num at hz
  have hmin : Function.minimalPeriod q z = 2 := by
    have hdvd : Function.minimalPeriod q z ∣ 2 := hper2.minimalPeriod_dvd
    have hpos : 0 < Function.minimalPeriod q z :=
      Function.minimalPeriod_pos_iff_mem_periodicPts.mpr ⟨2, two_pos, hper2⟩
    have hne1 : Function.minimalPeriod q z ≠ 1 := fun h1 ↦
      hnot_fix (Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1)
    have hle : Function.minimalPeriod q z ≤ 2 := Nat.le_of_dvd two_pos hdvd
    omega
  refine ⟨hmin, ?_, ?_⟩
  · ext w; simp only [mem_insert_iff, mem_singleton_iff, mem_ofPred_eq, hz₁]
    have hfac : 4 * (w - z) * (w - (-z - 1)) = 4 * w ^ 2 + 4 * w - 1 := by
      linear_combination -hz
    constructor
    · rintro (rfl | rfl)
      · exact hz
      · linear_combination hz
    · intro hw
      have hmul : (w - z) * (w - (-z - 1)) = 0 := by linear_combination (hfac.trans hw) / 4
      exact (mul_eq_zero.mp hmul).imp sub_eq_zero.mp sub_eq_zero.mp
  · rw [Dynamics.minimalMultiplier_def, hmin, Dynamics.periodicMultiplier_eq_prod
      fun _ _ ↦ Complex.differentiableAt_quadraticMap _ _]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Function.iterate_zero_apply,
      Function.iterate_one, Complex.deriv_quadraticMap]
    change 2 * z * (2 * (q z)) = -1
    rw [hz₁]; linear_combination -hz

/-- The parameter $c = -5 / 4$ is a parabolic quadratic parameter. -/
theorem isParabolicQuadratic_neg_five_quarters : IsParabolicQuadratic (-5 / 4) := by
  let z : ℂ := (((-1 + Real.sqrt 2) / 2 : ℝ) : ℂ)
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hz : 4 * z ^ 2 + 4 * z - 1 = 0 := by dsimp [z]; push_cast; linear_combination h2
  obtain ⟨hmin, _, hmult⟩ := minimalPeriod_and_minimalMultiplier_quadraticMap_neg_five_quarters hz
  refine ⟨z, Function.minimalPeriod_pos_iff_mem_periodicPts.mp (by omega), 2, two_pos, ?_⟩
  rw [hmult]; norm_num

/-- At $c = -7 / 4$, every complex root $z$ of $8 z^3 + 4 z^2 - 18 z - 1 = 0$ has minimal period
$3$ under $q_{-7/4}$, cycle
$\{z, q_{-7/4}(z), q_{-7/4}^{[2]}(z)\} = \{w \in \mathbb{C} \mid 8 w^3 + 4 w^2 - 18 w - 1 = 0\}$,
and minimal multiplier $1$. -/
theorem minimalPeriod_and_minimalMultiplier_quadraticMap_neg_seven_quarters {z : ℂ}
    (hz : 8 * z ^ 3 + 4 * z ^ 2 - 18 * z - 1 = 0) :
    Function.minimalPeriod (Complex.quadraticMap (-7 / 4)) z = 3 ∧
      ({z, Complex.quadraticMap (-7 / 4) z,
          (Complex.quadraticMap (-7 / 4))^[2] z} : Set ℂ) =
        {w : ℂ | 8 * w ^ 3 + 4 * w ^ 2 - 18 * w - 1 = 0} ∧
      Dynamics.minimalMultiplier (Complex.quadraticMap (-7 / 4)) z = 1 := by
  set q := Complex.quadraticMap (-7 / 4 : ℂ)
  have hz₁ : q z = z ^ 2 - 7 / 4 := by dsimp only [q]; rw [Complex.quadraticMap_def]; ring
  have hz₂ : q^[2] z = -z ^ 2 - z + 5 / 4 := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hz₁]
    dsimp only [q]; rw [Complex.quadraticMap_def]
    linear_combination ((z - 1 / 2) / 8) * hz
  have hper3 : Function.IsPeriodicPt q 3 z := by
    change q (q^[2] z) = z
    rw [hz₂]; dsimp only [q]; rw [Complex.quadraticMap_def]
    linear_combination ((z + 3 / 2) / 8) * hz
  have hnot_fix : ¬ Function.IsFixedPt q z := fun hfix ↦ by
    have hf : z ^ 2 - 7 / 4 = z := hz₁.symm.trans hfix.eq
    have hz_eq : z = -5 / 2 := by linear_combination (hz - (8 * z + 12) * hf) / 8
    rw [hz_eq] at hf; norm_num at hf
  have hmin : Function.minimalPeriod q z = 3 := by
    have hdvd : Function.minimalPeriod q z ∣ 3 := hper3.minimalPeriod_dvd
    have hpos : 0 < Function.minimalPeriod q z :=
      Function.minimalPeriod_pos_iff_mem_periodicPts.mpr ⟨3, by decide, hper3⟩
    have hne1 : Function.minimalPeriod q z ≠ 1 := fun h1 ↦
      hnot_fix (Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1)
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdvd with h1 | h3
    · exact absurd h1 hne1
    · exact h3
  refine ⟨hmin, ?_, ?_⟩
  · ext w; simp only [mem_insert_iff, mem_singleton_iff, mem_ofPred_eq]
    have hfac : 8 * (w - z) * (w - q z) * (w - q^[2] z) = 8 * w ^ 3 + 4 * w ^ 2 - 18 * w - 1 := by
      rw [hz₁, hz₂]
      linear_combination (-w * (z + 1 / 2) + (z ^ 2 + z / 2 - 1)) * hz
    constructor
    · rintro (rfl | rfl | rfl)
      · exact hz
      · linear_combination -hfac
      · linear_combination -hfac
    · intro hw
      have hmul : ((w - z) * (w - q z)) * (w - q^[2] z) = 0 := by
        linear_combination (hfac.trans hw) / 8
      rcases mul_eq_zero.mp hmul with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
      · exact Or.inr (Or.inr (sub_eq_zero.mp h3))
  · rw [Dynamics.minimalMultiplier_def, hmin, Dynamics.periodicMultiplier_eq_prod
      fun _ _ ↦ Complex.differentiableAt_quadraticMap _ _]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Function.iterate_zero_apply,
      Function.iterate_one, Complex.deriv_quadraticMap]
    change 2 * z * (2 * (q z)) * (2 * (q^[2] z)) = 1
    rw [hz₁, hz₂]; linear_combination -(z ^ 2 + z / 2 - 1) * hz

/-- The parameter $c = -7 / 4$ is a parabolic quadratic parameter. -/
theorem isParabolicQuadratic_neg_seven_quarters : IsParabolicQuadratic (-7 / 4) := by
  let P : ℂ[X] := C 8 * X ^ 3 + C 4 * X ^ 2 - C 18 * X - 1
  have hdeg : P.degree ≠ 0 := by
    have hnd : P.natDegree = 3 := by dsimp [P]; compute_degree!
    rw [degree_eq_natDegree (by intro h0; rw [h0, natDegree_zero] at hnd; omega), hnd]; decide
  obtain ⟨z, hz_root⟩ := IsAlgClosed.exists_root P hdeg
  have hz : 8 * z ^ 3 + 4 * z ^ 2 - 18 * z - 1 = 0 := by simpa [P, IsRoot.def] using hz_root
  obtain ⟨hmin, _, hmult⟩ := minimalPeriod_and_minimalMultiplier_quadraticMap_neg_seven_quarters hz
  refine ⟨z, Function.minimalPeriod_pos_iff_mem_periodicPts.mp (by omega), 1, zero_lt_one, ?_⟩
  rw [pow_one, hmult]

end ExplicitParabolicCycles

/-! ### 3. Real Interval Exclusions and Kronecker--Joukowski Candidate Eliminations -/

section RealExclusionsAndCandidates

/-- Every real parameter $r \in (-3 / 4, 1 / 4)$ belongs to `Complex.mainCardioid`. -/
theorem ofReal_mem_mainCardioid_of_mem_Ioo {r : ℝ} (hr : r ∈ Set.Ioo (-3 / 4 : ℝ) (1 / 4)) :
    (r : ℂ) ∈ Complex.mainCardioid := by
  rcases hr with ⟨hr_lo, hr_hi⟩
  let s : ℝ := Real.sqrt (1 - 4 * r)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_lt : s < 2 := (Real.sqrt_lt' two_pos).mpr (by linarith)
  have hs_sq : s ^ 2 = 1 - 4 * r := Real.sq_sqrt (by linarith)
  refine Complex.mem_mainCardioid_iff.mpr ⟨((1 - s : ℝ) : ℂ), ?_, ?_⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith
  · push_cast; have h : (1 - s) / 2 - (1 - s) ^ 2 / 4 = r := by linear_combination -hs_sq / 4
    exact_mod_cast h.symm

/-- For every $r \in (-3 / 4, 1 / 4)$, $q_r$ admits an attracting fixed point whose basin contains
the critical point $0$. -/
theorem exists_isAttractingFixedPt_and_zero_mem_attractingBasin_of_mem_Ioo {r : ℝ}
    (hr : r ∈ Set.Ioo (-3 / 4 : ℝ) (1 / 4)) :
    ∃ z₀ : ℂ, Dynamics.IsAttractingFixedPt (Complex.quadraticMap (r : ℂ)) z₀ ∧
      (0 : ℂ) ∈ Dynamics.attractingBasin (Complex.quadraticMap (r : ℂ)) z₀ := by
  obtain ⟨z₀, hz₀⟩ :=
    Complex.mem_mainCardioid_iff_exists_isAttractingFixedPt.mp
      (ofReal_mem_mainCardioid_of_mem_Ioo hr)
  have h0 := Complex.zero_mem_cycleAttractingBasin_quadraticMap
    (Dynamics.isAttractingPeriodicPt_one_iff.mpr hz₀)
  obtain ⟨j, hj, hmem⟩ := Dynamics.mem_cycleAttractingBasin_iff.mp h0
  have hj0 : j = 0 := by omega
  exact ⟨z₀, hz₀, by simpa [hj0] using hmem⟩

/-- No real parameter $r \in (-3 / 4, 1 / 4)$ is parabolic. -/
theorem not_isParabolicQuadratic_ofReal_of_mem_Ioo_neg_three_quarters_quarter {r : ℝ}
    (hr : r ∈ Set.Ioo (-3 / 4 : ℝ) (1 / 4)) : ¬ IsParabolicQuadratic (r : ℂ) :=
  Complex.not_isParabolicQuadratic_of_mem_mainCardioid (ofReal_mem_mainCardioid_of_mem_Ioo hr)

/-- Every real parameter $r \in (-5 / 4, -3 / 4)$ belongs to `Complex.periodTwoBulb`. -/
theorem ofReal_mem_periodTwoBulb_of_mem_Ioo {r : ℝ} (hr : r ∈ Set.Ioo (-5 / 4 : ℝ) (-3 / 4)) :
    (r : ℂ) ∈ Complex.periodTwoBulb := by
  rw [Complex.mem_periodTwoBulb_iff,
    show (r : ℂ) + 1 = ((r + 1 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs, abs_lt]
  exact ⟨by linarith [hr.1], by linarith [hr.2]⟩

/-- For every $r \in (-5 / 4, -3 / 4)$, $q_r$ admits an attracting $2$-periodic non-fixed point
whose cycle basin contains the critical point $0$. -/
theorem exists_isAttractingPeriodicPt_two_and_zero_mem_cycleAttractingBasin_of_mem_Ioo {r : ℝ}
    (hr : r ∈ Set.Ioo (-5 / 4 : ℝ) (-3 / 4)) :
    ∃ z₀ : ℂ, Dynamics.IsAttractingPeriodicPt (Complex.quadraticMap (r : ℂ)) 2 z₀ ∧
      ¬ Function.IsFixedPt (Complex.quadraticMap (r : ℂ)) z₀ ∧
      (0 : ℂ) ∈ Dynamics.cycleAttractingBasin (Complex.quadraticMap (r : ℂ)) 2 z₀ := by
  obtain ⟨z₀, hz₀, hnot_fix⟩ :=
    Complex.mem_periodTwoBulb_iff_exists_isAttractingPeriodicPt_two.mp
      (ofReal_mem_periodTwoBulb_of_mem_Ioo hr)
  exact ⟨z₀, hz₀, hnot_fix, Complex.zero_mem_cycleAttractingBasin_quadraticMap hz₀⟩

/-- No real parameter $r \in (-5 / 4, -3 / 4)$ is parabolic. -/
theorem not_isParabolicQuadratic_ofReal_of_mem_Ioo_neg_five_quarters_neg_three_quarters {r : ℝ}
    (hr : r ∈ Set.Ioo (-5 / 4 : ℝ) (-3 / 4)) : ¬ IsParabolicQuadratic (r : ℂ) :=
  Complex.not_isParabolicQuadratic_of_mem_periodTwoBulb (ofReal_mem_periodTwoBulb_of_mem_Ioo hr)

/-- Every real parameter $r \in (-\infty, -2) \cup (1 / 4, +\infty)$ lies outside
`Complex.mandelbrotSet`. -/
theorem ofReal_notMem_mandelbrotSet_of_lt_neg_two_or_quarter_lt {r : ℝ}
    (hr : r < -2 ∨ 1 / 4 < r) : (r : ℂ) ∉ Complex.mandelbrotSet := by
  rw [Complex.ofReal_mem_mandelbrotSet_iff, Set.mem_Icc]
  rcases hr with hlt | hgt <;> intro h <;> linarith [h.1, h.2]

/-- No real parameter $r \in (-\infty, -2) \cup (1 / 4, +\infty)$ is parabolic. -/
theorem not_isParabolicQuadratic_ofReal_of_lt_neg_two_or_quarter_lt {r : ℝ}
    (hr : r < -2 ∨ 1 / 4 < r) : ¬ IsParabolicQuadratic (r : ℂ) :=
  fun hp ↦ ofReal_notMem_mandelbrotSet_of_lt_neg_two_or_quarter_lt hr hp.mem_mandelbrotSet

/-- Real parabolic interval dichotomy: any real parabolic parameter $r \in \mathbb{R}$ equals
$1 / 4$, $-3 / 4$, or $-5 / 4$, or belongs to $[-2, -5 / 4)$. -/
theorem eq_or_mem_Ico_of_isParabolicQuadratic_ofReal {r : ℝ}
    (hr : IsParabolicQuadratic (r : ℂ)) :
    r = 1 / 4 ∨ r = -3 / 4 ∨ r = -5 / 4 ∨ r ∈ Set.Ico (-2 : ℝ) (-5 / 4) := by
  obtain ⟨hlo, hhi⟩ := Complex.ofReal_mem_mandelbrotSet_iff.mp hr.mem_mandelbrotSet
  by_contra! hall
  obtain ⟨hne1, hne2, hne3, hnot_ico⟩ := hall
  rw [Set.mem_Ico, not_and] at hnot_ico
  have hge54 : -5 / 4 ≤ r := not_lt.mp (hnot_ico hlo)
  rcases lt_or_gt_of_ne hne2 with hlt34 | hgt34
  · exact not_isParabolicQuadratic_ofReal_of_mem_Ioo_neg_five_quarters_neg_three_quarters
      ⟨lt_of_le_of_ne hge54 (Ne.symm hne3), hlt34⟩ hr
  · exact not_isParabolicQuadratic_ofReal_of_mem_Ioo_neg_three_quarters_quarter
      ⟨hgt34, lt_of_le_of_ne hhi hne1⟩ hr

/-- If $c \in \overline{\mathbb{Q}}$ is totally real and parabolic, then either
$c \in \{1/4, -3/4, -5/4\}$, or all complex Galois conjugates of $c$ belong to $[-2, -5 / 4)$. -/
theorem eq_or_forall_rootSet_mem_Ico_of_isTotallyRealElem_of_isParabolicQuadratic
    {c : algebraicClosure ℚ ℂ} (htr : IsTotallyRealElem c)
    (hp : IsParabolicQuadratic (c : ℂ)) :
    c = 1 / 4 ∨ c = -3 / 4 ∨ c = -5 / 4 ∨
      ∀ z ∈ (minpoly ℚ c).rootSet ℂ, ∃ r ∈ Set.Ico (-2 : ℝ) (-5 / 4), (r : ℂ) = z := by
  by_cases hc_rat : c = 1 / 4 ∨ c = -3 / 4 ∨ c = -5 / 4
  · rcases hc_rat with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  push Not at hc_rat
  obtain ⟨hne1, hne2, hne3⟩ := hc_rat
  refine Or.inr (Or.inr (Or.inr fun z hz ↦ ?_))
  obtain ⟨r, rfl⟩ := (isTotallyRealElem_iff.mp htr) z hz
  have hr_para : IsParabolicQuadratic (r : ℂ) := hp.of_mem_rootSet_minpoly hz
  have hrat_eq : ∀ q : ℚ, (r : ℝ) = (q : ℝ) → c = (q : algebraicClosure ℚ ℂ) := fun q hq ↦ by
    have haeval_c : (minpoly ℚ c).aeval ((q : ℝ) : ℂ) = 0 := hq ▸ (mem_rootSet.mp hz).2
    have hq_cast : ((q : ℝ) : ℂ) = algebraMap ℚ ℂ q := by push_cast; rfl
    rw [hq_cast, aeval_algebraMap_apply] at haeval_c
    have heval_q : (minpoly ℚ c).eval q = 0 :=
      (RingHom.injective (algebraMap ℚ ℂ)) (haeval_c.trans (map_zero _).symm)
    obtain ⟨g, hg_fac⟩ := dvd_iff_isRoot.mpr heval_q
    have hc_int : IsIntegral ℚ c := Algebra.IsIntegral.isIntegral c
    have hnot_unit : ¬ IsUnit (X - C q : ℚ[X]) := fun hu ↦ by
      have hdeg := natDegree_eq_zero_of_isUnit hu
      rw [natDegree_X_sub_C] at hdeg; omega
    have hg_unit : IsUnit g :=
      ((minpoly.irreducible hc_int).isUnit_or_isUnit hg_fac).resolve_left hnot_unit
    obtain ⟨a, ha⟩ := natDegree_eq_zero.mp (natDegree_eq_zero_of_isUnit hg_unit)
    have hlead := congrArg Polynomial.leadingCoeff hg_fac
    rw [(minpoly.monic hc_int).leadingCoeff, ← ha, leadingCoeff_mul,
      (monic_X_sub_C q).leadingCoeff, leadingCoeff_C, one_mul] at hlead
    have hmin_eq : minpoly ℚ c = X - C q := by rw [hg_fac, ← ha, ← hlead, C_1, mul_one]
    have hc_root := minpoly.aeval ℚ c
    rw [hmin_eq, map_sub, aeval_X, aeval_C, eq_ratCast, sub_eq_zero] at hc_root
    exact hc_root
  rcases eq_or_mem_Ico_of_isParabolicQuadratic_ofReal hr_para with hr1 | hr2 | hr3 | hrico
  · exact False.elim (hne1 (by simpa using hrat_eq (1 / 4) (by norm_num [hr1])))
  · exact False.elim (hne2 (by simpa using hrat_eq (-3 / 4) (by norm_num [hr2])))
  · exact False.elim (hne3 (by simpa using hrat_eq (-5 / 4) (by norm_num [hr3])))
  · exact ⟨r, hrico, rfl⟩

/-- At $c = (\sqrt{5} - 13) / 8$, the quadratic map $q_c$ possesses an attracting periodic point of
minimal period $4$. -/
theorem exists_isAttractingPeriodicPt_four_sqrtFiveMinusThirteenDivEight :
    ∃ z : ℂ,
      Dynamics.IsAttractingPeriodicPt
        (Complex.quadraticMap (sqrtFiveMinusThirteenDivEight : ℂ)) 4 z ∧
      Function.minimalPeriod
        (Complex.quadraticMap (sqrtFiveMinusThirteenDivEight : ℂ)) z = 4 := by
  let cR : ℝ := (Real.sqrt 5 - 13) / 8
  let f : ℝ → ℝ := fun x ↦ x ^ 2 + cR
  have hs_lo : (2236 / 1000 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs_hi : Real.sqrt 5 < 22361 / 10000 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hc_lo : (-13455 / 10000 : ℝ) < cR := by dsimp [cR]; linarith
  have hc_hi : cR < -134548 / 100000 := by dsimp [cR]; linarith
  have horb_bounds : ∀ x ∈ Set.Icc (-3 / 50 : ℝ) (-1 / 20),
      f x ∈ Set.Icc (-13431 / 10000 : ℝ) (-13418 / 10000) ∧
      f^[2] x ∈ Set.Icc (4549 / 10000 : ℝ) (4585 / 10000) ∧
      f^[3] x ∈ Set.Icc (-11386 / 10000 : ℝ) (-11352 / 10000) := fun x ⟨hx1, hx2⟩ ↦ by
    have hsq0 : (1 / 400 : ℝ) ≤ x ^ 2 ∧ x ^ 2 ≤ 9 / 2500 := ⟨by nlinarith, by nlinarith⟩
    have hf1 : -13431 / 10000 ≤ f x ∧ f x ≤ -13418 / 10000 := by
      dsimp [f]; exact ⟨by linarith, by linarith⟩
    have hsq1 : (13418 / 10000 : ℝ) ^ 2 ≤ (f x) ^ 2 ∧ (f x) ^ 2 ≤ (13431 / 10000 : ℝ) ^ 2 :=
      ⟨by nlinarith, by nlinarith⟩
    have hf2 : 4549 / 10000 ≤ f^[2] x ∧ f^[2] x ≤ 4585 / 10000 := by
      change 4549 / 10000 ≤ (f x) ^ 2 + cR ∧ (f x) ^ 2 + cR ≤ 4585 / 10000
      exact ⟨by linarith, by linarith⟩
    have hsq2 : (4549 / 10000 : ℝ) ^ 2 ≤ (f^[2] x) ^ 2 ∧ (f^[2] x) ^ 2 ≤ (4585 / 10000 : ℝ) ^ 2 :=
      ⟨by nlinarith, by nlinarith⟩
    have hf3 : -11386 / 10000 ≤ f^[3] x ∧ f^[3] x ≤ -11352 / 10000 := by
      change -11386 / 10000 ≤ (f^[2] x) ^ 2 + cR ∧ (f^[2] x) ^ 2 + cR ≤ -11352 / 10000
      exact ⟨by linarith, by linarith⟩
    exact ⟨hf1, hf2, hf3⟩
  have hleft_pos : 0 ≤ f^[4] (-3 / 50) - (-3 / 50) := by
    have ha1 : f (-3 / 50) ≤ -134188 / 100000 := by dsimp [f]; nlinarith
    have ha1_lo : -134190 / 100000 ≤ f (-3 / 50) := by dsimp [f]; nlinarith
    have ha2_lo : 4551 / 10000 ≤ f^[2] (-3 / 50) := by
      change 4551 / 10000 ≤ (f (-3 / 50)) ^ 2 + cR; nlinarith
    have ha2_hi : f^[2] (-3 / 50) ≤ 4553 / 10000 := by
      change (f (-3 / 50)) ^ 2 + cR ≤ 4553 / 10000; nlinarith
    have ha3_hi : f^[3] (-3 / 50) ≤ -11381 / 10000 := by
      change (f^[2] (-3 / 50)) ^ 2 + cR ≤ -11381 / 10000; nlinarith
    change 0 ≤ (f^[3] (-3 / 50)) ^ 2 + cR - (-3 / 50); nlinarith
  have hright_neg : f^[4] (-1 / 20) - (-1 / 20) ≤ 0 := by
    have sq_ge_of_le_neg : ∀ {y a : ℝ}, y ≤ -a → 0 ≤ a → a ^ 2 ≤ y ^ 2 := fun {y a} hy ha ↦ by
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (by linarith : y - a ≤ 0) (by linarith : y + a ≤ 0)]
    have hb1_hi : f (-1 / 20) ≤ -(13429 / 10000) := by dsimp [f]; linarith
    have hb1_sq : 180338041 / 100000000 ≤ (f (-1 / 20)) ^ 2 :=
      (by norm_num : (180338041 / 100000000 : ℝ) ≤ (13429 / 10000) ^ 2).trans
        (sq_ge_of_le_neg hb1_hi (by norm_num))
    have hb2_lo : 4578 / 10000 ≤ f^[2] (-1 / 20) := by
      change 4578 / 10000 ≤ (f (-1 / 20)) ^ 2 + cR; linarith
    have hb2_sq : 5239521 / 25000000 ≤ (f^[2] (-1 / 20)) ^ 2 :=
      (by norm_num : (5239521 / 25000000 : ℝ) ≤ (4578 / 10000) ^ 2).trans (by nlinarith)
    have hb3_lo : -11360 / 10000 ≤ f^[3] (-1 / 20) := by
      change -11360 / 10000 ≤ (f^[2] (-1 / 20)) ^ 2 + cR; linarith
    have hb3_hi : f^[3] (-1 / 20) ≤ -11352 / 10000 :=
      (horb_bounds (-1 / 20) ⟨by norm_num, le_rfl⟩).2.2.2
    have hb3_sq : (f^[3] (-1 / 20)) ^ 2 ≤ 20164 / 15625 :=
      (by nlinarith : (f^[3] (-1 / 20)) ^ 2 ≤ (11360 / 10000) ^ 2).trans (by norm_num)
    change (f^[3] (-1 / 20)) ^ 2 + cR - (-1 / 20) ≤ 0; linarith
  have hf_cont : Continuous f := (continuous_pow 2).add continuous_const
  have hcont : ContinuousOn (fun x ↦ f^[4] x - x) (Set.Icc (-3 / 50) (-1 / 20)) :=
    ((hf_cont.iterate 4).sub continuous_id).continuousOn
  obtain ⟨x₀, hx₀_mem, hx₀_zero⟩ := intermediate_value_Icc' (by norm_num : (-3 / 50 : ℝ) ≤ -1 / 20)
    hcont ⟨hright_neg, hleft_pos⟩
  have hx₀_fix : f^[4] x₀ = x₀ := sub_eq_zero.mp hx₀_zero
  obtain ⟨hb1, hb2, hb3⟩ := horb_bounds x₀ hx₀_mem
  set q := Complex.quadraticMap (sqrtFiveMinusThirteenDivEight : ℂ)
  have hcoe_iter : ∀ n : ℕ,
      (Complex.quadraticMap (sqrtFiveMinusThirteenDivEight : ℂ))^[n] (x₀ : ℂ) =
        ((f^[n] x₀ : ℝ) : ℂ) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp only [f, cR, coe_sqrtFiveMinusThirteenDivEight, Complex.quadraticMap_def]
      push_cast; rfl
  have hper4 : Function.IsPeriodicPt q 4 (x₀ : ℂ) := by
    change (Complex.quadraticMap (sqrtFiveMinusThirteenDivEight : ℂ))^[4] (x₀ : ℂ) = (x₀ : ℂ)
    rw [hcoe_iter 4, hx₀_fix]
  have hattr : Dynamics.IsAttractingPeriodicPt q 4 (x₀ : ℂ) := by
    refine ⟨by decide, hper4, ((Complex.differentiable_quadraticMap _).iterate 4) _, ?_⟩
    rw [Dynamics.deriv_iterate_eq_prod fun _ _ ↦ Complex.differentiableAt_quadraticMap _ _]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Complex.deriv_quadraticMap]
    change ‖2 * (Complex.quadraticMap (sqrtFiveMinusThirteenDivEight : ℂ))^[0] (x₀ : ℂ) *
        (2 * (Complex.quadraticMap (sqrtFiveMinusThirteenDivEight : ℂ))^[1] (x₀ : ℂ)) *
        (2 * (Complex.quadraticMap (sqrtFiveMinusThirteenDivEight : ℂ))^[2] (x₀ : ℂ)) *
        (2 * (Complex.quadraticMap (sqrtFiveMinusThirteenDivEight : ℂ))^[3] (x₀ : ℂ))‖ < 1
    rw [hcoe_iter 0, hcoe_iter 1, hcoe_iter 2, hcoe_iter 3]
    have hcast_prod :
        2 * ((f^[0] x₀ : ℝ) : ℂ) * (2 * ((f^[1] x₀ : ℝ) : ℂ)) *
          (2 * ((f^[2] x₀ : ℝ) : ℂ)) * (2 * ((f^[3] x₀ : ℝ) : ℂ)) =
          ((16 * x₀ * f x₀ * f^[2] x₀ * f^[3] x₀ : ℝ) : ℂ) := by
      simp only [Function.iterate_zero_apply, Function.iterate_one]; push_cast; ring
    rw [hcast_prod, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul]
    have ha0 : |x₀| ≤ 3 / 50 := abs_le.mpr ⟨by linarith [hx₀_mem.1], by linarith [hx₀_mem.2]⟩
    have ha1 : |f x₀| ≤ 135 / 100 := abs_le.mpr ⟨by linarith [hb1.1], by linarith [hb1.2]⟩
    have ha2 : |f^[2] x₀| ≤ 46 / 100 := abs_le.mpr ⟨by linarith [hb2.1], by linarith [hb2.2]⟩
    have ha3 : |f^[3] x₀| ≤ 114 / 100 := abs_le.mpr ⟨by linarith [hb3.1], by linarith [hb3.2]⟩
    have h16 : |(16 : ℝ)| = 16 := by norm_num
    rw [h16]
    have hp1 : 16 * |x₀| ≤ 48 / 50 := by linarith
    have hp2 : 16 * |x₀| * |f x₀| ≤ (48 / 50) * (135 / 100) :=
      mul_le_mul hp1 ha1 (abs_nonneg _) (by positivity)
    have hp3 : 16 * |x₀| * |f x₀| * |f^[2] x₀| ≤ (48 / 50) * (135 / 100) * (46 / 100) :=
      mul_le_mul hp2 ha2 (abs_nonneg _) (by positivity)
    have hp4 : 16 * |x₀| * |f x₀| * |f^[2] x₀| * |f^[3] x₀| ≤
        (48 / 50) * (135 / 100) * (46 / 100) * (114 / 100) :=
      mul_le_mul hp3 ha3 (abs_nonneg _) (by positivity)
    linarith
  have hmin4 : Function.minimalPeriod q (x₀ : ℂ) = 4 := by
    have hdvd : Function.minimalPeriod q (x₀ : ℂ) ∣ 4 := hper4.minimalPeriod_dvd
    have hpos : 0 < Function.minimalPeriod q (x₀ : ℂ) :=
      Function.minimalPeriod_pos_iff_mem_periodicPts.mpr ⟨4, by decide, hper4⟩
    have hnot2 : ¬ Function.IsPeriodicPt q 2 (x₀ : ℂ) := fun hp2 ↦ by
      have heq_r : f^[2] x₀ = x₀ := Complex.ofReal_injective ((hcoe_iter 2).symm.trans hp2.eq)
      linarith [hb2.1, hx₀_mem.2]
    have hle : Function.minimalPeriod q (x₀ : ℂ) ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    by_contra hne4
    have hcases : Function.minimalPeriod q (x₀ : ℂ) = 1 ∨
        Function.minimalPeriod q (x₀ : ℂ) = 2 ∨ Function.minimalPeriod q (x₀ : ℂ) = 3 := by omega
    rcases hcases with h1 | h2 | h3
    · exact hnot2 ((Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1).isPeriodicPt 2)
    · exact hnot2 (h2 ▸ Function.isPeriodicPt_minimalPeriod q (x₀ : ℂ))
    · rw [h3] at hdvd; omega
  exact ⟨(x₀ : ℂ), hattr, hmin4⟩

/-- The parameter $c = (\sqrt{5} - 13) / 8$ is not parabolic. -/
theorem not_isParabolicQuadratic_sqrtFiveMinusThirteenDivEight :
    ¬ IsParabolicQuadratic (sqrtFiveMinusThirteenDivEight : ℂ) := by
  obtain ⟨z, hattr, _⟩ := exists_isAttractingPeriodicPt_four_sqrtFiveMinusThirteenDivEight
  exact Complex.not_isParabolicQuadratic_of_isAttractingPeriodicPt hattr

/-- The conjugate parameter $c = (-\sqrt{5} - 13) / 8$ is not parabolic. -/
theorem not_isParabolicQuadratic_negSqrtFiveMinusThirteenDivEight :
    ¬ IsParabolicQuadratic (negSqrtFiveMinusThirteenDivEight : ℂ) := fun hp ↦
  not_isParabolicQuadratic_sqrtFiveMinusThirteenDivEight (hp.of_mem_rootSet_minpoly
    coe_sqrtFive_mem_rootSet_negSqrtFiveMinusThirteenDivEight)

end RealExclusionsAndCandidates

/-! ### 4. Complete Classification of Totally Real Parabolic Parameters -/

section TotallyRealParabolicClassification

/-- **Buff--Koch classification (forward direction)**: every totally real parameter
$c \in \overline{\mathbb{Q}}$ for which $q_c(z) = z^2 + c$ has a parabolic cycle belongs to
$\{1 / 4, -3 / 4, -5 / 4, -7 / 4\}$. -/
theorem eq_of_isTotallyRealElem_of_isParabolicQuadratic {c : algebraicClosure ℚ ℂ}
    (htr : IsTotallyRealElem c) (hp : IsParabolicQuadratic (c : ℂ)) :
    c = 1 / 4 ∨ c = -3 / 4 ∨ c = -5 / 4 ∨ c = -7 / 4 := by
  rcases eq_or_forall_rootSet_mem_Ico_of_isTotallyRealElem_of_isParabolicQuadratic htr hp
      with rfl | rfl | rfl | hroots
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · let b : algebraicClosure ℚ ℂ := 4 * c + 6
    have hb_tr : IsTotallyRealElem b :=
      ((isTotallyRealElem_natCast 4).mul htr).add (isTotallyRealElem_natCast 6)
    have hb_coe : (b : ℂ) = 4 * (c : ℂ) + 6 := rfl
    have hb_int : IsIntegral ℤ (b : ℂ) := by
      rw [hb_coe]; exact (isParabolicQuadratic_isIntegral_four_mul hp).add (isIntegral_intCast 6)
    have hb_roots : ∀ w ∈ (minpoly ℚ b).rootSet ℂ, ∃ s ∈ Set.Ico (-2 : ℝ) 1, (s : ℂ) = w := by
      intro w hw
      obtain ⟨σ, rfl⟩ := exists_ringEquiv_complex_of_mem_rootSet b hw
      have hσc_mem : σ (c : ℂ) ∈ (minpoly ℚ c).rootSet ℂ := by
        rw [mem_rootSet]
        refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral c), ?_⟩
        let ψ : ℂ →+* ℂ := σ.toRingHom
        have hcomp : ψ.comp (algebraMap ℚ ℂ) = algebraMap ℚ ℂ := Subsingleton.elim _ _
        change (minpoly ℚ c).aeval (ψ (c : ℂ)) = 0
        rw [aeval_def, ← hcomp, ← hom_eval₂, ← aeval_def, ← minpoly_rat_coe_algebraicClosure c,
          minpoly.aeval ℚ (c : ℂ), map_zero]
      obtain ⟨r, ⟨hr_lo, hr_hi⟩, hrc⟩ := hroots (σ (c : ℂ)) hσc_mem
      refine ⟨4 * r + 6, ⟨by linarith, by linarith⟩, ?_⟩
      rw [hb_coe, map_add, map_mul, map_ofNat, map_ofNat, ← hrc]; push_cast; rfl
    rcases eq_of_isTotallyRealElem_and_isIntegral_and_rootSet_mem_Ico_neg_two_one
        hb_tr hb_int hb_roots with hb | hb | hb | hb | hb
    · exfalso
      have hc2 : (c : ℂ) = -2 := by rw [hb_coe] at hb; linear_combination hb / 4
      exact not_isParabolicQuadratic_neg_two (hc2 ▸ hp)
    · refine Or.inr (Or.inr (Or.inr (Subtype.ext ?_)))
      change (c : ℂ) = (-7 / 4 : ℂ); rw [hb_coe] at hb; linear_combination hb / 4
    · exfalso
      have hc32 : (c : ℂ) = -3 / 2 := by rw [hb_coe] at hb; linear_combination hb / 4
      exact not_isParabolicQuadratic_neg_three_halves (hc32 ▸ hp)
    · exfalso
      have hc_eq : (c : ℂ) = (sqrtFiveMinusThirteenDivEight : ℂ) := by
        rw [hb_coe] at hb; rw [coe_sqrtFiveMinusThirteenDivEight]
        push_cast at hb ⊢; linear_combination hb / 4
      exact not_isParabolicQuadratic_sqrtFiveMinusThirteenDivEight (hc_eq ▸ hp)
    · exfalso
      have hc_eq : (c : ℂ) = (negSqrtFiveMinusThirteenDivEight : ℂ) := by
        rw [hb_coe] at hb; rw [coe_negSqrtFiveMinusThirteenDivEight]
        push_cast at hb ⊢; linear_combination hb / 4
      exact not_isParabolicQuadratic_negSqrtFiveMinusThirteenDivEight (hc_eq ▸ hp)

/-- **Buff--Koch theorem**: an algebraic parameter $c \in \overline{\mathbb{Q}}$ is totally real
and has a parabolic cycle under $z \mapsto z^2 + c$ if and only if
$c \in \{1 / 4, -3 / 4, -5 / 4, -7 / 4\}$. -/
theorem isTotallyRealElem_and_isParabolicQuadratic_iff (c : algebraicClosure ℚ ℂ) :
    IsTotallyRealElem c ∧ IsParabolicQuadratic (c : ℂ) ↔
      c = 1 / 4 ∨ c = -3 / 4 ∨ c = -5 / 4 ∨ c = -7 / 4 := by
  constructor
  · rintro ⟨htr, hp⟩; exact eq_of_isTotallyRealElem_of_isParabolicQuadratic htr hp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨isTotallyRealElem_one_div_four,
        by push_cast; exact Complex.isParabolicQuadratic_quarter⟩
    · exact ⟨isTotallyRealElem_neg_three_div_four,
        by push_cast; exact Complex.isParabolicQuadratic_neg_three_quarters⟩
    · exact ⟨isTotallyRealElem_neg_five_div_four,
        by push_cast; exact isParabolicQuadratic_neg_five_quarters⟩
    · exact ⟨isTotallyRealElem_neg_seven_div_four,
        by push_cast; exact isParabolicQuadratic_neg_seven_quarters⟩

/-- The set of totally real parabolic quadratic parameters in `algebraicClosure ℚ ℂ` equals
$\{1 / 4, -3 / 4, -5 / 4, -7 / 4\}$. -/
theorem setOf_isTotallyRealElem_and_isParabolicQuadratic :
    {c : algebraicClosure ℚ ℂ | IsTotallyRealElem c ∧ IsParabolicQuadratic (c : ℂ)} =
      {1 / 4, -3 / 4, -5 / 4, -7 / 4} := by
  ext c
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff,
    isTotallyRealElem_and_isParabolicQuadratic_iff]

/-- Ambient complex-plane formulation of the Buff--Koch classification: a parameter
$c \in \mathbb{C}$ is parabolic with all complex roots of $\mathrm{minpoly}_{\mathbb{Q}}(c)$ real
if and only if $c \in \{1 / 4, -3 / 4, -5 / 4, -7 / 4\}$. -/
theorem isParabolicQuadratic_and_forall_rootSet_im_eq_zero_iff {c : ℂ} :
    (IsParabolicQuadratic c ∧ ∀ z ∈ (minpoly ℚ c).rootSet ℂ, z.im = 0) ↔
      c = 1 / 4 ∨ c = -3 / 4 ∨ c = -5 / 4 ∨ c = -7 / 4 := by
  constructor
  · rintro ⟨hp, him⟩
    let c_alg : algebraicClosure ℚ ℂ := ⟨c, isParabolicQuadratic_mem_algebraicClosure hp⟩
    have htr : IsTotallyRealElem c_alg :=
      (isTotallyRealElem_iff_forall_mem_rootSet_im_eq_zero c_alg).mpr him
    rcases eq_of_isTotallyRealElem_of_isParabolicQuadratic htr hp with h | h | h | h
    · exact Or.inl (by
        have hc := congrArg ((↑) : algebraicClosure ℚ ℂ → ℂ) h
        push_cast at hc; exact hc)
    · exact Or.inr (Or.inl (by
        have hc := congrArg ((↑) : algebraicClosure ℚ ℂ → ℂ) h
        push_cast at hc; exact hc))
    · exact Or.inr (Or.inr (Or.inl (by
        have hc := congrArg ((↑) : algebraicClosure ℚ ℂ → ℂ) h
        push_cast at hc; exact hc)))
    · exact Or.inr (Or.inr (Or.inr (by
        have hc := congrArg ((↑) : algebraicClosure ℚ ℂ → ℂ) h
        push_cast at hc; exact hc)))
  · have hrat_im : ∀ q : ℚ, ∀ z ∈ (minpoly ℚ (q : ℂ)).rootSet ℂ, z.im = 0 := fun q z hz ↦ by
      have hq_alg : (q : ℂ) = ((q : algebraicClosure ℚ ℂ) : ℂ) := by push_cast; rfl
      rw [hq_alg] at hz
      exact (isTotallyRealElem_iff_forall_mem_rootSet_im_eq_zero
        (q : algebraicClosure ℚ ℂ)).mp (isTotallyRealElem_ratCast q) z hz
    rintro (rfl | rfl | rfl | rfl)
    · refine ⟨Complex.isParabolicQuadratic_quarter, fun z hz ↦ ?_⟩
      exact hrat_im (1 / 4) z (by push_cast; exact hz)
    · refine ⟨Complex.isParabolicQuadratic_neg_three_quarters, fun z hz ↦ ?_⟩
      exact hrat_im (-3 / 4) z (by push_cast; exact hz)
    · refine ⟨isParabolicQuadratic_neg_five_quarters, fun z hz ↦ ?_⟩
      exact hrat_im (-5 / 4) z (by push_cast; exact hz)
    · refine ⟨isParabolicQuadratic_neg_seven_quarters, fun z hz ↦ ?_⟩
      exact hrat_im (-7 / 4) z (by push_cast; exact hz)

end TotallyRealParabolicClassification

end Papers.arxiv_2211_15725

end
