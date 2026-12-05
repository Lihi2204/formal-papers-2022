module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Lessard, "The Analysis of
   Optimization Algorithms, A Dissipativity Approach", arXiv:2205.14264 (v1),
   https://arxiv.org/abs/2205.14264, DOI: https://doi.org/10.1109/MCS.2022.3157115. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.Conic.YakubovichSLemma
public import PaperLib.Optimization.FirstOrder.ConvexProjection
public import PaperLib.Optimization.FirstOrder.StrongSmooth

import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Supply Rates and Oracle Classes for Optimization Algorithms

Quadratic supply rates, oracle classes, S-procedure identities, and nestedness relations for
sector-bounded ($\mathcal{C}_{m,L}$), slope-restricted ($\mathcal{M}_{m,L}$), and smooth strongly
convex ($\mathcal{F}_{m,L}$) optimization oracles on real inner product spaces.

## Main declarations

* `Papers.arxiv_2205_14264.sectorSupplyRate`, `Papers.arxiv_2205_14264.InSectorClass`,
  `Papers.arxiv_2205_14264.sectorMatrix`: sector supply rate, sector-bounded oracle class,
  and $2 \times 2$ sector matrix.
* `Papers.arxiv_2205_14264.sectorSupplyRate_eq_norm_lower`,
  `Papers.arxiv_2205_14264.sectorSupplyRate_eq_norm_upper`,
  `Papers.arxiv_2205_14264.sectorSupplyRate_eq_inner_lower`,
  `Papers.arxiv_2205_14264.sectorSupplyRate_eq_inner_upper`,
  `Papers.arxiv_2205_14264.norm_le_of_sectorSupplyRate_nonpos`,
  `Papers.arxiv_2205_14264.inner_le_of_sectorSupplyRate_nonpos`,
  `Papers.arxiv_2205_14264.passiveSupplyRate`,
  `Papers.arxiv_2205_14264.tendsto_div_sectorSupplyRate_zero`,
  `Papers.arxiv_2205_14264.sectorSupplyRate_one_sub_one_add_nonpos_iff`: S-procedure algebraic
  identities, norm/inner-product consequences, small-gain, passivity limit, and multiplicative
  noise characterization.
* `Papers.arxiv_2205_14264.lossless_sProcedure_iff`,
  `Papers.arxiv_2205_14264.normBoundTargetMatrix`,
  `Papers.arxiv_2205_14264.sector_norm_lmi_iff_eq`: lossless S-procedure equivalence and unique
  multiplier $\lambda = (L - m) / (2m)$ for the $2 \times 2$ norm-bound LMI.
* `Papers.arxiv_2205_14264.slopeSupplyRate`, `Papers.arxiv_2205_14264.InSlopeClass`,
  `Papers.arxiv_2205_14264.inSlopeClass_zero_one_proximalMap`,
  `Papers.arxiv_2205_14264.inSlopeClass_zero_one_convexProj`,
  `Papers.arxiv_2205_14264.IsMonotoneSubdiff`,
  `Papers.arxiv_2205_14264.isMonotoneSubdiff_subdifferential`: slope-restricted supply rate,
  proximal/projection membership in $\mathcal{M}_{0, 1}$, and monotone subdifferentials.
* `Papers.arxiv_2205_14264.smoothStrongConvexSupplyRate`,
  `Papers.arxiv_2205_14264.InSmoothStrongConvexClass`,
  `Papers.arxiv_2205_14264.smoothStrongConvexSupplyRate_le_sub`: smooth strongly convex supply
  rate and potential-difference dissipation inequality.
* `Papers.arxiv_2205_14264.inSlopeClass_of_inSmoothStrongConvexClass`,
  `Papers.arxiv_2205_14264.inSectorClass_of_inSlopeClass`,
  `Papers.arxiv_2205_14264.inSmoothStrongConvexClass_of_inSlopeClass_real`: nestedness
  $\mathcal{F}_{m, L} \subseteq \mathcal{M}_{m, L} \subseteq \mathcal{C}_{m, L}$ and the
  one-dimensional converse $\mathcal{M}_{m, L} \subseteq \mathcal{F}_{m, L}$.

## Source correspondence

Formalized from `main.tex` (`arXiv:2205.14264v1`): Section 4.1, Section 4.2, Section 4.3
(`\label{eq:strcvx}`, Theorem 1), Section 4.5 (nestedness and 1D converse), and Appendix B.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter PaperLib Set
open scoped InnerProductSpace Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2205_14264

/-! ### Sector-Bounded Supply Rate and Oracle Class -/

section SectorSupply

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Quadratic supply rate `m * L * ‖y‖ ^ 2 - (L + m) * ⟪y, u⟫_ℝ + ‖u‖ ^ 2` for a sector-bounded
input-output pair `(y, u)` with sector bounds `(m, L)`. -/
def sectorSupplyRate (m L : ℝ) (y u : H) : ℝ :=
  m * L * ‖y‖ ^ 2 - (L + m) * ⟪y, u⟫_ℝ + ‖u‖ ^ 2

/-- Definitional expansion of `sectorSupplyRate`. -/
lemma sectorSupplyRate_def (m L : ℝ) (y u : H) :
    sectorSupplyRate m L y u = m * L * ‖y‖ ^ 2 - (L + m) * ⟪y, u⟫_ℝ + ‖u‖ ^ 2 := rfl

/-- Evaluation formula for `sectorSupplyRate`. -/
@[simp, grind =]
lemma sectorSupplyRate_apply (m L : ℝ) (y u : H) :
    sectorSupplyRate m L y u = m * L * ‖y‖ ^ 2 - (L + m) * ⟪y, u⟫_ℝ + ‖u‖ ^ 2 := rfl

/-- Evaluating `sectorSupplyRate` at `y = 0` yields `‖u‖ ^ 2`. -/
lemma sectorSupplyRate_zero_left (m L : ℝ) (u : H) : sectorSupplyRate m L 0 u = ‖u‖ ^ 2 := by simp

/-- Evaluating `sectorSupplyRate` at `u = 0` yields `m * L * ‖y‖ ^ 2`. -/
lemma sectorSupplyRate_zero_right (m L : ℝ) (y : H) :
    sectorSupplyRate m L y 0 = m * L * ‖y‖ ^ 2 := by simp

/-- Simultaneous negation of `y` and `u` leaves `sectorSupplyRate` invariant. -/
lemma sectorSupplyRate_neg (m L : ℝ) (y u : H) :
    sectorSupplyRate m L (-y) (-u) = sectorSupplyRate m L y u := by simp

/-- Homogeneous scaling of `sectorSupplyRate` by a real scalar `c`. -/
lemma sectorSupplyRate_smul (m L c : ℝ) (y u : H) :
    sectorSupplyRate m L (c • y) (c • u) = c ^ 2 * sectorSupplyRate m L y u := by
  simp only [sectorSupplyRate_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, real_inner_smul_right]
  ring

/-- Inner-product factorization `sectorSupplyRate m L y u = ⟪u - m • y, u - L • y⟫_ℝ`. -/
theorem sectorSupplyRate_eq_inner_factor (m L : ℝ) (y u : H) :
    sectorSupplyRate m L y u = ⟪u - m • y, u - L • y⟫_ℝ := by
  rw [sectorSupplyRate_apply, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm u y]
  ring

/-- Membership of `φ : H → H` in the sector-bounded class with bounds `(m, L)`:
every input-output pair `(y, φ y)` satisfies `sectorSupplyRate m L y (φ y) ≤ 0`. -/
def InSectorClass (m L : ℝ) (φ : H → H) : Prop :=
  ∀ y : H, sectorSupplyRate m L y (φ y) ≤ 0

/-- Definitional expansion of `InSectorClass`. -/
lemma inSectorClass_def (m L : ℝ) (φ : H → H) :
    InSectorClass m L φ = ∀ y : H, sectorSupplyRate m L y (φ y) ≤ 0 := rfl

/-- Characterization of `InSectorClass` as pointwise nonpositivity of `sectorSupplyRate`. -/
@[simp, grind =]
theorem inSectorClass_iff {m L : ℝ} {φ : H → H} :
    InSectorClass m L φ ↔ ∀ y : H, sectorSupplyRate m L y (φ y) ≤ 0 := Iff.rfl

/-- Pointwise sector supply rate bound for a map in `InSectorClass m L`. -/
theorem InSectorClass.apply {m L : ℝ} {φ : H → H} (hφ : InSectorClass m L φ) (y : H) :
    sectorSupplyRate m L y (φ y) ≤ 0 := hφ y

end SectorSupply

section SectorMatrix

/-- Symmetric $2 \times 2$ matrix representing the sector supply rate quadratic form with sector
bounds `(m, L)`. -/
def sectorMatrix (m L : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => m * L
    | 0, 1 => -(L + m) / 2
    | 1, 0 => -(L + m) / 2
    | 1, 1 => 1

/-- Definitional expansion of `sectorMatrix`. -/
lemma sectorMatrix_def (m L : ℝ) :
    sectorMatrix m L =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => m * L
        | 0, 1 => -(L + m) / 2
        | 1, 0 => -(L + m) / 2
        | 1, 1 => 1 := rfl

@[simp, grind =] lemma sectorMatrix_zero_zero (m L : ℝ) : sectorMatrix m L 0 0 = m * L := rfl
@[simp, grind =] lemma sectorMatrix_zero_one (m L : ℝ) : sectorMatrix m L 0 1 = -(L + m) / 2 := rfl
@[simp, grind =] lemma sectorMatrix_one_zero (m L : ℝ) : sectorMatrix m L 1 0 = -(L + m) / 2 := rfl
@[simp, grind =] lemma sectorMatrix_one_one (m L : ℝ) : sectorMatrix m L 1 1 = 1 := rfl

/-- `sectorMatrix m L` is symmetric for all `m, L : ℝ`. -/
theorem isSymm_sectorMatrix (m L : ℝ) : (sectorMatrix m L).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Evaluating the quadratic form of `sectorMatrix m L` on `![a, b]` recovers
`sectorSupplyRate m L a b`. -/
theorem dotProduct_sectorMatrix_mulVec (m L a b : ℝ) :
    ![a, b] ⬝ᵥ sectorMatrix m L *ᵥ ![a, b] = sectorSupplyRate m L a b := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, sectorMatrix_zero_zero, sectorMatrix_zero_one,
    sectorMatrix_one_zero, sectorMatrix_one_one, sectorSupplyRate_apply, Real.norm_eq_abs,
    sq_abs, RCLike.inner_apply, conj_trivial]
  ring

end SectorMatrix

/-! ### S-Procedure Algebraic Identities, Bounds, Special Cases, and Lossless S-Lemma -/

section SProcedureIdentities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Lower-norm sum-of-squares identity for `sectorSupplyRate` when `m ≠ 0`. -/
theorem sectorSupplyRate_eq_norm_lower {m : ℝ} (hm : m ≠ 0) (L : ℝ) (y u : H) :
    sectorSupplyRate m L y u =
      (L - m) / (2 * m) * (m ^ 2 * ‖y‖ ^ 2 - ‖u‖ ^ 2) +
        (L + m) / (2 * m) * ‖m • y - u‖ ^ 2 := by
  rw [sectorSupplyRate_apply, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left]
  field_simp [hm]; ring

/-- Upper-norm sum-of-squares identity for `sectorSupplyRate` when `L ≠ 0`. -/
theorem sectorSupplyRate_eq_norm_upper (m : ℝ) {L : ℝ} (hL : L ≠ 0) (y u : H) :
    sectorSupplyRate m L y u =
      (L - m) / (2 * L) * (‖u‖ ^ 2 - L ^ 2 * ‖y‖ ^ 2) +
        (L + m) / (2 * L) * ‖u - L • y‖ ^ 2 := by
  rw [sectorSupplyRate_apply, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right, real_inner_comm u y]
  field_simp [hL]; ring

/-- Lower-inner-product sum-of-squares identity for `sectorSupplyRate`. -/
theorem sectorSupplyRate_eq_inner_lower (m L : ℝ) (y u : H) :
    sectorSupplyRate m L y u =
      (L - m) * (m * ‖y‖ ^ 2 - ⟪u, y⟫_ℝ) + ‖m • y - u‖ ^ 2 := by
  rw [sectorSupplyRate_apply, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, real_inner_comm u y]
  ring

/-- Upper-inner-product sum-of-squares identity for `sectorSupplyRate`. -/
theorem sectorSupplyRate_eq_inner_upper (m L : ℝ) (y u : H) :
    sectorSupplyRate m L y u =
      (L - m) * (⟪u, y⟫_ℝ - L * ‖y‖ ^ 2) + ‖u - L • y‖ ^ 2 := by
  rw [sectorSupplyRate_apply, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right, real_inner_comm u y]
  ring

/-- Inner-product sector bounds `m * ‖y‖ ^ 2 ≤ ⟪u, y⟫_ℝ` and `⟪u, y⟫_ℝ ≤ L * ‖y‖ ^ 2` implied by
`sectorSupplyRate m L y u ≤ 0` whenever `m ≤ L`. -/
theorem inner_le_of_sectorSupplyRate_nonpos {m L : ℝ} (hmL : m ≤ L) {y u : H}
    (h : sectorSupplyRate m L y u ≤ 0) :
    m * ‖y‖ ^ 2 ≤ ⟪u, y⟫_ℝ ∧ ⟪u, y⟫_ℝ ≤ L * ‖y‖ ^ 2 := by
  rcases hmL.eq_or_lt with hEq | hlt
  · subst hEq
    rw [sectorSupplyRate_eq_inner_lower] at h
    have hu : u = m • y :=
      (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (m • y - u)]))).symm
    subst hu
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact ⟨le_rfl, le_rfl⟩
  · have hLm : 0 < L - m := sub_pos.mpr hlt
    have h1 := sectorSupplyRate_eq_inner_lower m L y u
    have h2 := sectorSupplyRate_eq_inner_upper m L y u
    have hlow : (L - m) * (m * ‖y‖ ^ 2 - ⟪u, y⟫_ℝ) ≤ 0 := by nlinarith [sq_nonneg ‖m • y - u‖]
    have hupp : (L - m) * (⟪u, y⟫_ℝ - L * ‖y‖ ^ 2) ≤ 0 := by nlinarith [sq_nonneg ‖u - L • y‖]
    exact ⟨sub_nonpos.mp (nonpos_of_mul_nonpos_right hlow hLm),
      sub_nonpos.mp (nonpos_of_mul_nonpos_right hupp hLm)⟩

/-- Lower norm bound `m * ‖y‖ ≤ ‖u‖` implied by `sectorSupplyRate m L y u ≤ 0` for all `m ≤ L`. -/
theorem mul_norm_le_of_sectorSupplyRate_nonpos {m L : ℝ} (hmL : m ≤ L) {y u : H}
    (h : sectorSupplyRate m L y u ≤ 0) : m * ‖y‖ ≤ ‖u‖ := by
  by_cases hm : m ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hm (norm_nonneg y)).trans (norm_nonneg u)
  · push Not at hm
    rcases hmL.eq_or_lt with hEq | hlt
    · subst hEq
      rw [sectorSupplyRate_eq_inner_lower] at h
      have hu : u = m • y :=
        (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (m • y - u)]))).symm
      rw [hu, norm_smul, Real.norm_of_nonneg hm.le]
    · have hid := sectorSupplyRate_eq_norm_lower hm.ne' L y u
      have hc1 : 0 < (L - m) / (2 * m) := div_pos (sub_pos.mpr hlt) (by positivity)
      have hc2 : 0 ≤ (L + m) / (2 * m) := div_nonneg (by linarith) (by linarith)
      have hprod : (L - m) / (2 * m) * (m ^ 2 * ‖y‖ ^ 2 - ‖u‖ ^ 2) ≤ 0 := by
        nlinarith [sq_nonneg ‖m • y - u‖]
      have hsq : m ^ 2 * ‖y‖ ^ 2 ≤ ‖u‖ ^ 2 := sub_nonpos.mp (nonpos_of_mul_nonpos_right hprod hc1)
      have hmy : 0 ≤ m * ‖y‖ := mul_nonneg hm.le (norm_nonneg y)
      nlinarith [norm_nonneg u]

/-- Two-sided norm bounds `m * ‖y‖ ≤ ‖u‖` and `‖u‖ ≤ L * ‖y‖` implied by
`sectorSupplyRate m L y u ≤ 0` whenever `m ≤ L` and `0 ≤ m + L`. -/
theorem norm_le_of_sectorSupplyRate_nonpos {m L : ℝ} (hmL : m ≤ L) (hmL0 : 0 ≤ m + L) {y u : H}
    (h : sectorSupplyRate m L y u ≤ 0) : m * ‖y‖ ≤ ‖u‖ ∧ ‖u‖ ≤ L * ‖y‖ := by
  refine ⟨mul_norm_le_of_sectorSupplyRate_nonpos hmL h, ?_⟩
  have hL_nonneg : 0 ≤ L := by linarith
  rcases hL_nonneg.eq_or_lt with hL0 | hLpos
  · have hm0 : m = 0 := by linarith
    subst hL0 hm0
    simp only [sectorSupplyRate_apply, mul_zero, zero_mul, zero_add, sub_zero] at h
    have hu0 : ‖u‖ = 0 := by nlinarith [norm_nonneg u]
    simp [hu0]
  · rcases hmL.eq_or_lt with hEq | hlt
    · subst hEq
      rw [sectorSupplyRate_eq_inner_upper] at h
      have hu : u = m • y :=
        sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (u - m • y)]))
      rw [hu, norm_smul, Real.norm_of_nonneg hLpos.le]
    · have hid := sectorSupplyRate_eq_norm_upper m hLpos.ne' y u
      have hc1 : 0 < (L - m) / (2 * L) := div_pos (sub_pos.mpr hlt) (by positivity)
      have hc2 : 0 ≤ (L + m) / (2 * L) := div_nonneg (by linarith) (by positivity)
      have hprod : (L - m) / (2 * L) * (‖u‖ ^ 2 - L ^ 2 * ‖y‖ ^ 2) ≤ 0 := by
        nlinarith [sq_nonneg ‖u - L • y‖]
      have hsq : ‖u‖ ^ 2 ≤ L ^ 2 * ‖y‖ ^ 2 := sub_nonpos.mp (nonpos_of_mul_nonpos_right hprod hc1)
      have hLy : 0 ≤ L * ‖y‖ := mul_nonneg hLpos.le (norm_nonneg y)
      nlinarith [norm_nonneg u]

/-- Small-gain specialization of `sectorSupplyRate` at `m = -γ` and `L = γ`. -/
theorem sectorSupplyRate_neg_self (γ : ℝ) (y u : H) :
    sectorSupplyRate (-γ) γ y u = ‖u‖ ^ 2 - γ ^ 2 * ‖y‖ ^ 2 := by
  rw [sectorSupplyRate_apply]; ring

/-- Small-gain norm bound `‖u‖ ≤ γ * ‖y‖` equivalent to `sectorSupplyRate (-γ) γ y u ≤ 0` for
`0 ≤ γ`. -/
theorem sectorSupplyRate_neg_self_nonpos_iff {γ : ℝ} (hγ : 0 ≤ γ) (y u : H) :
    sectorSupplyRate (-γ) γ y u ≤ 0 ↔ ‖u‖ ≤ γ * ‖y‖ := by
  rw [sectorSupplyRate_neg_self, sub_nonpos]
  have hLy : 0 ≤ γ * ‖y‖ := mul_nonneg hγ (norm_nonneg y)
  exact ⟨fun h ↦ by nlinarith [norm_nonneg u], fun h ↦ by nlinarith [norm_nonneg u]⟩

/-- Passivity supply rate `-⟪y, u⟫_ℝ` obtained as the `L → ∞` limit of `sectorSupplyRate 0 L / L`.
-/
def passiveSupplyRate (y u : H) : ℝ := -⟪y, u⟫_ℝ

/-- Definitional expansion of `passiveSupplyRate`. -/
lemma passiveSupplyRate_def (y u : H) : passiveSupplyRate y u = -⟪y, u⟫_ℝ := rfl

/-- Evaluation formula for `passiveSupplyRate`. -/
@[simp, grind =]
lemma passiveSupplyRate_apply (y u : H) : passiveSupplyRate y u = -⟪y, u⟫_ℝ := rfl

/-- Nonpositivity of `passiveSupplyRate y u` is equivalent to `0 ≤ ⟪y, u⟫_ℝ`. -/
theorem passiveSupplyRate_nonpos_iff (y u : H) : passiveSupplyRate y u ≤ 0 ↔ 0 ≤ ⟪y, u⟫_ℝ := by
  rw [passiveSupplyRate_apply, neg_nonpos]

/-- Dividing `sectorSupplyRate 0 L y u` by `L` converges to `passiveSupplyRate y u` as
`L → atTop`. -/
theorem tendsto_div_sectorSupplyRate_zero (y u : H) :
    Tendsto (fun L : ℝ ↦ sectorSupplyRate 0 L y u / L) atTop (𝓝 (passiveSupplyRate y u)) := by
  have heq : ∀ᶠ L : ℝ in atTop,
      sectorSupplyRate 0 L y u / L = passiveSupplyRate y u + ‖u‖ ^ 2 / L := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    rw [sectorSupplyRate_apply, passiveSupplyRate_apply]
    field_simp [hL.ne']; ring
  rw [tendsto_congr' heq]
  simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := ‖u‖ ^ 2)).div_atTop tendsto_id)

/-- Multiplicative noise characterization: `sectorSupplyRate (1 - ε) (1 + ε) y u ≤ 0` is
equivalent to `‖u - y‖ ≤ ε * ‖y‖` for `0 ≤ ε`. -/
theorem sectorSupplyRate_one_sub_one_add_nonpos_iff {ε : ℝ} (hε : 0 ≤ ε) (y u : H) :
    sectorSupplyRate (1 - ε) (1 + ε) y u ≤ 0 ↔ ‖u - y‖ ≤ ε * ‖y‖ := by
  have hid : sectorSupplyRate (1 - ε) (1 + ε) y u = ‖u - y‖ ^ 2 - ε ^ 2 * ‖y‖ ^ 2 := by
    rw [sectorSupplyRate_apply, norm_sub_sq_real, real_inner_comm u y]; ring
  rw [hid, sub_nonpos]
  have hεy : 0 ≤ ε * ‖y‖ := mul_nonneg hε (norm_nonneg y)
  exact ⟨fun h ↦ by nlinarith [norm_nonneg (u - y)], fun h ↦ by nlinarith [norm_nonneg (u - y)]⟩

end SProcedureIdentities

section LosslessSProcedure

/-- **Lossless S-procedure**: for real symmetric matrices `S` and `Q` satisfying Slater strict
feasibility `∃ x₀, x₀ ⬝ᵥ S *ᵥ x₀ < 0`, the quadratic implication
`∀ x, x ⬝ᵥ S *ᵥ x ≤ 0 → x ⬝ᵥ Q *ᵥ x ≤ 0` holds if and only if there exists `lam ≥ 0` such that
`lam • Q ≤ S` in the Loewner order. -/
theorem lossless_sProcedure_iff {n : Type*} [Fintype n] {S Q : Matrix n n ℝ}
    (hS : S.IsSymm) (hQ : Q.IsSymm) (hSlater : ∃ x₀ : n → ℝ, x₀ ⬝ᵥ S *ᵥ x₀ < 0) :
    (∀ x : n → ℝ, x ⬝ᵥ S *ᵥ x ≤ 0 → x ⬝ᵥ Q *ᵥ x ≤ 0) ↔
      ∃ lam : ℝ, 0 ≤ lam ∧ Q ≤ lam • S := by
  rw [Matrix.sLemma_homog_iff hQ hS hSlater]
  simp only [sub_nonpos]

/-- Diagonal $2 \times 2$ matrix `diag(m ^ 2, -1)` representing the lower-norm bound quadratic
form `m ^ 2 * y ^ 2 - u ^ 2`. -/
def normBoundTargetMatrix (m : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => m ^ 2
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => -1

/-- Definitional expansion of `normBoundTargetMatrix`. -/
lemma normBoundTargetMatrix_def (m : ℝ) :
    normBoundTargetMatrix m =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => m ^ 2
        | 0, 1 => 0
        | 1, 0 => 0
        | 1, 1 => -1 := rfl

@[simp, grind =]
lemma normBoundTargetMatrix_zero_zero (m : ℝ) : normBoundTargetMatrix m 0 0 = m ^ 2 := rfl

@[simp, grind =]
lemma normBoundTargetMatrix_zero_one (m : ℝ) : normBoundTargetMatrix m 0 1 = 0 := rfl

@[simp, grind =]
lemma normBoundTargetMatrix_one_zero (m : ℝ) : normBoundTargetMatrix m 1 0 = 0 := rfl

@[simp, grind =]
lemma normBoundTargetMatrix_one_one (m : ℝ) : normBoundTargetMatrix m 1 1 = -1 := rfl

/-- `normBoundTargetMatrix m` is symmetric for every `m : ℝ`. -/
theorem isSymm_normBoundTargetMatrix (m : ℝ) : (normBoundTargetMatrix m).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Slater strict feasibility for `sectorMatrix m L` whenever `m < L`, witnessed by
`![1, (L + m) / 2]`. -/
theorem exists_dotProduct_sectorMatrix_lt_zero {m L : ℝ} (hmL : m < L) :
    ∃ x₀ : Fin 2 → ℝ, x₀ ⬝ᵥ sectorMatrix m L *ᵥ x₀ < 0 := by
  refine ⟨![1, (L + m) / 2], ?_⟩
  rw [dotProduct_sectorMatrix_mulVec, sectorSupplyRate_apply]
  simp only [Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial]
  have hpos : 0 < (L - m) ^ 2 / 4 :=
    div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hmL.ne')) (by norm_num)
  linarith [show m * L * 1 ^ 2 - (L + m) * ((L + m) / 2 * 1) + ((L + m) / 2) ^ 2 =
    -((L - m) ^ 2 / 4) by ring]

/-- Uniqueness of the S-procedure multiplier: for `0 < m` and `m ≤ L`, a nonnegative scalar `lam`
satisfies the $2 \times 2$ LMI `lam • normBoundTargetMatrix m ≤ sectorMatrix m L` if and only if
`lam = (L - m) / (2 * m)`. -/
theorem sector_norm_lmi_iff_eq {m L lam : ℝ} (hm : 0 < m) (hmL : m ≤ L) :
    0 ≤ lam ∧ lam • normBoundTargetMatrix m ≤ sectorMatrix m L ↔ lam = (L - m) / (2 * m) := by
  constructor
  · rintro ⟨hlam0, hlmi⟩
    have h0 : 0 ≤ ![2 * (1 + lam), L + m] ⬝ᵥ
        (sectorMatrix m L - lam • normBoundTargetMatrix m) *ᵥ ![2 * (1 + lam), L + m] := by
      simpa using (Matrix.le_iff.mp hlmi).dotProduct_mulVec_nonneg ![2 * (1 + lam), L + m]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.sub_apply, Matrix.smul_apply,
      sectorMatrix_zero_zero, sectorMatrix_zero_one, sectorMatrix_one_zero, sectorMatrix_one_one,
      normBoundTargetMatrix_zero_zero, normBoundTargetMatrix_zero_one,
      normBoundTargetMatrix_one_zero, normBoundTargetMatrix_one_one, smul_eq_mul] at h0
    have hid :
        2 * (1 + lam) * ((m * L - lam * m ^ 2) * (2 * (1 + lam)) +
          (-(L + m) / 2 - lam * 0) * (L + m)) +
        (L + m) * ((-(L + m) / 2 - lam * 0) * (2 * (1 + lam)) +
          (1 - lam * -1) * (L + m)) =
        -((1 + lam) * (2 * m * lam - (L - m)) ^ 2) := by ring
    rw [hid] at h0
    have hsq_nonpos : (2 * m * lam - (L - m)) ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right (a := 1 + lam) (by linarith) (by linarith)
    have hlin : 2 * m * lam - (L - m) = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hsq_nonpos (sq_nonneg _))
    have h2m : 2 * m ≠ 0 := by positivity
    field_simp [h2m]; linarith
  · rintro rfl
    refine ⟨div_nonneg (sub_nonneg.mpr hmL) (by positivity), ?_⟩
    rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(isSymm_sectorMatrix m L).sub ((isSymm_normBoundTargetMatrix m).smul _), fun x ↦ ?_⟩
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
      sectorMatrix_zero_zero, sectorMatrix_zero_one, sectorMatrix_one_zero, sectorMatrix_one_one,
      normBoundTargetMatrix_zero_zero, normBoundTargetMatrix_zero_one,
      normBoundTargetMatrix_one_zero, normBoundTargetMatrix_one_one, smul_eq_mul, star_trivial]
    have hcoeff : 0 ≤ (L + m) / (2 * m) := div_nonneg (by linarith) (by linarith)
    have hid :
        x 0 * ((m * L - (L - m) / (2 * m) * m ^ 2) * x 0 +
          (-(L + m) / 2 - (L - m) / (2 * m) * 0) * x 1) +
        x 1 * ((-(L + m) / 2 - (L - m) / (2 * m) * 0) * x 0 +
          (1 - (L - m) / (2 * m) * -1) * x 1) =
        (L + m) / (2 * m) * (m * x 0 - x 1) ^ 2 := by
      field_simp [hm.ne']; ring
    rw [hid]
    exact mul_nonneg hcoeff (sq_nonneg _)

end LosslessSProcedure

/-! ### Slope-Restricted Supply Rate, Proximal/Projection Maps, and Subdifferentials -/

section SlopeSupply

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Incremental quadratic supply rate `sectorSupplyRate m L (y₂ - y₁) (u₂ - u₁)` for a
slope-restricted oracle with slope bounds `(m, L)`. -/
def slopeSupplyRate (m L : ℝ) (y₁ y₂ u₁ u₂ : H) : ℝ :=
  sectorSupplyRate m L (y₂ - y₁) (u₂ - u₁)

/-- Definitional expansion of `slopeSupplyRate`. -/
lemma slopeSupplyRate_def (m L : ℝ) (y₁ y₂ u₁ u₂ : H) :
    slopeSupplyRate m L y₁ y₂ u₁ u₂ = sectorSupplyRate m L (y₂ - y₁) (u₂ - u₁) := rfl

/-- Evaluation formula for `slopeSupplyRate`. -/
@[simp, grind =]
lemma slopeSupplyRate_apply (m L : ℝ) (y₁ y₂ u₁ u₂ : H) :
    slopeSupplyRate m L y₁ y₂ u₁ u₂ = sectorSupplyRate m L (y₂ - y₁) (u₂ - u₁) := rfl

/-- Symmetry of `slopeSupplyRate` under swapping `(y₁, u₁)` and `(y₂, u₂)`. -/
theorem slopeSupplyRate_symm (m L : ℝ) (y₁ y₂ u₁ u₂ : H) :
    slopeSupplyRate m L y₂ y₁ u₂ u₁ = slopeSupplyRate m L y₁ y₂ u₁ u₂ := by
  rw [slopeSupplyRate_apply, slopeSupplyRate_apply, ← neg_sub y₂ y₁, ← neg_sub u₂ u₁,
    sectorSupplyRate_neg]

/-- Evaluating `slopeSupplyRate` with basepoint `(0, 0)` recovers `sectorSupplyRate`. -/
lemma slopeSupplyRate_zero_left (m L : ℝ) (y u : H) :
    slopeSupplyRate m L 0 y 0 u = sectorSupplyRate m L y u := by simp

/-- At `(m, L) = (0, 1)`, `slopeSupplyRate 0 1 y₁ y₂ u₁ u₂ ≤ 0` is equivalent to the firm
nonexpansiveness inequality `‖u₂ - u₁‖ ^ 2 ≤ ⟪u₂ - u₁, y₂ - y₁⟫_ℝ`. -/
theorem slopeSupplyRate_zero_one_iff (y₁ y₂ u₁ u₂ : H) :
    slopeSupplyRate 0 1 y₁ y₂ u₁ u₂ ≤ 0 ↔ ‖u₂ - u₁‖ ^ 2 ≤ ⟪u₂ - u₁, y₂ - y₁⟫_ℝ := by
  rw [slopeSupplyRate_apply, sectorSupplyRate_apply, real_inner_comm (y₂ - y₁) (u₂ - u₁)]
  constructor <;> intro h <;> linarith

/-- Membership of `φ : H → H` in the slope-restricted class $\mathcal{M}_{m, L}$: every pair of
input-output pairs satisfies `slopeSupplyRate m L y₁ y₂ (φ y₁) (φ y₂) ≤ 0`. -/
def InSlopeClass (m L : ℝ) (φ : H → H) : Prop :=
  ∀ y₁ y₂ : H, slopeSupplyRate m L y₁ y₂ (φ y₁) (φ y₂) ≤ 0

/-- Definitional expansion of `InSlopeClass`. -/
lemma inSlopeClass_def (m L : ℝ) (φ : H → H) :
    InSlopeClass m L φ = ∀ y₁ y₂ : H, slopeSupplyRate m L y₁ y₂ (φ y₁) (φ y₂) ≤ 0 := rfl

/-- Characterization of `InSlopeClass` as pairwise nonpositivity of `slopeSupplyRate`. -/
@[simp, grind =]
theorem inSlopeClass_iff {m L : ℝ} {φ : H → H} :
    InSlopeClass m L φ ↔ ∀ y₁ y₂ : H, slopeSupplyRate m L y₁ y₂ (φ y₁) (φ y₂) ≤ 0 := Iff.rfl

/-- Pairwise slope supply rate bound for a map in `InSlopeClass m L`. -/
theorem InSlopeClass.apply {m L : ℝ} {φ : H → H} (hφ : InSlopeClass m L φ) (y₁ y₂ : H) :
    slopeSupplyRate m L y₁ y₂ (φ y₁) (φ y₂) ≤ 0 := hφ y₁ y₂

/-- Incremental inner-product bounds implied by `slopeSupplyRate m L y₁ y₂ u₁ u₂ ≤ 0` for
`m ≤ L`. -/
theorem inner_sub_le_of_slopeSupplyRate_nonpos {m L : ℝ} (hmL : m ≤ L) {y₁ y₂ u₁ u₂ : H}
    (h : slopeSupplyRate m L y₁ y₂ u₁ u₂ ≤ 0) :
    m * ‖y₂ - y₁‖ ^ 2 ≤ ⟪u₂ - u₁, y₂ - y₁⟫_ℝ ∧
      ⟪u₂ - u₁, y₂ - y₁⟫_ℝ ≤ L * ‖y₂ - y₁‖ ^ 2 :=
  inner_le_of_sectorSupplyRate_nonpos hmL h

/-- Incremental two-sided norm bounds implied by `slopeSupplyRate m L y₁ y₂ u₁ u₂ ≤ 0` whenever
`m ≤ L` and `0 ≤ m + L`. -/
theorem norm_sub_le_of_slopeSupplyRate_nonpos {m L : ℝ} (hmL : m ≤ L) (hmL0 : 0 ≤ m + L)
    {y₁ y₂ u₁ u₂ : H} (h : slopeSupplyRate m L y₁ y₂ u₁ u₂ ≤ 0) :
    m * ‖y₂ - y₁‖ ≤ ‖u₂ - u₁‖ ∧ ‖u₂ - u₁‖ ≤ L * ‖y₂ - y₁‖ :=
  norm_le_of_sectorSupplyRate_nonpos hmL hmL0 h

/-- The proximal operator `TauCeti.proximalMap φ η` of a proper, lower semicontinuous functional `φ`
with convex epigraph (`0 < η`) belongs to `InSlopeClass 0 1`. -/
theorem inSlopeClass_zero_one_proximalMap [CompleteSpace H] {φ : H → EReal}
    (hφ : TauCeti.IsProper φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) {η : ℝ≥0} (hη : 0 < η) :
    InSlopeClass 0 1 (TauCeti.proximalMap φ η) := fun y₁ y₂ ↦
  (slopeSupplyRate_zero_one_iff _ _ _ _).mpr
    (TauCeti.norm_proximalMap_sub_sq_le_inner hφ hconv hlsc hη y₂ y₁)

/-- The metric projection `Optimization.convexProj C` onto a nonempty closed convex set `C`
belongs to `InSlopeClass 0 1`. -/
theorem inSlopeClass_zero_one_convexProj [CompleteSpace H] {C : Set H}
    (hCne : C.Nonempty) (hCcl : IsClosed C) (hC : Convex ℝ C) :
    InSlopeClass 0 1 (Optimization.convexProj C) := by
  intro y₁ y₂
  rw [slopeSupplyRate_zero_one_iff]
  have hfirm := Optimization.isFirmlyNonexpansive_convexProj hCne hCcl hC
  rw [isFirmlyNonexpansive_iff_isCocoercive_one, isCocoercive_iff] at hfirm
  simpa only [one_mul, real_inner_comm] using hfirm y₂ y₁

/-- Monotonicity predicate for set-valued subdifferential operators `G : H → Set H`:
`0 ≤ ⟪v₁ - v₂, x₁ - x₂⟫_ℝ` for all `v₁ ∈ G x₁` and `v₂ ∈ G x₂`. -/
def IsMonotoneSubdiff (G : H → Set H) : Prop :=
  ∀ ⦃x₁ x₂ v₁ v₂ : H⦄, v₁ ∈ G x₁ → v₂ ∈ G x₂ → 0 ≤ ⟪v₁ - v₂, x₁ - x₂⟫_ℝ

/-- Definitional expansion of `IsMonotoneSubdiff`. -/
lemma isMonotoneSubdiff_def (G : H → Set H) :
    IsMonotoneSubdiff G =
      ∀ ⦃x₁ x₂ v₁ v₂ : H⦄, v₁ ∈ G x₁ → v₂ ∈ G x₂ → 0 ≤ ⟪v₁ - v₂, x₁ - x₂⟫_ℝ := rfl

/-- Characterization of `IsMonotoneSubdiff`. -/
@[simp, grind =]
theorem isMonotoneSubdiff_iff {G : H → Set H} :
    IsMonotoneSubdiff G ↔
      ∀ ⦃x₁ x₂ v₁ v₂ : H⦄, v₁ ∈ G x₁ → v₂ ∈ G x₂ → 0 ≤ ⟪v₁ - v₂, x₁ - x₂⟫_ℝ := Iff.rfl

/-- The subdifferential `TauCeti.subdifferential (innerₗ H) φ` of any extended-real functional `φ`
on a real inner product space is monotone. -/
theorem isMonotoneSubdiff_subdifferential (φ : H → EReal) :
    IsMonotoneSubdiff fun x : H ↦ TauCeti.subdifferential (innerₗ H) φ x := by
  intro x₁ x₂ v₁ v₂ hv₁ hv₂
  have h := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ H) hv₁ hv₂
  simp only [innerₗ_apply_apply, inner_sub_left] at h
  rw [real_inner_comm v₁ x₂, real_inner_comm v₁ x₁, real_inner_comm v₂ x₂,
    real_inner_comm v₂ x₁] at h
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  linarith

end SlopeSupply

/-! ### Smooth Strongly Convex Supply Rate and Potential-Difference Bound -/

section SmoothStrongConvexSupply

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Supply rate `1 / (2 * (L - m)) * slopeSupplyRate m L y₁ y₂ u₁ u₂ + 1 / 2 * ⟪u₁ + u₂, y₂ - y₁⟫_ℝ`
for gradients of `m`-strongly convex functions with `L`-Lipschitz gradients. -/
def smoothStrongConvexSupplyRate (m L : ℝ) (y₁ y₂ u₁ u₂ : H) : ℝ :=
  1 / (2 * (L - m)) * slopeSupplyRate m L y₁ y₂ u₁ u₂ +
    1 / 2 * ⟪u₁ + u₂, y₂ - y₁⟫_ℝ

/-- Definitional expansion of `smoothStrongConvexSupplyRate`. -/
lemma smoothStrongConvexSupplyRate_def (m L : ℝ) (y₁ y₂ u₁ u₂ : H) :
    smoothStrongConvexSupplyRate m L y₁ y₂ u₁ u₂ =
      1 / (2 * (L - m)) * slopeSupplyRate m L y₁ y₂ u₁ u₂ +
        1 / 2 * ⟪u₁ + u₂, y₂ - y₁⟫_ℝ := rfl

/-- Evaluation formula for `smoothStrongConvexSupplyRate`. -/
@[simp, grind =]
lemma smoothStrongConvexSupplyRate_apply (m L : ℝ) (y₁ y₂ u₁ u₂ : H) :
    smoothStrongConvexSupplyRate m L y₁ y₂ u₁ u₂ =
      1 / (2 * (L - m)) * slopeSupplyRate m L y₁ y₂ u₁ u₂ +
        1 / 2 * ⟪u₁ + u₂, y₂ - y₁⟫_ℝ := rfl

/-- Adding `smoothStrongConvexSupplyRate` at `(y₁, y₂, u₁, u₂)` and `(y₂, y₁, u₂, u₁)` cancels
the inner-product term and recovers `1 / (L - m) * slopeSupplyRate m L y₁ y₂ u₁ u₂`. -/
theorem smoothStrongConvexSupplyRate_add_swap (m L : ℝ) (y₁ y₂ u₁ u₂ : H) :
    smoothStrongConvexSupplyRate m L y₁ y₂ u₁ u₂ +
        smoothStrongConvexSupplyRate m L y₂ y₁ u₂ u₁ =
      1 / (L - m) * slopeSupplyRate m L y₁ y₂ u₁ u₂ := by
  rw [smoothStrongConvexSupplyRate_apply, smoothStrongConvexSupplyRate_apply,
    slopeSupplyRate_symm m L y₁ y₂ u₁ u₂, add_comm u₂ u₁, ← neg_sub y₂ y₁, inner_neg_right]
  have hhalf : 1 / (2 * (L - m)) + 1 / (2 * (L - m)) = 1 / (L - m) := by
    calc 1 / (2 * (L - m)) + 1 / (2 * (L - m)) = (2 * 1) / (2 * (L - m)) := by ring
      _ = 1 / (L - m) := mul_div_mul_left 1 (L - m) two_ne_zero
  have hadd :
      1 / (2 * (L - m)) * slopeSupplyRate m L y₁ y₂ u₁ u₂ +
        1 / (2 * (L - m)) * slopeSupplyRate m L y₁ y₂ u₁ u₂ =
      1 / (L - m) * slopeSupplyRate m L y₁ y₂ u₁ u₂ := by
    rw [← add_mul, hhalf]
  linarith

/-- Membership of `g : H → H` in the smooth strongly convex gradient class $\mathcal{F}_{m, L}$:
there exists a potential `f : H → ℝ` that is `m`-strongly convex on `Set.univ` and has
`L`-Lipschitz gradient `g`. -/
def InSmoothStrongConvexClass (m L : ℝ) (g : H → H) : Prop :=
  ∃ f : H → ℝ, StrongConvexOn Set.univ m f ∧ TauCeti.HasLipschitzGrad L f g

/-- Definitional expansion of `InSmoothStrongConvexClass`. -/
lemma inSmoothStrongConvexClass_def (m L : ℝ) (g : H → H) :
    InSmoothStrongConvexClass m L g =
      ∃ f : H → ℝ, StrongConvexOn Set.univ m f ∧ TauCeti.HasLipschitzGrad L f g := rfl

/-- Characterization of `InSmoothStrongConvexClass`. -/
@[simp, grind =]
theorem inSmoothStrongConvexClass_iff {m L : ℝ} {g : H → H} :
    InSmoothStrongConvexClass m L g ↔
      ∃ f : H → ℝ, StrongConvexOn Set.univ m f ∧ TauCeti.HasLipschitzGrad L f g := Iff.rfl

/-- Potential-difference dissipation inequality for gradients of `m`-strongly convex functions
with `L`-Lipschitz gradients (`m < L`):
`smoothStrongConvexSupplyRate m L y₁ y₂ (g y₁) (g y₂) ≤ f y₂ - f y₁`. -/
theorem smoothStrongConvexSupplyRate_le_sub {m L : ℝ} (hmL : m < L) {f : H → ℝ} {g : H → H}
    (hf : StrongConvexOn Set.univ m f) (hsmooth : TauCeti.HasLipschitzGrad L f g) (y₁ y₂ : H) :
    smoothStrongConvexSupplyRate m L y₁ y₂ (g y₁) (g y₂) ≤ f y₂ - f y₁ := by
  set φ : H → ℝ := fun z ↦ f z - m / 2 * ‖z‖ ^ 2
  set h : H → H := fun z ↦ g z - m • z
  have hφ_conv : ConvexOn ℝ Set.univ φ := TauCeti.strongConvexOn_sub_half_norm_sq_convexOn hf
  have hφ_deriv : ∀ z : H, HasFDerivAt φ (innerSL ℝ (h z)) z := fun z ↦
    TauCeti.hasFDerivAt_sub_half_mul_norm_sq (hsmooth.hasFDerivAt z)
  have hφ_ub : ∀ u v : H, φ v ≤ φ u + ⟪h u, v - u⟫_ℝ + (L - m) / 2 * ‖v - u‖ ^ 2 := by
    intro u v
    have hfu := hsmooth.apply_le_add_inner_add_div_norm_sq u v
    have hnsq : ‖v‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, v - u⟫_ℝ + ‖v - u‖ ^ 2 := by
      simpa only [add_sub_cancel] using norm_add_sq_real u (v - u)
    have hhu : ⟪h u, v - u⟫_ℝ = ⟪g u, v - u⟫_ℝ - m * ⟪u, v - u⟫_ℝ := by
      dsimp only [h]; rw [inner_sub_left, real_inner_smul_left]
    dsimp only [φ]; rw [hnsq, hhu]; linarith
  have hbh := TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman (sub_pos.mpr hmL) hφ_conv
    hφ_deriv hφ_ub y₁ y₂
  have hh_sub : h y₂ - h y₁ = (g y₂ - g y₁) - m • (y₂ - y₁) := by
    dsimp only [h]; rw [smul_sub]; abel
  have hh_norm : ‖h y₂ - h y₁‖ ^ 2 =
      ‖g y₂ - g y₁‖ ^ 2 - 2 * m * ⟪y₂ - y₁, g y₂ - g y₁⟫_ℝ + m ^ 2 * ‖y₂ - y₁‖ ^ 2 := by
    rw [hh_sub, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, real_inner_comm (g y₂ - g y₁) (y₂ - y₁)]
    ring
  have hnsq12 : ‖y₂‖ ^ 2 = ‖y₁‖ ^ 2 + 2 * ⟪y₁, y₂ - y₁⟫_ℝ + ‖y₂ - y₁‖ ^ 2 := by
    simpa only [add_sub_cancel] using norm_add_sq_real y₁ (y₂ - y₁)
  have hφ_rhs : φ y₂ - φ y₁ - ⟪h y₁, y₂ - y₁⟫_ℝ =
      f y₂ - f y₁ - ⟪g y₁, y₂ - y₁⟫_ℝ - m / 2 * ‖y₂ - y₁‖ ^ 2 := by
    dsimp only [φ, h]; rw [hnsq12, inner_sub_left, real_inner_smul_left]; ring
  rw [hh_norm, hφ_rhs] at hbh
  rw [smoothStrongConvexSupplyRate_apply, slopeSupplyRate_apply, sectorSupplyRate_apply]
  have hin_sum : ⟪g y₁ + g y₂, y₂ - y₁⟫_ℝ =
      2 * ⟪g y₁, y₂ - y₁⟫_ℝ + ⟪y₂ - y₁, g y₂ - g y₁⟫_ℝ := by
    rw [inner_add_left, real_inner_comm (g y₂ - g y₁) (y₂ - y₁), inner_sub_left]
    ring
  rw [hin_sum]
  have hLm0 : L - m ≠ 0 := (sub_pos.mpr hmL).ne'
  have hid :
      1 / (2 * (L - m)) *
          (m * L * ‖y₂ - y₁‖ ^ 2 - (L + m) * ⟪y₂ - y₁, g y₂ - g y₁⟫_ℝ + ‖g y₂ - g y₁‖ ^ 2) +
        1 / 2 * (2 * ⟪g y₁, y₂ - y₁⟫_ℝ + ⟪y₂ - y₁, g y₂ - g y₁⟫_ℝ) =
      1 / (2 * (L - m)) *
          (‖g y₂ - g y₁‖ ^ 2 - 2 * m * ⟪y₂ - y₁, g y₂ - g y₁⟫_ℝ + m ^ 2 * ‖y₂ - y₁‖ ^ 2) +
        ⟪g y₁, y₂ - y₁⟫_ℝ + m / 2 * ‖y₂ - y₁‖ ^ 2 := by
    field_simp [hLm0]; ring
  linarith

end SmoothStrongConvexSupply

/-! ### Nestedness of Oracle Classes and One-Dimensional Converse -/

section Nestedness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Inclusion $\mathcal{F}_{m, L} \subseteq \mathcal{M}_{m, L}$ for `m < L`: every gradient of an
`m`-strongly convex function with `L`-Lipschitz gradient is slope-restricted with bounds `(m, L)`.
-/
theorem inSlopeClass_of_inSmoothStrongConvexClass {m L : ℝ} (hmL : m < L) {g : H → H}
    (hg : InSmoothStrongConvexClass m L g) : InSlopeClass m L g := by
  obtain ⟨f, hf, hsmooth⟩ := hg
  intro y₁ y₂
  have h1 := smoothStrongConvexSupplyRate_le_sub hmL hf hsmooth y₁ y₂
  have h2 := smoothStrongConvexSupplyRate_le_sub hmL hf hsmooth y₂ y₁
  have hsum := smoothStrongConvexSupplyRate_add_swap m L y₁ y₂ (g y₁) (g y₂)
  have hdiv : 1 / (L - m) * slopeSupplyRate m L y₁ y₂ (g y₁) (g y₂) ≤ 0 := by linarith
  exact nonpos_of_mul_nonpos_right hdiv (one_div_pos.mpr (sub_pos.mpr hmL))

/-- Inclusion $\mathcal{M}_{m, L} \subseteq \mathcal{C}_{m, L}$ for maps fixing the origin:
every slope-restricted map with `φ 0 = 0` is sector-bounded with the same bounds `(m, L)`. -/
theorem inSectorClass_of_inSlopeClass {m L : ℝ} {φ : H → H}
    (hφ : InSlopeClass m L φ) (hφ0 : φ 0 = 0) : InSectorClass m L φ := by
  intro y
  have h := hφ 0 y
  rwa [hφ0, slopeSupplyRate_zero_left] at h

/-- Equilibrium-shifted sector bound: if `φ ∈ InSlopeClass m L`, then
`sectorSupplyRate m L (y - yStar) (φ y - φ yStar) ≤ 0` for all `y, yStar : H`. -/
theorem sectorSupplyRate_sub_nonpos_of_inSlopeClass {m L : ℝ} {φ : H → H}
    (hφ : InSlopeClass m L φ) (y yStar : H) :
    sectorSupplyRate m L (y - yStar) (φ y - φ yStar) ≤ 0 :=
  hφ yStar y

/-- One-dimensional converse $\mathcal{M}_{m, L} \subseteq \mathcal{F}_{m, L}$: on `ℝ`, every
slope-restricted map `φ : ℝ → ℝ` with `m ≤ L` and `0 ≤ m + L` is the derivative of the
`m`-strongly convex `L`-smooth antiderivative `x ↦ ∫ t in (0 : ℝ)..x, φ t`. -/
theorem inSmoothStrongConvexClass_of_inSlopeClass_real {m L : ℝ} (hmL : m ≤ L) (hmL0 : 0 ≤ m + L)
    {φ : ℝ → ℝ} (hφ : InSlopeClass m L φ) :
    InSmoothStrongConvexClass m L φ := by
  have hL_nonneg : 0 ≤ L := by linarith
  have hlip : ∀ x y : ℝ, ‖φ x - φ y‖ ≤ L * ‖x - y‖ := fun x y ↦
    (norm_sub_le_of_slopeSupplyRate_nonpos hmL hmL0 (hφ y x)).2
  have hcont : Continuous φ :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun x y ↦ by
      simpa only [dist_eq_norm, Real.coe_toNNReal L hL_nonneg] using hlip x y).continuous
  let f : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, φ t
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (φ x) x := fun x ↦
    (intervalIntegral.integral_hasStrictDerivAt_right
      (hcont.intervalIntegrable 0 x)
      (hcont.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 x))
      hcont.continuousAt).hasDerivAt
  have hf_fderiv : ∀ x : ℝ, HasFDerivAt f (innerSL ℝ (φ x)) x := fun x ↦
    (hf_deriv x).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
  have hmono : Monotone fun x : ℝ ↦ φ x - m * x := by
    intro x₁ x₂ hx
    rcases hx.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have hin := (inner_sub_le_of_slopeSupplyRate_nonpos hmL (hφ x₁ x₂)).1
      simp only [Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial] at hin
      have hdiff : 0 < x₂ - x₁ := sub_pos.mpr hlt
      have hprod : 0 ≤ (x₂ - x₁) * ((φ x₂ - m * x₂) - (φ x₁ - m * x₁)) := by nlinarith
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hprod hdiff)
  have hshift_deriv : ∀ x : ℝ, HasDerivAt (fun z : ℝ ↦ f z - m / 2 * ‖z‖ ^ 2) (φ x - m * x) x := by
    intro x
    have hq : HasDerivAt (fun z : ℝ ↦ m / 2 * z ^ 2) (m / 2 * (2 * x)) x :=
      ((hasDerivAt_pow 2 x).const_mul (m / 2)).congr_deriv (by simp)
    have heq : (fun z : ℝ ↦ f z - m / 2 * ‖z‖ ^ 2) = fun z : ℝ ↦ f z - m / 2 * z ^ 2 := by
      ext z; simp [Real.norm_eq_abs, sq_abs]
    rw [heq]
    exact (hf_deriv x).sub (hq.congr_deriv (by ring))
  have hderiv_eq : deriv (fun z : ℝ ↦ f z - m / 2 * ‖z‖ ^ 2) = fun x : ℝ ↦ φ x - m * x :=
    funext fun x ↦ (hshift_deriv x).deriv
  have hconv : ConvexOn ℝ Set.univ (fun z : ℝ ↦ f z - m / 2 * ‖z‖ ^ 2) :=
    (hderiv_eq ▸ hmono).convexOn_univ_of_deriv fun x ↦ (hshift_deriv x).differentiableAt
  exact ⟨f, strongConvexOn_iff_convex.mpr hconv, ⟨hL_nonneg, hf_fderiv, hlip⟩⟩

/-- Exact equivalence $\mathcal{F}_{m, L} \leftrightarrow \mathcal{M}_{m, L}$ in one dimension
whenever `m < L` and `0 ≤ m + L`. -/
theorem inSmoothStrongConvexClass_iff_inSlopeClass_real {m L : ℝ} (hmL : m < L) (hmL0 : 0 ≤ m + L)
    (φ : ℝ → ℝ) :
    InSmoothStrongConvexClass m L φ ↔ InSlopeClass m L φ :=
  ⟨inSlopeClass_of_inSmoothStrongConvexClass hmL,
    inSmoothStrongConvexClass_of_inSlopeClass_real hmL.le hmL0⟩

end Nestedness

end Papers.arxiv_2205_14264
