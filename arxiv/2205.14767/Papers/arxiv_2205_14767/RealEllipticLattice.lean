module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. E. Barnes, A. N. W. Hone, M.
   Senthilvelan, S. Stalin, "Similarity reductions of peakon equations: integrable cubic
   equations", arXiv:2205.14767 (v1), https://arxiv.org/abs/2205.14767v1, DOI:
   https://doi.org/10.1088/1751-8121/ac9653. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_14767.PeakonHierarchy
public import PaperLib.Analysis.SpecialFunctions.WeierstrassHalfPeriod
public import PaperLib.Analysis.SpecialFunctions.WeierstrassSigma
import PaperLib.Analysis.SpecialFunctions.SymmetricWeierstrass
import PaperLib.Analysis.SpecialFunctions.WeierstrassSigmaProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification
import TauCeti.Analysis.SpecialFunctions.Elliptic.Uniformization

/-!
# Rectangular Real Weierstrass Lattices, Conjugation Symmetry, and `(g₂ = 4, g₃ = -1)` Bounds

This module develops real-analytic and conjugation-symmetry foundations for complex Weierstrass
period lattices (`PeriodPair`) needed for the real-slice travelling-wave constructions of Examples
2.3 and 3.3 in L. E. Barnes, A. N. W. Hone, M. Senthilvelan, and S. Stalin, *Similarity
reductions of peakon equations: integrable cubic equations* (`arXiv:2205.14767v1`), under standard
Lean axioms:

1. **Complex conjugation symmetry for real invariants (`L.g₂.im = 0`, `L.g₃.im = 0`)**: defines
   `conjPeriodPair L` with periods `(star L.ω₁, star L.ω₂)`, proves lattice invariance when
   `g₂, g₃ ∈ ℝ`, and derives conjugation equivariance of `L.lattice`, `℘[L]`, `℘'[L]`,
   `L.weierstrassZeta`, and `L.weierstrassSigma` with real-axis corollaries
   (`weierstrassP_real_im`, `derivWeierstrassP_real_im`, `weierstrassZeta_real_im`,
   `weierstrassSigma_real_im`).
2. **Canonical rectangular bases for three distinct real roots**: defines `IsRectangularBasis L`
   (`0 < L.ω₁.re`, `L.ω₁.im = 0`, `L.ω₂.re = 0`, `0 < L.ω₂.im`), constructs a rectangular lattice
   for any `a, b ∈ ℝ` whose cubic `4 X³ - a X - b` has three distinct real roots `r₃ < r₂ < r₁`
   (`exists_rectangular_periodPair_of_realRoots`), identifies `L.e₁ = r₁`, `L.e₂ = r₃`,
   `L.e₃ = r₂`, and proves monotonicity on `(0, L.halfPeriod₁.re]` and slice bounds on
   `s + L.halfPeriod₃`.
3. **Example 2.3 and 3.3 cubic lattice (`g₂ = 4, g₃ = -1`)**: constructs `exampleCubicLattice`,
   proves `1 < exampleCubicLattice.halfPeriod₁.re`, `196 / 169 < (℘[exampleCubicLattice] 1).re`,
   and `13 / 5 < (℘'[exampleCubicLattice] 1).re ^ 2` via a degree-13 polynomial barrier `P(u)`,
   and establishes `(℘'[exampleCubicLattice] (s + halfPeriod₃)).re ^ 2 ≤ 1 + 8/(3√3) < 13 / 5`.
4. **Complex log-norm derivative and smoothness**: proves `HasDerivAt` and `ContDiffAt ℝ ∞` for
   `fun t : ℝ ↦ Real.log ‖E ((t : ℂ) + Z₀)‖` when `E` is holomorphic and nonvanishing along
   `ℝ + Z₀` with `E' = g * E`.

## Main declarations

* `Papers.arxiv_2205_14767.conjPeriodPair`,
  `Papers.arxiv_2205_14767.conj_mem_lattice_iff_of_real_invariants`,
  `Papers.arxiv_2205_14767.weierstrassP_conj_of_real_invariants`,
  `Papers.arxiv_2205_14767.derivWeierstrassP_conj_of_real_invariants`,
  `Papers.arxiv_2205_14767.weierstrassZeta_conj_of_real_invariants`,
  `Papers.arxiv_2205_14767.weierstrassSigma_conj_of_real_invariants`.
* `Papers.arxiv_2205_14767.IsRectangularBasis`,
  `Papers.arxiv_2205_14767.exists_rectangular_periodPair_of_realRoots`,
  `Papers.arxiv_2205_14767.IsRectangularBasis.strictAntiOn_weierstrassP_re_Ioc`,
  `Papers.arxiv_2205_14767.IsRectangularBasis.weierstrassP_add_halfPeriod₃_re_mem_Icc`.
* `Papers.arxiv_2205_14767.exampleCubicLattice`,
  `Papers.arxiv_2205_14767.exampleCubicLattice_halfPeriod₁_gt_one`,
  `Papers.arxiv_2205_14767.exampleCubicLattice_add_halfPeriod₃_bounds`.
* `Papers.arxiv_2205_14767.hasDerivAt_real_log_norm_comp_add`,
  `Papers.arxiv_2205_14767.contDiffAt_real_log_norm_comp_add`.

## Source correspondence

* Supports Section 2.2 Example 2.3 and Section 3.2 Example 3.3 of `cubicpeakonreduction.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter Metric PeriodPair Set Topology

namespace Papers.arxiv_2205_14767

/-! ### Part 1: Complex Conjugation Symmetry for Lattices with Real Invariants -/

/-- The complex-conjugate period pair `(star L.ω₁, star L.ω₂)` of `L`. -/
def conjPeriodPair (L : PeriodPair) : PeriodPair where
  ω₁ := star L.ω₁
  ω₂ := star L.ω₂
  indep := by
    refine LinearIndependent.pair_iff.mpr fun s t h ↦ LinearIndependent.pair_iff.mp L.indep s t ?_
    have hs := congrArg star h
    simpa [Complex.real_smul, star_add, star_mul, mul_comm] using hs

/-- Definitional formula for the first period of `conjPeriodPair L`. -/
@[simp, grind =]
theorem conjPeriodPair_ω₁ (L : PeriodPair) : (conjPeriodPair L).ω₁ = star L.ω₁ :=
  (rfl)

/-- Definitional formula for the second period of `conjPeriodPair L`. -/
@[simp, grind =]
theorem conjPeriodPair_ω₂ (L : PeriodPair) : (conjPeriodPair L).ω₂ = star L.ω₂ :=
  (rfl)

/-- Complex conjugation on period pairs is involutive. -/
@[simp, grind =]
theorem conjPeriodPair_conjPeriodPair (L : PeriodPair) :
    conjPeriodPair (conjPeriodPair L) = L := by
  ext <;> simp

/-- Membership characterization for the lattice of `conjPeriodPair L`. -/
@[simp, grind =]
theorem mem_conjPeriodPair_lattice_iff (L : PeriodPair) (z : ℂ) :
    z ∈ (conjPeriodPair L).lattice ↔ star z ∈ L.lattice := by
  simp only [PeriodPair.mem_lattice, conjPeriodPair_ω₁, conjPeriodPair_ω₂]
  constructor <;> rintro ⟨m, n, h⟩ <;> refine ⟨m, n, ?_⟩
  · have hs := congrArg (starRingEnd ℂ) h
    simp only [Complex.star_def, map_add, map_mul, map_intCast, Complex.conj_conj] at hs ⊢
    linear_combination hs
  · have hs := congrArg (starRingEnd ℂ) h
    simp only [Complex.star_def, map_add, map_mul, map_intCast, Complex.conj_conj] at hs ⊢
    linear_combination hs

private def conjLatticeEquiv (L : PeriodPair) :
    L.lattice ≃ (conjPeriodPair L).lattice where
  toFun l := ⟨star (l : ℂ),
    (mem_conjPeriodPair_lattice_iff L _).mpr (by rw [star_star]; exact l.2)⟩
  invFun l := ⟨star (l : ℂ), (mem_conjPeriodPair_lattice_iff L (l : ℂ)).mp l.2⟩
  left_inv l := Subtype.ext (star_star (l : ℂ))
  right_inv l := Subtype.ext (star_star (l : ℂ))

private lemma coe_conjLatticeEquiv (L : PeriodPair) (l : L.lattice) :
    (conjLatticeEquiv L l : ℂ) = star (l : ℂ) := rfl

private lemma coe_symm_conjLatticeEquiv (L : PeriodPair) (l : (conjPeriodPair L).lattice) :
    ((conjLatticeEquiv L).symm l : ℂ) = star (l : ℂ) := rfl

/-- The Eisenstein series `G n` of `conjPeriodPair L` equals `star (L.G n)`. -/
theorem conjPeriodPair_G (L : PeriodPair) (n : ℕ) :
    (conjPeriodPair L).G n = star (L.G n) := by
  rw [PeriodPair.G, PeriodPair.G, ← (conjLatticeEquiv L).tsum_eq]
  have h1 : (∑' l : L.lattice, (((conjLatticeEquiv L l : ℂ)) ^ n)⁻¹) =
      ∑' l : L.lattice, Complex.conjCLE (((l : ℂ) ^ n)⁻¹) := by
    refine tsum_congr fun l ↦ ?_
    rw [coe_conjLatticeEquiv]
    change (star (l : ℂ) ^ n)⁻¹ = star (((l : ℂ) ^ n)⁻¹)
    simp [star_pow, star_inv₀]
  rw [h1, ← Complex.conjCLE.map_tsum]
  rfl

/-- The invariant `g₂` of `conjPeriodPair L` equals `star L.g₂`. -/
theorem conjPeriodPair_g₂ (L : PeriodPair) : (conjPeriodPair L).g₂ = star L.g₂ := by
  rw [PeriodPair.g₂, PeriodPair.g₂, conjPeriodPair_G]
  simp [star_mul, mul_comm]

/-- The invariant `g₃` of `conjPeriodPair L` equals `star L.g₃`. -/
theorem conjPeriodPair_g₃ (L : PeriodPair) : (conjPeriodPair L).g₃ = star L.g₃ := by
  rw [PeriodPair.g₃, PeriodPair.g₃, conjPeriodPair_G]
  simp [star_mul, mul_comm]

/-- If `L.g₂` and `L.g₃` are real, then `conjPeriodPair L` spans the same lattice as `L`. -/
theorem conjPeriodPair_lattice_eq_of_real_invariants {L : PeriodPair} (hg₂ : L.g₂.im = 0)
    (hg₃ : L.g₃.im = 0) : (conjPeriodPair L).lattice = L.lattice := by
  rw [PeriodPair.lattice_eq_iff_g₂_eq_and_g₃_eq, conjPeriodPair_g₂, conjPeriodPair_g₃]
  exact ⟨Complex.conj_eq_iff_im.mpr hg₂, Complex.conj_eq_iff_im.mpr hg₃⟩

/-- For a period pair with real invariants, `L.lattice` is closed under complex conjugation. -/
theorem conj_mem_lattice_iff_of_real_invariants {L : PeriodPair} (hg₂ : L.g₂.im = 0)
    (hg₃ : L.g₃.im = 0) (z : ℂ) : star z ∈ L.lattice ↔ z ∈ L.lattice := by
  simpa [conjPeriodPair_lattice_eq_of_real_invariants hg₂ hg₃, star_star] using
    mem_conjPeriodPair_lattice_iff L (star z)

/-- Conjugation symmetry of `℘` on `conjPeriodPair L`. -/
theorem weierstrassP_conjPeriodPair (L : PeriodPair) (z : ℂ) :
    ℘[conjPeriodPair L] (star z) = star (℘[L] z) := by
  have h1 := (conjLatticeEquiv L).symm.hasSum_iff.mpr
    ((L.hasSum_weierstrassP z).map (starRingEnd ℂ).toAddMonoidHom Complex.continuous_conj)
  refine ((conjPeriodPair L).hasSum_weierstrassP (star z)).unique (h1.congr_fun fun l ↦ ?_)
  simp [Function.comp_def, coe_symm_conjLatticeEquiv]

/-- For a period pair with real invariants, `℘[L] (star z) = star (℘[L] z)`. -/
theorem weierstrassP_conj_of_real_invariants {L : PeriodPair} (hg₂ : L.g₂.im = 0)
    (hg₃ : L.g₃.im = 0) (z : ℂ) : ℘[L] (star z) = star (℘[L] z) :=
  (congrFun (PeriodPair.weierstrassP_eq_of_lattice_eq
    (conjPeriodPair_lattice_eq_of_real_invariants hg₂ hg₃).symm) (star z)).trans
    (weierstrassP_conjPeriodPair L z)

/-- Conjugation symmetry of `℘'` on `conjPeriodPair L`. -/
theorem derivWeierstrassP_conjPeriodPair (L : PeriodPair) (z : ℂ) :
    ℘'[conjPeriodPair L] (star z) = star (℘'[L] z) := by
  have h1 := (conjLatticeEquiv L).symm.hasSum_iff.mpr
    ((L.hasSum_derivWeierstrassP z).map (starRingEnd ℂ).toAddMonoidHom Complex.continuous_conj)
  refine ((conjPeriodPair L).hasSum_derivWeierstrassP (star z)).unique (h1.congr_fun fun l ↦ ?_)
  have h2c : (starRingEnd ℂ) (2 : ℂ) = 2 := by rw [map_ofNat]
  simp [Function.comp_def, coe_symm_conjLatticeEquiv, h2c]

/-- For a period pair with real invariants, `℘'[L] (star z) = star (℘'[L] z)`. -/
theorem derivWeierstrassP_conj_of_real_invariants {L : PeriodPair} (hg₂ : L.g₂.im = 0)
    (hg₃ : L.g₃.im = 0) (z : ℂ) : ℘'[L] (star z) = star (℘'[L] z) :=
  (congrFun (PeriodPair.derivWeierstrassP_eq_of_lattice_eq
    (conjPeriodPair_lattice_eq_of_real_invariants hg₂ hg₃).symm) (star z)).trans
    (derivWeierstrassP_conjPeriodPair L z)

/-- Conjugation symmetry of `weierstrassZeta` on `conjPeriodPair L`. -/
theorem weierstrassZeta_conjPeriodPair (L : PeriodPair) (z : ℂ) :
    (conjPeriodPair L).weierstrassZeta (star z) = star (L.weierstrassZeta z) := by
  have h1 := (conjLatticeEquiv L).symm.hasSum_iff.mpr
    ((L.hasSum_weierstrassZeta z).map (starRingEnd ℂ).toAddMonoidHom Complex.continuous_conj)
  refine ((conjPeriodPair L).hasSum_weierstrassZeta (star z)).unique (h1.congr_fun fun l ↦ ?_)
  simp [Function.comp_def, coe_symm_conjLatticeEquiv]

/-- For a period pair with real invariants, `L.weierstrassZeta (star z) = star (L.weierstrassZeta
z)`. -/
theorem weierstrassZeta_conj_of_real_invariants {L : PeriodPair} (hg₂ : L.g₂.im = 0)
    (hg₃ : L.g₃.im = 0) (z : ℂ) : L.weierstrassZeta (star z) = star (L.weierstrassZeta z) :=
  (congrFun (PeriodPair.weierstrassZeta_eq_of_lattice_eq
    (conjPeriodPair_lattice_eq_of_real_invariants hg₂ hg₃).symm) (star z)).trans
    (weierstrassZeta_conjPeriodPair L z)

/-- Conjugation symmetry of `weierstrassSigma` on `conjPeriodPair L`. -/
theorem weierstrassSigma_conjPeriodPair (L : PeriodPair) (z : ℂ) :
    (conjPeriodPair L).weierstrassSigma (star z) = star (L.weierstrassSigma z) := by
  have h1 := (conjLatticeEquiv L).symm.hasProd_iff.mpr
    ((L.hasProd_weierstrassSigma_lattice z).map (starRingEnd ℂ).toMonoidHom
      Complex.continuous_conj)
  have hdslope : dslope (conjPeriodPair L).weierstrassSigma 0 (star z) =
      star (dslope L.weierstrassSigma 0 z) := by
    refine ((conjPeriodPair L).hasProd_weierstrassSigma_lattice (star z)).unique
      (h1.congr_fun fun l ↦ ?_)
    change (if (l : ℂ) = 0 then 1
        else (1 - star z / (l : ℂ)) *
          cexp (star z / (l : ℂ) + star z ^ 2 / (2 * (l : ℂ) ^ 2))) =
      star (if ((conjLatticeEquiv L).symm l : ℂ) = 0 then 1
        else (1 - z / ((conjLatticeEquiv L).symm l : ℂ)) *
          cexp (z / ((conjLatticeEquiv L).symm l : ℂ) +
            z ^ 2 / (2 * ((conjLatticeEquiv L).symm l : ℂ) ^ 2)))
    rw [coe_symm_conjLatticeEquiv]
    by_cases hl : (l : ℂ) = 0
    · simp [hl]
    · have hstar_ne : star (l : ℂ) ≠ 0 := star_ne_zero.mpr hl
      have h2c : (starRingEnd ℂ) (2 : ℂ) = 2 := by rw [map_ofNat]
      have hexp : star (cexp (z / star (l : ℂ) + z ^ 2 / (2 * star (l : ℂ) ^ 2))) =
          cexp (star z / (l : ℂ) + star z ^ 2 / (2 * (l : ℂ) ^ 2)) := by
        rw [Complex.star_def, ← Complex.exp_conj]
        congr 1
        simp [h2c]
      simp only [hl, hstar_ne, ↓reduceIte]
      rw [star_mul, hexp, mul_comm (cexp _)]
      simp only [star_sub, star_one, star_div₀, star_star]
  have hfacL : L.weierstrassSigma z = z * dslope L.weierstrassSigma 0 z := by
    simpa [L.weierstrassSigma_zero] using (sub_smul_dslope L.weierstrassSigma 0 z).symm
  have hfacC : (conjPeriodPair L).weierstrassSigma (star z) =
      star z * dslope (conjPeriodPair L).weierstrassSigma 0 (star z) := by
    simpa [(conjPeriodPair L).weierstrassSigma_zero] using
      (sub_smul_dslope (conjPeriodPair L).weierstrassSigma 0 (star z)).symm
  rw [hfacC, hdslope, hfacL, star_mul, mul_comm]

/-- For a period pair with real invariants,
`L.weierstrassSigma (star z) = star (L.weierstrassSigma z)`. -/
theorem weierstrassSigma_conj_of_real_invariants {L : PeriodPair} (hg₂ : L.g₂.im = 0)
    (hg₃ : L.g₃.im = 0) (z : ℂ) : L.weierstrassSigma (star z) = star (L.weierstrassSigma z) :=
  (congrFun (PeriodPair.weierstrassSigma_eq_of_lattice_eq
    (conjPeriodPair_lattice_eq_of_real_invariants hg₂ hg₃).symm) (star z)).trans
    (weierstrassSigma_conjPeriodPair L z)

/-- For real invariants, `℘[L]` is real along the real axis. -/
theorem weierstrassP_real_im {L : PeriodPair} (hg₂ : L.g₂.im = 0) (hg₃ : L.g₃.im = 0) (x : ℝ) :
    (℘[L] (x : ℂ)).im = 0 :=
  Complex.conj_eq_iff_im.mp (by
    simpa using (weierstrassP_conj_of_real_invariants hg₂ hg₃ (x : ℂ)).symm)

/-- For real invariants, `℘'[L]` is real along the real axis. -/
theorem derivWeierstrassP_real_im {L : PeriodPair} (hg₂ : L.g₂.im = 0) (hg₃ : L.g₃.im = 0)
    (x : ℝ) : (℘'[L] (x : ℂ)).im = 0 :=
  Complex.conj_eq_iff_im.mp (by
    simpa using (derivWeierstrassP_conj_of_real_invariants hg₂ hg₃ (x : ℂ)).symm)

/-- For real invariants, `L.weierstrassZeta` is real along the real axis. -/
theorem weierstrassZeta_real_im {L : PeriodPair} (hg₂ : L.g₂.im = 0) (hg₃ : L.g₃.im = 0)
    (x : ℝ) : (L.weierstrassZeta (x : ℂ)).im = 0 :=
  Complex.conj_eq_iff_im.mp (by
    simpa using (weierstrassZeta_conj_of_real_invariants hg₂ hg₃ (x : ℂ)).symm)

/-- For real invariants, `L.weierstrassSigma` is real along the real axis. -/
theorem weierstrassSigma_real_im {L : PeriodPair} (hg₂ : L.g₂.im = 0) (hg₃ : L.g₃.im = 0)
    (x : ℝ) : (L.weierstrassSigma (x : ℂ)).im = 0 :=
  Complex.conj_eq_iff_im.mp (by
    simpa using (weierstrassSigma_conj_of_real_invariants hg₂ hg₃ (x : ℂ)).symm)

/-- For real invariants, `L.weierstrassZeta W + L.weierstrassZeta (star W)` is real for any
`W : ℂ`. -/
theorem weierstrassZeta_add_conj_im {L : PeriodPair} (hg₂ : L.g₂.im = 0) (hg₃ : L.g₃.im = 0)
    (W : ℂ) : (L.weierstrassZeta W + L.weierstrassZeta (star W)).im = 0 := by
  rw [weierstrassZeta_conj_of_real_invariants hg₂ hg₃ W]
  simp

/-! ### Part 2: Canonical Rectangular Basis and Real-Axis / Half-Period Slice Properties -/

/-- A period pair `L` has a canonical rectangular basis when `L.ω₁` is positive real and `L.ω₂` is
positive purely imaginary (`0 < L.ω₁.re`, `L.ω₁.im = 0`, `L.ω₂.re = 0`, `0 < L.ω₂.im`). -/
def IsRectangularBasis (L : PeriodPair) : Prop :=
  0 < L.ω₁.re ∧ L.ω₁.im = 0 ∧ L.ω₂.re = 0 ∧ 0 < L.ω₂.im

/-- Definitional formula for `IsRectangularBasis`. -/
theorem isRectangularBasis_def (L : PeriodPair) :
    IsRectangularBasis L = (0 < L.ω₁.re ∧ L.ω₁.im = 0 ∧ L.ω₂.re = 0 ∧ 0 < L.ω₂.im) :=
  (rfl)

/-- Unfolding characterization of `IsRectangularBasis`. -/
@[simp]
theorem isRectangularBasis_iff (L : PeriodPair) :
    IsRectangularBasis L ↔ 0 < L.ω₁.re ∧ L.ω₁.im = 0 ∧ L.ω₂.re = 0 ∧ 0 < L.ω₂.im := by
  rw [isRectangularBasis_def]

/-- For a rectangular basis, `0 < L.ω₁.re`. -/
theorem IsRectangularBasis.ω₁_re_pos {L : PeriodPair} (hL : IsRectangularBasis L) : 0 < L.ω₁.re :=
  ((isRectangularBasis_iff L).mp hL).1

/-- For a rectangular basis, `L.ω₁.im = 0`. -/
theorem IsRectangularBasis.ω₁_im {L : PeriodPair} (hL : IsRectangularBasis L) : L.ω₁.im = 0 :=
  ((isRectangularBasis_iff L).mp hL).2.1

/-- For a rectangular basis, `L.ω₂.re = 0`. -/
theorem IsRectangularBasis.ω₂_re {L : PeriodPair} (hL : IsRectangularBasis L) : L.ω₂.re = 0 :=
  ((isRectangularBasis_iff L).mp hL).2.2.1

/-- For a rectangular basis, `0 < L.ω₂.im`. -/
theorem IsRectangularBasis.ω₂_im_pos {L : PeriodPair} (hL : IsRectangularBasis L) : 0 < L.ω₂.im :=
  ((isRectangularBasis_iff L).mp hL).2.2.2

/-- A rectangular basis satisfies `L.ω₁ = (L.ω₁.re : ℂ)`. -/
theorem IsRectangularBasis.ω₁_eq_ofReal {L : PeriodPair} (hL : IsRectangularBasis L) :
    L.ω₁ = (L.ω₁.re : ℂ) := Complex.ext rfl hL.ω₁_im

/-- A rectangular basis satisfies `L.ω₂ = Complex.I * (L.ω₂.im : ℂ)`. -/
theorem IsRectangularBasis.ω₂_eq_I_mul {L : PeriodPair} (hL : IsRectangularBasis L) :
    L.ω₂ = Complex.I * (L.ω₂.im : ℂ) :=
  Complex.ext (by simp [hL.ω₂_re]) (by simp)

/-- For a rectangular basis, `L.halfPeriod₁` is positive real. -/
theorem IsRectangularBasis.halfPeriod₁_eq_ofReal {L : PeriodPair} (hL : IsRectangularBasis L) :
    L.halfPeriod₁ = ((L.halfPeriod₁.re : ℝ) : ℂ) := by
  rw [L.halfPeriod₁_def, hL.ω₁_eq_ofReal]
  apply Complex.ext <;> simp

/-- For a rectangular basis, `0 < L.halfPeriod₁.re`. -/
theorem IsRectangularBasis.halfPeriod₁_re_pos {L : PeriodPair} (hL : IsRectangularBasis L) :
    0 < L.halfPeriod₁.re := by
  rw [L.halfPeriod₁_def, Complex.div_ofNat_re]
  exact half_pos hL.ω₁_re_pos

/-- For a rectangular basis, `L.halfPeriod₂` is positive purely imaginary. -/
theorem IsRectangularBasis.halfPeriod₂_eq_I_mul {L : PeriodPair} (hL : IsRectangularBasis L) :
    L.halfPeriod₂ = Complex.I * ((L.halfPeriod₂.im : ℝ) : ℂ) := by
  rw [L.halfPeriod₂_def, hL.ω₂_eq_I_mul]
  apply Complex.ext <;> simp

/-- For a rectangular basis, `0 < L.halfPeriod₂.im`. -/
theorem IsRectangularBasis.halfPeriod₂_im_pos {L : PeriodPair} (hL : IsRectangularBasis L) :
    0 < L.halfPeriod₂.im := by
  rw [L.halfPeriod₂_def, Complex.div_ofNat_im]
  exact half_pos hL.ω₂_im_pos

/-- A rectangular lattice is conjugation-invariant: `(conjPeriodPair L).lattice = L.lattice`. -/
theorem IsRectangularBasis.conjPeriodPair_lattice_eq {L : PeriodPair}
    (hL : IsRectangularBasis L) : (conjPeriodPair L).lattice = L.lattice := by
  have h1 : star L.ω₁ = L.ω₁ := Complex.conj_eq_iff_im.mpr hL.ω₁_im
  have h2 : star L.ω₂ = -L.ω₂ := Complex.ext (by simp [hL.ω₂_re]) (by simp)
  ext z
  simp only [PeriodPair.mem_lattice, conjPeriodPair_ω₁, conjPeriodPair_ω₂, h1, h2]
  exact ⟨fun ⟨m, n, h⟩ ↦ ⟨m, -n, by push_cast; linear_combination h⟩,
    fun ⟨m, n, h⟩ ↦ ⟨m, -n, by push_cast; linear_combination h⟩⟩

/-- For a rectangular basis, `L.g₂` is real (`L.g₂.im = 0`). -/
theorem IsRectangularBasis.g₂_im {L : PeriodPair} (hL : IsRectangularBasis L) : L.g₂.im = 0 := by
  have h := (PeriodPair.g₂_eq_and_g₃_eq_of_lattice_eq hL.conjPeriodPair_lattice_eq).1
  rw [conjPeriodPair_g₂] at h
  exact Complex.conj_eq_iff_im.mp h

/-- For a rectangular basis, `L.g₃` is real (`L.g₃.im = 0`). -/
theorem IsRectangularBasis.g₃_im {L : PeriodPair} (hL : IsRectangularBasis L) : L.g₃.im = 0 := by
  have h := (PeriodPair.g₂_eq_and_g₃_eq_of_lattice_eq hL.conjPeriodPair_lattice_eq).2
  rw [conjPeriodPair_g₃] at h
  exact Complex.conj_eq_iff_im.mp h

/-- Rectangular lattice membership in terms of `z.re` and `z.im`. -/
theorem IsRectangularBasis.mem_lattice_iff {L : PeriodPair} (hL : IsRectangularBasis L) (z : ℂ) :
    z ∈ L.lattice ↔ (∃ m : ℤ, z.re = m * L.ω₁.re) ∧ (∃ n : ℤ, z.im = n * L.ω₂.im) := by
  rw [PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, rfl⟩
    rw [hL.ω₁_eq_ofReal, hL.ω₂_eq_I_mul]
    exact ⟨⟨m, by simp⟩, ⟨n, by simp⟩⟩
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    refine ⟨m, n, Complex.ext ?_ ?_⟩ <;> rw [hL.ω₁_eq_ofReal, hL.ω₂_eq_I_mul] <;>
      simp [hm, hn]

private lemma not_exists_int_mul_of_Ioo {y ω : ℝ} (hω : 0 < ω) (hy0 : 0 < y) (hy1 : y < ω) :
    ¬ ∃ m : ℤ, y = m * ω := by
  rintro ⟨m, hm⟩
  have h0 : (0 : ℤ) < m := by exact_mod_cast (mul_pos_iff_of_pos_right hω).mp (hm ▸ hy0)
  have h1 : m < (1 : ℤ) := by
    exact_mod_cast lt_of_mul_lt_mul_right
      (by simpa using hm ▸ hy1 : (m : ℝ) * ω < ((1 : ℤ) : ℝ) * ω) hω.le
  omega

/-- No point in `(0, L.ω₁.re)` lies in `L.lattice`. -/
theorem IsRectangularBasis.real_notMem_lattice_of_Ioo {L : PeriodPair} (hL : IsRectangularBasis L)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < L.ω₁.re) : (x : ℂ) ∉ L.lattice := by
  rw [hL.mem_lattice_iff]
  rintro ⟨h, -⟩
  exact not_exists_int_mul_of_Ioo hL.ω₁_re_pos hx0 hx1 (by simpa using h)

/-- Every point in `(0, L.halfPeriod₁.re]` avoids `L.lattice`. -/
theorem IsRectangularBasis.real_notMem_lattice_of_Ioc {L : PeriodPair} (hL : IsRectangularBasis L)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ L.halfPeriod₁.re) : (x : ℂ) ∉ L.lattice :=
  hL.real_notMem_lattice_of_Ioo hx0 (hx1.trans_lt (by
    rw [L.halfPeriod₁_def, Complex.div_ofNat_re]; linarith [hL.ω₁_re_pos]))

/-- Every point `s + L.halfPeriod₃` (`s : ℝ`) avoids `L.lattice`. -/
theorem IsRectangularBasis.add_halfPeriod₃_notMem_lattice {L : PeriodPair}
    (hL : IsRectangularBasis L) (s : ℝ) : (s : ℂ) + L.halfPeriod₃ ∉ L.lattice := by
  rw [hL.mem_lattice_iff]
  rintro ⟨-, ⟨n, hn⟩⟩
  simp only [Complex.add_im, Complex.ofReal_im, L.halfPeriod₃_def, Complex.div_ofNat_im,
    hL.ω₁_im, zero_add] at hn
  have h2 : ((2 * n : ℤ) : ℝ) * L.ω₂.im = ((1 : ℤ) : ℝ) * L.ω₂.im := by push_cast; linarith
  have heq : 2 * n = 1 := by exact_mod_cast mul_right_cancel₀ hL.ω₂_im_pos.ne' h2
  omega

/-- For a rectangular basis, `star (s + L.halfPeriod₃) = (s + L.halfPeriod₃) - L.ω₂`. -/
theorem IsRectangularBasis.star_add_halfPeriod₃ {L : PeriodPair} (hL : IsRectangularBasis L)
    (s : ℝ) : star ((s : ℂ) + L.halfPeriod₃) = (s : ℂ) + L.halfPeriod₃ - L.ω₂ := by
  apply Complex.ext
  · simp [L.halfPeriod₃_def, hL.ω₂_re]
  · simp [L.halfPeriod₃_def, hL.ω₁_im]; ring

/-- Along `s + L.halfPeriod₃` (`s : ℝ`), `℘[L]` is real-valued. -/
theorem IsRectangularBasis.weierstrassP_add_halfPeriod₃_im {L : PeriodPair}
    (hL : IsRectangularBasis L) (s : ℝ) : (℘[L] ((s : ℂ) + L.halfPeriod₃)).im = 0 := by
  have h := weierstrassP_conj_of_real_invariants hL.g₂_im hL.g₃_im ((s : ℂ) + L.halfPeriod₃)
  rw [hL.star_add_halfPeriod₃, L.weierstrassP_sub_coe _ ⟨L.ω₂, L.ω₂_mem_lattice⟩] at h
  exact Complex.conj_eq_iff_im.mp h.symm

/-- Along `s + L.halfPeriod₃` (`s : ℝ`), `℘'[L]` is real-valued. -/
theorem IsRectangularBasis.derivWeierstrassP_add_halfPeriod₃_im {L : PeriodPair}
    (hL : IsRectangularBasis L) (s : ℝ) : (℘'[L] ((s : ℂ) + L.halfPeriod₃)).im = 0 := by
  have h := derivWeierstrassP_conj_of_real_invariants hL.g₂_im hL.g₃_im ((s : ℂ) + L.halfPeriod₃)
  rw [hL.star_add_halfPeriod₃, L.derivWeierstrassP_sub_coe _ ⟨L.ω₂, L.ω₂_mem_lattice⟩] at h
  exact Complex.conj_eq_iff_im.mp h.symm

private lemma add_ofReal_ω₁_add_halfPeriod₃ {L : PeriodPair} (hL : IsRectangularBasis L)
    (s : ℝ) : ((s + L.ω₁.re : ℝ) : ℂ) + L.halfPeriod₃ =
      ((s : ℂ) + L.halfPeriod₃) + (⟨L.ω₁, L.ω₁_mem_lattice⟩ : L.lattice) := by
  push_cast; rw [← hL.ω₁_eq_ofReal]; ring

/-- Along `s + L.halfPeriod₃`, `℘[L]` is periodic in `s` with period `L.ω₁.re`. -/
theorem IsRectangularBasis.weierstrassP_add_halfPeriod₃_periodic {L : PeriodPair}
    (hL : IsRectangularBasis L) (s : ℝ) :
    ℘[L] (((s + L.ω₁.re : ℝ) : ℂ) + L.halfPeriod₃) = ℘[L] ((s : ℂ) + L.halfPeriod₃) := by
  rw [add_ofReal_ω₁_add_halfPeriod₃ hL, L.weierstrassP_add_coe]

/-- Along `s + L.halfPeriod₃`, `℘'[L]` is periodic in `s` with period `L.ω₁.re`. -/
theorem IsRectangularBasis.derivWeierstrassP_add_halfPeriod₃_periodic {L : PeriodPair}
    (hL : IsRectangularBasis L) (s : ℝ) :
    ℘'[L] (((s + L.ω₁.re : ℝ) : ℂ) + L.halfPeriod₃) = ℘'[L] ((s : ℂ) + L.halfPeriod₃) := by
  rw [add_ofReal_ω₁_add_halfPeriod₃ hL, L.derivWeierstrassP_add_coe]

/-- For a rectangular basis, `L.weierstrassZeta L.halfPeriod₁` is real. -/
theorem IsRectangularBasis.weierstrassZeta_halfPeriod₁_im {L : PeriodPair}
    (hL : IsRectangularBasis L) : (L.weierstrassZeta L.halfPeriod₁).im = 0 := by
  rw [hL.halfPeriod₁_eq_ofReal]
  exact weierstrassZeta_real_im hL.g₂_im hL.g₃_im _

/-- For a rectangular basis, `L.quasiPeriod ⟨L.ω₁, L.ω₁_mem_lattice⟩` is real. -/
theorem IsRectangularBasis.quasiPeriod_ω₁_im {L : PeriodPair} (hL : IsRectangularBasis L) :
    (L.quasiPeriod ⟨L.ω₁, L.ω₁_mem_lattice⟩).im = 0 := by
  rw [← L.weierstrassZeta_coe ⟨L.ω₁, L.ω₁_mem_lattice⟩]
  change (L.weierstrassZeta L.ω₁).im = 0
  rw [hL.ω₁_eq_ofReal]
  exact weierstrassZeta_real_im hL.g₂_im hL.g₃_im _

/-- Along `s + L.halfPeriod₃`, `Im(ζ_L(s + halfPeriod₃))` equals `(L.weierstrassZeta
L.halfPeriod₂).im`. -/
theorem IsRectangularBasis.weierstrassZeta_add_halfPeriod₃_im {L : PeriodPair}
    (hL : IsRectangularBasis L) (s : ℝ) :
    (L.weierstrassZeta ((s : ℂ) + L.halfPeriod₃)).im = (L.weierstrassZeta L.halfPeriod₂).im := by
  have h1 := weierstrassZeta_conj_of_real_invariants hL.g₂_im hL.g₃_im ((s : ℂ) + L.halfPeriod₃)
  rw [hL.star_add_halfPeriod₃, L.weierstrassZeta_sub_coe _ ⟨L.ω₂, L.ω₂_mem_lattice⟩] at h1
  have him1 := congrArg Complex.im h1
  simp only [Complex.star_def, Complex.conj_im, Complex.sub_im] at him1
  have hη : L.quasiPeriod ⟨L.ω₂, L.ω₂_mem_lattice⟩ = 2 * L.weierstrassZeta L.halfPeriod₂ := by
    simpa [L.halfPeriod₂_def] using
      L.quasiPeriod_eq_two_mul_weierstrassZeta ⟨L.ω₂, L.ω₂_mem_lattice⟩
  rw [hη] at him1
  simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero] at him1
  linarith

private lemma tendsto_one_div_sq_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ 1 / x ^ 2) (𝓝[>] 0) atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  let δ : ℝ := 1 / Real.sqrt (max M 1 + 1)
  have hM : 0 < max M 1 + 1 := by positivity
  have hδ : 0 < δ := by positivity
  filter_upwards [Ioo_mem_nhdsGT hδ] with x hx
  have hsq : x ^ 2 < δ ^ 2 := sq_lt_sq' (by linarith [hx.1]) hx.2
  have hδsq : δ ^ 2 = (max M 1 + 1)⁻¹ := by
    dsimp only [δ]; rw [div_pow, one_pow, Real.sq_sqrt hM.le, one_div]
  have hinv : max M 1 + 1 < 1 / x ^ 2 := by
    rw [lt_div_iff₀ (sq_pos_of_pos hx.1)]
    have := mul_lt_mul_of_pos_left hsq hM
    rwa [hδsq, mul_inv_cancel₀ hM.ne'] at this
  exact le_trans (le_max_left M 1) (by linarith)

private lemma continuousAt_re_comp_add (f : ℂ → ℂ) (Z₀ : ℂ) (s : ℝ)
    (hf : AnalyticAt ℂ f ((s : ℂ) + Z₀)) :
    ContinuousAt (fun t : ℝ ↦ (f ((t : ℂ) + Z₀)).re) s := by
  have hg : ContinuousAt (fun t : ℝ ↦ (t : ℂ) + Z₀) s := by fun_prop
  exact (Complex.continuous_re.continuousAt.comp_of_eq hf.continuousAt rfl).comp_of_eq hg rfl

private lemma continuousAt_re_comp_I_mul (f : ℂ → ℂ) (s : ℝ)
    (hf : AnalyticAt ℂ f (Complex.I * (s : ℂ))) :
    ContinuousAt (fun t : ℝ ↦ (f (Complex.I * (t : ℂ))).re) s := by
  have hg : ContinuousAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) s := by fun_prop
  exact (Complex.continuous_re.continuousAt.comp_of_eq hf.continuousAt rfl).comp_of_eq hg rfl

private lemma continuousAt_re_comp_ofReal (f : ℂ → ℂ) (s : ℝ)
    (hf : AnalyticAt ℂ f (s : ℂ)) :
    ContinuousAt (fun t : ℝ ↦ (f (t : ℂ)).re) s := by
  simpa using continuousAt_re_comp_add f 0 s (by simpa using hf)

/-- Along the positive real axis as `x → 0⁺`, `(℘[L] (x : ℂ)).re → +∞`. -/
theorem tendsto_weierstrassP_real_re_nhdsGT_zero (L : PeriodPair) :
    Tendsto (fun x : ℝ ↦ (℘[L] (x : ℂ)).re) (𝓝[>] 0) atTop := by
  have heq : (fun x : ℝ ↦ (℘[L] (x : ℂ)).re) =
      fun x : ℝ ↦ (℘[L - (0 : ℂ)] (x : ℂ)).re + 1 / x ^ 2 := by
    ext x
    have hadd := L.weierstrassPExcept_add (0 : L.lattice) (x : ℂ)
    simp only [ZeroMemClass.coe_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, div_zero] at hadd
    have hcast : ((1 / (x : ℂ) ^ 2 : ℂ)).re = 1 / x ^ 2 := by
      have hsq : (x : ℂ) ^ 2 = ((x ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hsq, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
    linarith [congrArg Complex.re hadd, Complex.add_re (℘[L - (0 : ℂ)] (x : ℂ)) (1 / (x : ℂ) ^ 2)]
  rw [heq]
  have ha : ContinuousAt (fun x : ℝ ↦ (℘[L - (0 : ℂ)] (x : ℂ)).re) 0 :=
    continuousAt_re_comp_ofReal (L.weierstrassPExcept 0) 0
      (by simpa using L.analyticAt_weierstrassPExcept (0 : ℂ))
  exact (ha.tendsto.mono_left nhdsWithin_le_nhds).add_atTop tendsto_one_div_sq_nhdsGT_zero

private lemma hasDerivAt_weierstrassP_real_re {L : PeriodPair} (hL : IsRectangularBasis L)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < L.ω₁.re) :
    HasDerivAt (fun t : ℝ ↦ (℘[L] (t : ℂ)).re) (℘'[L] (x : ℂ)).re x :=
  (L.hasDerivAt_weierstrassP (hL.real_notMem_lattice_of_Ioo hx0 hx1)).real_of_complex

/-- For a rectangular basis, `(℘'[L] (x : ℂ)).re < 0` on `(0, L.halfPeriod₁.re)`. -/
theorem IsRectangularBasis.derivWeierstrassP_real_re_neg_of_Ioo {L : PeriodPair}
    (hL : IsRectangularBasis L) {x : ℝ} (hx0 : 0 < x) (hx1 : x < L.halfPeriod₁.re) :
    (℘'[L] (x : ℂ)).re < 0 := by
  have hne : ∀ t ∈ Set.Ioo 0 L.halfPeriod₁.re, (℘'[L] (t : ℂ)).re ≠ 0 := by
    intro t ht hzero
    have ht_not := hL.real_notMem_lattice_of_Ioc ht.1 ht.2.le
    have h℘' : ℘'[L] (t : ℂ) = 0 :=
      Complex.ext hzero (derivWeierstrassP_real_im hL.g₂_im hL.g₃_im t)
    have h2 : 2 * (t : ℂ) ∈ L.lattice :=
      (L.derivWeierstrassP_eq_zero_iff_two_mul_mem_lattice ht_not).mp h℘'
    rw [hL.mem_lattice_iff] at h2
    have hlt : 2 * t < L.ω₁.re := by
      have hh : L.halfPeriod₁.re = L.ω₁.re / 2 := by rw [L.halfPeriod₁_def, Complex.div_ofNat_re]
      linarith [ht.2]
    exact not_exists_int_mul_of_Ioo hL.ω₁_re_pos (by linarith [ht.1]) hlt (by simpa using h2.1)
  have hex : ∃ x₀ ∈ Set.Ioo 0 L.halfPeriod₁.re, (℘'[L] (x₀ : ℂ)).re < 0 := by
    have hcontAt : ContinuousAt (fun t : ℝ ↦ (℘'[L - (0 : ℂ)] (t : ℂ)).re) 0 :=
      continuousAt_re_comp_ofReal (L.derivWeierstrassPExcept 0) 0
        (by simpa using L.analyticAt_derivWeierstrassPExcept (0 : ℂ))
    obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp hcontAt 1 zero_lt_one
    have h00 : (℘'[L - (0 : ℂ)] 0).re = 0 := by
      rw [L.derivWeierstrassPExcept_zero_zero, Complex.zero_re]
    set t₀ : ℝ := min (min (δ / 2) (L.halfPeriod₁.re / 2)) (1 / 2)
    have ht₀_pos : 0 < t₀ := by positivity [hL.halfPeriod₁_re_pos]
    have ht₀_lt_h1 : t₀ < L.halfPeriod₁.re := (min_le_left _ _).trans_lt
      ((min_le_right _ _).trans_lt (half_lt_self hL.halfPeriod₁_re_pos))
    have ht₀_lt_δ : dist t₀ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
      exact (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ0))
    have hbnd : |(℘'[L - (0 : ℂ)] (t₀ : ℂ)).re| < 1 := by
      simpa [Real.dist_eq, h00] using hδ ht₀_lt_δ
    have h2div : 16 ≤ 2 / t₀ ^ 3 := by
      have hpow : t₀ ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ ht₀_pos.le (min_le_right _ _) 3
      rw [le_div_iff₀ (pow_pos ht₀_pos 3)]; linarith
    have hsub := L.derivWeierstrassPExcept_sub (0 : L.lattice) (t₀ : ℂ)
    simp only [ZeroMemClass.coe_zero, sub_zero] at hsub
    have hcast : (2 / (t₀ : ℂ) ^ 3).re = 2 / t₀ ^ 3 := by
      have hpow : (t₀ : ℂ) ^ 3 = ((t₀ ^ 3 : ℝ) : ℂ) := by push_cast; rfl
      rw [hpow, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.ofReal_re]
    have hre := congrArg Complex.re hsub
    rw [Complex.sub_re, hcast] at hre
    exact ⟨t₀, ⟨ht₀_pos, ht₀_lt_h1⟩, by linarith [(abs_lt.mp hbnd).2]⟩
  obtain ⟨x₀, hx₀, hx₀_neg⟩ := hex
  by_contra! hnonneg
  have hcont : ∀ a b, 0 < a → b < L.halfPeriod₁.re →
      ContinuousOn (fun t : ℝ ↦ (℘'[L] (t : ℂ)).re) (Set.Icc a b) := fun a b ha hb t ht ↦
    (continuousAt_re_comp_ofReal L.derivWeierstrassP t
      (L.analyticOnNhd_derivWeierstrassP (t : ℂ)
        (hL.real_notMem_lattice_of_Ioc (ha.trans_le ht.1) (ht.2.trans hb.le)))).continuousWithinAt
  rcases le_total x x₀ with hxx₀ | hx₀x
  · obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' hxx₀ (hcont x x₀ hx0 hx₀.2)
      ⟨hx₀_neg.le, hnonneg⟩
    exact hne y ⟨hx0.trans_le hy.1, lt_of_le_of_lt hy.2 hx₀.2⟩ hy0
  · obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc hx₀x (hcont x₀ x hx₀.1 hx1)
      ⟨hx₀_neg.le, hnonneg⟩
    exact hne y ⟨hx₀.1.trans_le hy.1, lt_of_le_of_lt hy.2 hx1⟩ hy0

/-- On `(0, L.halfPeriod₁.re]`, `x ↦ (℘[L] (x : ℂ)).re` is strictly decreasing. -/
theorem IsRectangularBasis.strictAntiOn_weierstrassP_re_Ioc {L : PeriodPair}
    (hL : IsRectangularBasis L) :
    StrictAntiOn (fun x : ℝ ↦ (℘[L] (x : ℂ)).re) (Set.Ioc 0 L.halfPeriod₁.re) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 L.halfPeriod₁.re) ?_ ?_
  · intro x hx
    exact (continuousAt_re_comp_ofReal L.weierstrassP x
      (L.analyticOnNhd_weierstrassP (x : ℂ)
        (hL.real_notMem_lattice_of_Ioc hx.1 hx.2))).continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    have hlt : x < L.ω₁.re := lt_trans hx.2 (by
      rw [L.halfPeriod₁_def, Complex.div_ofNat_re]; linarith [hL.ω₁_re_pos])
    rw [(hasDerivAt_weierstrassP_real_re hL hx.1 hlt).deriv]
    exact hL.derivWeierstrassP_real_re_neg_of_Ioo hx.1 hx.2

/-- On `(0, L.halfPeriod₁.re)`, `(℘[L] (x : ℂ)).re > L.e₁.re`. -/
theorem IsRectangularBasis.weierstrassP_real_re_gt_e₁_of_Ioo {L : PeriodPair}
    (hL : IsRectangularBasis L) {x : ℝ} (hx0 : 0 < x) (hx1 : x < L.halfPeriod₁.re) :
    L.e₁.re < (℘[L] (x : ℂ)).re := by
  have heq : L.e₁.re = (℘[L] (L.halfPeriod₁.re : ℂ)).re := by
    rw [L.e₁_def, ← hL.halfPeriod₁_eq_ofReal]
  rw [heq]
  exact hL.strictAntiOn_weierstrassP_re_Ioc ⟨hx0, hx1.le⟩ ⟨hL.halfPeriod₁_re_pos, le_rfl⟩ hx1

private lemma realCubic_vieta {a b r₁ r₂ r₃ : ℝ} (hr₃₂ : r₃ < r₂) (hr₂₁ : r₂ < r₁)
    (hr₁ : 4 * r₁ ^ 3 - a * r₁ - b = 0) (hr₂ : 4 * r₂ ^ 3 - a * r₂ - b = 0)
    (hr₃ : 4 * r₃ ^ 3 - a * r₃ - b = 0) :
    r₁ + r₂ + r₃ = 0 ∧ a = -4 * (r₁ * r₂ + r₂ * r₃ + r₃ * r₁) ∧ b = 4 * r₁ * r₂ * r₃ ∧
      (a : ℂ) ^ 3 - 27 * (b : ℂ) ^ 2 ≠ 0 ∧
      ∀ x : ℂ, 4 * x ^ 3 - (a : ℂ) * x - (b : ℂ) = 4 * (x - r₁) * (x - r₂) * (x - r₃) := by
  have h12 : 4 * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) = a :=
    mul_right_cancel₀ (sub_ne_zero.mpr hr₂₁.ne') (by linear_combination hr₁ - hr₂)
  have h23 : 4 * (r₂ ^ 2 + r₂ * r₃ + r₃ ^ 2) = a :=
    mul_right_cancel₀ (sub_ne_zero.mpr hr₃₂.ne') (by linear_combination hr₂ - hr₃)
  have hsum : r₁ + r₂ + r₃ = 0 :=
    mul_right_cancel₀ (sub_ne_zero.mpr (hr₃₂.trans hr₂₁).ne')
      (mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0) (by linear_combination h12 - h23))
  have ha : a = -4 * (r₁ * r₂ + r₂ * r₃ + r₃ * r₁) := by
    linear_combination -h12 + 4 * (r₁ + r₂) * hsum
  have hb : b = 4 * r₁ * r₂ * r₃ := by
    linear_combination -hr₁ - r₁ * ha + 4 * r₁ ^ 2 * hsum
  have hΔ : (a ^ 3 - 27 * b ^ 2 : ℝ) = 16 * ((r₁ - r₂) * (r₂ - r₃) * (r₃ - r₁)) ^ 2 := by
    rw [ha, hb, show r₃ = -(r₁ + r₂) by linarith]; ring
  have hΔ_ne : (a ^ 3 - 27 * b ^ 2 : ℝ) ≠ 0 := by
    rw [hΔ]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2
      (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hr₂₁.ne') (sub_ne_zero.mpr hr₃₂.ne'))
        (sub_ne_zero.mpr (hr₃₂.trans hr₂₁).ne)))
  refine ⟨hsum, ha, hb, by exact_mod_cast hΔ_ne, fun x ↦ ?_⟩
  have hsumc : (r₁ : ℂ) + r₂ + r₃ = 0 := by exact_mod_cast hsum
  have hac : (a : ℂ) = -4 * (r₁ * r₂ + r₂ * r₃ + r₃ * r₁) := by exact_mod_cast ha
  have hbc : (b : ℂ) = 4 * r₁ * r₂ * r₃ := by exact_mod_cast hb
  rw [hac, hbc]
  linear_combination 4 * x ^ 2 * hsumc

/-- For a rectangular lattice with invariants `a, b ∈ ℝ` and three distinct real roots
`r₃ < r₂ < r₁` of `4 X³ - a X - b = 0`, the branch values satisfy `L.e₁ = r₁`, `L.e₂ = r₃`,
and `L.e₃ = r₂` (since `L.halfPeriod₂ = L.ω₂ / 2` and `L.halfPeriod₃ = (L.ω₁ + L.ω₂) / 2`). -/
theorem IsRectangularBasis.roots_eq_of_realRoots {L : PeriodPair} (hL : IsRectangularBasis L)
    {a b r₁ r₂ r₃ : ℝ} (hr₃₂ : r₃ < r₂) (hr₂₁ : r₂ < r₁)
    (hg₂ : L.g₂ = (a : ℂ)) (hg₃ : L.g₃ = (b : ℂ))
    (hr₁ : 4 * r₁ ^ 3 - a * r₁ - b = 0) (hr₂ : 4 * r₂ ^ 3 - a * r₂ - b = 0)
    (hr₃ : 4 * r₃ ^ 3 - a * r₃ - b = 0) :
    L.e₁ = (r₁ : ℂ) ∧ L.e₂ = (r₃ : ℂ) ∧ L.e₃ = (r₂ : ℂ) := by
  obtain ⟨hsum, _, _, _, hfac⟩ := realCubic_vieta hr₃₂ hr₂₁ hr₁ hr₂ hr₃
  have hroot : ∀ e : ℂ, (4 * Polynomial.X ^ 3 - Polynomial.C L.g₂ * Polynomial.X -
      Polynomial.C L.g₃).IsRoot e → e = r₁ ∨ e = r₂ ∨ e = r₃ := by
    intro e he
    rw [Polynomial.IsRoot.def, hg₂, hg₃] at he
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at he
    rw [hfac e] at he
    simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or, sub_eq_zero] at he
    tauto
  have he₁_ge : r₁ ≤ L.e₁.re := by
    by_contra! hlt
    obtain ⟨x₀, hx₀_gt, hx₀⟩ := (((tendsto_weierstrassP_real_re_nhdsGT_zero L).eventually
      (Filter.eventually_gt_atTop r₁)).and (Ioo_mem_nhdsGT hL.halfPeriod₁_re_pos)).exists
    have hcontOn : ContinuousOn (fun x : ℝ ↦ (℘[L] (x : ℂ)).re)
        (Set.Icc x₀ L.halfPeriod₁.re) := fun x hx ↦
      (continuousAt_re_comp_ofReal L.weierstrassP x
        (L.analyticOnNhd_weierstrassP (x : ℂ)
          (hL.real_notMem_lattice_of_Ioc (hx₀.1.trans_le hx.1) hx.2))).continuousWithinAt
    have he₁_eq : L.e₁.re = (℘[L] (L.halfPeriod₁.re : ℂ)).re := by
      rw [L.e₁_def, ← hL.halfPeriod₁_eq_ofReal]
    obtain ⟨x, hx, hqx⟩ := intermediate_value_Icc' hx₀.2.le hcontOn ⟨he₁_eq ▸ hlt.le, hx₀_gt.le⟩
    dsimp only at hqx
    have hx_lt : x < L.halfPeriod₁.re := lt_of_le_of_ne hx.2 fun hxeq ↦ by
      rw [hxeq, ← he₁_eq] at hqx; linarith
    have hx_not := hL.real_notMem_lattice_of_Ioc (hx₀.1.trans_le hx.1) hx.2
    have h℘'_neg := hL.derivWeierstrassP_real_re_neg_of_Ioo (hx₀.1.trans_le hx.1) hx_lt
    have hsq := L.derivWeierstrassP_sq (x : ℂ) hx_not
    have hPx : ℘[L] (x : ℂ) = (r₁ : ℂ) :=
      Complex.ext hqx (weierstrassP_real_im hL.g₂_im hL.g₃_im x)
    have hDx : ℘'[L] (x : ℂ) = ((℘'[L] (x : ℂ)).re : ℂ) :=
      Complex.ext rfl (derivWeierstrassP_real_im hL.g₂_im hL.g₃_im x)
    rw [hg₂, hg₃, hPx, hDx] at hsq
    have hzero : ((℘'[L] (x : ℂ)).re ^ 2 : ℂ) = ((4 * r₁ ^ 3 - a * r₁ - b : ℝ) : ℂ) := by
      push_cast; exact hsq
    have hr : (℘'[L] (x : ℂ)).re ^ 2 = 4 * r₁ ^ 3 - a * r₁ - b := by exact_mod_cast hzero
    exact h℘'_neg.ne (sq_eq_zero_iff.mp (by linarith [hr, hr₁]))
  have he₁ : L.e₁ = (r₁ : ℂ) := by
    rcases hroot L.e₁ L.isRoot_weierstrassCubic_e₁ with h | h | h
    · exact h
    · exfalso; have hre := congrArg Complex.re h; simp only [Complex.ofReal_re] at hre; linarith
    · exfalso; have hre := congrArg Complex.re h; simp only [Complex.ofReal_re] at hre; linarith
  have him_notMem : ∀ t : ℝ, 0 < t → t ≤ L.halfPeriod₂.im →
      Complex.I * (t : ℂ) ∉ L.lattice := by
    intro t ht0 ht2
    rw [hL.mem_lattice_iff]
    rintro ⟨-, ⟨n, hn⟩⟩
    have hlt : t < L.ω₂.im := by
      have hh : L.halfPeriod₂.im = L.ω₂.im / 2 := by rw [L.halfPeriod₂_def, Complex.div_ofNat_im]
      linarith [hL.ω₂_im_pos]
    exact not_exists_int_mul_of_Ioo hL.ω₂_im_pos ht0 hlt ⟨n, by simpa using hn⟩
  have him_im : ∀ t : ℝ, (℘[L] (Complex.I * (t : ℂ))).im = 0 := fun t ↦ by
    have hs : star (Complex.I * (t : ℂ)) = -(Complex.I * (t : ℂ)) := by simp [mul_comm]
    have hp := weierstrassP_conj_of_real_invariants hL.g₂_im hL.g₃_im (Complex.I * (t : ℂ))
    rw [hs, L.weierstrassP_neg] at hp
    exact Complex.conj_eq_iff_im.mp hp.symm
  have he₂_le : L.e₂.re ≤ r₃ := by
    have heq : (fun t : ℝ ↦ (℘[L] (Complex.I * (t : ℂ))).re) =
        fun t : ℝ ↦ (℘[L - (0 : ℂ)] (Complex.I * (t : ℂ))).re - 1 / t ^ 2 := by
      ext t
      have hadd := L.weierstrassPExcept_add (0 : L.lattice) (Complex.I * (t : ℂ))
      simp only [ZeroMemClass.coe_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, div_zero] at hadd
      have hsq : (Complex.I * (t : ℂ)) ^ 2 = -((t ^ 2 : ℝ) : ℂ) := by
        rw [mul_pow, Complex.I_sq]; push_cast; ring
      have hcast : (1 / (Complex.I * (t : ℂ)) ^ 2).re = -(1 / t ^ 2) := by
        rw [hsq, div_neg, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.neg_re,
          Complex.ofReal_re]
      linarith [congrArg Complex.re hadd,
        Complex.add_re (℘[L - (0 : ℂ)] (Complex.I * (t : ℂ))) (1 / (Complex.I * (t : ℂ)) ^ 2)]
    have hcont : Tendsto (fun t : ℝ ↦ (℘[L - (0 : ℂ)] (Complex.I * (t : ℂ))).re) (𝓝[>] 0)
        (𝓝 (℘[L - (0 : ℂ)] 0).re) := by
      have h0 : Complex.I * ((0 : ℝ) : ℂ) = 0 := by simp
      have ha : ContinuousAt (fun t : ℝ ↦ (℘[L - (0 : ℂ)] (Complex.I * (t : ℂ))).re) 0 :=
        continuousAt_re_comp_I_mul (L.weierstrassPExcept 0) 0
          (by simpa [h0] using L.analyticAt_weierstrassPExcept (0 : ℂ))
      simpa [h0] using ha.tendsto.mono_left nhdsWithin_le_nhds
    have htend : Tendsto (fun t : ℝ ↦ (℘[L] (Complex.I * (t : ℂ))).re) (𝓝[>] 0) atBot := by
      rw [heq]
      simpa only [sub_eq_add_neg, Function.comp_apply] using
        hcont.add_atBot (Filter.tendsto_neg_atTop_atBot.comp tendsto_one_div_sq_nhdsGT_zero)
    obtain ⟨t₀, ht₀_lt, ht₀_mem⟩ := ((htend.eventually (Filter.eventually_lt_atBot r₃)).and
      (Ioo_mem_nhdsGT hL.halfPeriod₂_im_pos)).exists
    by_contra! hgt
    have hcontOn : ContinuousOn (fun t : ℝ ↦ (℘[L] (Complex.I * (t : ℂ))).re)
        (Set.Icc t₀ L.halfPeriod₂.im) := fun t ht ↦
      (continuousAt_re_comp_I_mul L.weierstrassP t
        (L.analyticOnNhd_weierstrassP _
          (him_notMem t (ht₀_mem.1.trans_le ht.1) ht.2))).continuousWithinAt
    have he₂_eq : L.e₂.re = (℘[L] (Complex.I * (L.halfPeriod₂.im : ℂ))).re := by
      rw [L.e₂_def, ← hL.halfPeriod₂_eq_I_mul]
    obtain ⟨t, ht, hqt⟩ := intermediate_value_Icc ht₀_mem.2.le hcontOn
      ⟨ht₀_lt.le, he₂_eq ▸ hgt.le⟩
    dsimp only at hqt
    have ht_lt : t < L.halfPeriod₂.im := lt_of_le_of_ne ht.2 (fun hteq ↦ by
      rw [hteq, ← he₂_eq] at hqt; linarith)
    have ht_not : Complex.I * (t : ℂ) ∉ L.lattice := him_notMem t (ht₀_mem.1.trans_le ht.1) ht.2
    have h2t_not : 2 * (Complex.I * (t : ℂ)) ∉ L.lattice := by
      rw [hL.mem_lattice_iff]
      rintro ⟨-, ⟨n, hn⟩⟩
      have h2t : 2 * t < L.ω₂.im := by
        have hh : L.halfPeriod₂.im = L.ω₂.im / 2 := by
          rw [L.halfPeriod₂_def, Complex.div_ofNat_im]
        linarith
      exact not_exists_int_mul_of_Ioo hL.ω₂_im_pos (by linarith [ht₀_mem.1, ht.1]) h2t
        ⟨n, by simpa using hn⟩
    have h℘'_ne : ℘'[L] (Complex.I * (t : ℂ)) ≠ 0 :=
      (L.derivWeierstrassP_eq_zero_iff_two_mul_mem_lattice ht_not).not.mpr h2t_not
    have hsq := L.derivWeierstrassP_sq (Complex.I * (t : ℂ)) ht_not
    have hPt : ℘[L] (Complex.I * (t : ℂ)) = (r₃ : ℂ) := Complex.ext hqt (him_im t)
    rw [hg₂, hg₃, hPt] at hsq
    have hzero : ℘'[L] (Complex.I * (t : ℂ)) ^ 2 = 0 := by rw [hsq]; exact_mod_cast hr₃
    exact h℘'_ne (sq_eq_zero_iff.mp hzero)
  have he₂ : L.e₂ = (r₃ : ℂ) := by
    rcases hroot L.e₂ L.isRoot_weierstrassCubic_e₂ with h | h | h
    · exfalso; have hre := congrArg Complex.re h; simp only [Complex.ofReal_re] at hre; linarith
    · exfalso; have hre := congrArg Complex.re h; simp only [Complex.ofReal_re] at hre; linarith
    · exact h
  have he₃ : L.e₃ = (r₂ : ℂ) := by
    have hsumc : (r₁ : ℂ) + r₂ + r₃ = 0 := by exact_mod_cast hsum
    linear_combination L.e₁_add_e₂_add_e₃ - hsumc - he₁ - he₂
  exact ⟨he₁, he₂, he₃⟩

/-- Along the horizontal slice `s + L.halfPeriod₃` (`s : ℝ`), `(℘[L] (s + halfPeriod₃)).re` stays
in `[r₃, r₂]` for all `s : ℝ`. -/
theorem IsRectangularBasis.weierstrassP_add_halfPeriod₃_re_mem_Icc {L : PeriodPair}
    (hL : IsRectangularBasis L) {a b r₁ r₂ r₃ : ℝ} (hr₃₂ : r₃ < r₂) (hr₂₁ : r₂ < r₁)
    (hg₂ : L.g₂ = (a : ℂ)) (hg₃ : L.g₃ = (b : ℂ))
    (hr₁ : 4 * r₁ ^ 3 - a * r₁ - b = 0) (hr₂ : 4 * r₂ ^ 3 - a * r₂ - b = 0)
    (hr₃ : 4 * r₃ ^ 3 - a * r₃ - b = 0) (s : ℝ) :
    (℘[L] ((s : ℂ) + L.halfPeriod₃)).re ∈ Set.Icc r₃ r₂ := by
  obtain ⟨_, _, he₃⟩ := hL.roots_eq_of_realRoots hr₃₂ hr₂₁ hg₂ hg₃ hr₁ hr₂ hr₃
  obtain ⟨_, _, _, _, hfac⟩ := realCubic_vieta hr₃₂ hr₂₁ hr₁ hr₂ hr₃
  let f : ℝ → ℝ := fun u ↦ (℘[L] ((u : ℂ) + L.halfPeriod₃)).re
  have hnonneg : ∀ u : ℝ, 0 ≤ 4 * (f u - r₁) * (f u - r₂) * (f u - r₃) := by
    intro u
    have hsq := L.derivWeierstrassP_sq ((u : ℂ) + L.halfPeriod₃)
      (hL.add_halfPeriod₃_notMem_lattice u)
    have hPeq : ℘[L] ((u : ℂ) + L.halfPeriod₃) = (f u : ℂ) :=
      Complex.ext rfl (hL.weierstrassP_add_halfPeriod₃_im u)
    have hDeq : ℘'[L] ((u : ℂ) + L.halfPeriod₃) =
        ((℘'[L] ((u : ℂ) + L.halfPeriod₃)).re : ℂ) :=
      Complex.ext rfl (hL.derivWeierstrassP_add_halfPeriod₃_im u)
    rw [hg₂, hg₃, hfac, hPeq, hDeq] at hsq
    have hreal : (℘'[L] ((u : ℂ) + L.halfPeriod₃)).re ^ 2 =
        4 * (f u - r₁) * (f u - r₂) * (f u - r₃) := by
      exact_mod_cast congrArg Complex.re hsq
    rw [← hreal]
    exact sq_nonneg _
  have hr₃_le : ∀ u : ℝ, r₃ ≤ f u := fun u ↦ by
    by_contra! hlt
    have h12 : 0 < 4 * (f u - r₁) * (f u - r₂) := by
      rw [mul_assoc]
      exact mul_pos (by norm_num) (mul_pos_of_neg_of_neg (by linarith) (by linarith))
    have hprod : 4 * (f u - r₁) * (f u - r₂) * (f u - r₃) < 0 :=
      mul_neg_of_pos_of_neg h12 (by linarith)
    linarith [hnonneg u]
  have hnot_oo : ∀ u : ℝ, ¬ (r₂ < f u ∧ f u < r₁) := fun u ⟨h2, h1⟩ ↦ by
    have h12 : 4 * (f u - r₁) * (f u - r₂) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (by linarith)) (by linarith)
    have hprod : 4 * (f u - r₁) * (f u - r₂) * (f u - r₃) < 0 :=
      mul_neg_of_neg_of_pos h12 (by linarith)
    linarith [hnonneg u]
  have hf0 : f 0 = r₂ := by
    dsimp only [f]; rw [Complex.ofReal_zero, zero_add, ← L.e₃_def, he₃, Complex.ofReal_re]
  have hle_r₂ : f s ≤ r₂ := by
    by_contra! hgt
    have hs_ge : r₁ ≤ f s := by by_contra! hlt; exact hnot_oo s ⟨hgt, hlt⟩
    let m : ℝ := (r₂ + r₁) / 2
    have hm2 : r₂ < m := by dsimp [m]; linarith
    have hm1 : m < r₁ := by dsimp [m]; linarith
    have hcont : Continuous f := continuous_iff_continuousAt.mpr fun u ↦
      continuousAt_re_comp_add L.weierstrassP L.halfPeriod₃ u
        (L.analyticOnNhd_weierstrassP _ (hL.add_halfPeriod₃_notMem_lattice u))
    rcases le_total 0 s with h0s | hs0
    · obtain ⟨u, _, hu⟩ := intermediate_value_Icc h0s hcont.continuousOn
        ⟨hf0 ▸ hm2.le, hm1.le.trans hs_ge⟩
      exact hnot_oo u ⟨hu ▸ hm2, hu ▸ hm1⟩
    · obtain ⟨u, _, hu⟩ := intermediate_value_Icc' hs0 hcont.continuousOn
        ⟨hf0 ▸ hm2.le, hm1.le.trans hs_ge⟩
      exact hnot_oo u ⟨hu ▸ hm2, hu ▸ hm1⟩
  exact ⟨hr₃_le s, hle_r₂⟩

private lemma exists_generator_of_addSubgroup (S : AddSubgroup ℝ)
    (hne : ∃ x ∈ S, 0 < x) (hmin : ∃ r > 0, ∀ x ∈ S, x ≠ 0 → r ≤ |x|) :
    ∃ ω > 0, ω ∈ S ∧ ∀ x ∈ S, ∃ m : ℤ, x = m * ω := by
  obtain ⟨r, hr0, hr⟩ := hmin
  obtain ⟨x₀, hx₀S, hx₀_pos⟩ := hne
  obtain ⟨n, hn⟩ := exists_nat_gt (x₀ / r)
  have hex : ∃ k : ℕ, ∃ x ∈ S, 0 < x ∧ x < ((k : ℝ) + 1) * r :=
    ⟨n, x₀, hx₀S, hx₀_pos, by have := (div_lt_iff₀ hr0).mp hn; linarith⟩
  classical
  let k₀ := Nat.find hex
  obtain ⟨ω, hωS, hω_pos, hω_lt⟩ := Nat.find_spec hex
  have hω_min : ∀ x ∈ S, 0 < x → ω ≤ x := by
    intro x hxS hx_pos
    by_contra! hlt
    have hr_le : r ≤ ω - x := by
      have := hr (ω - x) (S.sub_mem hωS hxS) (sub_pos.mpr hlt).ne'
      rwa [abs_of_pos (sub_pos.mpr hlt)] at this
    have hx_lt : x < (k₀ : ℝ) * r := by linarith
    cases hk₀ : k₀ with
    | zero => rw [hk₀, Nat.cast_zero, zero_mul] at hx_lt; linarith
    | succ m =>
      exact Nat.find_min hex (by omega : m < k₀)
        ⟨x, hxS, hx_pos, by simpa [hk₀] using hx_lt⟩
  refine ⟨ω, hω_pos, hωS, fun x hxS ↦ ?_⟩
  let m : ℤ := ⌊x / ω⌋
  let d : ℝ := x - (m : ℝ) * ω
  have hdS : d ∈ S := S.sub_mem hxS (by simpa [zsmul_eq_mul] using S.zsmul_mem hωS m)
  have hd0 : 0 ≤ d := by
    have h1 := (mul_le_mul_of_nonneg_right (Int.floor_le (x / ω)) hω_pos.le).trans_eq
      (div_mul_cancel₀ x hω_pos.ne')
    dsimp only [d, m]; linarith
  have hd_lt : d < ω := by
    have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (x / ω)) hω_pos
    rw [div_mul_cancel₀ x hω_pos.ne', add_mul, one_mul] at h2
    dsimp only [d, m]; linarith
  have hd_eq : d = 0 := by
    by_contra hne0
    linarith [hω_min d hdS (lt_of_le_of_ne hd0 (Ne.symm hne0))]
  exact ⟨m, by dsimp only [d] at hd_eq; linarith⟩

/-- **Existence of a canonical rectangular period pair** for any `a, b ∈ ℝ` whose Weierstrass
cubic `4 X³ - a X - b = 0` has three distinct real roots `r₃ < r₂ < r₁`. -/
theorem exists_rectangular_periodPair_of_realRoots {a b r₁ r₂ r₃ : ℝ} (hr₃₂ : r₃ < r₂)
    (hr₂₁ : r₂ < r₁) (hr₁ : 4 * r₁ ^ 3 - a * r₁ - b = 0) (hr₂ : 4 * r₂ ^ 3 - a * r₂ - b = 0)
    (hr₃ : 4 * r₃ ^ 3 - a * r₃ - b = 0) :
    ∃ L : PeriodPair, IsRectangularBasis L ∧ L.g₂ = (a : ℂ) ∧ L.g₃ = (b : ℂ) ∧
      L.e₁ = (r₁ : ℂ) ∧ L.e₂ = (r₃ : ℂ) ∧ L.e₃ = (r₂ : ℂ) := by
  obtain ⟨_, _, _, hΔ, hfac⟩ := realCubic_vieta hr₃₂ hr₂₁ hr₁ hr₂ hr₃
  obtain ⟨L₀, hg₂, hg₃⟩ := PeriodPair.exists_g₂_g₃_eq hΔ
  have hg₂_im : L₀.g₂.im = 0 := by rw [hg₂, Complex.ofReal_im]
  have hg₃_im : L₀.g₃.im = 0 := by rw [hg₃, Complex.ofReal_im]
  have hroot_im : ∀ e : ℂ, (4 * Polynomial.X ^ 3 - Polynomial.C L₀.g₂ * Polynomial.X -
      Polynomial.C L₀.g₃).IsRoot e → e.im = 0 := fun e he ↦ by
    rw [Polynomial.IsRoot.def, hg₂, hg₃] at he
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at he
    rw [hfac e] at he
    simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or, sub_eq_zero] at he
    rcases he with (rfl | rfl) | rfl <;> simp
  have he₁_im : L₀.e₁.im = 0 := hroot_im L₀.e₁ L₀.isRoot_weierstrassCubic_e₁
  have he₂_im : L₀.e₂.im = 0 := hroot_im L₀.e₂ L₀.isRoot_weierstrassCubic_e₂
  have he₃_im : L₀.e₃.im = 0 := hroot_im L₀.e₃ L₀.isRoot_weierstrassCubic_e₃
  have hre_im_mem : ∀ l ∈ L₀.lattice, ((l.re : ℝ) : ℂ) ∈ L₀.lattice ∧
      Complex.I * (l.im : ℝ) ∈ L₀.lattice := fun l hl ↦ by
    set h : ℂ := l / 2
    have h2 : 2 * h = l := mul_div_cancel₀ l (two_ne_zero : (2 : ℂ) ≠ 0)
    have hre_eq : ((l.re : ℝ) : ℂ) = h + star h := Complex.ext (by simp [h]) (by simp)
    have hre_mem : ((l.re : ℝ) : ℂ) ∈ L₀.lattice := by
      by_cases hh : h ∈ L₀.lattice
      · rw [hre_eq]
        exact L₀.lattice.add_mem hh
          ((conj_mem_lattice_iff_of_real_invariants hg₂_im hg₃_im h).mpr hh)
      · have h℘' := (L₀.derivWeierstrassP_eq_zero_iff_two_mul_mem_lattice hh).mpr (h2 ▸ hl)
        have h℘_im : (℘[L₀] h).im = 0 := by
          rcases (L₀.derivWeierstrassP_eq_zero_iff_weierstrassP_eq hh).mp h℘' with
            h1 | h1 | h1 <;> simp [h1, he₁_im, he₂_im, he₃_im]
        have hconj_eq : ℘[L₀] (star h) = ℘[L₀] h := by
          rw [weierstrassP_conj_of_real_invariants hg₂_im hg₃_im h]
          exact Complex.conj_eq_iff_im.mpr h℘_im
        have hsh_not : star h ∉ L₀.lattice :=
          mt (conj_mem_lattice_iff_of_real_invariants hg₂_im hg₃_im h).mp hh
        rcases (L₀.weierstrassP_eq_iff hsh_not hh).mp hconj_eq with hsub | hadd
        · rw [hre_eq, show h + star h = (star h - h) + 2 * h by ring, h2]
          exact L₀.lattice.add_mem hsub hl
        · rw [hre_eq, add_comm]; exact hadd
    refine ⟨hre_mem, ?_⟩
    rw [show Complex.I * (l.im : ℝ) = l - ((l.re : ℝ) : ℂ) from Complex.ext (by simp) (by simp)]
    exact L₀.lattice.sub_mem hl hre_mem
  obtain ⟨r, hr0, hr⟩ := L₀.exists_pos_norm_le_of_ne_zero
  let S_re : AddSubgroup ℝ := L₀.lattice.toAddSubgroup.comap Complex.ofRealHom
  let S_im : AddSubgroup ℝ :=
    L₀.lattice.toAddSubgroup.comap ((AddMonoidHom.mulLeft Complex.I).comp Complex.ofRealHom)
  have hS_re_ne : ∃ x ∈ S_re, 0 < x := by
    have hex_nz : ∃ l ∈ L₀.lattice, l.re ≠ 0 := by
      by_cases h1 : L₀.ω₁.re = 0
      · refine ⟨L₀.ω₂, L₀.ω₂_mem_lattice, fun h2 ↦ L₀.ω₁_ne_zero ?_⟩
        have hzero : L₀.ω₂.im • L₀.ω₁ + (-L₀.ω₁.im) • L₀.ω₂ = 0 :=
          Complex.ext (by simp [Complex.real_smul, h1, h2]) (by simp [Complex.real_smul]; ring)
        have hli := LinearIndependent.pair_iff.mp L₀.indep L₀.ω₂.im (-L₀.ω₁.im) hzero
        exact Complex.ext h1 (by simpa using neg_eq_zero.mp hli.2)
      · exact ⟨L₀.ω₁, L₀.ω₁_mem_lattice, h1⟩
    obtain ⟨l, hl, hre_ne⟩ := hex_nz
    rcases lt_or_gt_of_ne hre_ne with hlt | hgt
    · exact ⟨-l.re, by simpa [S_re] using (hre_im_mem (-l) (L₀.lattice.neg_mem hl)).1,
        neg_pos.mpr hlt⟩
    · exact ⟨l.re, (hre_im_mem l hl).1, hgt⟩
  have hS_im_ne : ∃ y ∈ S_im, 0 < y := by
    have hex_nz : ∃ l ∈ L₀.lattice, l.im ≠ 0 := by
      by_cases h1 : L₀.ω₁.im = 0
      · refine ⟨L₀.ω₂, L₀.ω₂_mem_lattice, fun h2 ↦ L₀.ω₁_ne_zero ?_⟩
        have hzero : L₀.ω₂.re • L₀.ω₁ + (-L₀.ω₁.re) • L₀.ω₂ = 0 :=
          Complex.ext (by simp [Complex.real_smul]; ring) (by simp [Complex.real_smul, h1, h2])
        have hli := LinearIndependent.pair_iff.mp L₀.indep L₀.ω₂.re (-L₀.ω₁.re) hzero
        exact Complex.ext (by simpa using neg_eq_zero.mp hli.2) h1
      · exact ⟨L₀.ω₁, L₀.ω₁_mem_lattice, h1⟩
    obtain ⟨l, hl, him_ne⟩ := hex_nz
    rcases lt_or_gt_of_ne him_ne with hlt | hgt
    · exact ⟨-l.im, by simpa [S_im] using (hre_im_mem (-l) (L₀.lattice.neg_mem hl)).2,
        neg_pos.mpr hlt⟩
    · exact ⟨l.im, (hre_im_mem l hl).2, hgt⟩
  obtain ⟨ω₁₀, hω₁₀_pos, hω₁₀_mem, hω₁₀_gen⟩ :=
    exists_generator_of_addSubgroup S_re hS_re_ne ⟨r, hr0, fun x hxS hx0 ↦ by
      simpa using hr ⟨(x : ℂ), hxS⟩ (Complex.ofReal_ne_zero.mpr hx0)⟩
  obtain ⟨ω₂₀, hω₂₀_pos, hω₂₀_mem, hω₂₀_gen⟩ :=
    exists_generator_of_addSubgroup S_im hS_im_ne ⟨r, hr0, fun y hyS hy0 ↦ by
      have hne : Complex.I * (y : ℂ) ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hy0)
      simpa [Complex.norm_I] using hr ⟨Complex.I * (y : ℂ), hyS⟩ hne⟩
  let L : PeriodPair :=
    { ω₁ := (ω₁₀ : ℂ)
      ω₂ := Complex.I * (ω₂₀ : ℂ)
      indep := by
        refine LinearIndependent.pair_iff.mpr fun s t h ↦ ?_
        have hre : s * ω₁₀ = 0 := by simpa [Complex.real_smul] using congrArg Complex.re h
        have him : t * ω₂₀ = 0 := by simpa [Complex.real_smul] using congrArg Complex.im h
        exact ⟨mul_eq_zero.mp hre |>.resolve_right hω₁₀_pos.ne',
          mul_eq_zero.mp him |>.resolve_right hω₂₀_pos.ne'⟩ }
  have hrect : IsRectangularBasis L := by
    simp only [isRectangularBasis_iff, L]; exact ⟨hω₁₀_pos, rfl, by simp, by simp [hω₂₀_pos]⟩
  have hlat : L.lattice = L₀.lattice := by
    ext z
    constructor
    · intro hz
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
      have hω₁₀_z : (ω₁₀ : ℂ) ∈ L₀.lattice := hω₁₀_mem
      have hω₂₀_z : Complex.I * (ω₂₀ : ℂ) ∈ L₀.lattice := hω₂₀_mem
      exact L₀.lattice.add_mem
        (by simpa [zsmul_eq_mul] using L₀.lattice.smul_mem m hω₁₀_z)
        (by simpa [zsmul_eq_mul] using L₀.lattice.smul_mem n hω₂₀_z)
    · intro hz
      obtain ⟨hre_z, him_z⟩ := hre_im_mem z hz
      obtain ⟨m, hm⟩ := hω₁₀_gen z.re hre_z
      obtain ⟨n, hn⟩ := hω₂₀_gen z.im him_z
      exact PeriodPair.mem_lattice.mpr ⟨m, n, Complex.ext (by simp [L, hm]) (by simp [L, hn])⟩
  have ⟨hg₂L, hg₃L⟩ := PeriodPair.g₂_eq_and_g₃_eq_of_lattice_eq hlat
  obtain ⟨he₁, he₂, he₃⟩ :=
    hrect.roots_eq_of_realRoots hr₃₂ hr₂₁ (hg₂L.trans hg₂) (hg₃L.trans hg₃) hr₁ hr₂ hr₃
  exact ⟨L, hrect, hg₂L.trans hg₂, hg₃L.trans hg₃, he₁, he₂, he₃⟩

/-! ### Part 3: Example 2.3 and 3.3 Lattice `(g₂ = 4, g₃ = -1)` and Polynomial Barrier Bounds -/

private lemma exampleCubicRoots_aux :
    ∃ r₁ r₂ r₃ : ℝ, (-2 : ℝ) < r₃ ∧ r₃ < 0 ∧ 0 < r₂ ∧ r₂ < 1 / 2 ∧ 1 / 2 < r₁ ∧ r₁ < 1 ∧
      4 * r₁ ^ 3 - 4 * r₁ + 1 = 0 ∧ 4 * r₂ ^ 3 - 4 * r₂ + 1 = 0 ∧
      4 * r₃ ^ 3 - 4 * r₃ + 1 = 0 := by
  let f : ℝ → ℝ := fun t ↦ 4 * t ^ 3 - 4 * t + 1
  have hcont : Continuous f := by fun_prop
  have hm2 : f (-2) = -23 := by dsimp [f]; norm_num
  have h0 : f 0 = 1 := by dsimp [f]; norm_num
  have hh : f (1 / 2) = -1 / 2 := by dsimp [f]; norm_num
  have h1 : f 1 = 1 := by dsimp [f]; norm_num
  obtain ⟨r₃, hr₃m, hr₃e⟩ := intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ 0)
    hcont.continuousOn (by rw [hm2, h0]; norm_num : (0 : ℝ) ∈ Set.Icc (f (-2)) (f 0))
  obtain ⟨r₂, hr₂m, hr₂e⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 2)
    hcont.continuousOn (by rw [h0, hh]; norm_num : (0 : ℝ) ∈ Set.Icc (f (1 / 2)) (f 0))
  obtain ⟨r₁, hr₁m, hr₁e⟩ := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1)
    hcont.continuousOn (by rw [hh, h1]; norm_num : (0 : ℝ) ∈ Set.Icc (f (1 / 2)) (f 1))
  refine ⟨r₁, r₂, r₃, ?_, ?_, ?_, ?_, ?_, ?_, hr₁e, hr₂e, hr₃e⟩
  · exact lt_of_le_of_ne hr₃m.1 fun h ↦ by rw [← h, hm2] at hr₃e; norm_num at hr₃e
  · exact lt_of_le_of_ne hr₃m.2 fun h ↦ by rw [h, h0] at hr₃e; norm_num at hr₃e
  · exact lt_of_le_of_ne hr₂m.1 fun h ↦ by rw [← h, h0] at hr₂e; norm_num at hr₂e
  · exact lt_of_le_of_ne hr₂m.2 fun h ↦ by rw [h, hh] at hr₂e; norm_num at hr₂e
  · exact lt_of_le_of_ne hr₁m.1 fun h ↦ by rw [← h, hh] at hr₁e; norm_num at hr₁e
  · exact lt_of_le_of_ne hr₁m.2 fun h ↦ by rw [h, h1] at hr₁e; norm_num at hr₁e

private lemma exists_exampleCubicLattice_spec :
    ∃ L : PeriodPair, IsRectangularBasis L ∧ L.g₂ = 4 ∧ L.g₃ = -1 ∧
      (-2 : ℝ) < L.e₂.re ∧ L.e₂.re < 0 ∧ 0 < L.e₃.re ∧ L.e₃.re < 1 / 2 ∧
      1 / 2 < L.e₁.re ∧ L.e₁.re < 1 ∧ L.e₁.im = 0 ∧ L.e₂.im = 0 ∧ L.e₃.im = 0 := by
  obtain ⟨r₁, r₂, r₃, hm2, hr30, h0r2, hr2h, hhr1, hr11, h1, h2, h3⟩ := exampleCubicRoots_aux
  obtain ⟨L, hrect, hg₂, hg₃, he₁, he₂, he₃⟩ :=
    exists_rectangular_periodPair_of_realRoots (a := 4) (b := -1)
      (hr₃₂ := hr30.trans h0r2) (hr₂₁ := hr2h.trans hhr1)
      (by linear_combination h1) (by linear_combination h2) (by linear_combination h3)
  exact ⟨L, hrect, by simpa using hg₂, by simpa using hg₃, by simpa [he₂] using hm2,
    by simpa [he₂] using hr30, by simpa [he₃] using h0r2, by simpa [he₃] using hr2h,
    by simpa [he₁] using hhr1, by simpa [he₁] using hr11, by simp [he₁], by simp [he₂],
    by simp [he₃]⟩

/-- Canonical rectangular period pair for the `(g₂ = 4, g₃ = -1)` Weierstrass cubic in Examples
2.3 and 3.3 of `arXiv:2205.14767v1`. -/
def exampleCubicLattice : PeriodPair := exists_exampleCubicLattice_spec.choose

/-- `exampleCubicLattice` has a canonical rectangular basis. -/
theorem exampleCubicLattice_isRectangularBasis : IsRectangularBasis exampleCubicLattice :=
  exists_exampleCubicLattice_spec.choose_spec.1

/-- `exampleCubicLattice.g₂ = 4`. -/
@[simp]
theorem exampleCubicLattice_g₂ : exampleCubicLattice.g₂ = 4 :=
  exists_exampleCubicLattice_spec.choose_spec.2.1

/-- `exampleCubicLattice.g₃ = -1`. -/
@[simp]
theorem exampleCubicLattice_g₃ : exampleCubicLattice.g₃ = -1 :=
  exists_exampleCubicLattice_spec.choose_spec.2.2.1

/-- The real roots `e₂ < e₃ < e₁` of `exampleCubicLattice` satisfy
`-2 < e₂ < 0 < e₃ < 1/2 < e₁ < 1`. -/
theorem exampleCubicLattice_roots :
    (-2 : ℝ) < exampleCubicLattice.e₂.re ∧ exampleCubicLattice.e₂.re < 0 ∧
      0 < exampleCubicLattice.e₃.re ∧ exampleCubicLattice.e₃.re < 1 / 2 ∧
      1 / 2 < exampleCubicLattice.e₁.re ∧ exampleCubicLattice.e₁.re < 1 ∧
      exampleCubicLattice.e₁.im = 0 ∧ exampleCubicLattice.e₂.im = 0 ∧
      exampleCubicLattice.e₃.im = 0 :=
  exists_exampleCubicLattice_spec.choose_spec.2.2.2

private def barrierQ (u : ℝ) : ℝ := u ^ 4 - u ^ 6 / 4

private def barrierP (u : ℝ) : ℝ :=
  u + (u ^ 5 / 10 - u ^ 7 / 56) + (3 / 8 : ℝ) * (u ^ 9 / 9 - u ^ 11 / 22 + u ^ 13 / 208)

private def barrierDerivP (u : ℝ) : ℝ :=
  1 + (1 / 2 : ℝ) * barrierQ u + (3 / 8 : ℝ) * barrierQ u ^ 2

private lemma hasDerivAt_barrierP (u : ℝ) : HasDerivAt barrierP (barrierDerivP u) u := by
  have h5 : HasDerivAt (fun t : ℝ ↦ t ^ 5 / 10 - t ^ 7 / 56) (u ^ 4 / 2 - u ^ 6 / 8) u := by
    convert ((hasDerivAt_pow 5 u).div_const 10).sub ((hasDerivAt_pow 7 u).div_const 56) using 1
    ring
  have h9 : HasDerivAt (fun t : ℝ ↦ t ^ 9 / 9 - t ^ 11 / 22 + t ^ 13 / 208)
      (u ^ 8 - u ^ 10 / 2 + u ^ 12 / 16) u := by
    convert (((hasDerivAt_pow 9 u).div_const 9).sub ((hasDerivAt_pow 11 u).div_const 22)).add
      ((hasDerivAt_pow 13 u).div_const 208) using 1
    ring
  refine (((hasDerivAt_id u).add h5).add (h9.const_mul (3 / 8 : ℝ))).congr_deriv ?_
  dsimp only [barrierDerivP, barrierQ]; ring

private lemma continuous_barrierP : Continuous barrierP :=
  continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_barrierP u).continuousAt

private lemma one_sub_barrierDerivP_mul_sqrt_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ 1 - barrierDerivP u * Real.sqrt (1 - barrierQ u) := by
  set q := barrierQ u
  have hq0 : 0 ≤ q := by
    have hu2 : u ^ 2 ≤ 4 := by nlinarith
    rw [show q = u ^ 4 * (1 - u ^ 2 / 4) by dsimp [q, barrierQ]; ring]
    exact mul_nonneg (pow_nonneg hu0 4) (by linarith)
  have hq1 : q ≤ 1 := by
    have hu4 : u ^ 4 ≤ 1 := pow_le_one₀ hu0 hu1
    have hu6 : 0 ≤ u ^ 6 / 4 := by positivity
    dsimp [q, barrierQ]; linarith
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have hid : 1 - barrierDerivP u ^ 2 * (1 - q) = q ^ 3 / 64 * (40 + 15 * q + 9 * q ^ 2) := by
    dsimp only [barrierDerivP]; ring
  have hsq_le : (barrierDerivP u * Real.sqrt (1 - q)) ^ 2 ≤ 1 := by
    rw [mul_pow, Real.sq_sqrt h1q]
    have hnonneg : 0 ≤ q ^ 3 / 64 * (40 + 15 * q + 9 * q ^ 2) := by positivity
    linarith [hid]
  nlinarith

/-- **Lower bound on the real half-period and `W = 1` values for Example 2.3 / Example 3.3**:
for `L = exampleCubicLattice` (`g₂ = 4, g₃ = -1`), `1 < L.halfPeriod₁.re`, `1 ∉ L.lattice`,
`196 / 169 < (℘[L] 1).re`, `℘[L] 1` and `℘'[L] 1` are real with `(℘'[L] 1).re < 0`, and
`13 / 5 < (℘'[L] 1).re ^ 2`. -/
theorem exampleCubicLattice_halfPeriod₁_gt_one :
    1 < exampleCubicLattice.halfPeriod₁.re ∧
      ((1 : ℝ) : ℂ) ∉ exampleCubicLattice.lattice ∧
      (196 / 169 : ℝ) < (℘[exampleCubicLattice] 1).re ∧
      (℘[exampleCubicLattice] 1).im = 0 ∧
      (℘'[exampleCubicLattice] 1).re < 0 ∧
      (℘'[exampleCubicLattice] 1).im = 0 ∧
      (13 / 5 : ℝ) < (℘'[exampleCubicLattice] 1).re ^ 2 := by
  let L := exampleCubicLattice
  have hL := exampleCubicLattice_isRectangularBasis
  have hh₁ := hL.halfPeriod₁_re_pos
  obtain ⟨_, _, _, _, he₁_gt, he₁_lt, _, _, _⟩ := exampleCubicLattice_roots
  let p : ℝ → ℝ := fun x ↦ (℘[L] (x : ℂ)).re
  let φ : ℝ → ℝ := fun x ↦ (Real.sqrt (p x))⁻¹
  have hp_gt_half : ∀ x ∈ Set.Ioc 0 L.halfPeriod₁.re, 1 / 2 < p x := fun x hx ↦ by
    have hle : L.e₁.re ≤ p x := by
      rcases lt_or_eq_of_le hx.2 with hlt | rfl
      · exact (hL.weierstrassP_real_re_gt_e₁_of_Ioo hx.1 hlt).le
      · dsimp only [p]; rw [L.e₁_def, ← hL.halfPeriod₁_eq_ofReal]
    linarith
  have hp_pos : ∀ x ∈ Set.Ioc 0 L.halfPeriod₁.re, 0 < p x :=
    fun x hx ↦ by linarith [hp_gt_half x hx]
  have hp_contOn : ContinuousOn p (Set.Ioc 0 L.halfPeriod₁.re) := fun x hx ↦
    (continuousAt_re_comp_ofReal L.weierstrassP x
      (L.analyticOnNhd_weierstrassP (x : ℂ)
        (hL.real_notMem_lattice_of_Ioc hx.1 hx.2))).continuousWithinAt
  have hφ_contOn : ContinuousOn φ (Set.Ioc 0 L.halfPeriod₁.re) := fun x hx ↦
    ((hp_contOn x hx).sqrt.inv₀ (Real.sqrt_pos.mpr (hp_pos x hx)).ne')
  have hφ_mono : StrictMonoOn φ (Set.Ioc 0 L.halfPeriod₁.re) := fun x hx y hy hxy ↦
    inv_strictAnti₀ (Real.sqrt_pos.mpr (hp_pos y hy))
      (Real.sqrt_lt_sqrt (hp_pos y hy).le (hL.strictAntiOn_weierstrassP_re_Ioc hx hy hxy))
  have hφ_tend : Tendsto φ (𝓝[>] 0) (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_weierstrassP_real_re_nhdsGT_zero L)).inv_tendsto_atTop
  have hφ_h1 : (13 / 14 : ℝ) < φ L.halfPeriod₁.re := by
    have hph1 : p L.halfPeriod₁.re = L.e₁.re := by
      dsimp only [p]; rw [L.e₁_def, ← hL.halfPeriod₁_eq_ofReal]
    have hsqrt_lt1 : Real.sqrt L.e₁.re < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
    have h1_lt : 1 < (Real.sqrt L.e₁.re)⁻¹ :=
      (one_lt_inv₀ (Real.sqrt_pos.mpr (by linarith))).mpr hsqrt_lt1
    dsimp only [φ]; rw [hph1]; linarith
  have hφ_pos : ∀ x ∈ Set.Ioc 0 L.halfPeriod₁.re, 0 < φ x := fun x hx ↦
    inv_pos.mpr (Real.sqrt_pos.mpr (hp_pos x hx))
  have hφ_deriv : ∀ x ∈ Set.Ioo 0 L.halfPeriod₁.re,
      HasDerivAt φ (Real.sqrt (1 - barrierQ (φ x))) x := fun x hx ↦ by
    have hlt_ω1 : x < L.ω₁.re := lt_trans hx.2 (by
      rw [L.halfPeriod₁_def, Complex.div_ofNat_re]; linarith [hL.ω₁_re_pos])
    have hx_not := hL.real_notMem_lattice_of_Ioc hx.1 hx.2.le
    have hpx_pos := hp_pos x ⟨hx.1, hx.2.le⟩
    have hdp := hasDerivAt_weierstrassP_real_re hL hx.1 hlt_ω1
    have hdp_neg := hL.derivWeierstrassP_real_re_neg_of_Ioo hx.1 hx.2
    have hderiv_raw := (hdp.sqrt hpx_pos.ne').inv (Real.sqrt_pos.mpr hpx_pos).ne'
    have hsq_ode : (℘'[L] (x : ℂ)).re ^ 2 = 4 * p x ^ 3 - 4 * p x + 1 := by
      have hsq := L.derivWeierstrassP_sq (x : ℂ) hx_not
      have hPe : ℘[L] (x : ℂ) = (p x : ℂ) :=
        Complex.ext rfl (weierstrassP_real_im hL.g₂_im hL.g₃_im x)
      have hDe : ℘'[L] (x : ℂ) = ((℘'[L] (x : ℂ)).re : ℂ) :=
        Complex.ext rfl (derivWeierstrassP_real_im hL.g₂_im hL.g₃_im x)
      rw [exampleCubicLattice_g₂, exampleCubicLattice_g₃, hPe, hDe] at hsq
      exact_mod_cast (by push_cast; linear_combination hsq :
        ((℘'[L] (x : ℂ)).re ^ 2 : ℂ) = ((4 * p x ^ 3 - 4 * p x + 1 : ℝ) : ℂ))
    have hderiv_nonneg : 0 ≤ -((℘'[L] (x : ℂ)).re / (2 * Real.sqrt (p x))) /
        Real.sqrt (p x) ^ 2 :=
      div_nonneg (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hdp_neg.le (by positivity)))
        (sq_nonneg _)
    have hφ_sq : φ x ^ 2 = (p x)⁻¹ := by dsimp only [φ]; rw [inv_pow, Real.sq_sqrt hpx_pos.le]
    have hpow4 : φ x ^ 4 = (p x)⁻¹ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hφ_sq]
    have hpow6 : φ x ^ 6 = (p x)⁻¹ ^ 3 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hφ_sq]
    have h1q_nonneg : 0 ≤ 1 - barrierQ (φ x) := by
      rw [show 1 - barrierQ (φ x) = (4 * p x ^ 3 - 4 * p x + 1) / (4 * p x ^ 3) by
        dsimp only [barrierQ]; rw [hpow4, hpow6]; field_simp [hpx_pos.ne']; ring, ← hsq_ode]
      positivity
    have hsq_match : (-((℘'[L] (x : ℂ)).re / (2 * Real.sqrt (p x))) / Real.sqrt (p x) ^ 2) ^ 2 =
        Real.sqrt (1 - barrierQ (φ x)) ^ 2 := by
      have h2sqrt : (2 * Real.sqrt (p x)) ^ 2 = 4 * p x := by
        rw [mul_pow, Real.sq_sqrt hpx_pos.le]; ring
      rw [Real.sq_sqrt h1q_nonneg]
      dsimp only [barrierQ]
      rw [hpow4, hpow6, div_pow, neg_sq, div_pow, h2sqrt, Real.sq_sqrt hpx_pos.le, hsq_ode]
      field_simp [hpx_pos.ne']; ring
    exact hderiv_raw.congr_deriv ((sq_eq_sq₀ hderiv_nonneg (Real.sqrt_nonneg _)).mp hsq_match)
  obtain ⟨t₀, ht₀_lt, ht₀_mem⟩ :=
    ((hφ_tend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 13 / 14))).and
      (Ioo_mem_nhdsGT hh₁)).exists
  obtain ⟨x₁, hx₁_mem, hx₁_eq⟩ := intermediate_value_Icc ht₀_mem.2.le
    (hφ_contOn.mono (Set.Icc_subset_Ioc_iff ht₀_mem.2.le |>.mpr ⟨ht₀_mem.1, le_rfl⟩))
    ⟨ht₀_lt.le, hφ_h1.le⟩
  have hx₁_pos : 0 < x₁ := ht₀_mem.1.trans_le hx₁_mem.1
  have hx₁_lt : x₁ < L.halfPeriod₁.re :=
    lt_of_le_of_ne hx₁_mem.2 (fun h ↦ by rw [h] at hx₁_eq; linarith)
  have hF_le : ∀ ε ∈ Set.Ioo 0 x₁, ε - barrierP (φ ε) ≤ x₁ - barrierP (13 / 14) := fun ε hε ↦ by
    let F : ℝ → ℝ := fun t ↦ t - barrierP (φ t)
    have hsub : Set.Icc ε x₁ ⊆ Set.Ioc 0 L.halfPeriod₁.re := fun t ht ↦
      ⟨hε.1.trans_le ht.1, ht.2.trans hx₁_lt.le⟩
    have hF_deriv : ∀ t ∈ Set.Ioo ε x₁, HasDerivAt F
        (1 - barrierDerivP (φ t) * Real.sqrt (1 - barrierQ (φ t))) t := fun t ht ↦
      (hasDerivAt_id t).sub ((hasDerivAt_barrierP (φ t)).comp t
        (hφ_deriv t ⟨hε.1.trans ht.1, ht.2.trans hx₁_lt⟩))
    have hF_mono : MonotoneOn F (Set.Icc ε x₁) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc ε x₁) ?_ ?_ ?_
      · exact continuousOn_id.sub (continuous_barrierP.comp_continuousOn (hφ_contOn.mono hsub))
      · intro t ht; rw [interior_Icc] at ht
        exact (hF_deriv t ht).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Icc] at ht
        rw [(hF_deriv t ht).deriv]
        have hφ_le : φ t ≤ 13 / 14 :=
          hx₁_eq ▸ (hφ_mono ⟨hε.1.trans ht.1, (ht.2.trans hx₁_lt).le⟩ ⟨hx₁_pos, hx₁_lt.le⟩
            ht.2).le
        exact one_sub_barrierDerivP_mul_sqrt_nonneg
          (hφ_pos t ⟨hε.1.trans ht.1, (ht.2.trans hx₁_lt).le⟩).le (hφ_le.trans (by norm_num))
    simpa [F, hx₁_eq] using
      hF_mono (Set.left_mem_Icc.mpr hε.2.le) (Set.right_mem_Icc.mpr hε.2.le) hε.2.le
  have hF_tend : Tendsto (fun ε : ℝ ↦ ε - barrierP (φ ε)) (𝓝[>] 0) (𝓝 0) := by
    have hsub := (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).sub
      (continuous_barrierP.continuousAt.tendsto.comp hφ_tend)
    simpa [show (0 : ℝ) - barrierP 0 = 0 by dsimp [barrierP]; norm_num] using hsub
  have hx₁_ge : barrierP (13 / 14) ≤ x₁ := by
    have hle := le_of_tendsto hF_tend
      (by filter_upwards [Ioo_mem_nhdsGT hx₁_pos] with ε hε using hF_le ε hε)
    linarith
  have h1_lt_x₁ : 1 < x₁ :=
    (by dsimp only [barrierP]; norm_num : (1 : ℝ) < barrierP (13 / 14)).trans_le hx₁_ge
  have h1_lt_h1 : 1 < L.halfPeriod₁.re := h1_lt_x₁.trans hx₁_lt
  have h1_notMem : ((1 : ℝ) : ℂ) ∉ L.lattice :=
    hL.real_notMem_lattice_of_Ioc zero_lt_one h1_lt_h1.le
  have hφ1_lt : φ 1 < 13 / 14 :=
    hx₁_eq ▸ hφ_mono ⟨zero_lt_one, h1_lt_h1.le⟩ ⟨hx₁_pos, hx₁_lt.le⟩ h1_lt_x₁
  have hp1_gt : (196 / 169 : ℝ) < p 1 := by
    have h1 : (14 / 13 : ℝ) < Real.sqrt (p 1) :=
      (inv_lt_inv₀ (Real.sqrt_pos.mpr (hp_pos 1 ⟨zero_lt_one, h1_lt_h1.le⟩))
        (by norm_num : (0 : ℝ) < 14 / 13)).mp (by simpa [φ] using hφ1_lt)
    have hsq := pow_lt_pow_left₀ h1 (by norm_num) two_ne_zero
    rw [Real.sq_sqrt (hp_pos 1 ⟨zero_lt_one, h1_lt_h1.le⟩).le] at hsq; linarith
  have h℘1_im : (℘[L] 1).im = 0 := by simpa using weierstrassP_real_im hL.g₂_im hL.g₃_im 1
  have h℘'1_neg : (℘'[L] 1).re < 0 := by
    simpa using hL.derivWeierstrassP_real_re_neg_of_Ioo zero_lt_one h1_lt_h1
  have h℘'1_im : (℘'[L] 1).im = 0 := by simpa using derivWeierstrassP_real_im hL.g₂_im hL.g₃_im 1
  have h℘'1_sq : (13 / 5 : ℝ) < (℘'[L] 1).re ^ 2 := by
    have hsq := L.derivWeierstrassP_sq (1 : ℂ) (by simpa using h1_notMem)
    have hP1 : ℘[L] 1 = (p 1 : ℂ) := Complex.ext (by simp [p]) h℘1_im
    have hD1 : ℘'[L] 1 = ((℘'[L] 1).re : ℂ) := Complex.ext rfl h℘'1_im
    rw [exampleCubicLattice_g₂, exampleCubicLattice_g₃, hP1, hD1] at hsq
    have hre : (℘'[L] 1).re ^ 2 = 4 * p 1 ^ 3 - 4 * p 1 + 1 := by
      exact_mod_cast (by push_cast; linear_combination hsq :
        ((℘'[L] 1).re ^ 2 : ℂ) = ((4 * p 1 ^ 3 - 4 * p 1 + 1 : ℝ) : ℂ))
    have hdiff : (4 * p 1 ^ 3 - 4 * p 1 + 1) - (4 * (196 / 169 : ℝ) ^ 3 - 4 * (196 / 169) + 1) =
        (p 1 - 196 / 169) * (4 * (p 1 ^ 2 + 196 / 169 * p 1 + (196 / 169) ^ 2) - 4) := by ring
    nlinarith [hp1_gt, hre, hdiff,
      (by norm_num : (13 / 5 : ℝ) < 4 * (196 / 169 : ℝ) ^ 3 - 4 * (196 / 169) + 1)]
  exact ⟨h1_lt_h1, h1_notMem, by simpa [p] using hp1_gt, h℘1_im, h℘'1_neg, h℘'1_im, h℘'1_sq⟩

/-- **Horizontal half-period slice bounds for `exampleCubicLattice`**: for every `s : ℝ`,
`s + halfPeriod₃ ∉ lattice`, `℘[exampleCubicLattice]` is real in `[e₂.re, e₃.re] ⊂ (-2, 1/2)`,
`℘'[exampleCubicLattice]` is real, and `℘'[exampleCubicLattice] (s + halfPeriod₃)^2 ≤
1 + 8 / (3√3) < 13 / 5 < (℘'[exampleCubicLattice] 1).re ^ 2`. -/
theorem exampleCubicLattice_add_halfPeriod₃_bounds (s : ℝ) :
    (s : ℂ) + exampleCubicLattice.halfPeriod₃ ∉ exampleCubicLattice.lattice ∧
      (℘[exampleCubicLattice] ((s : ℂ) + exampleCubicLattice.halfPeriod₃)).im = 0 ∧
      (℘'[exampleCubicLattice] ((s : ℂ) + exampleCubicLattice.halfPeriod₃)).im = 0 ∧
      (℘[exampleCubicLattice] ((s : ℂ) + exampleCubicLattice.halfPeriod₃)).re ∈
        Set.Icc exampleCubicLattice.e₂.re exampleCubicLattice.e₃.re ∧
      (℘[exampleCubicLattice] ((s : ℂ) + exampleCubicLattice.halfPeriod₃)).re < 1 / 2 ∧
      (℘'[exampleCubicLattice] ((s : ℂ) + exampleCubicLattice.halfPeriod₃)).re ^ 2 ≤
        1 + 8 / (3 * Real.sqrt 3) ∧
      (℘'[exampleCubicLattice] ((s : ℂ) + exampleCubicLattice.halfPeriod₃)).re ^ 2 < 13 / 5 ∧
      (℘'[exampleCubicLattice] ((s : ℂ) + exampleCubicLattice.halfPeriod₃)).re ^ 2 <
        (℘'[exampleCubicLattice] 1).re ^ 2 := by
  let L := exampleCubicLattice
  have hL := exampleCubicLattice_isRectangularBasis
  obtain ⟨_, he₂_lt0, he₃_gt0, he₃_lt, he₁_gt, _, he₁_im, he₂_im, he₃_im⟩ :=
    exampleCubicLattice_roots
  have hnot := hL.add_halfPeriod₃_notMem_lattice s
  have himP := hL.weierstrassP_add_halfPeriod₃_im s
  have himD := hL.derivWeierstrassP_add_halfPeriod₃_im s
  have heq_root : ∀ e : ℂ, e.im = 0 → (4 * Polynomial.X ^ 3 - Polynomial.C L.g₂ * Polynomial.X -
      Polynomial.C L.g₃).IsRoot e → 4 * e.re ^ 3 - 4 * e.re + 1 = 0 := fun e him he ↦ by
    rw [Polynomial.IsRoot.def, exampleCubicLattice_g₂, exampleCubicLattice_g₃] at he
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at he
    rw [show e = (e.re : ℂ) from Complex.ext rfl him] at he
    exact_mod_cast (by push_cast; linear_combination he :
      ((4 * e.re ^ 3 - 4 * e.re + 1 : ℝ) : ℂ) = 0)
  have hr₁ := heq_root L.e₁ he₁_im L.isRoot_weierstrassCubic_e₁
  have hr₂ := heq_root L.e₃ he₃_im L.isRoot_weierstrassCubic_e₃
  have hr₃ := heq_root L.e₂ he₂_im L.isRoot_weierstrassCubic_e₂
  have hmem := hL.weierstrassP_add_halfPeriod₃_re_mem_Icc (a := 4) (b := -1)
    (he₂_lt0.trans he₃_gt0) (he₃_lt.trans he₁_gt)
    exampleCubicLattice_g₂ (by simp)
    (by linear_combination hr₁) (by linear_combination hr₂) (by linear_combination hr₃) s
  set t := (℘[L] ((s : ℂ) + L.halfPeriod₃)).re
  have ht_lt : t < 1 / 2 := hmem.2.trans_lt he₃_lt
  have hsq : (℘'[L] ((s : ℂ) + L.halfPeriod₃)).re ^ 2 = 4 * t ^ 3 - 4 * t + 1 := by
    have h := L.derivWeierstrassP_sq ((s : ℂ) + L.halfPeriod₃) hnot
    rw [exampleCubicLattice_g₂, exampleCubicLattice_g₃,
      show ℘[L] ((s : ℂ) + L.halfPeriod₃) = (t : ℂ) from Complex.ext rfl himP,
      show ℘'[L] ((s : ℂ) + L.halfPeriod₃) = ((℘'[L] ((s : ℂ) + L.halfPeriod₃)).re : ℂ) from
        Complex.ext rfl himD] at h
    exact_mod_cast (by push_cast; linear_combination h :
      ((℘'[L] ((s : ℂ) + L.halfPeriod₃)).re ^ 2 : ℂ) = ((4 * t ^ 3 - 4 * t + 1 : ℝ) : ℂ))
  have hub : (℘'[L] ((s : ℂ) + L.halfPeriod₃)).re ^ 2 ≤ 1 + 8 / (3 * Real.sqrt 3) := by
    let r := (Real.sqrt 3)⁻¹
    have hr3 : 3 * r ^ 2 = 1 := by
      dsimp only [r]; rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    have hr8 : 8 / (3 * Real.sqrt 3) = 8 * r ^ 3 := by
      dsimp only [r]; rw [inv_pow, pow_succ, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
    have hdiff : (1 + 8 / (3 * Real.sqrt 3)) - (4 * t ^ 3 - 4 * t + 1) =
        4 * (t + r) ^ 2 * (2 * r - t) := by rw [hr8]; linear_combination -(4 * t) * hr3
    have h2r_gt : t < 2 * r := ht_lt.trans (by
      nlinarith [inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)),
        show (1 / 2 : ℝ) ^ 2 < (2 * r) ^ 2 by
          rw [mul_pow, show r ^ 2 = 1 / 3 by linarith [hr3]]; norm_num])
    linarith [hsq, hdiff, mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg (t + r)))
      (sub_nonneg.mpr h2r_gt.le)]
  have hlt135 : 1 + 8 / (3 * Real.sqrt 3) < 13 / 5 := by
    have h5 : (5 : ℝ) < 3 * Real.sqrt 3 := by
      nlinarith [Real.sqrt_nonneg 3, show (5 : ℝ) ^ 2 < (3 * Real.sqrt 3) ^ 2 by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num]
    linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 8) (by norm_num) h5]
  have hlt_wp1 := (hub.trans_lt hlt135).trans exampleCubicLattice_halfPeriod₁_gt_one.2.2.2.2.2.2
  exact ⟨hnot, himP, himD, hmem, ht_lt, hub, hub.trans_lt hlt135, hlt_wp1⟩

/-! ### Part 4: Real-Slice Complex Log-Norm Derivative and Smoothness -/

private lemma re_sq_add_im_sq_eq_normSq (z : ℂ) : z.re ^ 2 + z.im ^ 2 = Complex.normSq z := by
  rw [Complex.normSq_apply]; ring

private lemma log_norm_eq_half_log_sq (z : ℂ) :
    Real.log ‖z‖ = 1 / 2 * Real.log (z.re ^ 2 + z.im ^ 2) := by
  have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, re_sq_add_im_sq_eq_normSq]
  rw [← hsq, Real.log_pow]; ring

/-- For a complex function `E : ℂ → ℂ` nonvanishing at `(s : ℂ) + Z₀` and satisfying
`HasDerivAt E (g ((s : ℂ) + Z₀) * E ((s : ℂ) + Z₀)) ((s : ℂ) + Z₀)`, the real log-norm
`t ↦ Real.log ‖E ((t : ℂ) + Z₀)‖` has derivative `(g ((s : ℂ) + Z₀)).re` at `s`. -/
theorem hasDerivAt_real_log_norm_comp_add {E g : ℂ → ℂ} {Z₀ : ℂ} {s : ℝ}
    (hE_ne : E ((s : ℂ) + Z₀) ≠ 0)
    (hE_deriv : HasDerivAt E (g ((s : ℂ) + Z₀) * E ((s : ℂ) + Z₀)) ((s : ℂ) + Z₀)) :
    HasDerivAt (fun t : ℝ ↦ Real.log ‖E ((t : ℂ) + Z₀)‖) (g ((s : ℂ) + Z₀)).re s := by
  let w : ℝ → ℂ := fun t ↦ E ((t : ℂ) + Z₀)
  let c : ℂ := g ((s : ℂ) + Z₀) * w s
  have h1 : HasDerivAt (fun z : ℂ ↦ E (z + Z₀)) c (s : ℂ) := by
    simpa using hE_deriv.comp_add_const (s : ℂ) Z₀
  have hw_deriv : HasDerivAt w c s := h1.comp_ofReal
  have hre : HasDerivAt (fun t : ℝ ↦ (w t).re) c.re s := h1.real_of_complex
  have him : HasDerivAt (fun t : ℝ ↦ (w t).im) c.im s := by
    simpa [Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hw_deriv
  have hnormSq : HasDerivAt (fun t : ℝ ↦ (w t).re ^ 2 + (w t).im ^ 2)
      (2 * (w s).re * c.re + 2 * (w s).im * c.im) s := by
    convert ((hre.pow 2).add (him.pow 2)) using 1; ring
  have hns_pos : 0 < (w s).re ^ 2 + (w s).im ^ 2 := by
    rw [re_sq_add_im_sq_eq_normSq, Complex.normSq_pos]; exact hE_ne
  have hhalf_log : HasDerivAt (fun t : ℝ ↦ 1 / 2 * Real.log ((w t).re ^ 2 + (w t).im ^ 2))
      (g ((s : ℂ) + Z₀)).re s := by
    refine ((hnormSq.log hns_pos.ne').const_mul (1 / 2 : ℝ)).congr_deriv ?_
    have hnum : (w s).re * c.re + (w s).im * c.im =
        (g ((s : ℂ) + Z₀)).re * ((w s).re ^ 2 + (w s).im ^ 2) := by
      dsimp only [c]; simp only [Complex.mul_re, Complex.mul_im]; ring
    rw [show 1 / 2 * ((2 * (w s).re * c.re + 2 * (w s).im * c.im) /
          ((w s).re ^ 2 + (w s).im ^ 2)) =
        ((w s).re * c.re + (w s).im * c.im) / ((w s).re ^ 2 + (w s).im ^ 2) by ring,
      hnum, mul_div_cancel_right₀ _ hns_pos.ne']
  exact hhalf_log.congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ log_norm_eq_half_log_sq (w t))

/-- Smoothness transfer (`ContDiffAt ℝ n`) for `t ↦ Real.log ‖E ((t : ℂ) + Z₀)‖` when
`E` is `ContDiffAt ℝ n` and nonvanishing at `(s : ℂ) + Z₀`. -/
theorem contDiffAt_real_log_norm_comp_add_of_contDiffAt {E : ℂ → ℂ} {Z₀ : ℂ} {s : ℝ}
    {n : WithTop ℕ∞} (hE_ne : E ((s : ℂ) + Z₀) ≠ 0)
    (hE_smooth : ContDiffAt ℝ n E ((s : ℂ) + Z₀)) :
    ContDiffAt ℝ n (fun t : ℝ ↦ Real.log ‖E ((t : ℂ) + Z₀)‖) s := by
  let w : ℝ → ℂ := fun t ↦ E ((t : ℂ) + Z₀)
  have hw : ContDiffAt ℝ n w s :=
    hE_smooth.comp s (Complex.ofRealCLM.contDiff.add contDiff_const).contDiffAt
  have hns : ContDiffAt ℝ n (fun t : ℝ ↦ (w t).re ^ 2 + (w t).im ^ 2) s :=
    ((Complex.reCLM.contDiff.contDiffAt.comp s hw).pow 2).add
      ((Complex.imCLM.contDiff.contDiffAt.comp s hw).pow 2)
  have hns_pos : (w s).re ^ 2 + (w s).im ^ 2 ≠ 0 := by
    rw [re_sq_add_im_sq_eq_normSq]; exact (Complex.normSq_pos.mpr hE_ne).ne'
  exact ((contDiffAt_const (c := (1 / 2 : ℝ))).mul (hns.log hns_pos)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ log_norm_eq_half_log_sq (w t))

open scoped ContDiff in
/-- Smoothness (`ContDiffAt ℝ ∞`) for `t ↦ Real.log ‖E ((t : ℂ) + Z₀)‖` when `E` is
`ℂ`-differentiable near `(s : ℂ) + Z₀` and nonvanishing at `(s : ℂ) + Z₀`. -/
theorem contDiffAt_real_log_norm_comp_add {E : ℂ → ℂ} {Z₀ : ℂ} {s : ℝ}
    (hE_ne : E ((s : ℂ) + Z₀) ≠ 0)
    (hE_diff : ∀ᶠ z in 𝓝 ((s : ℂ) + Z₀), DifferentiableAt ℂ E z) :
    ContDiffAt ℝ ∞ (fun t : ℝ ↦ Real.log ‖E ((t : ℂ) + Z₀)‖) s := by
  obtain ⟨U, hU_sub, hU_open, hzU⟩ := _root_.eventually_nhds_iff.mp hE_diff
  have hE_an : AnalyticAt ℂ E ((s : ℂ) + Z₀) :=
    (DifferentiableOn.analyticOnNhd (fun z hz ↦ (hU_sub z hz).differentiableWithinAt)
      hU_open) _ hzU
  exact contDiffAt_real_log_norm_comp_add_of_contDiffAt hE_ne
    ((hE_an.contDiffAt : ContDiffAt ℂ ∞ E ((s : ℂ) + Z₀)).restrict_scalars ℝ)

end Papers.arxiv_2205_14767

end
