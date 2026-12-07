module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge González-Camus, "Well-posedness for
   Cauchy fractional problems involving discrete convolution operators", arXiv:2207.14110v2,
   https://arxiv.org/abs/2207.14110. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachAlgebra.DiscreteConvolution
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Discrete Convolution Operators on $\ell^p(\mathbb{Z})$, Fractional Kernels, and Semigroups

This module formalizes Sections 2.1, 2.2, 2.2.1, and 2.2.2 of Jorge González-Camus,
*Well-posedness for Cauchy fractional problems involving discrete convolution operators*
(`arXiv:2207.14110v2`), in Lean with standard Lean axioms. We instantiate $\ell^1(\mathbb{Z})$ as
`ConvL1 := DiscreteConvolution.MonoidLpOneAlgebra ℝ (Multiplicative ℤ)`, construct the bounded
discrete convolution algebra representation `convOp p : ConvL1 →ₐ[ℝ] (lpSeq p →L[ℝ] lpSeq p)` on
$\ell^p(\mathbb{Z})$ for $1 \le p \le \infty$, prove Young's inequality `‖convOp p a‖ ≤ ‖a‖`, the
isometric identity `‖convOp 1 a‖ = ‖a‖`, exponential compatibility `convOp_exp`, and action on
$\mathbf{1} \in \ell^\infty(\mathbb{Z})$, and formalize the difference operators $\Delta_d$,
$-\Delta$, and $\nabla$, their fractional kernels $K_d^\alpha$ and $K_\pm^\alpha$ for
$\alpha \in (0, 1)$, their Fourier integral representations, and the closed Bessel and Poisson
formulas for their generated exponential semigroups.

## Main declarations

* `ConvL1`, `deltaMass`, `lpSeq`, `shiftOp`, `convOp`, `lpConstOne`, `convOp_apply_eval`,
  `norm_convOp_le`, `norm_convOp_one`, `convOp_exp`, `norm_exp_convOp_one`, `convOp_lpConstOne`.
* `deltaDiscKernel`, `fracLapCoeff`, `fracLapKernel`, `tsum_fracLapCoeff_eq_zero`,
  `fracLapCoeff_eq_fourier_integral`, `ofConv_exp_smul_deltaDiscKernel`.
* `fwdEulerKernel`, `bwdEulerKernel`, `fracFwdEulerCoeff`, `fracBwdEulerCoeff`,
  `fracFwdEulerKernel`, `fracBwdEulerKernel`, `fracFwdEulerCoeff_eq_fourier_integral`,
  `fracBwdEulerCoeff_eq_fourier_integral`, `ofConv_exp_smul_fwdEulerKernel`,
  `ofConv_exp_smul_neg_bwdEulerKernel`.

## Source correspondence

* Sections 2.1 and 2.2 (`main.tex`, lines 194–310): $\ell^1(\mathbb{Z})$
  algebra, discrete convolution on $\ell^p(\mathbb{Z})$, $\|A\|_1 = \|a\|_1$, $e^{tA} f = e^{ta}*f$,
  Section 2.2.1 ($\Delta_d$, $K_d^\alpha$, $e^{t\Delta_d}$), and Section 2.2.2 ($-\Delta$, $\nabla$,
  $K_\pm^\alpha$, $e^{t(\Delta / -\nabla)}$). (Section 2.2.3 $\Delta_{dd}$ is formalized in
  `Papers.arxiv_2207_14110.TwoStepLaplacian`.)
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Nat Real

namespace Papers.arxiv_2207_14110

/-! ### Banach Convolution Algebra $\ell^1(\mathbb{Z})$ and Kronecker Masses -/

/-- The commutative unital Banach algebra $\ell^1(\mathbb{Z})$ equipped with discrete convolution,
realized as `DiscreteConvolution.MonoidLpOneAlgebra ℝ (Multiplicative ℤ)`. -/
abbrev ConvL1 : Type := DiscreteConvolution.MonoidLpOneAlgebra ℝ (Multiplicative ℤ)

private def convFiberEquiv (n : ℤ) :
    ℤ ≃ {p : Multiplicative ℤ × Multiplicative ℤ // p.1 * p.2 = Multiplicative.ofAdd n} where
  toFun j := ⟨(Multiplicative.ofAdd (n - j), Multiplicative.ofAdd j), by
    rw [← ofAdd_add, sub_add_cancel]⟩
  invFun p := Multiplicative.toAdd p.1.2
  left_inv _ := rfl
  right_inv p := by
    have hp : Multiplicative.toAdd p.1.1 + Multiplicative.toAdd p.1.2 = n := by
      simpa [toAdd_mul] using congrArg Multiplicative.toAdd p.2
    have h1 : p.1.1 = Multiplicative.ofAdd (n - Multiplicative.toAdd p.1.2) := by
      apply Multiplicative.toAdd.injective; simp [hp.symm]
    exact Subtype.ext (Prod.ext h1.symm (Multiplicative.toAdd.symm_apply_apply p.1.2))

/-- For `a, b : ConvL1` and `n : ℤ`, `j ↦ a(n - j) * b(j)` is summable on `ℤ`. -/
theorem summable_ofConv_mul_sub (a b : ConvL1) (n : ℤ) :
    Summable fun j : ℤ ↦
      a.ofConv (Multiplicative.ofAdd (n - j)) * b.ofConv (Multiplicative.ofAdd j) :=
  ((convFiberEquiv n).summable_iff.2
    (DiscreteConvolution.MonoidLpOneAlgebra.summable_ofConv_mul_fiber a b
      (Multiplicative.ofAdd n))).congr fun _ ↦ rfl

/-- Discrete convolution coordinate formula `(a * b)(n) = ∑' j : ℤ, a(n - j) * b(j)`. -/
theorem ofConv_mul_ofAdd (a b : ConvL1) (n : ℤ) :
    (a * b).ofConv (Multiplicative.ofAdd n) =
      ∑' j : ℤ, a.ofConv (Multiplicative.ofAdd (n - j)) * b.ofConv (Multiplicative.ofAdd j) := by
  rw [DiscreteConvolution.MonoidLpOneAlgebra.ofConv_mul_apply]
  exact ((convFiberEquiv n).tsum_eq fun p ↦ a.ofConv p.1.1 * b.ofConv p.1.2).symm

/-- The $\ell^1$ norm of `a : ConvL1` equals `∑' n : ℤ, ‖a.ofConv (Multiplicative.ofAdd n)‖`. -/
theorem tsum_norm_ofConv_int (a : ConvL1) :
    (∑' n : ℤ, ‖a.ofConv (Multiplicative.ofAdd n)‖) = ‖a‖ := by
  rw [← DiscreteConvolution.MonoidLpOneAlgebra.tsum_norm_ofConv a]
  exact Multiplicative.ofAdd.tsum_eq fun m ↦ ‖a.ofConv m‖

/-- Coordinate norms `n ↦ ‖a.ofConv (Multiplicative.ofAdd n)‖` are summable on `ℤ`. -/
theorem summable_norm_ofConv_int (a : ConvL1) :
    Summable fun n : ℤ ↦ ‖a.ofConv (Multiplicative.ofAdd n)‖ :=
  Multiplicative.ofAdd.summable_iff.2
    (DiscreteConvolution.MonoidLpOneAlgebra.summable_norm_ofConv a)

/-- Coordinates `n ↦ a.ofConv (Multiplicative.ofAdd n)` are summable on `ℤ`. -/
theorem summable_ofConv_int (a : ConvL1) :
    Summable fun n : ℤ ↦ a.ofConv (Multiplicative.ofAdd n) := (summable_norm_ofConv_int a).of_norm

/-- Kronecker point mass $\delta_n \in \ell^1(\mathbb{Z})$ concentrated at $n \in \mathbb{Z}$. -/
def deltaMass (n : ℤ) : ConvL1 :=
  DiscreteConvolution.MonoidLpOneAlgebra.single (Multiplicative.ofAdd n) 1

/-- Definitional unfolding of `deltaMass`. -/
theorem deltaMass_def (n : ℤ) :
    deltaMass n = DiscreteConvolution.MonoidLpOneAlgebra.single (Multiplicative.ofAdd n) 1 := (rfl)

/-- The `n`-coordinate of `deltaMass n` is `1`. -/
@[simp] theorem ofConv_deltaMass_self (n : ℤ) :
    (deltaMass n).ofConv (Multiplicative.ofAdd n) = 1 :=
  DiscreteConvolution.MonoidLpOneAlgebra.ofConv_single_self _ 1

/-- Every coordinate of `deltaMass n` at `m ≠ n` vanishes. -/
theorem ofConv_deltaMass_of_ne {n m : ℤ} (hm : m ≠ n) :
    (deltaMass n).ofConv (Multiplicative.ofAdd m) = 0 :=
  DiscreteConvolution.MonoidLpOneAlgebra.ofConv_single_of_ne 1 fun h ↦
    hm (Multiplicative.ofAdd.injective h)

/-- Kronecker coordinate formula `(deltaMass n)(m) = if m = n then 1 else 0`. -/
@[simp, grind =] theorem ofConv_deltaMass_apply (n m : ℤ) :
    (deltaMass n).ofConv (Multiplicative.ofAdd m) = if m = n then 1 else 0 := by
  split_ifs with h
  · subst h; exact ofConv_deltaMass_self m
  · exact ofConv_deltaMass_of_ne h

/-- Every Kronecker mass `deltaMass n` has $\ell^1$ norm `1`. -/
@[simp] theorem norm_deltaMass (n : ℤ) : ‖deltaMass n‖ = 1 := by
  rw [deltaMass_def, DiscreteConvolution.MonoidLpOneAlgebra.norm_single, norm_one]

/-- The Kronecker mass $\delta_0$ is the multiplicative identity of `ConvL1`. -/
@[simp] theorem deltaMass_zero_eq_one : deltaMass 0 = 1 := (rfl)

/-- Convolution of Kronecker masses adds indices: $\delta_m * \delta_n = \delta_{m + n}$. -/
@[simp] theorem deltaMass_mul_deltaMass (m n : ℤ) :
    deltaMass m * deltaMass n = deltaMass (m + n) := by
  rw [deltaMass_def, deltaMass_def, deltaMass_def,
    DiscreteConvolution.MonoidLpOneAlgebra.single_mul_single, ← ofAdd_add, mul_one]

/-- Convolution powers of a Kronecker mass satisfy $(\delta_m)^k = \delta_{k m}$. -/
@[simp] theorem deltaMass_pow (m : ℤ) (k : ℕ) : deltaMass m ^ k = deltaMass ((k : ℤ) * m) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, deltaMass_mul_deltaMass]; congr 1; push_cast; ring

/-- Unconditional $\ell^1$ expansion `a = ∑' n : ℤ, a(n) • deltaMass n` in `ConvL1`. -/
theorem hasSum_deltaMass (a : ConvL1) :
    HasSum (fun n : ℤ ↦ a.ofConv (Multiplicative.ofAdd n) • deltaMass n) a := by
  refine (Multiplicative.ofAdd.hasSum_iff.2
    (DiscreteConvolution.MonoidLpOneAlgebra.hasSum_single a)).congr_fun fun n ↦ ?_
  dsimp only [Function.comp_apply]
  rw [deltaMass_def, ← DiscreteConvolution.MonoidLpOneAlgebra.single_smul, mul_one]

/-- Multiplicativity extension from Kronecker masses `deltaMass` to all of `ConvL1` for any
continuous `ℝ`-linear map into a normed `ℝ`-algebra. -/
theorem clm_map_mul_of_deltaMass {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    (L : ConvL1 →L[ℝ] B) (h : ∀ j k : ℤ, L (deltaMass (j + k)) = L (deltaMass j) * L (deltaMass k))
    (a b : ConvL1) : L (a * b) = L a * L b := by
  have hleft (j : ℤ) (x : ConvL1) : L (deltaMass j * x) = L (deltaMass j) * L x := by
    let L₁ : ConvL1 →L[ℝ] B := L.comp (ContinuousLinearMap.mul ℝ ConvL1 (deltaMass j))
    let L₂ : ConvL1 →L[ℝ] B := (ContinuousLinearMap.mul ℝ B (L (deltaMass j))).comp L
    refine ((hasSum_deltaMass x).mapL L₁).unique
      (((hasSum_deltaMass x).mapL L₂).congr_fun fun k ↦ ?_)
    dsimp only [L₁, L₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply']
    rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, deltaMass_mul_deltaMass, h j k]
  let M₁ : ConvL1 →L[ℝ] B := L.comp ((ContinuousLinearMap.mul ℝ ConvL1).flip b)
  let M₂ : ConvL1 →L[ℝ] B := ((ContinuousLinearMap.mul ℝ B).flip (L b)).comp L
  refine ((hasSum_deltaMass a).mapL M₁).unique
    (((hasSum_deltaMass a).mapL M₂).congr_fun fun j ↦ ?_)
  dsimp only [M₁, M₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.mul_apply']
  rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, hleft]

/-! ### Sequence Spaces $\ell^p(\mathbb{Z})$, Shifts, and Discrete Convolution Operators -/

/-- The real sequence space $\ell^p(\mathbb{Z})$ for $p \in [0, \infty]$. -/
abbrev lpSeq (p : ℝ≥0∞) : Type := lp (fun _ : ℤ ↦ ℝ) p

private theorem memℓp_subRight (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℤ) (f : lpSeq p) :
    Memℓp (fun n : ℤ ↦ f (n - k)) p := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le (Fact.out : 1 ≤ p))
  rcases eq_or_ne p ∞ with rfl | hptop
  · exact memℓp_infty ⟨‖f‖, by rintro _ ⟨n, rfl⟩; exact lp.norm_apply_le_norm hp0 f (n - k)⟩
  · exact memℓp_gen ((Equiv.subRight k).summable_iff.2
      ((lp.memℓp f).summable (ENNReal.toReal_pos hp0 hptop)))

private def shiftLinearMap (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℤ) : lpSeq p →ₗ[ℝ] lpSeq p where
  toFun f := ⟨fun n ↦ f (n - k), memℓp_subRight p k f⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

private theorem norm_shiftLinearMap_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℤ) (f : lpSeq p) :
    ‖shiftLinearMap p k f‖ ≤ ‖f‖ := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le (Fact.out : 1 ≤ p))
  rcases eq_or_ne p ∞ with rfl | hptop
  · exact lp.norm_le_of_forall_le (lp.norm_nonneg' f) fun n ↦ lp.norm_apply_le_norm hp0 f (n - k)
  · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
    rw [lp.norm_eq_tsum_rpow hpr, lp.norm_eq_tsum_rpow hpr]
    change (∑' n : ℤ, ‖f (n - k)‖ ^ p.toReal) ^ (1 / p.toReal) ≤ _
    exact le_of_eq (congrArg (· ^ (1 / p.toReal))
      ((Equiv.subRight k).tsum_eq fun n : ℤ ↦ ‖f n‖ ^ p.toReal))

/-- The lattice translation linear isometry `(shiftOp p k f) n = f (n - k)` on `lpSeq p`. -/
def shiftOp (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℤ) : lpSeq p →ₗᵢ[ℝ] lpSeq p where
  toLinearMap := shiftLinearMap p k
  norm_map' f := by
    refine le_antisymm (norm_shiftLinearMap_le p k f) ?_
    have hinv : shiftLinearMap p (-k) (shiftLinearMap p k f) = f := by
      ext n; exact congrArg f (by omega : n - -k - k = n)
    exact (congrArg norm hinv).symm.trans_le (norm_shiftLinearMap_le p (-k) (shiftLinearMap p k f))

/-- Coordinate evaluation of `shiftOp p k`: `(shiftOp p k f) n = f (n - k)`. -/
@[simp, grind =] theorem shiftOp_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℤ) (f : lpSeq p) (n : ℤ) :
    shiftOp p k f n = f (n - k) := by rfl

/-- Shifting by `0` is the identity on `lpSeq p`. -/
@[simp] theorem shiftOp_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (shiftOp p 0).toContinuousLinearMap = ContinuousLinearMap.id ℝ (lpSeq p) := by ext f n; simp

/-- Composition of shift operators adds the translation steps. -/
@[simp] theorem shiftOp_comp (p : ℝ≥0∞) [Fact (1 ≤ p)] (j k : ℤ) :
    (shiftOp p j).toContinuousLinearMap * (shiftOp p k).toContinuousLinearMap =
      (shiftOp p (j + k)).toContinuousLinearMap := by ext f n; simp [sub_sub]

private theorem summable_norm_convOp_series (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : ConvL1) :
    Summable fun k : ℤ ↦
      ‖a.ofConv (Multiplicative.ofAdd k) • (shiftOp p k).toContinuousLinearMap‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (summable_norm_ofConv_int a)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (shiftOp p k).norm_toContinuousLinearMap_le

/-- Summability of the operator-valued series defining discrete convolution on `lpSeq p`. -/
theorem summable_convOp_series (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : ConvL1) :
    Summable fun k : ℤ ↦
      a.ofConv (Multiplicative.ofAdd k) • (shiftOp p k).toContinuousLinearMap :=
  (summable_norm_convOp_series p a).of_norm

private def convOpLM (p : ℝ≥0∞) [Fact (1 ≤ p)] : ConvL1 →ₗ[ℝ] (lpSeq p →L[ℝ] lpSeq p) where
  toFun a := ∑' k : ℤ, a.ofConv (Multiplicative.ofAdd k) • (shiftOp p k).toContinuousLinearMap
  map_add' a b := by
    simp only [DiscreteConvolution.MonoidLpOneAlgebra.ofConv_add_apply, add_smul]
    exact (summable_convOp_series p a).tsum_add (summable_convOp_series p b)
  map_smul' c a := by
    simp only [DiscreteConvolution.MonoidLpOneAlgebra.ofConv_smul_apply, mul_smul, RingHom.id_apply]
    exact ((summable_convOp_series p a).hasSum.const_smul c).tsum_eq

private theorem norm_convOpLM_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : ConvL1) :
    ‖convOpLM p a‖ ≤ ‖a‖ := by
  refine (norm_tsum_le_tsum_norm (summable_norm_convOp_series p a)).trans ?_
  refine ((summable_norm_convOp_series p a).tsum_le_tsum (fun k ↦ ?_)
    (summable_norm_ofConv_int a)).trans_eq (tsum_norm_ofConv_int a)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (shiftOp p k).norm_toContinuousLinearMap_le

private def convOpCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] : ConvL1 →L[ℝ] (lpSeq p →L[ℝ] lpSeq p) :=
  LinearMap.mkContinuous (convOpLM p) 1 (fun a ↦ by simpa only [one_mul] using norm_convOpLM_le p a)

private theorem convOpCLM_deltaMass (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℤ) :
    convOpCLM p (deltaMass k) = (shiftOp p k).toContinuousLinearMap := by
  change (∑' m : ℤ,
    (deltaMass k).ofConv (Multiplicative.ofAdd m) • (shiftOp p m).toContinuousLinearMap) = _
  rw [tsum_eq_single k]; · simp
  intro m hm; rw [ofConv_deltaMass_of_ne hm, zero_smul]

/-- The unital $\mathbb{R}$-algebra homomorphism sending $a \in \ell^1(\mathbb{Z})$ to the bounded
discrete convolution operator $f \mapsto a * f$ on $\ell^p(\mathbb{Z})$. -/
def convOp (p : ℝ≥0∞) [Fact (1 ≤ p)] : ConvL1 →ₐ[ℝ] (lpSeq p →L[ℝ] lpSeq p) where
  toFun := convOpCLM p
  map_one' := by rw [← deltaMass_zero_eq_one, convOpCLM_deltaMass, shiftOp_zero]; rfl
  map_mul' := clm_map_mul_of_deltaMass (convOpCLM p) fun j k ↦ by
    rw [convOpCLM_deltaMass, convOpCLM_deltaMass, convOpCLM_deltaMass, shiftOp_comp]
  map_zero' := map_zero (convOpCLM p)
  map_add' := map_add (convOpCLM p)
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, ← deltaMass_zero_eq_one,
      convOpCLM_deltaMass, shiftOp_zero]; rfl

/-- Series definition of `convOp p a` in `lpSeq p →L[ℝ] lpSeq p`. -/
theorem convOp_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : ConvL1) :
    convOp p a =
      ∑' k : ℤ, a.ofConv (Multiplicative.ofAdd k) • (shiftOp p k).toContinuousLinearMap := by rfl

/-- Continuity of `convOp p : ConvL1 → (lpSeq p →L[ℝ] lpSeq p)`. -/
@[fun_prop] theorem continuous_convOp (p : ℝ≥0∞) [Fact (1 ≤ p)] : Continuous (convOp p) :=
  (convOpCLM p).continuous

/-- The convolution operator of `deltaMass k` is `shiftOp p k`. -/
@[simp] theorem convOp_deltaMass (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℤ) :
    convOp p (deltaMass k) = (shiftOp p k).toContinuousLinearMap := convOpCLM_deltaMass p k

/-- Young's inequality `‖convOp p a‖ ≤ ‖a‖` on $\ell^p(\mathbb{Z})$ for `1 ≤ p ≤ ∞`. -/
theorem norm_convOp_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : ConvL1) : ‖convOp p a‖ ≤ ‖a‖ :=
  norm_convOpLM_le p a

/-- Unconditional convergence of `j ↦ a(n - j) * f(j)` to `(convOp p a f) n`. -/
theorem hasSum_convOp_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : ConvL1) (f : lpSeq p) (n : ℤ) :
    HasSum (fun j : ℤ ↦ a.ofConv (Multiplicative.ofAdd (n - j)) * f j) ((convOp p a f) n) := by
  let evalAt : (lpSeq p →L[ℝ] lpSeq p) →L[ℝ] ℝ :=
    (lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) p n).comp (ContinuousLinearMap.apply ℝ (lpSeq p) f)
  have h := (summable_convOp_series p a).hasSum.mapL evalAt
  change HasSum (fun k : ℤ ↦ evalAt
    (a.ofConv (Multiplicative.ofAdd k) • (shiftOp p k).toContinuousLinearMap))
    ((convOp p a f) n) at h
  refine ((Equiv.subLeft n).hasSum_iff.2 h).congr_fun fun j ↦ ?_
  dsimp only [evalAt, Function.comp_apply, Equiv.subLeft_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, lp.evalCLM_apply]
  simp [sub_sub_cancel]

/-- Absolute summability of `j ↦ a(n - j) * f(j)` for `a : ConvL1` and `f : lpSeq p`. -/
theorem summable_norm_convOp_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : ConvL1) (f : lpSeq p) (n : ℤ) :
    Summable fun j : ℤ ↦ ‖a.ofConv (Multiplicative.ofAdd (n - j)) * f j‖ := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le (Fact.out : 1 ≤ p))
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
    (((Equiv.subLeft n).summable_iff.2 (summable_norm_ofConv_int a)).mul_right ‖f‖)
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm hp0 f j) (norm_nonneg _)

/-- Summability of `j ↦ a(n - j) * f(j)` on `ℤ`. -/
theorem summable_convOp_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : ConvL1) (f : lpSeq p) (n : ℤ) :
    Summable fun j : ℤ ↦ a.ofConv (Multiplicative.ofAdd (n - j)) * f j :=
  (hasSum_convOp_apply p a f n).summable

/-- Pointwise evaluation formula `(convOp p a f) n = ∑' j : ℤ, a(n - j) * f(j)`. -/
@[simp, grind =] theorem convOp_apply_eval (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : ConvL1) (f : lpSeq p)
    (n : ℤ) : (convOp p a f) n = ∑' j : ℤ, a.ofConv (Multiplicative.ofAdd (n - j)) * f j :=
  (hasSum_convOp_apply p a f n).tsum_eq.symm

/-- Action of `convOp p a` on the unit impulse at `0` in `lpSeq p` recovers `a(n)`. -/
theorem convOp_single_zero_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : ConvL1) (n : ℤ) :
    (convOp p a (lp.single p 0 1)) n = a.ofConv (Multiplicative.ofAdd n) := by
  rw [convOp_apply_eval, tsum_eq_single 0]; · simp
  intro j hj; simp [lp.single_apply, Pi.single_eq_of_ne hj]

/-- Isometric operator-norm identity on $\ell^1(\mathbb{Z})$: `‖convOp 1 a‖ = ‖a‖`. -/
@[simp] theorem norm_convOp_one (a : ConvL1) : ‖convOp 1 a‖ = ‖a‖ := by
  refine le_antisymm (norm_convOp_le 1 a) ?_
  let e₀ : lpSeq 1 := lp.single 1 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, lp.norm_single zero_lt_one]
  have hnorm_apply : ‖convOp 1 a e₀‖ = ‖a‖ :=
    (lp.hasSum_norm_one (convOp 1 a e₀)).unique
      ((Multiplicative.ofAdd.hasSum_iff.2
        (DiscreteConvolution.MonoidLpOneAlgebra.hasSum_norm a)).congr_fun fun n ↦ by
        dsimp only [e₀, Function.comp_apply]; rw [convOp_single_zero_apply])
  calc ‖a‖ = ‖convOp 1 a e₀‖ := hnorm_apply.symm
    _ ≤ ‖convOp 1 a‖ * ‖e₀‖ := (convOp 1 a).le_opNorm e₀
    _ = ‖convOp 1 a‖ := by rw [he₀, mul_one]

/-- Compatibility of `convOp p` with `NormedSpace.exp`. -/
theorem convOp_exp (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : ConvL1) (t : ℝ) :
    convOp p (NormedSpace.exp (t • a)) = NormedSpace.exp (t • convOp p a) := by
  let +nondep : NormedAlgebra ℚ ConvL1 := .restrictScalars ℚ ℝ ConvL1
  let +nondep : NormedAlgebra ℚ (lpSeq p →L[ℝ] lpSeq p) :=
    .restrictScalars ℚ ℝ (lpSeq p →L[ℝ] lpSeq p)
  rw [← map_smul (convOp p) t a]
  exact NormedSpace.map_exp (convOp p) (continuous_convOp p) (t • a)

/-- Operator norm identity `‖exp (t • convOp 1 a)‖ = ‖exp (t • a)‖` on $\ell^1(\mathbb{Z})$. -/
theorem norm_exp_convOp_one (a : ConvL1) (t : ℝ) :
    ‖NormedSpace.exp (t • convOp 1 a)‖ = ‖NormedSpace.exp (t • a)‖ := by
  rw [← convOp_exp, norm_convOp_one]

/-- The constant-`1` sequence $\mathbf{1} \in \ell^\infty(\mathbb{Z})$. -/
def lpConstOne : lpSeq ∞ := ⟨fun _ ↦ 1, memℓp_infty ⟨1, by rintro _ ⟨_, rfl⟩; norm_num⟩⟩

/-- Every coordinate of `lpConstOne` is `1`. -/
@[simp, grind =] theorem lpConstOne_apply (n : ℤ) : lpConstOne n = 1 := by rfl

/-- The $\ell^\infty$ norm of `lpConstOne` is `1`. -/
@[simp] theorem norm_lpConstOne : ‖lpConstOne‖ = 1 :=
  le_antisymm (lp.norm_le_of_forall_le zero_le_one fun _ ↦ by simp)
    (by simpa using lp.norm_apply_le_norm (by simp) lpConstOne 0)

/-- Action of `convOp ∞ a` on $\mathbf{1} \in \ell^\infty(\mathbb{Z})$ sums kernel coordinates. -/
theorem convOp_lpConstOne (a : ConvL1) (n : ℤ) :
    (convOp ∞ a lpConstOne) n = ∑' m : ℤ, a.ofConv (Multiplicative.ofAdd m) := by
  rw [convOp_apply_eval]; simp only [lpConstOne_apply, mul_one]
  exact (Equiv.subLeft n).tsum_eq fun m : ℤ ↦ a.ofConv (Multiplicative.ofAdd m)

/-! ### Exponential of Point Masses, Lattice Doubling, and Shared Helpers -/

private def coordCLM (n : ℤ) : ConvL1 →L[ℝ] ℝ :=
  (lp.evalCLM ℝ (fun _ : Multiplicative ℤ ↦ ℝ) 1 (Multiplicative.ofAdd n)).comp
    (DiscreteConvolution.MonoidLpOneAlgebra.linearIsometryEquiv ℝ
      (Multiplicative ℤ)).toContinuousLinearEquiv.toContinuousLinearMap

private theorem hasSum_ofConv_exp (a : ConvL1) (n : ℤ) :
    HasSum (fun k : ℕ ↦ ((k ! : ℝ)⁻¹ * (a ^ k).ofConv (Multiplicative.ofAdd n)))
      ((NormedSpace.exp a).ofConv (Multiplicative.ofAdd n)) :=
  ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) a).mapL (coordCLM n)).congr_fun fun _ ↦
    by simp [coordCLM]

private theorem ofConv_exp_smul_deltaMass_one (t : ℝ) (n : ℤ) :
    (NormedSpace.exp (t • deltaMass 1)).ofConv (Multiplicative.ofAdd n) =
      if 0 ≤ n then t ^ n.toNat / (n.toNat ! : ℝ) else 0 := by
  have h := hasSum_ofConv_exp (t • deltaMass 1) n
  have hterm (k : ℕ) : (if n = (k : ℤ) then t ^ k / (k ! : ℝ) else 0) =
      (k ! : ℝ)⁻¹ * ((t • deltaMass 1) ^ k).ofConv (Multiplicative.ofAdd n) := by
    rw [smul_pow, deltaMass_pow, mul_one, DiscreteConvolution.MonoidLpOneAlgebra.ofConv_smul_apply,
      ofConv_deltaMass_apply]; split_ifs <;> ring
  rw [(h.congr_fun hterm).tsum_eq.symm]
  split_ifs with hn
  · rw [tsum_eq_single n.toNat]; · rw [ite_eq_left (Int.toNat_of_nonneg hn).symm]
    intro k hk; exact ite_eq_right fun hnk ↦ hk (by omega)
  · exact (tsum_congr fun k ↦ ite_eq_right fun hnk ↦ hn (by omega)).trans tsum_zero

private theorem ofConv_exp_smul_deltaMass_neg_one (t : ℝ) (n : ℤ) :
    (NormedSpace.exp (t • deltaMass (-1))).ofConv (Multiplicative.ofAdd n) =
      if n ≤ 0 then t ^ (-n).toNat / ((-n).toNat ! : ℝ) else 0 := by
  have h := hasSum_ofConv_exp (t • deltaMass (-1)) n
  have hterm (k : ℕ) : (if n = -(k : ℤ) then t ^ k / (k ! : ℝ) else 0) =
      (k ! : ℝ)⁻¹ * ((t • deltaMass (-1)) ^ k).ofConv (Multiplicative.ofAdd n) := by
    rw [smul_pow, deltaMass_pow, mul_neg_one,
      DiscreteConvolution.MonoidLpOneAlgebra.ofConv_smul_apply, ofConv_deltaMass_apply]
    split_ifs <;> ring
  rw [(h.congr_fun hterm).tsum_eq.symm]
  split_ifs with hn
  · rw [tsum_eq_single (-n).toNat]; · rw [ite_eq_left (by omega : n = -(((-n).toNat : ℕ) : ℤ))]
    intro k hk; exact ite_eq_right fun hnk ↦ hk (by omega)
  · exact (tsum_congr fun k ↦ ite_eq_right fun hnk ↦ hn (by omega)).trans tsum_zero

private theorem besselI_neg_natCast (m : ℕ) (x : ℝ) :
    Real.besselI (-(m : ℝ)) x = Real.besselI (m : ℝ) x := by
  have hneg := Real.hasSum_besselI (-(m : ℝ)) x
  have hinj : Function.Injective (fun k : ℕ ↦ k + m) := by
    intro a b hab; dsimp only at hab; omega
  have hz : ∀ j ∉ Set.range (fun k : ℕ ↦ k + m),
      (x / 2) ^ (2 * (j : ℝ) + -(m : ℝ)) / ((j ! : ℝ) * Real.Gamma ((j : ℝ) + -(m : ℝ) + 1)) =
        0 := by
    intro j hj
    have hlt : j < m := by by_contra hge; exact hj ⟨j - m, by dsimp only; omega⟩
    have harg : (j : ℝ) + -(m : ℝ) + 1 = -(((m - 1 - j : ℕ) : ℝ)) := by
      push_cast [Nat.sub_le, show j ≤ m - 1 by omega, show 1 ≤ m by omega]; ring
    rw [harg, Real.Gamma_neg_nat_eq_zero, mul_zero, div_zero]
  rw [← hinj.hasSum_iff hz] at hneg
  refine hneg.unique ((Real.hasSum_besselI_natCast m x).congr_fun fun k ↦ ?_)
  dsimp only [Function.comp_apply]
  have hexp : 2 * ((k + m : ℕ) : ℝ) + -(m : ℝ) = ((2 * k + m : ℕ) : ℝ) := by push_cast; ring
  have hgam : ((k + m : ℕ) : ℝ) + -(m : ℝ) + 1 = (k : ℝ) + 1 := by push_cast; ring
  rw [hexp, Real.rpow_natCast, hgam, Real.Gamma_nat_eq_factorial, mul_comm ((k + m)! : ℝ)]

private theorem summable_and_tsum_of_alpha_telescope {d : ℕ → ℝ} {α c : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c) (hd0 : 0 < d 0) (hd_neg : ∀ k, d (k + 1) < 0)
    (hanti : Antitone fun k ↦ |d (k + 1)|)
    (htel : ∀ N : ℕ, c * (∑ k ∈ Finset.range N, d (k + 1)) = -α * d 0 - ((N : ℝ) - α) * d N) :
    (Summable fun k : ℕ ↦ |d k|) ∧ c * (∑' k : ℕ, d (k + 1)) = -α * d 0 := by
  let u : ℕ → ℝ := fun k ↦ |d (k + 1)|
  have hu_sum : Summable u := by
    refine summable_of_sum_range_le (c := α * d 0 / c) (fun _ ↦ abs_nonneg _) fun N ↦ ?_
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp only [Finset.range_zero, Finset.sum_empty]; positivity
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
      have ht := htel (m + 1)
      have hnegsum : ∑ k ∈ Finset.range (m + 1), d (k + 1) =
          -∑ k ∈ Finset.range (m + 1), u k := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ neg_eq_iff_eq_neg.mp (abs_of_neg (hd_neg k)).symm
      have hm1 : 0 < ((m + 1 : ℕ) : ℝ) - α := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
      have hm2 := hd_neg m
      rw [hnegsum] at ht; rw [le_div_iff₀ hc]; nlinarith
  have hs := hu_sum.hasSum.tendsto_sum_nat
  have hdiff : Tendsto (fun m : ℕ ↦ (∑ k ∈ Finset.range (2 * m), u k) -
      ∑ k ∈ Finset.range m, u k) atTop (𝓝 0) := by
    have hraw := (hs.comp (tendsto_id.const_mul_atTop' two_pos)).sub hs
    rw [sub_self] at hraw; exact hraw.congr fun _ ↦ rfl
  have hmu : Tendsto (fun m : ℕ ↦ (m : ℝ) * u (2 * m)) atTop (𝓝 0) := by
    refine squeeze_zero (fun m ↦ mul_nonneg (Nat.cast_nonneg m) (abs_nonneg _)) (fun m ↦ ?_) hdiff
    rw [← Finset.sum_Ico_eq_sub _ (by omega : m ≤ 2 * m)]
    calc (m : ℝ) * u (2 * m) = ∑ _k ∈ Finset.Ico m (2 * m), u (2 * m) := by simp [two_mul]
      _ ≤ ∑ k ∈ Finset.Ico m (2 * m), u k :=
        Finset.sum_le_sum fun k hk ↦ hanti (by rw [Finset.mem_Ico] at hk; omega)
  have hu2m : Tendsto (fun m : ℕ ↦ u (2 * m)) atTop (𝓝 0) :=
    (hu_sum.tendsto_atTop_zero.comp (tendsto_id.const_mul_atTop' two_pos)).congr fun _ ↦ rfl
  have hbound : Tendsto (fun m : ℕ ↦ 2 * ((m : ℝ) * u (2 * m)) + u (2 * m)) atTop (𝓝 0) := by
    simpa using (hmu.const_mul 2).add hu2m
  have hrem0 : Tendsto (fun m : ℕ ↦ (((2 * m + 1 : ℕ) : ℝ) - α) * d (2 * m + 1)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun m ↦ ?_) hbound
    dsimp only [u]
    have hpos : 0 ≤ ((2 * m + 1 : ℕ) : ℝ) - α := by
      push_cast; linarith [hα1, Nat.cast_nonneg (α := ℝ) m]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos]
    calc (((2 * m + 1 : ℕ) : ℝ) - α) * |d (2 * m + 1)|
        ≤ (2 * (m : ℝ) + 1) * |d (2 * m + 1)| :=
          mul_le_mul_of_nonneg_right (by push_cast; linarith [hα0]) (abs_nonneg _)
      _ = 2 * ((m : ℝ) * |d (2 * m + 1)|) + |d (2 * m + 1)| := by ring
  have hidx : Tendsto (fun m : ℕ ↦ 2 * m + 1) atTop atTop :=
    ((tendsto_add_atTop_nat 1).comp (tendsto_id.const_mul_atTop' two_pos)).congr fun _ ↦ rfl
  have hlim1 := (hu_sum.of_abs.hasSum.tendsto_sum_nat.comp hidx).const_mul c
  have hlim2 : Tendsto (fun m : ℕ ↦ -α * d 0 - (((2 * m + 1 : ℕ) : ℝ) - α) * d (2 * m + 1))
      atTop (𝓝 (-α * d 0 - 0)) := tendsto_const_nhds.sub hrem0
  have heq := tendsto_nhds_unique hlim1 (hlim2.congr fun m ↦ (htel (2 * m + 1)).symm)
  exact ⟨(summable_nat_add_iff 1).mp hu_sum, by linarith⟩

private theorem alpha_sub_nat_ne_neg_nat {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k m : ℕ) :
    α - (k : ℝ) ≠ -(m : ℝ) := by
  intro h; rcases lt_trichotomy k m with hlt | rfl | hgt
  · have hle : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt
    linarith
  · linarith
  · have hge : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgt
    linarith

private theorem gamma_alpha_sub_nat_ne_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) :
    Real.Gamma (α - (k : ℝ)) ≠ 0 := Real.Gamma_ne_zero (alpha_sub_nat_ne_neg_nat hα0 hα1 k)

private theorem alpha_sub_nat_ne_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) :
    α - (k : ℝ) ≠ 0 := by simpa using alpha_sub_nat_ne_neg_nat hα0 hα1 k 0

private theorem neg_one_zpow_neg (n : ℤ) : (-1 : ℝ) ^ (-n) = (-1 : ℝ) ^ n := by
  rw [zpow_neg]; rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show (-1 : ℝ) ^ (k + k) = 1 by
      rw [← two_mul, zpow_mul, zpow_two, neg_one_mul, neg_neg, one_zpow], inv_one]
  · rw [show (-1 : ℝ) ^ (2 * k + 1) = -1 by
      rw [zpow_add₀ (by norm_num), zpow_mul, zpow_two, neg_one_mul, neg_neg, one_zpow, zpow_one,
        one_mul]]; norm_num

/-- Real part of the Fourier integral of a nonnegative continuous symbol raised to power
`α > 0`. -/
theorem re_fourier_integral_nonneg_cpow {α : ℝ} (hα0 : 0 < α) {w : ℝ → ℝ}
    (hw_cont : Continuous w) (hw_nn : ∀ θ, 0 ≤ w θ) (n : ℤ) :
    (∫ θ in -Real.pi..Real.pi,
        ((w θ : ℝ) : ℂ) ^ (α : ℂ) * Complex.exp (-((n : ℂ) * θ * Complex.I))).re =
      ∫ θ in -Real.pi..Real.pi, (w θ) ^ α * Real.cos ((n : ℝ) * θ) := by
  have hreal (θ : ℝ) : ((w θ : ℝ) : ℂ) ^ (α : ℂ) * Complex.exp (-((n : ℂ) * θ * Complex.I)) =
      (((w θ) ^ α : ℝ) : ℂ) * Complex.exp (((-(n : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ofReal_cpow (hw_nn θ)]; congr 2; push_cast; ring
  have hcont_c : Continuous fun θ : ℝ ↦
      ((w θ : ℝ) : ℂ) ^ (α : ℂ) * Complex.exp (-((n : ℂ) * θ * Complex.I)) := by
    simp_rw [hreal]
    exact (Complex.continuous_ofReal.comp
      ((Real.continuous_rpow_const hα0.le).comp hw_cont)).mul (by fun_prop)
  rw [← RCLike.re_to_complex, ← intervalIntegral.intervalIntegral_re
    (hcont_c.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [RCLike.re_to_complex, hreal, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    neg_mul, Real.cos_neg]

/-! ### 1. The Discrete Laplacian $\Delta_d$, Fractional Kernel $K_d^\alpha$, and Semigroup -/

/-- Convolution kernel $\delta_{-1} - 2 \delta_0 + \delta_1 \in \ell^1(\mathbb{Z})$ of $\Delta_d$.
-/
def deltaDiscKernel : ConvL1 := deltaMass (-1) - 2 • deltaMass 0 + deltaMass 1

/-- Definitional unfolding of `deltaDiscKernel`. -/
theorem deltaDiscKernel_def : deltaDiscKernel = deltaMass (-1) - 2 • deltaMass 0 + deltaMass 1 :=
  (rfl)

/-- Action of $\Delta_d$ on $\ell^p(\mathbb{Z})$: $(\Delta_d f)(n) = f(n + 1) - 2 f(n) + f(n - 1)$.
-/
@[grind =] theorem convOp_deltaDiscKernel_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : lpSeq p)
    (n : ℤ) : (convOp p deltaDiscKernel f) n = f (n + 1) - 2 * f n + f (n - 1) := by
  rw [deltaDiscKernel_def, map_add, map_sub, map_nsmul, convOp_deltaMass, convOp_deltaMass,
    convOp_deltaMass]; simp [sub_neg_eq_add, two_mul]

/-- Modified Bessel representation `(exp (t • deltaDiscKernel))(n) = exp (-2 * t) * besselI n (2t)`.
-/
theorem ofConv_exp_smul_deltaDiscKernel (t : ℝ) (n : ℤ) :
    (NormedSpace.exp (t • deltaDiscKernel)).ofConv (Multiplicative.ofAdd n) =
      Real.exp (-2 * t) * Real.besselI (n : ℝ) (2 * t) := by
  let +nondep : NormedAlgebra ℚ ConvL1 := .restrictScalars ℚ ℝ ConvL1
  have hsplit : t • deltaDiscKernel =
      (-2 * t) • (1 : ConvL1) + (t • deltaMass 1 + t • deltaMass (-1)) := by
    ext m; obtain ⟨k, rfl⟩ := Multiplicative.ofAdd.surjective m
    rw [deltaDiscKernel_def, ← deltaMass_zero_eq_one]
    simp only [DiscreteConvolution.MonoidLpOneAlgebra.ofConv_smul_apply,
      DiscreteConvolution.MonoidLpOneAlgebra.ofConv_add_apply,
      DiscreteConvolution.MonoidLpOneAlgebra.ofConv_sub_apply, two_smul, ofConv_deltaMass_apply]
    split_ifs <;> ring
  rw [hsplit, NormedSpace.exp_add_of_commute (Commute.all _ _),
    NormedSpace.exp_add_of_commute (Commute.all _ _), NormedSpace.exp_real_smul_one,
    smul_mul_assoc, one_mul, DiscreteConvolution.MonoidLpOneAlgebra.ofConv_smul_apply,
    ofConv_mul_ofAdd]
  congr 1; simp_rw [ofConv_exp_smul_deltaMass_one, ofConv_exp_smul_deltaMass_neg_one]
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · have hinj : Function.Injective (fun k : ℕ ↦ -(k : ℤ)) := by
      intro a b hab; dsimp only at hab; omega
    have hsupp : Function.support (fun j : ℤ ↦
        (if 0 ≤ (m : ℤ) - j then t ^ ((m : ℤ) - j).toNat / (((m : ℤ) - j).toNat ! : ℝ) else 0) *
          (if j ≤ 0 then t ^ (-j).toNat / ((-j).toNat ! : ℝ) else 0)) ⊆
        Set.range (fun k : ℕ ↦ -(k : ℤ)) := by
      intro j hj; rw [Function.mem_support] at hj; by_contra hjr
      have hjpos : ¬ j ≤ 0 := fun hle ↦ hjr ⟨(-j).toNat, by dsimp only; omega⟩
      exact hj (by rw [ite_eq_right hjpos, mul_zero])
    rw [← hinj.tsum_eq hsupp, Int.cast_natCast]
    refine ((Real.hasSum_besselI_natCast m (2 * t)).congr_fun fun k ↦ ?_).tsum_eq
    rw [ite_eq_left (by omega : 0 ≤ (m : ℤ) - -(k : ℤ)), ite_eq_left (by omega : -(k : ℤ) ≤ 0),
      show ((m : ℤ) - -(k : ℤ)).toNat = k + m by omega, show (- -(k : ℤ)).toNat = k by omega,
      show 2 * t / 2 = t by ring, show 2 * k + m = (k + m) + k by omega, pow_add]
    field_simp; ring
  · have hinj : Function.Injective (fun k : ℕ ↦ -((k + m : ℕ) : ℤ)) := by
      intro a b hab; dsimp only at hab; omega
    have hsupp : Function.support (fun j : ℤ ↦
        (if 0 ≤ -(m : ℤ) - j then t ^ (-(m : ℤ) - j).toNat / ((-(m : ℤ) - j).toNat ! : ℝ) else 0) *
          (if j ≤ 0 then t ^ (-j).toNat / ((-j).toNat ! : ℝ) else 0)) ⊆
        Set.range (fun k : ℕ ↦ -((k + m : ℕ) : ℤ)) := by
      intro j hj; rw [Function.mem_support] at hj; by_contra hjr
      have hjgt : ¬ 0 ≤ -(m : ℤ) - j := fun hle ↦
        hjr ⟨(-(m : ℤ) - j).toNat, by dsimp only; omega⟩
      exact hj (by rw [ite_eq_right hjgt, zero_mul])
    rw [← hinj.tsum_eq hsupp, Int.cast_neg, Int.cast_natCast, besselI_neg_natCast]
    refine ((Real.hasSum_besselI_natCast m (2 * t)).congr_fun fun k ↦ ?_).tsum_eq
    rw [ite_eq_left (by omega : 0 ≤ -(m : ℤ) - -((k + m : ℕ) : ℤ)),
      ite_eq_left (by omega : -((k + m : ℕ) : ℤ) ≤ 0),
      show (-(m : ℤ) - -((k + m : ℕ) : ℤ)).toNat = k by omega,
      show (- -((k + m : ℕ) : ℤ)).toNat = k + m by omega, show 2 * t / 2 = t by ring,
      show 2 * k + m = k + (k + m) by omega, pow_add]
    field_simp; ring

/-- Semigroup action of $e^{t \Delta_d}$ on $\ell^p(\mathbb{Z})$. -/
theorem exp_convOp_deltaDiscKernel_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (t : ℝ) (f : lpSeq p) (n : ℤ) :
    (NormedSpace.exp (t • convOp p deltaDiscKernel) f) n =
      ∑' m : ℤ, Real.exp (-2 * t) * Real.besselI ((n - m : ℤ) : ℝ) (2 * t) * f m := by
  rw [← convOp_exp, convOp_apply_eval]
  exact tsum_congr fun m ↦ by rw [ofConv_exp_smul_deltaDiscKernel]

/-- Closed-form Gamma coefficient $K_d^\alpha(n)$ of $(-\Delta_d)^\alpha$ for $\alpha \in (0, 1)$.
-/
def fracLapCoeff (α : ℝ) (n : ℤ) : ℝ :=
  (-1 : ℝ) ^ n * Real.Gamma (2 * α + 1) / (Real.Gamma (1 + α + n) * Real.Gamma (1 + α - n))

/-- Definitional unfolding of `fracLapCoeff`. -/
theorem fracLapCoeff_def (α : ℝ) (n : ℤ) :
    fracLapCoeff α n = (-1 : ℝ) ^ n * Real.Gamma (2 * α + 1) /
      (Real.Gamma (1 + α + n) * Real.Gamma (1 + α - n)) := (rfl)

/-- Spatial evenness of $K_d^\alpha$: `fracLapCoeff α (-n) = fracLapCoeff α n`. -/
@[simp] theorem fracLapCoeff_neg (α : ℝ) (n : ℤ) : fracLapCoeff α (-n) = fracLapCoeff α n := by
  rw [fracLapCoeff_def, fracLapCoeff_def, neg_one_zpow_neg, Int.cast_neg, sub_neg_eq_add,
    ← sub_eq_add_neg, mul_comm (Real.Gamma (1 + α - n))]

private theorem fracLapCoeff_succ_nat {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) :
    fracLapCoeff α ((k + 1 : ℕ) : ℤ) =
      fracLapCoeff α (k : ℤ) * ((k : ℝ) - α) / ((k : ℝ) + 1 + α) := by
  rw [fracLapCoeff_def, fracLapCoeff_def, zpow_natCast, zpow_natCast, pow_succ]
  have hg1 : Real.Gamma (1 + α + (((k + 1 : ℕ) : ℤ) : ℝ)) =
      (1 + α + (k : ℝ)) * Real.Gamma (1 + α + (k : ℝ)) := by
    rw [show 1 + α + (((k + 1 : ℕ) : ℤ) : ℝ) = (1 + α + (k : ℝ)) + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity)]
  have hg2 : Real.Gamma (1 + α - ((k : ℤ) : ℝ)) =
      (α - (k : ℝ)) * Real.Gamma (1 + α - (((k + 1 : ℕ) : ℤ) : ℝ)) := by
    rw [show 1 + α - ((k : ℤ) : ℝ) = (α - (k : ℝ)) + 1 by push_cast; ring,
      show 1 + α - (((k + 1 : ℕ) : ℤ) : ℝ) = α - (k : ℝ) by push_cast; ring,
      Real.Gamma_add_one (alpha_sub_nat_ne_zero hα0 hα1 k)]
  have hne1 : Real.Gamma (1 + α + (k : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hne2 : Real.Gamma (1 + α - (((k + 1 : ℕ) : ℤ) : ℝ)) ≠ 0 := by
    rw [show 1 + α - (((k + 1 : ℕ) : ℤ) : ℝ) = α - (k : ℝ) by push_cast; ring]
    exact gamma_alpha_sub_nat_ne_zero hα0 hα1 k
  have hne3 : α - (k : ℝ) ≠ 0 := alpha_sub_nat_ne_zero hα0 hα1 k
  have hne4 : (k : ℝ) + 1 + α ≠ 0 := by positivity
  rw [hg1, hg2]; simp only [Int.cast_natCast]; field_simp; ring

private theorem fracLapCoeff_nat_props {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (Summable fun k : ℕ ↦ |fracLapCoeff α (k : ℤ)|) ∧
      2 * α * (∑' k : ℕ, fracLapCoeff α ((k + 1 : ℕ) : ℤ)) = -α * fracLapCoeff α 0 := by
  have hd0 : 0 < fracLapCoeff α 0 := by
    rw [fracLapCoeff_def]; simp only [zpow_zero, one_mul, Int.cast_zero, add_zero, sub_zero]
    have h1 := Real.Gamma_pos_of_pos (by positivity : 0 < 2 * α + 1)
    have h2 := Real.Gamma_pos_of_pos (by positivity : 0 < 1 + α)
    positivity
  have hd_neg (k : ℕ) : fracLapCoeff α ((k + 1 : ℕ) : ℤ) < 0 := by
    induction k with
    | zero =>
      rw [fracLapCoeff_succ_nat hα0 hα1 0]; simp only [Nat.cast_zero, zero_sub, zero_add]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hd0 (neg_lt_zero.mpr hα0)) (by positivity)
    | succ k ih =>
      rw [fracLapCoeff_succ_nat hα0 hα1 (k + 1)]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ih
        (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])) (by positivity)
  have hanti : Antitone fun k : ℕ ↦ |fracLapCoeff α ((k + 1 : ℕ) : ℤ)| :=
    antitone_nat_of_succ_le fun k ↦ by
      rw [fracLapCoeff_succ_nat hα0 hα1 (k + 1), abs_div, abs_mul]
      have hnum : 0 ≤ ((k + 1 : ℕ) : ℝ) - α := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hden : 0 < ((k + 1 : ℕ) : ℝ) + 1 + α := by positivity
      rw [abs_of_nonneg hnum, abs_of_pos hden, div_le_iff₀ hden]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  refine summable_and_tsum_of_alpha_telescope (d := fun k : ℕ ↦ fracLapCoeff α (k : ℤ))
    hα0 hα1 (by positivity) hd0 hd_neg hanti fun N ↦ ?_
  have hstep (k : ℕ) : 2 * α * fracLapCoeff α ((k + 1 : ℕ) : ℤ) =
      ((k : ℝ) - α) * fracLapCoeff α (k : ℤ) -
        (((k + 1 : ℕ) : ℝ) - α) * fracLapCoeff α ((k + 1 : ℕ) : ℤ) := by
    have hmul := (eq_div_iff (by positivity : (k : ℝ) + 1 + α ≠ 0)).mp
      (fracLapCoeff_succ_nat hα0 hα1 k)
    push_cast at hmul ⊢; linear_combination hmul
  rw [Finset.mul_sum, Finset.sum_congr rfl fun k _ ↦ hstep k,
    Finset.sum_range_sub' fun k : ℕ ↦ ((k : ℝ) - α) * fracLapCoeff α (k : ℤ)]
  simp only [Nat.cast_zero, zero_sub]

/-- Summability in $\ell^1(\mathbb{Z})$ of $K_d^\alpha$ for $\alpha \in (0, 1)$. -/
theorem memLp_fracLapCoeff {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Memℓp (fun m : Multiplicative ℤ ↦ fracLapCoeff α (Multiplicative.toAdd m)) 1 := by
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
  rw [← Multiplicative.ofAdd.summable_iff]; simp only [Function.comp_def, toAdd_ofAdd]
  have hs := (fracLapCoeff_nat_props hα0 hα1).1
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨hs, by simpa only [fracLapCoeff_neg] using hs⟩

/-- The fractional discrete Laplacian kernel $K_d^\alpha \in \ell^1(\mathbb{Z})$ for
$\alpha \in (0, 1)$. -/
def fracLapKernel (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) : ConvL1 :=
  DiscreteConvolution.MonoidLpOneAlgebra.toConv
    ⟨fun m ↦ fracLapCoeff α (Multiplicative.toAdd m), memLp_fracLapCoeff hα0 hα1⟩

/-- Coordinate evaluation of `fracLapKernel`. -/
@[simp, grind =] theorem ofConv_fracLapKernel {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (n : ℤ) :
    (fracLapKernel α hα0 hα1).ofConv (Multiplicative.ofAdd n) = fracLapCoeff α n := by rfl

/-- Action of $(-\Delta_d)^\alpha$ on $\ell^p(\mathbb{Z})$ for $\alpha \in (0, 1)$. -/
theorem convOp_fracLapKernel_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (f : lpSeq p) (n : ℤ) :
    (convOp p (fracLapKernel α hα0 hα1) f) n = ∑' k : ℤ, fracLapCoeff α (n - k) * f k := by
  rw [convOp_apply_eval]; exact tsum_congr fun k ↦ by rw [ofConv_fracLapKernel]

/-- Zero total mass `∑' n : ℤ, fracLapCoeff α n = 0` for $\alpha \in (0, 1)$. -/
theorem tsum_fracLapCoeff_eq_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (∑' n : ℤ, fracLapCoeff α n) = 0 := by
  obtain ⟨hs, hts⟩ := fracLapCoeff_nat_props hα0 hα1
  have hzero_comb : α * (2 * (∑' k : ℕ, fracLapCoeff α ((k + 1 : ℕ) : ℤ)) +
      fracLapCoeff α 0) = 0 := by linarith
  have h2sum := (mul_eq_zero.mp hzero_comb).resolve_left hα0.ne'
  have hint_sum : Summable fun n : ℤ ↦ fracLapCoeff α n :=
    (summable_int_iff_summable_nat_and_neg.mpr
      ⟨hs, by simpa only [fracLapCoeff_neg] using hs⟩).of_abs
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat (fun n ↦ fracLapCoeff_neg α n) hint_sum, two_smul,
    tsum_pnat_eq_tsum_succ (f := fun k : ℕ ↦ fracLapCoeff α (k : ℤ))]
  linarith

private theorem integral_sin_rpow_two_mul {α : ℝ} (hα0 : 0 < α) :
    (∫ u in (0 : ℝ)..Real.pi, (Real.sin u) ^ (2 * α)) =
      ProbabilityTheory.beta (1 / 2) (α + 1 / 2) := by
  let s : Set ℝ := Ioo 0 Real.pi
  let gCos : ℝ → ℝ := fun u ↦ -Real.cos u
  have himg : gCos '' s = Ioo (-1 : ℝ) 1 := by
    ext y; simp only [s, gCos, mem_image, mem_Ioo]; constructor
    · rintro ⟨u, ⟨hu0, hupi⟩, rfl⟩
      have h1 := Real.strictAntiOn_cos ⟨hu0.le, hupi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hupi
      have h2 := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hu0.le, hupi.le⟩ hu0
      rw [Real.cos_pi] at h1; rw [Real.cos_zero] at h2; exact ⟨by linarith, by linarith⟩
    · rintro ⟨hy1, hy2⟩
      exact ⟨Real.arccos (-y), ⟨Real.arccos_pos.mpr (by linarith),
        Real.arccos_lt_pi.mpr (by linarith)⟩,
        by rw [Real.cos_arccos (by linarith) (by linarith), neg_neg]⟩
  have hinj : InjOn gCos s := fun u₁ hu₁ u₂ hu₂ heq ↦
    (Real.strictAntiOn_cos.injOn (Ioo_subset_Icc_self hu₁) (Ioo_subset_Icc_self hu₂))
      (neg_inj.mp heq)
  have hderiv : ∀ u ∈ s, HasDerivWithinAt gCos (Real.sin u) s u := fun u _ ↦
    ((Real.hasDerivAt_cos u).neg.congr_deriv (neg_neg _)).hasDerivWithinAt
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv
    hinj (fun x : ℝ ↦ (1 - x ^ 2) ^ ((α + 1 / 2) - 1))
  rw [himg, TauCeti.integral_Ioo_one_sub_sq_rpow (by positivity)] at hchg
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo, hchg]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hsin : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2
  dsimp only [gCos, smul_eq_mul]
  have hpow : Real.sin u * ((Real.sin u) ^ (2 : ℕ)) ^ (α + 1 / 2 - 1) =
      (Real.sin u) ^ (2 * α) := by
    rw [← Real.rpow_natCast (Real.sin u) 2, ← Real.rpow_mul hsin.le]
    calc Real.sin u * (Real.sin u) ^ ((2 : ℕ) * (α + 1 / 2 - 1))
        = (Real.sin u) ^ (1 : ℝ) * (Real.sin u) ^ ((2 : ℕ) * (α + 1 / 2 - 1)) := by
          rw [Real.rpow_one]
      _ = (Real.sin u) ^ (1 + (2 : ℕ) * (α + 1 / 2 - 1)) := (Real.rpow_add hsin _ _).symm
      _ = (Real.sin u) ^ (2 * α) := by congr 1; push_cast; ring
  rw [abs_of_pos hsin, neg_sq, ← Real.sin_sq, hpow]

/-- Trigonometric integral identity computing `fracLapCoeff α (k : ℤ)` from
`∫_0^π sin^(2α)(u) cos(2 k u) du`. -/
theorem integral_sin_rpow_mul_cos_two_nat {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) :
    Real.pi⁻¹ * (2 : ℝ) ^ (2 * α) *
        (∫ u in (0 : ℝ)..Real.pi, (Real.sin u) ^ (2 * α) * Real.cos (2 * (k : ℝ) * u)) =
      fracLapCoeff α (k : ℤ) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one]
    change _ = fracLapCoeff α 0
    rw [integral_sin_rpow_two_mul hα0, ProbabilityTheory.beta, Real.Gamma_one_half_eq,
      show (1 : ℝ) / 2 + (α + 1 / 2) = 1 + α by ring, fracLapCoeff_def]
    simp only [zpow_zero, one_mul, Int.cast_zero, add_zero, sub_zero]
    have hdup := Real.Gamma_mul_Gamma_add_half (α + 1 / 2)
    rw [show α + 1 / 2 + 1 / 2 = 1 + α by ring, show 2 * (α + 1 / 2) = 2 * α + 1 by ring,
      show 1 - (2 * α + 1) = -(2 * α) by ring] at hdup
    have hgpos : Real.Gamma (1 + α) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have h2pow : (2 : ℝ) ^ (2 * α) * (2 : ℝ) ^ (-(2 * α)) = 1 := by
      rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
    have hsq : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
    rw [← mul_div_assoc, div_eq_div_iff hgpos (mul_ne_zero hgpos hgpos)]
    calc Real.pi⁻¹ * (2 : ℝ) ^ (2 * α) * (√Real.pi * Real.Gamma (α + 1 / 2)) *
          (Real.Gamma (1 + α) * Real.Gamma (1 + α))
        = Real.pi⁻¹ * (2 : ℝ) ^ (2 * α) * √Real.pi *
            (Real.Gamma (α + 1 / 2) * Real.Gamma (1 + α)) * Real.Gamma (1 + α) := by ring
      _ = Real.pi⁻¹ * ((2 : ℝ) ^ (2 * α) * (2 : ℝ) ^ (-(2 * α))) * (√Real.pi * √Real.pi) *
            Real.Gamma (2 * α + 1) * Real.Gamma (1 + α) := by rw [hdup]; ring
      _ = Real.Gamma (2 * α + 1) * Real.Gamma (1 + α) := by rw [h2pow, hsq]; field_simp
  | succ k ih =>
    let Ψ : ℝ → ℝ := fun u ↦ (Real.sin u) ^ (2 * α + 1) * Real.cos ((2 * (k : ℝ) + 1) * u)
    let ψ' : ℝ → ℝ := fun u ↦
      ((k : ℝ) + 1 + α) * ((Real.sin u) ^ (2 * α) * Real.cos (2 * ((k + 1 : ℕ) : ℝ) * u)) -
        ((k : ℝ) - α) * ((Real.sin u) ^ (2 * α) * Real.cos (2 * (k : ℝ) * u))
    have hc1 : Continuous fun u : ℝ ↦ (Real.sin u) ^ (2 * α) :=
      (Real.continuous_rpow_const (by positivity : 0 ≤ 2 * α)).comp Real.continuous_sin
    have hcont : Continuous Ψ :=
      ((Real.continuous_rpow_const (by positivity : 0 ≤ 2 * α + 1)).comp
        Real.continuous_sin).mul (by fun_prop)
    have hint1 : IntervalIntegrable (fun u : ℝ ↦ ((k : ℝ) + 1 + α) *
        ((Real.sin u) ^ (2 * α) * Real.cos (2 * ((k + 1 : ℕ) : ℝ) * u))) volume 0 Real.pi :=
      (continuous_const.mul (hc1.mul (by fun_prop))).intervalIntegrable 0 Real.pi
    have hint2 : IntervalIntegrable (fun u : ℝ ↦ ((k : ℝ) - α) *
        ((Real.sin u) ^ (2 * α) * Real.cos (2 * (k : ℝ) * u))) volume 0 Real.pi :=
      (continuous_const.mul (hc1.mul (by fun_prop))).intervalIntegrable 0 Real.pi
    have hderiv : ∀ u ∈ Ioo 0 Real.pi, HasDerivAt Ψ (ψ' u) u := by
      intro u hu
      have hsin : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2
      have hd1 := (Real.hasDerivAt_sin u).rpow_const (p := 2 * α + 1) (Or.inl hsin.ne')
      rw [add_sub_cancel_right] at hd1
      have hd2 := ((hasDerivAt_id u).const_mul (2 * (k : ℝ) + 1)).cos
      refine (hd1.mul hd2).congr_deriv ?_
      dsimp only [ψ', id_eq]
      have h1 := Real.cos_add ((2 * (k : ℝ) + 1) * u) u
      have h2 := Real.cos_sub ((2 * (k : ℝ) + 1) * u) u
      rw [show (2 * (k : ℝ) + 1) * u + u = 2 * ((k + 1 : ℕ) : ℝ) * u by push_cast; ring] at h1
      rw [show (2 * (k : ℝ) + 1) * u - u = 2 * (k : ℝ) * u by ring] at h2
      rw [Real.rpow_add_one hsin.ne' (2 * α)]
      linear_combination
        -((2 * α + 1) / 2 * (Real.sin u) ^ (2 * α)) * (h1 + h2) +
          ((2 * (k : ℝ) + 1) / 2 * (Real.sin u) ^ (2 * α)) * (h2 - h1)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le
      hcont.continuousOn hderiv (hint1.sub hint2)
    have hΨ0 : Ψ 0 = 0 := by simp [Ψ, Real.zero_rpow (by positivity : (2 * α + 1 : ℝ) ≠ 0)]
    have hΨpi : Ψ Real.pi = 0 := by simp [Ψ, Real.zero_rpow (by positivity : (2 * α + 1 : ℝ) ≠ 0)]
    dsimp only [ψ'] at hftc
    rw [hΨpi, hΨ0, sub_zero, intervalIntegral.integral_sub hint1 hint2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, sub_eq_zero] at hftc
    have hden : (k : ℝ) + 1 + α ≠ 0 := by positivity
    have hstep : (∫ u in (0 : ℝ)..Real.pi,
          (Real.sin u) ^ (2 * α) * Real.cos (2 * ((k + 1 : ℕ) : ℝ) * u)) =
        ((k : ℝ) - α) / ((k : ℝ) + 1 + α) *
          ∫ u in (0 : ℝ)..Real.pi, (Real.sin u) ^ (2 * α) * Real.cos (2 * (k : ℝ) * u) := by
      rw [div_mul_eq_mul_div, eq_div_iff hden]; linarith
    rw [hstep, fracLapCoeff_succ_nat hα0 hα1 k, ← ih]; ring

/-- Exact Fourier integral representation of $K_d^\alpha(n)$ for $\alpha \in (0, 1)$:
`fracLapCoeff α n = (2π)⁻¹ * Re ∫_{-π}^π (4 sin²(θ / 2))^α e^{-i n θ} dθ`. -/
theorem fracLapCoeff_eq_fourier_integral {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (n : ℤ) :
    fracLapCoeff α n =
      (2 * Real.pi)⁻¹ *
        (∫ θ in -Real.pi..Real.pi,
          ((4 * (Real.sin (θ / 2)) ^ 2 : ℝ) : ℂ) ^ (α : ℂ) *
            Complex.exp (-((n : ℂ) * θ * Complex.I))).re := by
  rw [re_fourier_integral_nonneg_cpow hα0 (by fun_prop) (fun _ ↦ by positivity) n]
  have hnat : fracLapCoeff α n = fracLapCoeff α (n.natAbs : ℤ) := by
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n <;> simp
  set k := n.natAbs
  let f : ℝ → ℝ := fun θ ↦ (4 * (Real.sin (θ / 2)) ^ 2) ^ α * Real.cos ((k : ℝ) * θ)
  have hf_eq : (∫ θ in -Real.pi..Real.pi,
      (4 * (Real.sin (θ / 2)) ^ 2) ^ α * Real.cos ((n : ℝ) * θ)) = ∫ θ in -Real.pi..Real.pi, f θ :=
    intervalIntegral.integral_congr fun θ _ ↦ by
      dsimp only [f, k]
      obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n <;> simp [neg_mul, Real.cos_neg]
  rw [hf_eq, hnat, ← integral_sin_rpow_mul_cos_two_nat hα0 hα1 k]
  have hf_cont : Continuous f :=
    ((Real.continuous_rpow_const hα0.le).comp (by fun_prop)).mul (by fun_prop)
  have heven : (∫ θ in -Real.pi..Real.pi, f θ) = 2 * ∫ θ in (0 : ℝ)..Real.pi, f θ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) (-Real.pi) 0)
      (hf_cont.intervalIntegrable (μ := volume) 0 Real.pi)]
    have hneg := intervalIntegral.integral_comp_neg f (a := (0 : ℝ)) (b := Real.pi)
    simp only [neg_zero] at hneg
    have hfev : (∫ θ in (0 : ℝ)..Real.pi, f (-θ)) = ∫ θ in (0 : ℝ)..Real.pi, f θ :=
      intervalIntegral.integral_congr fun θ _ ↦ by
        dsimp only [f]; rw [neg_div, Real.sin_neg, neg_sq, mul_neg, Real.cos_neg]
    rw [← hneg, hfev, two_mul]
  have hsub2 : (∫ θ in (0 : ℝ)..Real.pi, f θ) = 2 * ∫ u in (0 : ℝ)..Real.pi / 2, f (2 * u) := by
    have h := intervalIntegral.integral_comp_mul_left f (two_ne_zero : (2 : ℝ) ≠ 0)
      (a := 0) (b := Real.pi / 2)
    simp only [mul_zero, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), smul_eq_mul] at h
    linarith
  let g : ℝ → ℝ := fun u ↦ (Real.sin u) ^ (2 * α) * Real.cos (2 * (k : ℝ) * u)
  have hg_cont : Continuous g :=
    ((Real.continuous_rpow_const (by positivity : 0 ≤ 2 * α)).comp Real.continuous_sin).mul
      (by fun_prop)
  have hf2u : (∫ u in (0 : ℝ)..Real.pi / 2, f (2 * u)) =
      (2 : ℝ) ^ (2 * α) * ∫ u in (0 : ℝ)..Real.pi / 2, g u := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hu
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hu.1 (by linarith [hu.2, Real.pi_pos])
    dsimp only [f, g]
    rw [mul_div_cancel_left₀ u (two_ne_zero : (2 : ℝ) ≠ 0),
      show 4 * (Real.sin u) ^ 2 = (2 * Real.sin u) ^ 2 by ring,
      ← Real.rpow_natCast (2 * Real.sin u) 2, ← Real.rpow_mul (by positivity),
      Real.mul_rpow two_pos.le hsin, show (k : ℝ) * (2 * u) = 2 * (k : ℝ) * u by ring]
    push_cast; ring
  have hsym_pi : (∫ u in (0 : ℝ)..Real.pi, g u) = 2 * ∫ u in (0 : ℝ)..Real.pi / 2, g u := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) 0 (Real.pi / 2))
      (hg_cont.intervalIntegrable (μ := volume) (Real.pi / 2) Real.pi)
    have hrefl := intervalIntegral.integral_comp_sub_left g Real.pi (a := 0) (b := Real.pi / 2)
    rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hrefl
    have hg_refl : (∫ u in (0 : ℝ)..Real.pi / 2, g (Real.pi - u)) =
        ∫ u in (0 : ℝ)..Real.pi / 2, g u :=
      intervalIntegral.integral_congr fun u _ ↦ by
        dsimp only [g]
        have hcos_per : Real.cos (2 * (k : ℝ) * (Real.pi - u)) = Real.cos (2 * (k : ℝ) * u) := by
          rw [show 2 * (k : ℝ) * (Real.pi - u) = -(2 * (k : ℝ) * u) + (k : ℝ) * (2 * Real.pi) by
            ring, Real.cos_add_nat_mul_two_pi, Real.cos_neg]
        rw [Real.sin_pi_sub, hcos_per]
    linarith
  rw [heven, hsub2, hf2u, hsym_pi]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp

/-! ### 2. Forward and Backward Euler Operators, Fractional Kernels $K_\pm^\alpha$, Semigroups -/

/-- Convolution kernel $\delta_{-1} - \delta_0 \in \ell^1(\mathbb{Z})$ of $\Delta$. -/
def fwdEulerKernel : ConvL1 := deltaMass (-1) - deltaMass 0

/-- Definitional unfolding of `fwdEulerKernel`. -/
theorem fwdEulerKernel_def : fwdEulerKernel = deltaMass (-1) - deltaMass 0 := (rfl)

/-- Convolution kernel $\delta_0 - \delta_1 \in \ell^1(\mathbb{Z})$ of $\nabla$. -/
def bwdEulerKernel : ConvL1 := deltaMass 0 - deltaMass 1

/-- Definitional unfolding of `bwdEulerKernel`. -/
theorem bwdEulerKernel_def : bwdEulerKernel = deltaMass 0 - deltaMass 1 := (rfl)

/-- Action of $\Delta$ on $\ell^p(\mathbb{Z})$: $(\Delta f)(n) = f(n + 1) - f(n)$. -/
@[grind =] theorem convOp_fwdEulerKernel_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : lpSeq p)
    (n : ℤ) : (convOp p fwdEulerKernel f) n = f (n + 1) - f n := by
  rw [fwdEulerKernel_def, map_sub, convOp_deltaMass, convOp_deltaMass]; simp [sub_neg_eq_add]

/-- Action of $-\Delta$ on $\ell^p(\mathbb{Z})$: $(-\Delta f)(n) = f(n) - f(n + 1)$. -/
@[grind =] theorem convOp_neg_fwdEulerKernel_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : lpSeq p)
    (n : ℤ) : (convOp p (-fwdEulerKernel) f) n = f n - f (n + 1) := by
  rw [map_neg, neg_apply, lp.coeFn_neg, Pi.neg_apply, convOp_fwdEulerKernel_apply, neg_sub]

/-- Action of $\nabla$ on $\ell^p(\mathbb{Z})$: $(\nabla f)(n) = f(n) - f(n - 1)$. -/
@[grind =] theorem convOp_bwdEulerKernel_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : lpSeq p)
    (n : ℤ) : (convOp p bwdEulerKernel f) n = f n - f (n - 1) := by
  rw [bwdEulerKernel_def, map_sub, convOp_deltaMass, convOp_deltaMass]; simp

/-- Action of $-\nabla$ on $\ell^p(\mathbb{Z})$: $(-\nabla f)(n) = f(n - 1) - f(n)$. -/
@[grind =] theorem convOp_neg_bwdEulerKernel_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : lpSeq p)
    (n : ℤ) : (convOp p (-bwdEulerKernel) f) n = f (n - 1) - f n := by
  rw [map_neg, neg_apply, lp.coeFn_neg, Pi.neg_apply, convOp_bwdEulerKernel_apply, neg_sub]

/-- Semigroup kernel of $e^{t \Delta}$ (`exp (t • fwdEulerKernel)`), supported on $\mathbb{Z}_-$. -/
theorem ofConv_exp_smul_fwdEulerKernel (t : ℝ) (n : ℤ) :
    (NormedSpace.exp (t • fwdEulerKernel)).ofConv (Multiplicative.ofAdd n) =
      if n ≤ 0 then Real.exp (-t) * t ^ (-n).toNat / ((-n).toNat ! : ℝ) else 0 := by
  let +nondep : NormedAlgebra ℚ ConvL1 := .restrictScalars ℚ ℝ ConvL1
  have hsplit : t • fwdEulerKernel = (-t) • (1 : ConvL1) + t • deltaMass (-1) := by
    rw [fwdEulerKernel_def, deltaMass_zero_eq_one, smul_sub, neg_smul, sub_eq_neg_add]
  rw [hsplit, NormedSpace.exp_add_of_commute (Commute.all _ _), NormedSpace.exp_real_smul_one,
    smul_mul_assoc, one_mul, DiscreteConvolution.MonoidLpOneAlgebra.ofConv_smul_apply,
    ofConv_exp_smul_deltaMass_neg_one]
  split_ifs <;> ring

/-- Semigroup kernel of $e^{t(-\nabla)}$ (`exp (t • (-bwdEulerKernel))`), supported on
$\mathbb{Z}_+$. -/
theorem ofConv_exp_smul_neg_bwdEulerKernel (t : ℝ) (n : ℤ) :
    (NormedSpace.exp (t • (-bwdEulerKernel))).ofConv (Multiplicative.ofAdd n) =
      if 0 ≤ n then Real.exp (-t) * t ^ n.toNat / (n.toNat ! : ℝ) else 0 := by
  let +nondep : NormedAlgebra ℚ ConvL1 := .restrictScalars ℚ ℝ ConvL1
  have hsplit : t • (-bwdEulerKernel) = (-t) • (1 : ConvL1) + t • deltaMass 1 := by
    rw [bwdEulerKernel_def, deltaMass_zero_eq_one, neg_sub, smul_sub, neg_smul, sub_eq_neg_add]
  rw [hsplit, NormedSpace.exp_add_of_commute (Commute.all _ _), NormedSpace.exp_real_smul_one,
    smul_mul_assoc, one_mul, DiscreteConvolution.MonoidLpOneAlgebra.ofConv_smul_apply,
    ofConv_exp_smul_deltaMass_one]
  split_ifs <;> ring

/-- Semigroup kernel of $e^{t(-\Delta)}$ (`exp (t • (-fwdEulerKernel))`). -/
theorem ofConv_exp_smul_neg_fwdEulerKernel (t : ℝ) (n : ℤ) :
    (NormedSpace.exp (t • (-fwdEulerKernel))).ofConv (Multiplicative.ofAdd n) =
      if n ≤ 0 then Real.exp t * (-t) ^ (-n).toNat / ((-n).toNat ! : ℝ) else 0 := by
  simpa only [smul_neg, ← neg_smul, neg_neg] using ofConv_exp_smul_fwdEulerKernel (-t) n

/-- Semigroup kernel of $e^{t \nabla}$ (`exp (t • bwdEulerKernel)`). -/
theorem ofConv_exp_smul_bwdEulerKernel (t : ℝ) (n : ℤ) :
    (NormedSpace.exp (t • bwdEulerKernel)).ofConv (Multiplicative.ofAdd n) =
      if 0 ≤ n then Real.exp t * (-t) ^ n.toNat / (n.toNat ! : ℝ) else 0 := by
  simpa only [neg_smul, smul_neg, neg_neg] using ofConv_exp_smul_neg_bwdEulerKernel (-t) n

/-- Semigroup action of $e^{t \Delta}$ on $\ell^p(\mathbb{Z})$. -/
theorem exp_convOp_fwdEulerKernel_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (t : ℝ) (f : lpSeq p) (n : ℤ) :
    (NormedSpace.exp (t • convOp p fwdEulerKernel) f) n =
      ∑' m : ℤ, (if n - m ≤ 0 then
        Real.exp (-t) * t ^ (-(n - m)).toNat / ((-(n - m)).toNat ! : ℝ) else 0) * f m := by
  rw [← convOp_exp, convOp_apply_eval]
  exact tsum_congr fun m ↦ by rw [ofConv_exp_smul_fwdEulerKernel]

/-- Semigroup action of $e^{t(-\nabla)}$ on $\ell^p(\mathbb{Z})$. -/
theorem exp_convOp_neg_bwdEulerKernel_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (t : ℝ) (f : lpSeq p)
    (n : ℤ) :
    (NormedSpace.exp (t • convOp p (-bwdEulerKernel)) f) n =
      ∑' m : ℤ, (if 0 ≤ n - m then
        Real.exp (-t) * t ^ (n - m).toNat / ((n - m).toNat ! : ℝ) else 0) * f m := by
  rw [← convOp_exp, convOp_apply_eval]
  exact tsum_congr fun m ↦ by rw [ofConv_exp_smul_neg_bwdEulerKernel]

/-- Coefficient $K_+^\alpha(n)$ of $\nabla^\alpha$ for $\alpha \in (0, 1)$, supported on
$\mathbb{Z}_+$. -/
def fracFwdEulerCoeff (α : ℝ) (n : ℤ) : ℝ :=
  if 0 ≤ n then (-1 : ℝ) ^ n * Real.Gamma (α + 1) / (Real.Gamma (α - n + 1) * Real.Gamma (n + 1))
  else 0

/-- Definitional unfolding of `fracFwdEulerCoeff`. -/
theorem fracFwdEulerCoeff_def (α : ℝ) (n : ℤ) :
    fracFwdEulerCoeff α n = if 0 ≤ n then
      (-1 : ℝ) ^ n * Real.Gamma (α + 1) / (Real.Gamma (α - n + 1) * Real.Gamma (n + 1))
    else 0 := (rfl)

/-- Coefficient $K_-^\alpha(n)$ of $(-\Delta)^\alpha$ for $\alpha \in (0, 1)$, supported on
$\mathbb{Z}_-$. -/
def fracBwdEulerCoeff (α : ℝ) (n : ℤ) : ℝ :=
  if n ≤ 0 then (-1 : ℝ) ^ n * Real.Gamma (α + 1) / (Real.Gamma (α + n + 1) * Real.Gamma (-n + 1))
  else 0

/-- Definitional unfolding of `fracBwdEulerCoeff`. -/
theorem fracBwdEulerCoeff_def (α : ℝ) (n : ℤ) :
    fracBwdEulerCoeff α n = if n ≤ 0 then
      (-1 : ℝ) ^ n * Real.Gamma (α + 1) / (Real.Gamma (α + n + 1) * Real.Gamma (-n + 1))
    else 0 := (rfl)

/-- Reflection identity $K_-^\alpha(n) = K_+^\alpha(-n)$. -/
@[simp] theorem fracBwdEulerCoeff_eq_fracFwdEulerCoeff_neg (α : ℝ) (n : ℤ) :
    fracBwdEulerCoeff α n = fracFwdEulerCoeff α (-n) := by
  rw [fracBwdEulerCoeff_def, fracFwdEulerCoeff_def]
  have hiff : (n ≤ 0) ↔ (0 ≤ -n) := by omega
  by_cases hn : n ≤ 0
  · rw [ite_eq_left hn, ite_eq_left (hiff.mp hn), neg_one_zpow_neg, Int.cast_neg, sub_neg_eq_add]
  · rw [ite_eq_right hn, ite_eq_right fun h ↦ hn (hiff.mpr h)]

private theorem fracFwdEulerCoeff_zero {α : ℝ} (hα0 : 0 < α) : fracFwdEulerCoeff α 0 = 1 := by
  rw [fracFwdEulerCoeff_def, ite_eq_left le_rfl]
  simp only [zpow_zero, one_mul, Int.cast_zero, sub_zero, zero_add, Real.Gamma_one, mul_one]
  exact div_self (Real.Gamma_pos_of_pos (by positivity)).ne'

private theorem fracFwdEulerCoeff_succ_nat {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) :
    fracFwdEulerCoeff α ((k + 1 : ℕ) : ℤ) =
      fracFwdEulerCoeff α (k : ℤ) * ((k : ℝ) - α) / ((k : ℝ) + 1) := by
  rw [fracFwdEulerCoeff_def, fracFwdEulerCoeff_def,
    ite_eq_left (Int.natCast_nonneg (k + 1)), ite_eq_left (Int.natCast_nonneg k),
    zpow_natCast, zpow_natCast, pow_succ]
  have hg1 : Real.Gamma ((((k + 1 : ℕ) : ℤ) : ℝ) + 1) =
      ((k : ℝ) + 1) * Real.Gamma (((k : ℤ) : ℝ) + 1) := by
    rw [show ((((k + 1 : ℕ) : ℤ) : ℝ) + 1) = ((k : ℝ) + 1) + 1 by push_cast; ring,
      Int.cast_natCast, Real.Gamma_add_one (by positivity)]
  have hg2 : Real.Gamma (α - ((k : ℤ) : ℝ) + 1) =
      (α - (k : ℝ)) * Real.Gamma (α - (((k + 1 : ℕ) : ℤ) : ℝ) + 1) := by
    rw [show α - ((k : ℤ) : ℝ) + 1 = (α - (k : ℝ)) + 1 by push_cast; ring,
      show α - (((k + 1 : ℕ) : ℤ) : ℝ) + 1 = α - (k : ℝ) by push_cast; ring,
      Real.Gamma_add_one (alpha_sub_nat_ne_zero hα0 hα1 k)]
  have hne1 : Real.Gamma (((k : ℤ) : ℝ) + 1) ≠ 0 := by
    simp only [Int.cast_natCast]; exact (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hne2 : Real.Gamma (α - (((k + 1 : ℕ) : ℤ) : ℝ) + 1) ≠ 0 := by
    rw [show α - (((k + 1 : ℕ) : ℤ) : ℝ) + 1 = α - (k : ℝ) by push_cast; ring]
    exact gamma_alpha_sub_nat_ne_zero hα0 hα1 k
  have hne3 : α - (k : ℝ) ≠ 0 := alpha_sub_nat_ne_zero hα0 hα1 k
  have hne4 : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [hg1, hg2]; field_simp; ring

private theorem fracFwdEulerCoeff_eq_multichoose {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) :
    fracFwdEulerCoeff α (k : ℤ) = Ring.multichoose (-α) k := by
  induction k with
  | zero => simp [fracFwdEulerCoeff_zero hα0]
  | succ k ih =>
    rw [fracFwdEulerCoeff_succ_nat hα0 hα1 k, ih]
    have h1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (-α) k
    have h2 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (-α) (k + 1)
    rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h1 h2
    rw [Nat.factorial_succ, Nat.cast_mul, ascPochhammer_succ_eval,
      show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring] at h2
    rw [div_eq_iff (by positivity : (k : ℝ) + 1 ≠ 0)]
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
    linear_combination -h2 + ((k : ℝ) - α) * h1

private theorem fracFwdEulerCoeff_nat_props {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (Summable fun k : ℕ ↦ |fracFwdEulerCoeff α (k : ℤ)|) ∧
      α * (∑' k : ℕ, fracFwdEulerCoeff α ((k + 1 : ℕ) : ℤ)) = -α * fracFwdEulerCoeff α 0 := by
  have hd0 : 0 < fracFwdEulerCoeff α 0 := by rw [fracFwdEulerCoeff_zero hα0]; exact zero_lt_one
  have hd_neg (k : ℕ) : fracFwdEulerCoeff α ((k + 1 : ℕ) : ℤ) < 0 := by
    induction k with
    | zero =>
      rw [fracFwdEulerCoeff_succ_nat hα0 hα1 0, Int.ofNat_zero, fracFwdEulerCoeff_zero hα0]
      simp only [Nat.cast_zero, zero_sub, zero_add, one_mul, div_one]; linarith
    | succ k ih =>
      rw [fracFwdEulerCoeff_succ_nat hα0 hα1 (k + 1)]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ih
        (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])) (by positivity)
  have hanti : Antitone fun k : ℕ ↦ |fracFwdEulerCoeff α ((k + 1 : ℕ) : ℤ)| :=
    antitone_nat_of_succ_le fun k ↦ by
      rw [fracFwdEulerCoeff_succ_nat hα0 hα1 (k + 1), abs_div, abs_mul]
      have hnum : 0 ≤ ((k + 1 : ℕ) : ℝ) - α := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hden : 0 < ((k + 1 : ℕ) : ℝ) + 1 := by positivity
      rw [abs_of_nonneg hnum, abs_of_pos hden, div_le_iff₀ hden]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  refine summable_and_tsum_of_alpha_telescope (d := fun k : ℕ ↦ fracFwdEulerCoeff α (k : ℤ))
    hα0 hα1 hα0 hd0 hd_neg hanti fun N ↦ ?_
  have hstep (k : ℕ) : α * fracFwdEulerCoeff α ((k + 1 : ℕ) : ℤ) =
      ((k : ℝ) - α) * fracFwdEulerCoeff α (k : ℤ) -
        (((k + 1 : ℕ) : ℝ) - α) * fracFwdEulerCoeff α ((k + 1 : ℕ) : ℤ) := by
    have hmul := (eq_div_iff (by positivity : (k : ℝ) + 1 ≠ 0)).mp
      (fracFwdEulerCoeff_succ_nat hα0 hα1 k)
    push_cast at hmul ⊢; linear_combination hmul
  rw [Finset.mul_sum, Finset.sum_congr rfl fun k _ ↦ hstep k,
    Finset.sum_range_sub' fun k : ℕ ↦ ((k : ℝ) - α) * fracFwdEulerCoeff α (k : ℤ)]
  simp only [Nat.cast_zero, zero_sub]

/-- Summability in $\ell^1(\mathbb{Z})$ of $K_+^\alpha$ for $\alpha \in (0, 1)$. -/
theorem memLp_fracFwdEulerCoeff {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Memℓp (fun m : Multiplicative ℤ ↦ fracFwdEulerCoeff α (Multiplicative.toAdd m)) 1 := by
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
  rw [← Multiplicative.ofAdd.summable_iff]; simp only [Function.comp_def, toAdd_ofAdd]
  refine (Int.ofNat_injective.summable_iff ?_).1 (fracFwdEulerCoeff_nat_props hα0 hα1).1
  intro n hn
  rw [fracFwdEulerCoeff_def, ite_eq_right fun h0 ↦ hn ⟨n.toNat, Int.toNat_of_nonneg h0⟩, abs_zero]

/-- Summability in $\ell^1(\mathbb{Z})$ of $K_-^\alpha$ for $\alpha \in (0, 1)$. -/
theorem memLp_fracBwdEulerCoeff {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Memℓp (fun m : Multiplicative ℤ ↦ fracBwdEulerCoeff α (Multiplicative.toAdd m)) 1 := by
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs,
    fracBwdEulerCoeff_eq_fracFwdEulerCoeff_neg]
  rw [← Multiplicative.ofAdd.summable_iff]; simp only [Function.comp_def, toAdd_ofAdd]
  have hmem := (memLp_fracFwdEulerCoeff hα0 hα1).summable one_pos
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] at hmem
  exact (Equiv.neg ℤ).summable_iff.2 (Multiplicative.ofAdd.summable_iff.2 hmem)

/-- The fractional forward Euler kernel $K_+^\alpha \in \ell^1(\mathbb{Z})$ for $\alpha \in (0, 1)$.
-/
def fracFwdEulerKernel (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) : ConvL1 :=
  DiscreteConvolution.MonoidLpOneAlgebra.toConv
    ⟨fun m ↦ fracFwdEulerCoeff α (Multiplicative.toAdd m), memLp_fracFwdEulerCoeff hα0 hα1⟩

/-- Coordinate evaluation of `fracFwdEulerKernel`. -/
@[simp, grind =] theorem ofConv_fracFwdEulerKernel {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (n : ℤ) :
    (fracFwdEulerKernel α hα0 hα1).ofConv (Multiplicative.ofAdd n) = fracFwdEulerCoeff α n := by rfl

/-- The fractional backward Euler kernel $K_-^\alpha \in \ell^1(\mathbb{Z})$ for
$\alpha \in (0, 1)$. -/
def fracBwdEulerKernel (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) : ConvL1 :=
  DiscreteConvolution.MonoidLpOneAlgebra.toConv
    ⟨fun m ↦ fracBwdEulerCoeff α (Multiplicative.toAdd m), memLp_fracBwdEulerCoeff hα0 hα1⟩

/-- Coordinate evaluation of `fracBwdEulerKernel`. -/
@[simp, grind =] theorem ofConv_fracBwdEulerKernel {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (n : ℤ) :
    (fracBwdEulerKernel α hα0 hα1).ofConv (Multiplicative.ofAdd n) = fracBwdEulerCoeff α n := by rfl

/-- Action of $\nabla^\alpha$ (`fracFwdEulerKernel`) on $\ell^p(\mathbb{Z})$. -/
theorem convOp_fracFwdEulerKernel_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (f : lpSeq p) (n : ℤ) :
    (convOp p (fracFwdEulerKernel α hα0 hα1) f) n =
      ∑' k : ℤ, fracFwdEulerCoeff α (n - k) * f k := by
  rw [convOp_apply_eval]; exact tsum_congr fun k ↦ by rw [ofConv_fracFwdEulerKernel]

/-- Action of $(-\Delta)^\alpha$ (`fracBwdEulerKernel`) on $\ell^p(\mathbb{Z})$. -/
theorem convOp_fracBwdEulerKernel_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (f : lpSeq p) (n : ℤ) :
    (convOp p (fracBwdEulerKernel α hα0 hα1) f) n =
      ∑' k : ℤ, fracBwdEulerCoeff α (n - k) * f k := by
  rw [convOp_apply_eval]; exact tsum_congr fun k ↦ by rw [ofConv_fracBwdEulerKernel]

/-- Zero total mass `∑' n : ℤ, fracFwdEulerCoeff α n = 0` for $\alpha \in (0, 1)$. -/
theorem tsum_fracFwdEulerCoeff_eq_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (∑' n : ℤ, fracFwdEulerCoeff α n) = 0 := by
  obtain ⟨hs, hts⟩ := fracFwdEulerCoeff_nat_props hα0 hα1
  have hzero_comb : α * ((∑' k : ℕ, fracFwdEulerCoeff α ((k + 1 : ℕ) : ℤ)) +
      fracFwdEulerCoeff α 0) = 0 := by linarith
  have hsum0 := (mul_eq_zero.mp hzero_comb).resolve_left hα0.ne'
  have htsum_nat : (∑' k : ℕ, fracFwdEulerCoeff α (k : ℤ)) = 0 := by
    rw [hs.of_abs.tsum_eq_zero_add, Nat.cast_zero]; linarith
  have hsupp : Function.support (fracFwdEulerCoeff α) ⊆ Set.range (fun k : ℕ ↦ (k : ℤ)) := by
    intro n hn; rw [Function.mem_support] at hn; by_contra hnr
    exact hn (by rw [fracFwdEulerCoeff_def,
      ite_eq_right fun h0 ↦ hnr ⟨n.toNat, Int.toNat_of_nonneg h0⟩])
  rw [← Int.ofNat_injective.tsum_eq hsupp]; exact htsum_nat

/-- Zero total mass `∑' n : ℤ, fracBwdEulerCoeff α n = 0` for $\alpha \in (0, 1)$. -/
theorem tsum_fracBwdEulerCoeff_eq_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (∑' n : ℤ, fracBwdEulerCoeff α n) = 0 := by
  simp_rw [fracBwdEulerCoeff_eq_fracFwdEulerCoeff_neg]
  exact ((Equiv.neg ℤ).tsum_eq (fracFwdEulerCoeff α)).trans (tsum_fracFwdEulerCoeff_eq_zero hα0 hα1)

private theorem tendsto_one_sub_mul_cexp_cpow {α : ℝ} (hα0 : 0 < α) (θ : ℝ) :
    Tendsto (fun r : ℝ ↦ (1 - (r : ℂ) * Complex.exp (θ * Complex.I)) ^ (α : ℂ))
      (𝓝 1) (𝓝 ((1 - Complex.exp (θ * Complex.I)) ^ (α : ℂ))) := by
  have hre : 0 ≤ (1 - Complex.exp (θ * Complex.I)).re ∨
      (1 - Complex.exp (θ * Complex.I)).im ≠ 0 := by
    left
    have heq : Complex.exp (θ * Complex.I) = Complex.exp (((θ : ℝ) : ℂ) * Complex.I) := rfl
    rw [heq, Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re]
    linarith [Real.cos_le_one θ]
  have hcpow := Complex.continuousAt_cpow_const_of_re_pos
    (z := 1 - Complex.exp (θ * Complex.I)) (w := (α : ℂ)) hre (by simpa using hα0)
  have hcont_in : Continuous (fun r : ℝ ↦ (1 : ℂ) - (r : ℂ) * Complex.exp (θ * Complex.I)) :=
    by fun_prop
  have hinner : Tendsto (fun r : ℝ ↦ (1 : ℂ) - (r : ℂ) * Complex.exp (θ * Complex.I))
      (𝓝 1) (𝓝 (1 - Complex.exp (θ * Complex.I))) := by
    simpa only [Complex.ofReal_one, one_mul] using hcont_in.continuousAt (x := (1 : ℝ)) |>.tendsto
  exact hcpow.tendsto.comp hinner

private theorem integral_one_sub_r_cexp_cpow {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hr0 : 0 < r) (hr1 : r < 1) (n : ℤ) :
    (2 * Real.pi)⁻¹ *
        (∫ θ in -Real.pi..Real.pi,
          (1 - (r : ℂ) * Complex.exp (θ * Complex.I)) ^ (α : ℂ) *
            Complex.exp (-((n : ℂ) * θ * Complex.I))).re =
      if 0 ≤ n then fracFwdEulerCoeff α n * r ^ n.toNat else 0 := by
  have hbound_sum := (fracFwdEulerCoeff_nat_props hα0 hα1).1
  have hterm_sum (θ : ℝ) : HasSum (fun k : ℕ ↦
        ((fracFwdEulerCoeff α (k : ℤ) * r ^ k : ℝ) : ℂ) *
          Complex.exp ((((k : ℤ) - n : ℤ) : ℂ) * θ * Complex.I))
      ((1 - (r : ℂ) * Complex.exp (θ * Complex.I)) ^ (α : ℂ) *
        Complex.exp (-((n : ℂ) * θ * Complex.I))) := by
    have hnorm : ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
        Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr1
    have hbin := TauCeti.hasSum_multichoose_mul_geometric_complex_of_norm_lt_one
      (r := (-(α : ℂ))) hnorm
    rw [one_div, Complex.cpow_neg, inv_inv] at hbin
    refine (hbin.mul_right (Complex.exp (-((n : ℂ) * θ * Complex.I)))).congr_fun fun k ↦ ?_
    have hmc : Ring.multichoose (-(α : ℂ)) k = (fracFwdEulerCoeff α (k : ℤ) : ℂ) := by
      rw [fracFwdEulerCoeff_eq_multichoose hα0 hα1 k]
      change Ring.multichoose (-(Complex.ofRealHom α)) k =
        Complex.ofRealHom (Ring.multichoose (-α) k)
      rw [← map_neg, Ring.map_multichoose]
    rw [hmc, mul_pow, ← Complex.exp_nat_mul]
    have hcoeff : ((fracFwdEulerCoeff α (k : ℤ) * r ^ k : ℝ) : ℂ) =
        (fracFwdEulerCoeff α (k : ℤ) : ℂ) * (r : ℂ) ^ k := by push_cast; rfl
    rw [hcoeff]
    calc (fracFwdEulerCoeff α (k : ℤ) : ℂ) * (r : ℂ) ^ k *
            Complex.exp ((((k : ℤ) - n : ℤ) : ℂ) * θ * Complex.I)
        = (fracFwdEulerCoeff α (k : ℤ) : ℂ) * ((r : ℂ) ^ k *
            Complex.exp ((k : ℂ) * (θ * Complex.I) + (-((n : ℂ) * θ * Complex.I)))) := by
          rw [mul_assoc]; congr 3; push_cast; ring
      _ = (fracFwdEulerCoeff α (k : ℤ) : ℂ) * ((r : ℂ) ^ k *
            (Complex.exp ((k : ℂ) * (θ * Complex.I)) *
              Complex.exp (-((n : ℂ) * θ * Complex.I)))) := by rw [Complex.exp_add]
      _ = (fracFwdEulerCoeff α (k : ℤ) : ℂ) * ((r : ℂ) ^ k *
            Complex.exp ((k : ℂ) * (θ * Complex.I))) *
            Complex.exp (-((n : ℂ) * θ * Complex.I)) := by ring
  have key := intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun (k : ℕ) (θ : ℝ) ↦ ((fracFwdEulerCoeff α (k : ℤ) * r ^ k : ℝ) : ℂ) *
      Complex.exp ((((k : ℤ) - n : ℤ) : ℂ) * θ * Complex.I))
    (f := fun θ : ℝ ↦ (1 - (r : ℂ) * Complex.exp (θ * Complex.I)) ^ (α : ℂ) *
      Complex.exp (-((n : ℂ) * θ * Complex.I)))
    (μ := volume) (a := -Real.pi) (b := Real.pi)
    (fun (k : ℕ) _ ↦ |fracFwdEulerCoeff α (k : ℤ)|)
    (fun (k : ℕ) ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
    (fun (k : ℕ) ↦ ae_of_all _ fun θ _ ↦ by
      have hexp1 : ‖Complex.exp ((((k : ℤ) - n : ℤ) : ℂ) * θ * Complex.I)‖ = 1 := by
        simpa [mul_assoc] using Complex.norm_exp_ofReal_mul_I ((((k : ℤ) - n : ℤ) : ℝ) * θ)
      rw [norm_mul, hexp1, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow,
        abs_of_pos hr0]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hr0.le hr1.le))
    (ae_of_all _ fun _ _ ↦ hbound_sum) intervalIntegrable_const (ae_of_all _ fun θ _ ↦ hterm_sum θ)
  have hint_eval (k : ℕ) : (∫ θ in -Real.pi..Real.pi,
        ((fracFwdEulerCoeff α (k : ℤ) * r ^ k : ℝ) : ℂ) *
          Complex.exp ((((k : ℤ) - n : ℤ) : ℂ) * θ * Complex.I)) =
      if (k : ℤ) = n then ((2 * Real.pi * (fracFwdEulerCoeff α (k : ℤ) * r ^ k) : ℝ) : ℂ)
      else 0 := by
    rw [intervalIntegral.integral_const_mul, TauCeti.integral_cexp_intCast_mul_mul_I ((k : ℤ) - n)]
    by_cases hkn : (k : ℤ) = n
    · subst hkn; simp [mul_comm, mul_left_comm]
    · rw [ite_eq_right (sub_ne_zero.mpr hkn), ite_eq_right hkn, mul_zero]
  rw [(key.congr_fun fun k ↦ (hint_eval k).symm).tsum_eq.symm]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  by_cases hn : 0 ≤ n
  · rw [ite_eq_left hn, tsum_eq_single n.toNat]
    · have hkn : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn
      rw [ite_eq_left hkn, hkn, Complex.ofReal_re]; field_simp
    · intro k hk; exact ite_eq_right fun hkn ↦ hk (by omega)
  · rw [ite_eq_right hn]
    have hz : (∑' k : ℕ, if (k : ℤ) = n then
        ((2 * Real.pi * (fracFwdEulerCoeff α (k : ℤ) * r ^ k) : ℝ) : ℂ) else 0) = 0 :=
      (tsum_congr fun k ↦ ite_eq_right fun hkn ↦ hn (by omega)).trans tsum_zero
    rw [hz, Complex.zero_re, mul_zero]

/-- Exact Fourier integral representation of $K_+^\alpha(n)$ for $\alpha \in (0, 1)$:
`fracFwdEulerCoeff α n = (2π)⁻¹ * Re ∫_{-π}^π (1 - e^{i θ})^α e^{-i n θ} dθ`. -/
theorem fracFwdEulerCoeff_eq_fourier_integral {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (n : ℤ) :
    fracFwdEulerCoeff α n =
      (2 * Real.pi)⁻¹ *
        (∫ θ in -Real.pi..Real.pi,
          (1 - Complex.exp (θ * Complex.I)) ^ (α : ℂ) *
            Complex.exp (-((n : ℂ) * θ * Complex.I))).re := by
  have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
  have hmeas : ∀ᶠ r : ℝ in 𝓝[<] 1, AEStronglyMeasurable
      (fun θ : ℝ ↦ (1 - (r : ℂ) * Complex.exp (θ * Complex.I)) ^ (α : ℂ) *
        Complex.exp (-((n : ℂ) * θ * Complex.I)))
      (volume.restrict (uIoc (-Real.pi) Real.pi)) := by
    filter_upwards [hIoo] with r hr
    have hcont : Continuous (fun θ : ℝ ↦
        ((1 : ℂ) - (r : ℂ) * Complex.exp (θ * Complex.I)) ^ (α : ℂ) *
          Complex.exp (-((n : ℂ) * θ * Complex.I))) := by
      refine (Continuous.cpow (by fun_prop) continuous_const fun θ ↦
        Complex.mem_slitPlane_iff.mpr (Or.inl ?_)).mul (by fun_prop)
      have heq : Complex.exp (θ * Complex.I) = Complex.exp (((θ : ℝ) : ℂ) * Complex.I) := rfl
      rw [heq, Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      nlinarith [Real.cos_le_one θ, hr.1, hr.2]
    exact hcont.aestronglyMeasurable
  have hbound : ∀ᶠ r : ℝ in 𝓝[<] 1, ∀ᵐ θ : ℝ ∂volume, θ ∈ uIoc (-Real.pi) Real.pi →
      ‖(1 - (r : ℂ) * Complex.exp (θ * Complex.I)) ^ (α : ℂ) *
        Complex.exp (-((n : ℂ) * θ * Complex.I))‖ ≤ (2 : ℝ) ^ α := by
    filter_upwards [hIoo] with r hr; refine ae_of_all _ fun θ _ ↦ ?_
    have hexp1 : ‖Complex.exp (-((n : ℂ) * θ * Complex.I))‖ = 1 := by
      simpa [mul_assoc] using Complex.norm_exp_ofReal_mul_I (-(n : ℝ) * θ)
    have h1r : ‖(1 : ℂ) - (r : ℂ) * Complex.exp (θ * Complex.I)‖ ≤ 2 := by
      calc ‖(1 : ℂ) - (r : ℂ) * Complex.exp (θ * Complex.I)‖
          ≤ ‖(1 : ℂ)‖ + ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ := norm_sub_le _ _
        _ = 1 + r := by rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hr.1, Complex.norm_exp_ofReal_mul_I, mul_one]
        _ ≤ 2 := by linarith [hr.2]
    rw [norm_mul, hexp1, mul_one, Complex.norm_cpow_real]
    exact Real.rpow_le_rpow (norm_nonneg _) h1r hα0.le
  have hlim_int := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ : ℝ ↦ (2 : ℝ) ^ α) hmeas hbound intervalIntegrable_const
    (ae_of_all _ fun θ _ ↦ ((tendsto_one_sub_mul_cexp_cpow hα0 θ).mono_left nhdsWithin_le_nhds).mul
      tendsto_const_nhds)
  have hlim_lhs := (Complex.continuous_re.continuousAt.tendsto.comp hlim_int).const_mul
    (2 * Real.pi)⁻¹
  have hlim_rhs : Tendsto (fun r : ℝ ↦ if 0 ≤ n then fracFwdEulerCoeff α n * r ^ n.toNat else 0)
      (𝓝[<] 1) (𝓝 (fracFwdEulerCoeff α n)) := by
    by_cases hn : 0 ≤ n
    · simp only [ite_eq_left hn]
      have hp : Tendsto (fun r : ℝ ↦ fracFwdEulerCoeff α n * r ^ n.toNat) (𝓝 1)
          (𝓝 (fracFwdEulerCoeff α n * 1 ^ n.toNat)) :=
        (continuous_const.mul (continuous_pow n.toNat)).continuousAt.tendsto
      rw [one_pow, mul_one] at hp; exact hp.mono_left nhdsWithin_le_nhds
    · simp only [ite_eq_right hn, show fracFwdEulerCoeff α n = 0 by
        rw [fracFwdEulerCoeff_def, ite_eq_right hn]]
      exact tendsto_const_nhds
  have hev : (fun r : ℝ ↦ (2 * Real.pi)⁻¹ *
        (∫ θ in -Real.pi..Real.pi, (1 - (r : ℂ) * Complex.exp (θ * Complex.I)) ^ (α : ℂ) *
          Complex.exp (-((n : ℂ) * θ * Complex.I))).re) =ᶠ[𝓝[<] 1]
      fun r : ℝ ↦ if 0 ≤ n then fracFwdEulerCoeff α n * r ^ n.toNat else 0 := by
    filter_upwards [hIoo] with r hr; exact integral_one_sub_r_cexp_cpow hα0 hα1 hr.1 hr.2 n
  exact tendsto_nhds_unique hlim_rhs (hlim_lhs.congr' hev)

/-- Exact Fourier integral representation of $K_-^\alpha(n)$ for $\alpha \in (0, 1)$:
`fracBwdEulerCoeff α n = (2π)⁻¹ * Re ∫_{-π}^π (1 - e^{-i θ})^α e^{-i n θ} dθ`. -/
theorem fracBwdEulerCoeff_eq_fourier_integral {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (n : ℤ) :
    fracBwdEulerCoeff α n =
      (2 * Real.pi)⁻¹ *
        (∫ θ in -Real.pi..Real.pi,
          (1 - Complex.exp (-(θ * Complex.I))) ^ (α : ℂ) *
            Complex.exp (-((n : ℂ) * θ * Complex.I))).re := by
  rw [fracBwdEulerCoeff_eq_fracFwdEulerCoeff_neg,
    fracFwdEulerCoeff_eq_fourier_integral hα0 hα1 (-n)]
  congr 2
  have h := intervalIntegral.integral_comp_neg
    (fun θ : ℝ ↦ (1 - Complex.exp (-(θ * Complex.I))) ^ (α : ℂ) *
      Complex.exp (-((n : ℂ) * θ * Complex.I))) (a := -Real.pi) (b := Real.pi)
  rw [neg_neg] at h; rw [← h]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [Complex.ofReal_neg, Int.cast_neg]; ring_nf

end Papers.arxiv_2207_14110
