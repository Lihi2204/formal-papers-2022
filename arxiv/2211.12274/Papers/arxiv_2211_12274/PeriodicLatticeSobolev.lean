module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Cazeaux, Drake Clark, Rebecca Engelke,
   Philip Kim, Mitchell Luskin, "Relaxation and domain wall structure of bilayer moire systems",
   arXiv:2211.12274 (v2), https://arxiv.org/abs/2211.12274. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12274.Geometry
public import Papers.arxiv_2211_12274.BilayerEnergy
public import PaperLib.Analysis.Fourier.PeriodicSobolev.Basic
public import PaperLib.Analysis.Fourier.PeriodicSobolev.Operators
public import PaperLib.Analysis.Fourier.PeriodicSobolev.Gradient
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Periodic Lattice Sobolev Spaces, Null-Lagrangian Identity, and Korn--Poincaré Inequality

Periodic Sobolev framework on $\Gamma_0 = \mathbb{R}^2 / A_0 \mathbb{Z}^2$ from Section 4.1
of Cazeaux, Clark, Engelke, Kim, and Luskin (`arXiv:2211.12274v2`), under standard Lean axioms.

## Main declarations

* `periodicPartialDeriv`, `torusCosCoeff_periodicPartialDeriv`,
  `torusSinCoeff_periodicPartialDeriv`, `sum_norm_sq_periodicPartialDeriv_eq`,
  `inner_periodicPartialDeriv_eq_neg`, `inner_periodicPartialDeriv_comm`: weak spatial derivatives
  on `UnitAddTorus.PeriodicSobolev 2 1 1` via `UnitAddTorus.periodicPartialDerivL2`.
* `PeriodicVecH1`, `PeriodicVecZeroMeanH1`, `latticeGradEntry`, `latticeDiv`,
  `latticeStrainEntry`, `latticeIntralayerEnergy`, `latticeH1NormSq`, `latticeH1Norm`:
  vector periodic Sobolev space $W^{1,2}_{\mathrm{per}}(\Gamma_0; \mathbb{R}^2)$, mean-zero
  subspace $W^{1,2}_0(\Gamma_0)$, weak operators, and intralayer elastic energy.
* `lattice_null_lagrangian`, `two_mul_latticeIntralayerEnergy_eq`, `frobNormSq`,
  `kornPoincareConst`, `lattice_korn_poincare`, `exists_norm_sq_equiv_latticeH1NormSq`,
  `exists_norm_equiv_latticeH1Norm`, `exists_coercive_latticeIntralayerEnergy`,
  `exists_nontrivial_periodicVecZeroMeanH1_witness`: null-Lagrangian identity, Lattice
  Korn--Poincaré inequality on $W^{1,2}_0(\Gamma_0)$, norm equivalence, and coercivity.
* `periodicVecH1OfPeriodic`, `latticeGradEntry_periodicVecH1OfPeriodic_ae`,
  `periodicVecH1OfPeriodic_mem_zeroMeanH1`, `latticeIntralayerEnergy_periodicVecH1OfPeriodic`,
  `exists_periodicVecH1_pullback`: $C^1$ $A_0$-periodic pullback matching weak Jacobians a.e.
  and intralayer elastic energy.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_12274

open MeasureTheory
open scoped InnerProductSpace

/-! ### 1. Real Weak Partial Derivatives on `UnitAddTorus.PeriodicSobolev 2 1 1` -/

section WeakPartialDerivatives

/-- Weak spatial partial derivative $\partial_i : H^1_{\mathrm{per}}([0, 1]^2) \to
L^2([0, 1]^2)$ for $i \in \{0, 1\}$, defined via `UnitAddTorus.periodicPartialDerivL2`. -/
abbrev periodicPartialDeriv (i : Fin 2) :
    UnitAddTorus.PeriodicSobolev 2 1 1 →L[ℝ]
      MeasureTheory.Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1) :=
  UnitAddTorus.periodicPartialDerivL2 2 1 i

/-- Cosine Fourier coefficient of `periodicPartialDeriv i u`. -/
theorem torusCosCoeff_periodicPartialDeriv (i : Fin 2)
    (u : UnitAddTorus.PeriodicSobolev 2 1 1) (k : Fin 2 → ℤ) :
    UnitAddTorus.torusCosCoeff (periodicPartialDeriv i u) k =
      -(2 * Real.pi * (k i : ℝ)) * UnitAddTorus.torusSinCoeff u.val k := by
  simpa only [periodicPartialDeriv, div_one, neg_mul] using
    UnitAddTorus.torusCosCoeff_periodicPartialDerivL2 i u k

/-- Sine Fourier coefficient of `periodicPartialDeriv i u`. -/
theorem torusSinCoeff_periodicPartialDeriv (i : Fin 2)
    (u : UnitAddTorus.PeriodicSobolev 2 1 1) (k : Fin 2 → ℤ) :
    UnitAddTorus.torusSinCoeff (periodicPartialDeriv i u) k =
      (2 * Real.pi * (k i : ℝ)) * UnitAddTorus.torusCosCoeff u.val k := by
  simpa only [periodicPartialDeriv, div_one] using
    UnitAddTorus.torusSinCoeff_periodicPartialDerivL2 i u k

/-- Sum of squared $L^2$-norms of the two weak partial derivatives equals the spectral
Dirichlet gradient energy `UnitAddTorus.periodicGradEnergy 2 1 u`. -/
theorem sum_norm_sq_periodicPartialDeriv_eq (u : UnitAddTorus.PeriodicSobolev 2 1 1) :
    ‖periodicPartialDeriv 0 u‖ ^ 2 + ‖periodicPartialDeriv 1 u‖ ^ 2 =
      UnitAddTorus.periodicGradEnergy 2 1 u := by
  simpa only [periodicPartialDeriv, Fin.sum_univ_two] using
    UnitAddTorus.sum_norm_sq_periodicPartialDerivL2_eq_periodicGradEnergy u

/-- Integration by parts for weak partial derivatives on the unit 2-torus. -/
theorem inner_periodicPartialDeriv_eq_neg (i : Fin 2)
    (u v : UnitAddTorus.PeriodicSobolev 2 1 1) :
    ⟪periodicPartialDeriv i u, v.val⟫_ℝ = -⟪u.val, periodicPartialDeriv i v⟫_ℝ := by
  simpa only [periodicPartialDeriv, UnitAddTorus.PeriodicSobolev.toL2_apply] using
    UnitAddTorus.inner_periodicPartialDerivL2_eq_neg i u v

/-- Mixed partial symmetry (torus null-Lagrangian identity) on `PeriodicSobolev 2 1 1`. -/
theorem inner_periodicPartialDeriv_comm (u v : UnitAddTorus.PeriodicSobolev 2 1 1) :
    ⟪periodicPartialDeriv 0 u, periodicPartialDeriv 1 v⟫_ℝ =
      ⟪periodicPartialDeriv 1 u, periodicPartialDeriv 0 v⟫_ℝ := by
  have h1 := UnitAddTorus.hasSum_inner_periodicBoxMeasure zero_lt_one
    (periodicPartialDeriv 0 u) (periodicPartialDeriv 1 v)
  have h2 := UnitAddTorus.hasSum_inner_periodicBoxMeasure zero_lt_one
    (periodicPartialDeriv 1 u) (periodicPartialDeriv 0 v)
  refine (h1.congr_fun fun k ↦ ?_).unique h2
  simp only [torusCosCoeff_periodicPartialDeriv, torusSinCoeff_periodicPartialDeriv]
  ring

end WeakPartialDerivatives

/-! ### 2. Periodic Vector Sobolev Space `PeriodicVecH1` and Mean-Zero Subspace -/

section VectorSobolevSpace

/-- Vector-valued periodic Sobolev Hilbert space $W^{1,2}_{\mathrm{per}}(\Gamma_0; \mathbb{R}^2)$
identified via pull-back to $[0, 1]^2$ as the $L^2$-product of two copies of
`UnitAddTorus.PeriodicSobolev 2 1 1`. -/
abbrev PeriodicVecH1 : Type :=
  WithLp 2 (UnitAddTorus.PeriodicSobolev 2 1 1 × UnitAddTorus.PeriodicSobolev 2 1 1)

/-- Closed mean-zero subspace $W^{1,2}_0(\Gamma_0)$ of periodic vector displacements in
`PeriodicVecH1` whose components both have vanishing spatial mean. -/
def PeriodicVecZeroMeanH1 : Submodule ℝ PeriodicVecH1 where
  carrier := {u | UnitAddTorus.IsPeriodicZeroMean u.fst.val ∧
    UnitAddTorus.IsPeriodicZeroMean u.snd.val}
  zero_mem' := ⟨UnitAddTorus.isPeriodicZeroMean_zero zero_lt_one,
    UnitAddTorus.isPeriodicZeroMean_zero zero_lt_one⟩
  add_mem' hu hv := ⟨hu.1.add zero_lt_one hv.1, hu.2.add zero_lt_one hv.2⟩
  smul_mem' c _ hu := ⟨hu.1.smul zero_lt_one c, hu.2.smul zero_lt_one c⟩

/-- Membership characterization for `PeriodicVecZeroMeanH1`. -/
@[simp]
theorem mem_periodicVecZeroMeanH1_iff (u : PeriodicVecH1) :
    u ∈ PeriodicVecZeroMeanH1 ↔
      UnitAddTorus.IsPeriodicZeroMean u.fst.val ∧
        UnitAddTorus.IsPeriodicZeroMean u.snd.val :=
  Iff.rfl

/-- `PeriodicVecZeroMeanH1` is a closed subset of `PeriodicVecH1`. -/
theorem isClosed_periodicVecZeroMeanH1 :
    IsClosed (PeriodicVecZeroMeanH1 : Set PeriodicVecH1) := by
  let cCLM := UnitAddTorus.PeriodicSobolev.cosCoeffCLM (d := 2) (L := 1) (m := 1) 0
  let L0 := cCLM.comp (WithLp.fstL 2 ℝ (UnitAddTorus.PeriodicSobolev 2 1 1)
    (UnitAddTorus.PeriodicSobolev 2 1 1))
  let L1 := cCLM.comp (WithLp.sndL 2 ℝ (UnitAddTorus.PeriodicSobolev 2 1 1) _)
  have heq : (PeriodicVecZeroMeanH1 : Set PeriodicVecH1) = (L0 ⁻¹' {0}) ∩ (L1 ⁻¹' {0}) := by
    ext u
    simp [UnitAddTorus.isPeriodicZeroMean_iff, L0, L1, cCLM]
  rw [heq]
  exact (isClosed_singleton.preimage L0.continuous).inter
    (isClosed_singleton.preimage L1.continuous)

/-- `PeriodicVecZeroMeanH1` is a complete real Hilbert space. -/
instance instCompleteSpacePeriodicVecZeroMeanH1 : CompleteSpace PeriodicVecZeroMeanH1 :=
  isClosed_periodicVecZeroMeanH1.completeSpace_coe

/-- Spatial weak Jacobian entry $(\nabla_x u)_{ij} = \sum_{m=0}^1 (A_0^{-1})_{mj} \partial_m u_i$
for `u : PeriodicVecH1` on $\Gamma_0 = \mathbb{R}^2 / A_0 \mathbb{Z}^2$. -/
@[expose] def latticeGradEntry (A₀ : Matrix (Fin 2) (Fin 2) ℝ) (u : PeriodicVecH1) (i j : Fin 2) :
    MeasureTheory.Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1) :=
  ∑ m : Fin 2, A₀⁻¹ m j • periodicPartialDeriv m (if i = 0 then u.fst else u.snd)

/-- Definitional unfolding of `latticeGradEntry`. -/
theorem latticeGradEntry_def (A₀ : Matrix (Fin 2) (Fin 2) ℝ) (u : PeriodicVecH1)
    (i j : Fin 2) :
    latticeGradEntry A₀ u i j =
      ∑ m : Fin 2, A₀⁻¹ m j • periodicPartialDeriv m (if i = 0 then u.fst else u.snd) :=
  rfl

/-- Additivity of `latticeGradEntry` in `u`. -/
theorem latticeGradEntry_add (A₀ : Matrix (Fin 2) (Fin 2) ℝ) (u v : PeriodicVecH1)
    (i j : Fin 2) :
    latticeGradEntry A₀ (u + v) i j =
      latticeGradEntry A₀ u i j + latticeGradEntry A₀ v i j := by
  simp only [latticeGradEntry_def, ← Finset.sum_add_distrib, ← smul_add]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  fin_cases i <;> simp [map_add]

/-- Real homogeneity of `latticeGradEntry` in `u`. -/
theorem latticeGradEntry_smul (A₀ : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) (u : PeriodicVecH1)
    (i j : Fin 2) :
    latticeGradEntry A₀ (c • u) i j = c • latticeGradEntry A₀ u i j := by
  simp only [latticeGradEntry_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  fin_cases i <;> simp [map_smul, smul_comm c]

/-- Spatial weak divergence $\mathrm{div}\, u = (\nabla_x u)_{00} + (\nabla_x u)_{11}$ on
$\Gamma_0 = \mathbb{R}^2 / A_0 \mathbb{Z}^2$. -/
@[expose] def latticeDiv (A₀ : Matrix (Fin 2) (Fin 2) ℝ) (u : PeriodicVecH1) :
    MeasureTheory.Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1) :=
  latticeGradEntry A₀ u 0 0 + latticeGradEntry A₀ u 1 1

/-- Definitional unfolding of `latticeDiv`. -/
theorem latticeDiv_def (A₀ : Matrix (Fin 2) (Fin 2) ℝ) (u : PeriodicVecH1) :
    latticeDiv A₀ u = latticeGradEntry A₀ u 0 0 + latticeGradEntry A₀ u 1 1 :=
  rfl

/-- Symmetric linearized strain entry
$\varepsilon_{ij}(u) = \frac{1}{2}\bigl((\nabla_x u)_{ij} + (\nabla_x u)_{ji}\bigr)$
on $\Gamma_0 = \mathbb{R}^2 / A_0 \mathbb{Z}^2$. -/
@[expose] def latticeStrainEntry (A₀ : Matrix (Fin 2) (Fin 2) ℝ) (u : PeriodicVecH1) (i j : Fin 2) :
    MeasureTheory.Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1) :=
  (1 / 2 : ℝ) • (latticeGradEntry A₀ u i j + latticeGradEntry A₀ u j i)

/-- Definitional unfolding of `latticeStrainEntry`. -/
theorem latticeStrainEntry_def (A₀ : Matrix (Fin 2) (Fin 2) ℝ) (u : PeriodicVecH1)
    (i j : Fin 2) :
    latticeStrainEntry A₀ u i j =
      (1 / 2 : ℝ) • (latticeGradEntry A₀ u i j + latticeGradEntry A₀ u j i) :=
  rfl

/-- Symmetry of the linearized strain tensor: $\varepsilon_{ij}(u) = \varepsilon_{ji}(u)$. -/
theorem latticeStrainEntry_symm (A₀ : Matrix (Fin 2) (Fin 2) ℝ) (u : PeriodicVecH1)
    (i j : Fin 2) :
    latticeStrainEntry A₀ u i j = latticeStrainEntry A₀ u j i := by
  rw [latticeStrainEntry_def, latticeStrainEntry_def, add_comm]

/-- Intralayer isotropic linear elastic energy on $\Gamma_0 = \mathbb{R}^2 / A_0 \mathbb{Z}^2$. -/
@[expose] def latticeIntralayerEnergy (A₀ : Matrix (Fin 2) (Fin 2) ℝ) (lam mu : ℝ)
    (u : PeriodicVecH1) : ℝ :=
  |A₀.det| * ((lam / 2) * ‖latticeDiv A₀ u‖ ^ 2 +
    mu * ∑ i : Fin 2, ∑ j : Fin 2, ‖latticeStrainEntry A₀ u i j‖ ^ 2)

/-- Definitional unfolding of `latticeIntralayerEnergy`. -/
theorem latticeIntralayerEnergy_def (A₀ : Matrix (Fin 2) (Fin 2) ℝ) (lam mu : ℝ)
    (u : PeriodicVecH1) :
    latticeIntralayerEnergy A₀ lam mu u =
      |A₀.det| * ((lam / 2) * ‖latticeDiv A₀ u‖ ^ 2 +
        mu * ∑ i : Fin 2, ∑ j : Fin 2, ‖latticeStrainEntry A₀ u i j‖ ^ 2) :=
  rfl

/-- Squared $W^{1,2}(\Gamma_0)$ Sobolev norm on `PeriodicVecH1`. -/
@[expose] def latticeH1NormSq (A₀ : Matrix (Fin 2) (Fin 2) ℝ) (u : PeriodicVecH1) : ℝ :=
  |A₀.det| * (‖u.fst.val‖ ^ 2 + ‖u.snd.val‖ ^ 2 +
    ∑ i : Fin 2, ∑ j : Fin 2, ‖latticeGradEntry A₀ u i j‖ ^ 2)

/-- Definitional unfolding of `latticeH1NormSq`. -/
theorem latticeH1NormSq_def (A₀ : Matrix (Fin 2) (Fin 2) ℝ) (u : PeriodicVecH1) :
    latticeH1NormSq A₀ u =
      |A₀.det| * (‖u.fst.val‖ ^ 2 + ‖u.snd.val‖ ^ 2 +
        ∑ i : Fin 2, ∑ j : Fin 2, ‖latticeGradEntry A₀ u i j‖ ^ 2) :=
  rfl

/-- Nonnegativity of `latticeH1NormSq`. -/
theorem latticeH1NormSq_nonneg (A₀ : Matrix (Fin 2) (Fin 2) ℝ) (u : PeriodicVecH1) :
    0 ≤ latticeH1NormSq A₀ u := by
  rw [latticeH1NormSq_def]; positivity

/-- $W^{1,2}(\Gamma_0)$ Sobolev norm $\|u\|_{1,2} = \sqrt{\|u\|_{1,2}^2}$. -/
@[expose] def latticeH1Norm (A₀ : Matrix (Fin 2) (Fin 2) ℝ) (u : PeriodicVecH1) : ℝ :=
  Real.sqrt (latticeH1NormSq A₀ u)

/-- Definitional unfolding of `latticeH1Norm`. -/
theorem latticeH1Norm_def (A₀ : Matrix (Fin 2) (Fin 2) ℝ) (u : PeriodicVecH1) :
    latticeH1Norm A₀ u = Real.sqrt (latticeH1NormSq A₀ u) :=
  rfl

/-- Nonnegativity of `latticeH1Norm`. -/
theorem latticeH1Norm_nonneg (A₀ : Matrix (Fin 2) (Fin 2) ℝ) (u : PeriodicVecH1) :
    0 ≤ latticeH1Norm A₀ u :=
  Real.sqrt_nonneg _

end VectorSobolevSpace

/-! ### 3. Null-Lagrangian Identity and Lattice Korn--Poincaré Inequality -/

section KornPoincare

private lemma inner_latticeGradEntry_eq (A₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (u v : PeriodicVecH1) (i₁ j₁ i₂ j₂ : Fin 2) :
    ⟪latticeGradEntry A₀ u i₁ j₁, latticeGradEntry A₀ v i₂ j₂⟫_ℝ =
      let u_i := if i₁ = 0 then u.fst else u.snd
      let v_i := if i₂ = 0 then v.fst else v.snd
      (A₀⁻¹ 0 j₁ * A₀⁻¹ 0 j₂) * ⟪periodicPartialDeriv 0 u_i, periodicPartialDeriv 0 v_i⟫_ℝ +
      (A₀⁻¹ 0 j₁ * A₀⁻¹ 1 j₂) * ⟪periodicPartialDeriv 0 u_i, periodicPartialDeriv 1 v_i⟫_ℝ +
      (A₀⁻¹ 1 j₁ * A₀⁻¹ 0 j₂) * ⟪periodicPartialDeriv 1 u_i, periodicPartialDeriv 0 v_i⟫_ℝ +
      (A₀⁻¹ 1 j₁ * A₀⁻¹ 1 j₂) * ⟪periodicPartialDeriv 1 u_i, periodicPartialDeriv 1 v_i⟫_ℝ := by
  simp only [latticeGradEntry_def, Fin.sum_univ_two, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, conj_trivial]
  ring

/-- **Periodic null-Lagrangian identity**:
$\int_{\Gamma_0} \bigl((\nabla_x u)_{00} (\nabla_x u)_{11}
- (\nabla_x u)_{01} (\nabla_x u)_{10}\bigr) \, dx = 0$. -/
theorem lattice_null_lagrangian (A₀ : Matrix (Fin 2) (Fin 2) ℝ) (u : PeriodicVecH1) :
    ⟪latticeGradEntry A₀ u 0 0, latticeGradEntry A₀ u 1 1⟫_ℝ -
      ⟪latticeGradEntry A₀ u 0 1, latticeGradEntry A₀ u 1 0⟫_ℝ = 0 := by
  rw [inner_latticeGradEntry_eq, inner_latticeGradEntry_eq]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
  rw [inner_periodicPartialDeriv_comm u.fst u.snd]
  ring

/-- Exact identity relating $2 \mathcal{E}^0_{\mathrm{intra}}[u]$ to the $L^2$-norms of
$\mathrm{div}\, u$ and the full weak Jacobian $\nabla_x u$ via the null-Lagrangian identity. -/
theorem two_mul_latticeIntralayerEnergy_eq (A₀ : Matrix (Fin 2) (Fin 2) ℝ) (lam mu : ℝ)
    (u : PeriodicVecH1) :
    2 * latticeIntralayerEnergy A₀ lam mu u =
      |A₀.det| * ((lam + mu) * ‖latticeDiv A₀ u‖ ^ 2 +
        mu * ∑ i : Fin 2, ∑ j : Fin 2, ‖latticeGradEntry A₀ u i j‖ ^ 2) := by
  let g00 := latticeGradEntry A₀ u 0 0
  let g01 := latticeGradEntry A₀ u 0 1
  let g10 := latticeGradEntry A₀ u 1 0
  let g11 := latticeGradEntry A₀ u 1 1
  have hdiag0 : latticeStrainEntry A₀ u 0 0 = g00 := by
    rw [latticeStrainEntry_def, ← two_smul ℝ g00, smul_smul]; norm_num [g00]
  have hdiag1 : latticeStrainEntry A₀ u 1 1 = g11 := by
    rw [latticeStrainEntry_def, ← two_smul ℝ g11, smul_smul]; norm_num [g11]
  have hhalf : ‖(1 / 2 : ℝ) • (g01 + g10)‖ ^ 2 = (1 / 4 : ℝ) * ‖g01 + g10‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]; norm_num
  have hnl : ⟪g01, g10⟫_ℝ = ⟪g00, g11⟫_ℝ := (sub_eq_zero.1 (lattice_null_lagrangian A₀ u)).symm
  rw [latticeIntralayerEnergy_def]
  simp only [Fin.sum_univ_two]
  change 2 * (|A₀.det| * ((lam / 2) * ‖latticeDiv A₀ u‖ ^ 2 +
      mu * ((‖latticeStrainEntry A₀ u 0 0‖ ^ 2 + ‖latticeStrainEntry A₀ u 0 1‖ ^ 2) +
        (‖latticeStrainEntry A₀ u 1 0‖ ^ 2 + ‖latticeStrainEntry A₀ u 1 1‖ ^ 2)))) =
    |A₀.det| * ((lam + mu) * ‖latticeDiv A₀ u‖ ^ 2 +
      mu * ((‖g00‖ ^ 2 + ‖g01‖ ^ 2) + (‖g10‖ ^ 2 + ‖g11‖ ^ 2)))
  rw [hdiag0, hdiag1, latticeStrainEntry_symm A₀ u 1 0]
  change 2 * (|A₀.det| * ((lam / 2) * ‖g00 + g11‖ ^ 2 +
      mu * ((‖g00‖ ^ 2 + ‖(1 / 2 : ℝ) • (g01 + g10)‖ ^ 2) +
        (‖(1 / 2 : ℝ) • (g01 + g10)‖ ^ 2 + ‖g11‖ ^ 2)))) =
    |A₀.det| * ((lam + mu) * ‖g00 + g11‖ ^ 2 +
      mu * ((‖g00‖ ^ 2 + ‖g01‖ ^ 2) + (‖g10‖ ^ 2 + ‖g11‖ ^ 2)))
  rw [hhalf, norm_add_sq_real g00 g11, norm_add_sq_real g01 g10, hnl]
  ring

/-- Nonnegativity of `latticeIntralayerEnergy` when `0 < mu` and `0 ≤ lam + mu`. -/
theorem latticeIntralayerEnergy_nonneg (A₀ : Matrix (Fin 2) (Fin 2) ℝ) {lam mu : ℝ}
    (hmu : 0 < mu) (hlam : 0 ≤ lam + mu) (u : PeriodicVecH1) :
    0 ≤ latticeIntralayerEnergy A₀ lam mu u := by
  have h2 := two_mul_latticeIntralayerEnergy_eq A₀ lam mu u
  have hrhs : 0 ≤ |A₀.det| * ((lam + mu) * ‖latticeDiv A₀ u‖ ^ 2 +
      mu * ∑ i : Fin 2, ∑ j : Fin 2, ‖latticeGradEntry A₀ u i j‖ ^ 2) :=
    mul_nonneg (abs_nonneg _) (add_nonneg (mul_nonneg hlam (sq_nonneg _))
      (mul_nonneg hmu.le (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
  linarith

/-- Squared Frobenius norm $\sum_{i,j} A_{ij}^2$ of a $2 \times 2$ real matrix. -/
@[expose] def frobNormSq (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, A i j ^ 2

/-- Definitional unfolding of `frobNormSq`. -/
theorem frobNormSq_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    frobNormSq A = ∑ i : Fin 2, ∑ j : Fin 2, A i j ^ 2 :=
  rfl

/-- Nonnegativity of `frobNormSq`. -/
theorem frobNormSq_nonneg (A : Matrix (Fin 2) (Fin 2) ℝ) : 0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private theorem det_rotNegHalfPi_mul (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (rotNegHalfPi * A).det = A.det := by
  rw [Matrix.det_mul, rotNegHalfPi_def, det_rot2D, one_mul]

private theorem frobNormSq_rotNegHalfPi_mul (A : Matrix (Fin 2) (Fin 2) ℝ) :
    frobNormSq (rotNegHalfPi * A) = frobNormSq A := by
  rw [rotNegHalfPi_eq]
  simp only [frobNormSq_def, Fin.sum_univ_two, Matrix.mul_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Explicit lattice-dependent Korn--Poincaré constant
$C_A^1 = \bigl(1 + \frac{1}{4\pi^2} \sum_{i,j} A_{ij}^2\bigr)^{-1}$. -/
@[expose] def kornPoincareConst (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (1 + (∑ i : Fin 2, ∑ j : Fin 2, A i j ^ 2) / (4 * Real.pi ^ 2))⁻¹

/-- Definitional unfolding of `kornPoincareConst`. -/
theorem kornPoincareConst_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    kornPoincareConst A =
      (1 + (∑ i : Fin 2, ∑ j : Fin 2, A i j ^ 2) / (4 * Real.pi ^ 2))⁻¹ :=
  rfl

/-- `kornPoincareConst A` is strictly positive for every $2 \times 2$ real matrix `A`. -/
theorem kornPoincareConst_pos (A : Matrix (Fin 2) (Fin 2) ℝ) : 0 < kornPoincareConst A := by
  rw [kornPoincareConst_def]
  have hfrob : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, A i j ^ 2 := frobNormSq_nonneg A
  positivity

private lemma norm_smul_add_smul_sq_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (a b : ℝ) (x y : H) :
    ‖a • x + b • y‖ ^ 2 ≤ (a ^ 2 + b ^ 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have htri : ‖a • x + b • y‖ ≤ |a| * ‖x‖ + |b| * ‖y‖ :=
    (norm_add_le _ _).trans (by simp only [norm_smul, Real.norm_eq_abs, le_rfl])
  have hsq : ‖a • x + b • y‖ ^ 2 ≤ (|a| * ‖x‖ + |b| * ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (|a| * ‖y‖ - |b| * ‖x‖), sq_abs a, sq_abs b]

private lemma sum_norm_sq_transformed_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (M : Matrix (Fin 2) (Fin 2) ℝ) (d₀ d₁ : H) :
    ‖M 0 0 • d₀ + M 1 0 • d₁‖ ^ 2 + ‖M 0 1 • d₀ + M 1 1 • d₁‖ ^ 2 ≤
      frobNormSq M * (‖d₀‖ ^ 2 + ‖d₁‖ ^ 2) := by
  have h0 := norm_smul_add_smul_sq_le (M 0 0) (M 1 0) d₀ d₁
  have h1 := norm_smul_add_smul_sq_le (M 0 1) (M 1 1) d₀ d₁
  rw [frobNormSq_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  linarith

private lemma sum_norm_sq_le_of_mul_eq_one {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {M B : Matrix (Fin 2) (Fin 2) ℝ} (hMB : M * B = 1) (d₀ d₁ : H) :
    ‖d₀‖ ^ 2 + ‖d₁‖ ^ 2 ≤
      frobNormSq B *
        (‖M 0 0 • d₀ + M 1 0 • d₁‖ ^ 2 + ‖M 0 1 • d₀ + M 1 1 • d₁‖ ^ 2) := by
  let g0 : H := M 0 0 • d₀ + M 1 0 • d₁
  let g1 : H := M 0 1 • d₀ + M 1 1 • d₁
  have hentry : ∀ r c : Fin 2, M r 0 * B 0 c + M r 1 * B 1 c = if r = c then 1 else 0 := by
    intro r c
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] using congrFun (congrFun hMB r) c
  have hd0 : d₀ = B 0 0 • g0 + B 1 0 • g1 := by
    have h00 := hentry 0 0; have h10 := hentry 1 0
    simp only [↓reduceIte, one_ne_zero] at h00 h10
    calc d₀ = (1 : ℝ) • d₀ + (0 : ℝ) • d₁ := by simp
      _ = (M 0 0 * B 0 0 + M 0 1 * B 1 0) • d₀ + (M 1 0 * B 0 0 + M 1 1 * B 1 0) • d₁ := by
          rw [h00, h10]
      _ = B 0 0 • g0 + B 1 0 • g1 := by simp only [g0, g1, smul_add, smul_smul]; module
  have hd1 : d₁ = B 0 1 • g0 + B 1 1 • g1 := by
    have h01 := hentry 0 1; have h11 := hentry 1 1
    simp only [zero_ne_one, ↓reduceIte] at h01 h11
    calc d₁ = (0 : ℝ) • d₀ + (1 : ℝ) • d₁ := by simp
      _ = (M 0 0 * B 0 1 + M 0 1 * B 1 1) • d₀ + (M 1 0 * B 0 1 + M 1 1 * B 1 1) • d₁ := by
          rw [h01, h11]
      _ = B 0 1 • g0 + B 1 1 • g1 := by simp only [g0, g1, smul_add, smul_smul]; module
  have hle0 := hd0 ▸ norm_smul_add_smul_sq_le (B 0 0) (B 1 0) g0 g1
  have hle1 := hd1 ▸ norm_smul_add_smul_sq_le (B 0 1) (B 1 1) g0 g1
  rw [frobNormSq_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  change ‖d₀‖ ^ 2 + ‖d₁‖ ^ 2 ≤
    ((B 0 0 ^ 2 + B 0 1 ^ 2) + (B 1 0 ^ 2 + B 1 1 ^ 2)) * (‖g0‖ ^ 2 + ‖g1‖ ^ 2)
  linarith

private lemma component_grad_norm_sq_le {A₀ : Matrix (Fin 2) (Fin 2) ℝ} (hA₀ : A₀.det ≠ 0)
    (w : UnitAddTorus.PeriodicSobolev 2 1 1) :
    UnitAddTorus.periodicGradEnergy 2 1 w ≤
      frobNormSq A₀ *
        (‖∑ m : Fin 2, A₀⁻¹ m 0 • periodicPartialDeriv m w‖ ^ 2 +
          ‖∑ m : Fin 2, A₀⁻¹ m 1 • periodicPartialDeriv m w‖ ^ 2) := by
  rw [← sum_norm_sq_periodicPartialDeriv_eq w]
  simpa only [Fin.sum_univ_two] using
    sum_norm_sq_le_of_mul_eq_one (Matrix.nonsing_inv_mul A₀ (Ne.isUnit hA₀))
      (periodicPartialDeriv 0 w) (periodicPartialDeriv 1 w)

private lemma component_poincare_le {w : UnitAddTorus.PeriodicSobolev 2 1 1}
    (hw : UnitAddTorus.IsPeriodicZeroMean w.val) :
    4 * Real.pi ^ 2 * ‖w.val‖ ^ 2 ≤ UnitAddTorus.periodicGradEnergy 2 1 w := by
  have hp := UnitAddTorus.periodicPoincare_le (d := 2) (L := 1) (u := w)
    (by simpa only [UnitAddTorus.PeriodicSobolev.toL2_apply] using hw)
  rw [UnitAddTorus.PeriodicSobolev.toL2_apply] at hp
  have hpi : (2 * Real.pi / (1 : ℝ)) ^ 2 = 4 * Real.pi ^ 2 := by ring
  linarith

/-- **Lattice Korn--Poincaré inequality** on $W^{1,2}_0(\Gamma_0)$. -/
theorem lattice_korn_poincare (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0)
    (lam mu : ℝ) (hmu : 0 < mu) (hlam : 0 ≤ lam + mu)
    {u : PeriodicVecH1} (hu : u ∈ PeriodicVecZeroMeanH1) :
    mu * kornPoincareConst A * latticeH1NormSq (!![0, 1; -1, 0] * A) u ≤
      2 * latticeIntralayerEnergy (!![0, 1; -1, 0] * A) lam mu u := by
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0] * A
  have hA₀ : A₀.det ≠ 0 := by
    rw [show A₀ = rotNegHalfPi * A from by simp [A₀, rotNegHalfPi_eq], det_rotNegHalfPi_mul]
    exact hA
  have hpoinc0 := component_poincare_le ((mem_periodicVecZeroMeanH1_iff u).1 hu).1
  have hpoinc1 := component_poincare_le ((mem_periodicVecZeroMeanH1_iff u).1 hu).2
  have hgrad0 : UnitAddTorus.periodicGradEnergy 2 1 u.fst ≤
      frobNormSq A₀ * (‖latticeGradEntry A₀ u 0 0‖ ^ 2 + ‖latticeGradEntry A₀ u 0 1‖ ^ 2) := by
    simpa only [latticeGradEntry_def, Fin.isValue, ↓reduceIte] using
      component_grad_norm_sq_le hA₀ u.fst
  have hgrad1 : UnitAddTorus.periodicGradEnergy 2 1 u.snd ≤
      frobNormSq A₀ * (‖latticeGradEntry A₀ u 1 0‖ ^ 2 + ‖latticeGradEntry A₀ u 1 1‖ ^ 2) := by
    simpa only [latticeGradEntry_def, Fin.isValue, one_ne_zero, ↓reduceIte] using
      component_grad_norm_sq_le hA₀ u.snd
  let Gsum : ℝ := ∑ i : Fin 2, ∑ j : Fin 2, ‖latticeGradEntry A₀ u i j‖ ^ 2
  have hGsum_eq : Gsum =
      (‖latticeGradEntry A₀ u 0 0‖ ^ 2 + ‖latticeGradEntry A₀ u 0 1‖ ^ 2) +
        (‖latticeGradEntry A₀ u 1 0‖ ^ 2 + ‖latticeGradEntry A₀ u 1 1‖ ^ 2) := by
    simp only [Gsum, Fin.sum_univ_two]
  have hpi_pos : 0 < 4 * Real.pi ^ 2 := by positivity
  have hl2_sum : ‖u.fst.val‖ ^ 2 + ‖u.snd.val‖ ^ 2 ≤
    (frobNormSq A₀ / (4 * Real.pi ^ 2)) * Gsum := by
    rw [div_mul_eq_mul_div, le_div_iff₀' hpi_pos, hGsum_eq]
    linarith
  have hH1_le : latticeH1NormSq A₀ u ≤
      (1 + frobNormSq A / (4 * Real.pi ^ 2)) * (|A₀.det| * Gsum) := by
    rw [latticeH1NormSq_def, ← frobNormSq_rotNegHalfPi_mul A, rotNegHalfPi_eq]
    change |A₀.det| * (‖u.fst.val‖ ^ 2 + ‖u.snd.val‖ ^ 2 + Gsum) ≤
      (1 + frobNormSq A₀ / (4 * Real.pi ^ 2)) * (|A₀.det| * Gsum)
    have hinner : ‖u.fst.val‖ ^ 2 + ‖u.snd.val‖ ^ 2 + Gsum ≤
        (1 + frobNormSq A₀ / (4 * Real.pi ^ 2)) * Gsum := by linarith
    calc |A₀.det| * (‖u.fst.val‖ ^ 2 + ‖u.snd.val‖ ^ 2 + Gsum)
        ≤ |A₀.det| * ((1 + frobNormSq A₀ / (4 * Real.pi ^ 2)) * Gsum) :=
          mul_le_mul_of_nonneg_left hinner (abs_nonneg _)
      _ = (1 + frobNormSq A₀ / (4 * Real.pi ^ 2)) * (|A₀.det| * Gsum) := by ring
  have hC_pos : 0 < kornPoincareConst A := kornPoincareConst_pos A
  have hkp : kornPoincareConst A * latticeH1NormSq A₀ u ≤ |A₀.det| * Gsum := by
    have hinv : kornPoincareConst A * (1 + frobNormSq A / (4 * Real.pi ^ 2)) = 1 := by
      rw [kornPoincareConst_def, frobNormSq_def]; exact inv_mul_cancel₀ (by positivity)
    calc kornPoincareConst A * latticeH1NormSq A₀ u
        ≤ kornPoincareConst A * ((1 + frobNormSq A / (4 * Real.pi ^ 2)) * (|A₀.det| * Gsum)) :=
          mul_le_mul_of_nonneg_left hH1_le hC_pos.le
      _ = (kornPoincareConst A * (1 + frobNormSq A / (4 * Real.pi ^ 2))) * (|A₀.det| * Gsum) := by
          ring
      _ = |A₀.det| * Gsum := by rw [hinv, one_mul]
  have hdiv_nonneg : 0 ≤ |A₀.det| * ((lam + mu) * ‖latticeDiv A₀ u‖ ^ 2) :=
    mul_nonneg (abs_nonneg _) (mul_nonneg hlam (sq_nonneg _))
  change mu * kornPoincareConst A * latticeH1NormSq A₀ u ≤ 2 * latticeIntralayerEnergy A₀ lam mu u
  rw [two_mul_latticeIntralayerEnergy_eq]
  change mu * kornPoincareConst A * latticeH1NormSq A₀ u ≤
    |A₀.det| * ((lam + mu) * ‖latticeDiv A₀ u‖ ^ 2 + mu * Gsum)
  have hmu_kp : mu * (kornPoincareConst A * latticeH1NormSq A₀ u) ≤ mu * (|A₀.det| * Gsum) :=
    mul_le_mul_of_nonneg_left hkp hmu.le
  linarith

/-- Lattice Korn--Poincaré inequality stated directly with quarter-turn matrix `rotNegHalfPi`. -/
theorem lattice_korn_poincare_rotNegHalfPi (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0)
    (lam mu : ℝ) (hmu : 0 < mu) (hlam : 0 ≤ lam + mu)
    {u : PeriodicVecH1} (hu : u ∈ PeriodicVecZeroMeanH1) :
    mu * kornPoincareConst A * latticeH1NormSq (rotNegHalfPi * A) u ≤
      2 * latticeIntralayerEnergy (rotNegHalfPi * A) lam mu u := by
  rw [rotNegHalfPi_eq]
  exact lattice_korn_poincare A hA lam mu hmu hlam hu

/-- Squared-norm equivalence between `latticeH1NormSq A₀ u` and `‖u‖ ^ 2` on `PeriodicVecH1`. -/
theorem exists_norm_sq_equiv_latticeH1NormSq (A₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (hA₀ : A₀.det ≠ 0) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ u : PeriodicVecH1, c₁ * ‖u‖ ^ 2 ≤ latticeH1NormSq A₀ u ∧
        latticeH1NormSq A₀ u ≤ c₂ * ‖u‖ ^ 2 := by
  let M₁ : ℝ := max 1 (frobNormSq A₀)
  let M₂ : ℝ := max 1 (frobNormSq A₀⁻¹)
  have hM₁ : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM₂ : 0 < M₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hdet : 0 < |A₀.det| := abs_pos.2 hA₀
  refine ⟨|A₀.det| / M₁, |A₀.det| * M₂, div_pos hdet hM₁, mul_pos hdet hM₂, fun u ↦ ?_⟩
  have hnorm_u : ‖u‖ ^ 2 = (‖u.fst.val‖ ^ 2 + ‖u.snd.val‖ ^ 2) +
      (UnitAddTorus.periodicGradEnergy 2 1 u.fst + UnitAddTorus.periodicGradEnergy 2 1 u.snd) := by
    rw [WithLp.prod_norm_sq_eq_of_L2, UnitAddTorus.norm_sq_one_eq_L2_add_periodicGradEnergy u.fst,
      UnitAddTorus.norm_sq_one_eq_L2_add_periodicGradEnergy u.snd,
      UnitAddTorus.PeriodicSobolev.toL2_apply, UnitAddTorus.PeriodicSobolev.toL2_apply]
    ring
  let Gsum : ℝ := ∑ i : Fin 2, ∑ j : Fin 2, ‖latticeGradEntry A₀ u i j‖ ^ 2
  have hGsum_eq : Gsum =
      (‖latticeGradEntry A₀ u 0 0‖ ^ 2 + ‖latticeGradEntry A₀ u 0 1‖ ^ 2) +
        (‖latticeGradEntry A₀ u 1 0‖ ^ 2 + ‖latticeGradEntry A₀ u 1 1‖ ^ 2) := by
    simp only [Gsum, Fin.sum_univ_two]
  have hGsum_nonneg : 0 ≤ Gsum :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hl2_nonneg : 0 ≤ ‖u.fst.val‖ ^ 2 + ‖u.snd.val‖ ^ 2 := by positivity
  have hgrad0_low : UnitAddTorus.periodicGradEnergy 2 1 u.fst ≤
      frobNormSq A₀ * (‖latticeGradEntry A₀ u 0 0‖ ^ 2 + ‖latticeGradEntry A₀ u 0 1‖ ^ 2) := by
    simpa only [latticeGradEntry_def, Fin.isValue, ↓reduceIte] using
      component_grad_norm_sq_le hA₀ u.fst
  have hgrad1_low : UnitAddTorus.periodicGradEnergy 2 1 u.snd ≤
      frobNormSq A₀ * (‖latticeGradEntry A₀ u 1 0‖ ^ 2 + ‖latticeGradEntry A₀ u 1 1‖ ^ 2) := by
    simpa only [latticeGradEntry_def, Fin.isValue, one_ne_zero, ↓reduceIte] using
      component_grad_norm_sq_le hA₀ u.snd
  have hlow_unscaled : ‖u‖ ^ 2 ≤ M₁ * (‖u.fst.val‖ ^ 2 + ‖u.snd.val‖ ^ 2 + Gsum) := by
    have h1 := le_mul_of_one_le_left hl2_nonneg (le_max_left (1 : ℝ) (frobNormSq A₀))
    have h2 : UnitAddTorus.periodicGradEnergy 2 1 u.fst +
        UnitAddTorus.periodicGradEnergy 2 1 u.snd ≤ M₁ * Gsum := by
      have : UnitAddTorus.periodicGradEnergy 2 1 u.fst +
          UnitAddTorus.periodicGradEnergy 2 1 u.snd ≤ frobNormSq A₀ * Gsum := by
        rw [hGsum_eq]; linarith
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hGsum_nonneg)
    rw [hnorm_u]; linarith
  have hgrad0_up : ‖latticeGradEntry A₀ u 0 0‖ ^ 2 + ‖latticeGradEntry A₀ u 0 1‖ ^ 2 ≤
      frobNormSq A₀⁻¹ * UnitAddTorus.periodicGradEnergy 2 1 u.fst := by
    rw [← sum_norm_sq_periodicPartialDeriv_eq u.fst]
    simpa only [latticeGradEntry_def, Fin.isValue, ↓reduceIte, Fin.sum_univ_two] using
      sum_norm_sq_transformed_le A₀⁻¹ (periodicPartialDeriv 0 u.fst) (periodicPartialDeriv 1 u.fst)
  have hgrad1_up : ‖latticeGradEntry A₀ u 1 0‖ ^ 2 + ‖latticeGradEntry A₀ u 1 1‖ ^ 2 ≤
      frobNormSq A₀⁻¹ * UnitAddTorus.periodicGradEnergy 2 1 u.snd := by
    rw [← sum_norm_sq_periodicPartialDeriv_eq u.snd]
    simpa only [latticeGradEntry_def, Fin.isValue, one_ne_zero, ↓reduceIte, Fin.sum_univ_two] using
      sum_norm_sq_transformed_le A₀⁻¹ (periodicPartialDeriv 0 u.snd) (periodicPartialDeriv 1 u.snd)
  have hgrad_nonneg : 0 ≤ UnitAddTorus.periodicGradEnergy 2 1 u.fst +
      UnitAddTorus.periodicGradEnergy 2 1 u.snd :=
    add_nonneg (UnitAddTorus.periodicGradEnergy_nonneg u.fst)
      (UnitAddTorus.periodicGradEnergy_nonneg u.snd)
  have hup_unscaled : ‖u.fst.val‖ ^ 2 + ‖u.snd.val‖ ^ 2 + Gsum ≤ M₂ * ‖u‖ ^ 2 := by
    have h1 := le_mul_of_one_le_left hl2_nonneg (le_max_left (1 : ℝ) (frobNormSq A₀⁻¹))
    have h2 : Gsum ≤ M₂ * (UnitAddTorus.periodicGradEnergy 2 1 u.fst +
        UnitAddTorus.periodicGradEnergy 2 1 u.snd) := by
      have : Gsum ≤ frobNormSq A₀⁻¹ *
          (UnitAddTorus.periodicGradEnergy 2 1 u.fst +
            UnitAddTorus.periodicGradEnergy 2 1 u.snd) := by
        rw [hGsum_eq]; linarith
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hgrad_nonneg)
    rw [hnorm_u]; linarith
  rw [latticeH1NormSq_def]
  change (|A₀.det| / M₁) * ‖u‖ ^ 2 ≤ |A₀.det| * (‖u.fst.val‖ ^ 2 + ‖u.snd.val‖ ^ 2 + Gsum) ∧
    |A₀.det| * (‖u.fst.val‖ ^ 2 + ‖u.snd.val‖ ^ 2 + Gsum) ≤ (|A₀.det| * M₂) * ‖u‖ ^ 2
  refine ⟨?_, ?_⟩
  · calc (|A₀.det| / M₁) * ‖u‖ ^ 2
        ≤ (|A₀.det| / M₁) * (M₁ * (‖u.fst.val‖ ^ 2 + ‖u.snd.val‖ ^ 2 + Gsum)) :=
          mul_le_mul_of_nonneg_left hlow_unscaled (div_nonneg hdet.le hM₁.le)
      _ = |A₀.det| * (‖u.fst.val‖ ^ 2 + ‖u.snd.val‖ ^ 2 + Gsum) := by field_simp [hM₁.ne']
  · calc |A₀.det| * (‖u.fst.val‖ ^ 2 + ‖u.snd.val‖ ^ 2 + Gsum)
        ≤ |A₀.det| * (M₂ * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_left hup_unscaled hdet.le
      _ = (|A₀.det| * M₂) * ‖u‖ ^ 2 := by ring

/-- Norm equivalence between `latticeH1Norm A₀ u` and `‖u‖` on `PeriodicVecH1`. -/
theorem exists_norm_equiv_latticeH1Norm (A₀ : Matrix (Fin 2) (Fin 2) ℝ) (hA₀ : A₀.det ≠ 0) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ u : PeriodicVecH1, c₁ * ‖u‖ ≤ latticeH1Norm A₀ u ∧ latticeH1Norm A₀ u ≤ c₂ * ‖u‖ := by
  obtain ⟨d₁, d₂, hd₁, hd₂, hsq⟩ := exists_norm_sq_equiv_latticeH1NormSq A₀ hA₀
  refine ⟨Real.sqrt d₁, Real.sqrt d₂, Real.sqrt_pos.2 hd₁, Real.sqrt_pos.2 hd₂, fun u ↦ ?_⟩
  obtain ⟨hlow, hup⟩ := hsq u
  rw [latticeH1Norm_def]
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (norm_nonneg u), ← Real.sqrt_mul hd₁.le]; exact Real.sqrt_le_sqrt hlow
  · rw [← Real.sqrt_sq (norm_nonneg u), ← Real.sqrt_mul hd₂.le]; exact Real.sqrt_le_sqrt hup

/-- Hilbert-norm coercivity of `latticeIntralayerEnergy` on `PeriodicVecZeroMeanH1`. -/
theorem exists_coercive_latticeIntralayerEnergy (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0)
    (lam mu : ℝ) (hmu : 0 < mu) (hlam : 0 ≤ lam + mu) :
    ∃ c > 0, ∀ {u : PeriodicVecH1}, u ∈ PeriodicVecZeroMeanH1 →
      c * ‖u‖ ^ 2 ≤ 2 * latticeIntralayerEnergy (!![0, 1; -1, 0] * A) lam mu u := by
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0] * A
  have hA₀ : A₀.det ≠ 0 := by
    rw [show A₀ = rotNegHalfPi * A from by simp [A₀, rotNegHalfPi_eq], det_rotNegHalfPi_mul]
    exact hA
  obtain ⟨d₁, _, hd₁, _, hnorm⟩ := exists_norm_sq_equiv_latticeH1NormSq A₀ hA₀
  have hC : 0 < kornPoincareConst A := kornPoincareConst_pos A
  refine ⟨mu * kornPoincareConst A * d₁, mul_pos (mul_pos hmu hC) hd₁, fun {u} hu ↦ ?_⟩
  have hkp := lattice_korn_poincare A hA lam mu hmu hlam hu
  have hlow := (hnorm u).1
  calc (mu * kornPoincareConst A * d₁) * ‖u‖ ^ 2
      = (mu * kornPoincareConst A) * (d₁ * ‖u‖ ^ 2) := by ring
    _ ≤ (mu * kornPoincareConst A) * latticeH1NormSq A₀ u :=
        mul_le_mul_of_nonneg_left hlow (mul_nonneg hmu.le hC.le)
    _ ≤ 2 * latticeIntralayerEnergy A₀ lam mu u := hkp

/-- Hilbert-norm coercivity stated directly with quarter-turn matrix `rotNegHalfPi`. -/
theorem exists_coercive_latticeIntralayerEnergy_rotNegHalfPi
    (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0)
    (lam mu : ℝ) (hmu : 0 < mu) (hlam : 0 ≤ lam + mu) :
    ∃ c > 0, ∀ {u : PeriodicVecH1}, u ∈ PeriodicVecZeroMeanH1 →
      c * ‖u‖ ^ 2 ≤ 2 * latticeIntralayerEnergy (rotNegHalfPi * A) lam mu u := by
  rw [rotNegHalfPi_eq]
  exact exists_coercive_latticeIntralayerEnergy A hA lam mu hmu hlam

/-- Concrete non-vacuity witness in `PeriodicVecZeroMeanH1`. -/
theorem exists_nontrivial_periodicVecZeroMeanH1_witness
    (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0)
    (lam mu : ℝ) (hmu : 0 < mu) (hlam : 0 ≤ lam + mu) :
    ∃ u : PeriodicVecH1, u ∈ PeriodicVecZeroMeanH1 ∧ u ≠ 0 ∧
      0 < latticeH1NormSq (rotNegHalfPi * A) u ∧
      0 < latticeIntralayerEnergy (rotNegHalfPi * A) lam mu u := by
  let k1 : Fin 2 → ℤ := ![1, 0]
  have hk1_ne0 : k1 ≠ 0 := fun h ↦ by simpa [k1] using congrFun h 0
  let c : (Fin 2 → ℤ) → ℝ := fun k ↦ if k = k1 ∨ k = -k1 then (1 : ℝ) else 0
  have hc_even : ∀ k, c (-k) = c k := fun k ↦ by
    by_cases h1 : k = k1
    · subst h1; simp [c]
    · by_cases h2 : k = -k1
      · subst h2; simp [c]
      · have h1' : -k ≠ k1 := fun h ↦ h2 (neg_eq_iff_eq_neg.mp h)
        have h2' : -k ≠ -k1 := fun h ↦ h1 (neg_injective h)
        simp [c, h1, h2, h1', h2']
  have hsum : Summable fun k : Fin 2 → ℤ ↦
      (1 + UnitAddTorus.periodicFreqSq 1 k) ^ 1 * (c k ^ 2 + (0 : ℝ) ^ 2) :=
    summable_of_ne_finset_zero (s := {k1, -k1}) fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [c, hk.1, hk.2]
  let w : UnitAddTorus.PeriodicSobolev 2 1 1 :=
    UnitAddTorus.PeriodicSobolev.ofRealFourierCoeffs c (fun _ ↦ 0) hc_even (fun _ ↦ by simp) hsum
  have hw_k1 : UnitAddTorus.torusCosCoeff w.val k1 = 1 := by
    simpa only [c, true_or, ↓reduceIte] using
      UnitAddTorus.PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs
        (d := 2) (L := 1) (m := 1) c (fun _ ↦ 0) hc_even (fun _ ↦ by simp) hsum k1
  have hw_0 : UnitAddTorus.torusCosCoeff w.val 0 = 0 := by
    simpa only [c, hk1_ne0.symm, (neg_ne_zero.2 hk1_ne0).symm, or_self, ↓reduceIte] using
      UnitAddTorus.PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs
        (d := 2) (L := 1) (m := 1) c (fun _ ↦ 0) hc_even (fun _ ↦ by simp) hsum 0
  let u : PeriodicVecH1 := WithLp.toLp 2 (w, 0)
  have hu_mem : u ∈ PeriodicVecZeroMeanH1 :=
    ⟨(UnitAddTorus.isPeriodicZeroMean_iff _).2 hw_0,
      UnitAddTorus.isPeriodicZeroMean_zero zero_lt_one⟩
  have hw_val_pos : 0 < ‖u.fst.val‖ ^ 2 := by
    have hts := UnitAddTorus.hasSum_norm_sq_periodicBoxMeasure zero_lt_one w.val
    have hle := hts.summable.le_tsum k1 fun j _ ↦ mul_nonneg (by norm_num) (by positivity)
    rw [hts.tsum_eq, hw_k1] at hle
    change (1 : ℝ) ^ 2 * ((1 : ℝ) ^ 2 + UnitAddTorus.torusSinCoeff w.val k1 ^ 2) ≤ ‖u.fst.val‖ ^ 2
      at hle
    nlinarith [sq_nonneg (UnitAddTorus.torusSinCoeff w.val k1)]
  have hu_ne0 : u ≠ 0 := fun h0 ↦ by
    have hval : u.fst.val = 0 := congrArg UnitAddTorus.PeriodicSobolev.val (congrArg WithLp.fst h0)
    rw [hval, norm_zero, zero_pow (by norm_num)] at hw_val_pos
    linarith
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := rotNegHalfPi * A
  have hdet : 0 < |A₀.det| := abs_pos.2 (by rw [det_rotNegHalfPi_mul]; exact hA)
  have hnorm_pos : 0 < latticeH1NormSq A₀ u := by
    rw [latticeH1NormSq_def]
    have hsum_nn : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, ‖latticeGradEntry A₀ u i j‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact mul_pos hdet (by linarith [sq_nonneg ‖u.snd.val‖])
  have henergy_pos : 0 < latticeIntralayerEnergy A₀ lam mu u := by
    have hkp := lattice_korn_poincare_rotNegHalfPi A hA lam mu hmu hlam hu_mem
    have hlhs : 0 < mu * kornPoincareConst A * latticeH1NormSq A₀ u :=
      mul_pos (mul_pos hmu (kornPoincareConst_pos A)) hnorm_pos
    linarith
  exact ⟨u, hu_mem, hu_ne0, hnorm_pos, henergy_pos⟩

end KornPoincare

/-! ### 4. Pullback of Classical $C^1$ Lattice-Periodic Vector Fields to `PeriodicVecH1` -/

section PullbackBridge

private lemma periodic_fderiv_of_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : (Fin 2 → ℝ) → E} (hF : Differentiable ℝ F)
    (hper : ∀ m : Fin 2 → ℤ, Function.Periodic F fun j ↦ (m j : ℝ))
    (m : Fin 2 → ℤ) (ξ : Fin 2 → ℝ) :
    fderiv ℝ F (ξ + fun j ↦ (m j : ℝ)) = fderiv ℝ F ξ := by
  let v : Fin 2 → ℝ := fun j ↦ (m j : ℝ)
  have h1 : HasFDerivAt F (fderiv ℝ F (ξ + v)) (ξ + v) := (hF (ξ + v)).hasFDerivAt
  have h2 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ F (y + v))
      ((fderiv ℝ F (ξ + v)).comp (ContinuousLinearMap.id ℝ (Fin 2 → ℝ))) ξ :=
    h1.comp ξ ((hasFDerivAt_id ξ).add_const v)
  have heq : (fun y : Fin 2 → ℝ ↦ F (y + v)) = F := funext fun y ↦ hper m y
  rw [heq, ContinuousLinearMap.comp_id] at h2
  exact h2.fderiv.symm

private def descendPeriodicFn {F : (Fin 2 → ℝ) → ℝ}
    (hF : Continuous F) (hper : ∀ m : Fin 2 → ℤ, Function.Periodic F fun j ↦ (m j : ℝ)) :
    UnitAddTorus (Fin 2) → ℝ :=
  Classical.choose (TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq hF hper)

private lemma continuous_descendPeriodicFn {F : (Fin 2 → ℝ) → ℝ}
    (hF : Continuous F) (hper : ∀ m : Fin 2 → ℤ, Function.Periodic F fun j ↦ (m j : ℝ)) :
    Continuous (descendPeriodicFn hF hper) :=
  (Classical.choose_spec (TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq hF hper)).1

private lemma descendPeriodicFn_coe {F : (Fin 2 → ℝ) → ℝ}
    (hF : Continuous F) (hper : ∀ m : Fin 2 → ℤ, Function.Periodic F fun j ↦ (m j : ℝ))
    (ξ : Fin 2 → ℝ) :
    descendPeriodicFn hF hper (fun j ↦ (ξ j : UnitAddCircle)) = F ξ :=
  (Classical.choose_spec (TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq hF hper)).2 ξ

private lemma descendPeriodicFn_apply {F : (Fin 2 → ℝ) → ℝ}
    (hF : Continuous F) (hper : ∀ m : Fin 2 → ℤ, Function.Periodic F fun j ↦ (m j : ℝ))
    (z : UnitAddTorus (Fin 2)) :
    descendPeriodicFn hF hper z = F (fun j ↦ (AddCircle.equivIco 1 0 (z j) : ℝ)) := by
  have hz : (fun j : Fin 2 ↦ ((AddCircle.equivIco 1 0 (z j) : ℝ) : UnitAddCircle)) = z := by
    ext j; exact AddCircle.coe_equivIco
  conv_lhs => rw [← hz]
  exact descendPeriodicFn_coe hF hper _

private def descendPeriodicLp {F : (Fin 2 → ℝ) → ℝ}
    (hF : Continuous F) (hper : ∀ m : Fin 2 → ℤ, Function.Periodic F fun j ↦ (m j : ℝ)) :
    MeasureTheory.Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1) :=
  ContinuousMap.toLp 2 (UnitAddTorus.periodicBoxMeasure 2 1) ℝ
    ⟨descendPeriodicFn hF hper, continuous_descendPeriodicFn hF hper⟩

private lemma descendPeriodicLp_ae {F : (Fin 2 → ℝ) → ℝ}
    (hF : Continuous F) (hper : ∀ m : Fin 2 → ℤ, Function.Periodic F fun j ↦ (m j : ℝ)) :
    ∀ᵐ z ∂UnitAddTorus.periodicBoxMeasure 2 1,
      descendPeriodicLp hF hper z = F (fun j ↦ (AddCircle.equivIco 1 0 (z j) : ℝ)) := by
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2)
    (μ := UnitAddTorus.periodicBoxMeasure 2 1) (𝕜 := ℝ)
    ⟨descendPeriodicFn hF hper, continuous_descendPeriodicFn hF hper⟩] with z hz
  exact hz.trans (descendPeriodicFn_apply hF hper z)

private lemma descendPeriodicLp_ae_vol {F : (Fin 2 → ℝ) → ℝ}
    (hF : Continuous F) (hper : ∀ m : Fin 2 → ℤ, Function.Periodic F fun j ↦ (m j : ℝ)) :
    (descendPeriodicLp hF hper : UnitAddTorus (Fin 2) → ℝ) =ᵐ[volume]
      descendPeriodicFn hF hper :=
  (UnitAddTorus.ae_periodicBoxMeasure_iff zero_lt_one).1 <|
    ContinuousMap.coeFn_toLp (p := 2) (μ := UnitAddTorus.periodicBoxMeasure 2 1) (𝕜 := ℝ)
      ⟨descendPeriodicFn hF hper, continuous_descendPeriodicFn hF hper⟩

private lemma mFourierCoeff_ofReal_eq {d : ℕ} {h : UnitAddTorus (Fin d) → ℝ}
    (hh : Integrable h) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (Complex.ofReal ∘ h) k =
      ((UnitAddTorus.torusCosCoeff h k : ℝ) : ℂ) +
        ((UnitAddTorus.torusSinCoeff h k : ℝ) : ℂ) * Complex.I := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hfun : (fun z : UnitAddTorus (Fin d) ↦
        UnitAddTorus.mFourier (-k) z • (Complex.ofReal ∘ h) z) =
      fun z ↦ Complex.ofRealCLM ((UnitAddTorus.mFourier (-k) z).re * h z) +
        Complex.ofRealCLM ((UnitAddTorus.mFourier (-k) z).im * h z) * Complex.I := by
    funext z; apply Complex.ext <;> simp [smul_eq_mul]
  rw [hfun]
  have hbnd : ∀ z : UnitAddTorus (Fin d), ‖UnitAddTorus.mFourier (-k) z‖ ≤ 1 := fun z ↦
    (UnitAddTorus.norm_mFourier_apply _ z).le
  have h1 : Integrable (fun z : UnitAddTorus (Fin d) ↦
      (UnitAddTorus.mFourier (-k) z).re * h z) :=
    hh.bdd_mul
      (Complex.continuous_re.comp (UnitAddTorus.mFourier (-k)).continuous).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ (Complex.abs_re_le_norm _).trans (hbnd z))
  have h2 : Integrable (fun z : UnitAddTorus (Fin d) ↦
      (UnitAddTorus.mFourier (-k) z).im * h z) :=
    hh.bdd_mul
      (Complex.continuous_im.comp (UnitAddTorus.mFourier (-k)).continuous).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ (Complex.abs_im_le_norm _).trans (hbnd z))
  rw [integral_add (Complex.ofRealCLM.integrable_comp h1)
      ((Complex.ofRealCLM.integrable_comp h2).mul_const Complex.I),
    integral_mul_const, Complex.ofRealCLM.integral_comp_comm h1,
    Complex.ofRealCLM.integral_comp_comm h2]
  simp only [Complex.ofRealCLM_apply, UnitAddTorus.torusCosCoeff_def,
    UnitAddTorus.torusSinCoeff_def, smul_eq_mul]

private def partialF (F : (Fin 2 → ℝ) → ℝ) (m : Fin 2) (ξ : Fin 2 → ℝ) : ℝ :=
  fderiv ℝ F ξ (Pi.single m 1)

private lemma continuous_partialF {F : (Fin 2 → ℝ) → ℝ} (hF : ContDiff ℝ 1 F) (m : Fin 2) :
    Continuous (partialF F m) :=
  (ContinuousLinearMap.apply ℝ ℝ (Pi.single m 1)).continuous.comp (hF.continuous_fderiv one_ne_zero)

private lemma periodic_partialF {F : (Fin 2 → ℝ) → ℝ} (hF : ContDiff ℝ 1 F)
    (hper : ∀ n : Fin 2 → ℤ, Function.Periodic F fun j ↦ (n j : ℝ)) (m : Fin 2) :
    ∀ n : Fin 2 → ℤ, Function.Periodic (partialF F m) fun j ↦ (n j : ℝ) := fun n ξ ↦ by
  simp only [partialF, periodic_fderiv_of_periodic (hF.differentiable one_ne_zero) hper n ξ]

private lemma torusCoeff_descendPeriodicFn_partialF {F : (Fin 2 → ℝ) → ℝ}
    (hF : ContDiff ℝ 1 F) (hper : ∀ n : Fin 2 → ℤ, Function.Periodic F fun j ↦ (n j : ℝ))
    (m : Fin 2) (k : Fin 2 → ℤ) :
    UnitAddTorus.torusCosCoeff
        (descendPeriodicFn (continuous_partialF hF m) (periodic_partialF hF hper m)) k =
      -(2 * Real.pi * (k m : ℝ)) *
        UnitAddTorus.torusSinCoeff (descendPeriodicFn hF.continuous hper) k ∧
    UnitAddTorus.torusSinCoeff
        (descendPeriodicFn (continuous_partialF hF m) (periodic_partialF hF hper m)) k =
      (2 * Real.pi * (k m : ℝ)) *
        UnitAddTorus.torusCosCoeff (descendPeriodicFn hF.continuous hper) k := by
  let f := descendPeriodicFn hF.continuous hper
  let g := descendPeriodicFn (continuous_partialF hF m) (periodic_partialF hF hper m)
  have hf_cont : Continuous f := continuous_descendPeriodicFn hF.continuous hper
  have hg_cont : Continuous g :=
    continuous_descendPeriodicFn (continuous_partialF hF m) (periodic_partialF hF hper m)
  let w : Fin 2 → ℝ := Pi.single m 1
  have hderiv : ∀ z : UnitAddTorus (Fin 2),
      HasDerivAt (fun t : ℝ ↦ (f (z + fun j ↦ ((t * w j : ℝ) : UnitAddCircle)) : ℂ))
        (g z : ℂ) 0 := by
    intro z
    obtain ⟨ξ, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
    have hline : HasDerivAt (fun t : ℝ ↦ ξ + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add ξ
    have hf_diff : HasFDerivAt F (fderiv ℝ F ξ) (ξ + (0 : ℝ) • w) := by
      rw [zero_smul, add_zero]
      exact (hF.differentiable one_ne_zero ξ).hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ ↦ ((F (ξ + t • w) : ℝ) : ℂ))
        ((g (fun j ↦ (ξ j : UnitAddCircle)) : ℝ) : ℂ) 0 := by
      have hg_eq : fderiv ℝ F ξ w = g (fun j ↦ (ξ j : UnitAddCircle)) :=
        (descendPeriodicFn_coe (continuous_partialF hF m) (periodic_partialF hF hper m) ξ).symm
      rw [← hg_eq]
      exact (hf_diff.comp_hasDerivAt 0 hline).ofReal_comp
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    have htorus : ((fun j : Fin 2 ↦ (ξ j : UnitAddCircle)) +
        fun j : Fin 2 ↦ ((t * w j : ℝ) : UnitAddCircle)) =
        fun j : Fin 2 ↦ (((ξ + t • w) j : ℝ) : UnitAddCircle) := by
      ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, AddCircle.coe_add]
    change (descendPeriodicFn hF.continuous hper
      ((fun j ↦ (ξ j : UnitAddCircle)) + fun j ↦ ((t * w j : ℝ) : UnitAddCircle)) : ℂ) =
      (F (ξ + t • w) : ℂ)
    rw [htorus, descendPeriodicFn_coe]
  have hm := TauCeti.UnitAddTorus.mFourierCoeff_eq_smul_of_hasDerivAt
    (Complex.continuous_ofReal.comp hf_cont) (Complex.continuous_ofReal.comp hg_cont) hderiv k
  rw [mFourierCoeff_ofReal_eq (hg_cont.integrable_of_hasCompactSupport (.of_compactSpace _)) k,
    mFourierCoeff_ofReal_eq (hf_cont.integrable_of_hasCompactSupport (.of_compactSpace _)) k] at hm
  have hsum_w : (∑ r : Fin 2, (k r : ℂ) * (w r : ℂ)) = (k m : ℂ) := by
    simp only [w, Fin.sum_univ_two]; fin_cases m <;> simp
  rw [hsum_w, smul_eq_mul] at hm
  have hre := congrArg Complex.re hm
  have him := congrArg Complex.im hm
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.intCast_re, Complex.intCast_im, Complex.add_im, Complex.mul_im] at hre him
  exact ⟨by linarith, by linarith⟩

private lemma memPeriodicSobolev_descendPeriodicLp {F : (Fin 2 → ℝ) → ℝ}
    (hF : ContDiff ℝ 1 F) (hper : ∀ n : Fin 2 → ℤ, Function.Periodic F fun j ↦ (n j : ℝ)) :
    UnitAddTorus.MemPeriodicSobolev (d := 2) 1 1 (descendPeriodicLp hF.continuous hper) := by
  rw [UnitAddTorus.memPeriodicSobolev_iff]
  let fLp := descendPeriodicLp hF.continuous hper
  let gLp : Fin 2 → MeasureTheory.Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1) :=
    fun m ↦ descendPeriodicLp (continuous_partialF hF m) (periodic_partialF hF hper m)
  have hsum_f : Summable fun k : Fin 2 → ℤ ↦
      UnitAddTorus.torusCosCoeff fLp k ^ 2 + UnitAddTorus.torusSinCoeff fLp k ^ 2 := by
    simpa only [one_pow, one_mul] using
      (UnitAddTorus.hasSum_norm_sq_periodicBoxMeasure (zero_lt_one : (0 : ℝ) < 1) fLp).summable
  have hsum_g : ∀ m : Fin 2, Summable fun k : Fin 2 → ℤ ↦
      UnitAddTorus.torusCosCoeff (gLp m) k ^ 2 + UnitAddTorus.torusSinCoeff (gLp m) k ^ 2 :=
    fun m ↦ by
      simpa only [one_pow, one_mul] using
        (UnitAddTorus.hasSum_norm_sq_periodicBoxMeasure
          (zero_lt_one : (0 : ℝ) < 1) (gLp m)).summable
  refine ((hsum_f.add (hsum_g 0)).add (hsum_g 1)).congr fun k ↦ ?_
  have hc0 := torusCoeff_descendPeriodicFn_partialF hF hper 0 k
  have hc1 := torusCoeff_descendPeriodicFn_partialF hF hper 1 k
  rw [UnitAddTorus.torusCosCoeff_congr_ae (descendPeriodicLp_ae_vol hF.continuous hper) k,
    UnitAddTorus.torusSinCoeff_congr_ae (descendPeriodicLp_ae_vol hF.continuous hper) k,
    UnitAddTorus.torusCosCoeff_congr_ae
      (descendPeriodicLp_ae_vol (continuous_partialF hF 0) (periodic_partialF hF hper 0)) k,
    UnitAddTorus.torusSinCoeff_congr_ae
      (descendPeriodicLp_ae_vol (continuous_partialF hF 0) (periodic_partialF hF hper 0)) k,
    UnitAddTorus.torusCosCoeff_congr_ae
      (descendPeriodicLp_ae_vol (continuous_partialF hF 1) (periodic_partialF hF hper 1)) k,
    UnitAddTorus.torusSinCoeff_congr_ae
      (descendPeriodicLp_ae_vol (continuous_partialF hF 1) (periodic_partialF hF hper 1)) k,
    hc0.1, hc0.2, hc1.1, hc1.2]
  simp only [UnitAddTorus.periodicFreqSq_def, Fin.sum_univ_two, div_one, pow_one]
  ring

private def descendPeriodicH1 {F : (Fin 2 → ℝ) → ℝ}
    (hF : ContDiff ℝ 1 F) (hper : ∀ n : Fin 2 → ℤ, Function.Periodic F fun j ↦ (n j : ℝ)) :
    UnitAddTorus.PeriodicSobolev 2 1 1 :=
  ⟨descendPeriodicLp hF.continuous hper, memPeriodicSobolev_descendPeriodicLp hF hper⟩

private lemma periodicPartialDeriv_descendPeriodicH1 {F : (Fin 2 → ℝ) → ℝ}
    (hF : ContDiff ℝ 1 F) (hper : ∀ n : Fin 2 → ℤ, Function.Periodic F fun j ↦ (n j : ℝ))
    (m : Fin 2) :
    periodicPartialDeriv m (descendPeriodicH1 hF hper) =
      descendPeriodicLp (continuous_partialF hF m) (periodic_partialF hF hper m) := by
  refine UnitAddTorus.eq_of_torusCoeff_eq_periodic zero_lt_one (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [torusCosCoeff_periodicPartialDeriv]
    dsimp only [descendPeriodicH1]
    rw [UnitAddTorus.torusSinCoeff_congr_ae (descendPeriodicLp_ae_vol hF.continuous hper) k,
      UnitAddTorus.torusCosCoeff_congr_ae
        (descendPeriodicLp_ae_vol (continuous_partialF hF m) (periodic_partialF hF hper m)) k]
    exact (torusCoeff_descendPeriodicFn_partialF hF hper m k).1.symm
  · rw [torusSinCoeff_periodicPartialDeriv]
    dsimp only [descendPeriodicH1]
    rw [UnitAddTorus.torusCosCoeff_congr_ae (descendPeriodicLp_ae_vol hF.continuous hper) k,
      UnitAddTorus.torusSinCoeff_congr_ae
        (descendPeriodicLp_ae_vol (continuous_partialF hF m) (periodic_partialF hF hper m)) k]
    exact (torusCoeff_descendPeriodicFn_partialF hF hper m k).2.symm

private def pullbackComp (A₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (u : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (i : Fin 2) (ξ : Fin 2 → ℝ) : ℝ :=
  u (A₀.mulVec ξ) i

private lemma contDiff_pullbackComp (A₀ : Matrix (Fin 2) (Fin 2) ℝ)
    {u : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hu : ContDiff ℝ 1 u) (i : Fin 2) :
    ContDiff ℝ 1 (pullbackComp A₀ u i) :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).contDiff.of_le le_top).comp
    (hu.comp ((Matrix.toLin' A₀).toContinuousLinearMap.contDiff.of_le le_top))

private lemma periodic_pullbackComp (A₀ : Matrix (Fin 2) (Fin 2) ℝ)
    {u : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hper : IsLatticePeriodic A₀ u) (i : Fin 2) :
    ∀ m : Fin 2 → ℤ, Function.Periodic (pullbackComp A₀ u i) fun j ↦ (m j : ℝ) := fun m ξ ↦ by
  simp only [pullbackComp, Matrix.mulVec_add, (isLatticePeriodic_iff_int A₀ u).mp hper]

private lemma partialF_pullbackComp (A₀ : Matrix (Fin 2) (Fin 2) ℝ)
    {u : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hu : ContDiff ℝ 1 u) (i m : Fin 2) (ξ : Fin 2 → ℝ) :
    partialF (pullbackComp A₀ u i) m ξ =
      ∑ r : Fin 2, A₀ r m * jacobianMatrix2D u (A₀.mulVec ξ) i r := by
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := (Matrix.toLin' A₀).toContinuousLinearMap
  have hcomp : HasFDerivAt (pullbackComp A₀ u i)
      ((fderiv ℝ (fun y : Fin 2 → ℝ ↦ u y i) (L ξ)).comp L) ξ :=
    (differentiableAt_pi.mp (hu.differentiable one_ne_zero (L ξ)) i).hasFDerivAt.comp ξ
      L.hasFDerivAt
  rw [partialF, hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hvec : L (Pi.single m (1 : ℝ)) = ∑ r : Fin 2, A₀ r m • Pi.single r (1 : ℝ) := by
    ext s; fin_cases s <;> fin_cases m <;> simp [L, Matrix.mulVec, dotProduct]
  rw [hvec, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_smul, smul_eq_mul, jacobianMatrix2D_apply]
  rfl

private lemma sum_inv_mul_partialF_pullbackComp {A₀ : Matrix (Fin 2) (Fin 2) ℝ}
    (hA₀ : A₀.det ≠ 0) {u : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hu : ContDiff ℝ 1 u)
    (i j : Fin 2) (ξ : Fin 2 → ℝ) :
    (∑ m : Fin 2, A₀⁻¹ m j * partialF (pullbackComp A₀ u i) m ξ) =
      jacobianMatrix2D u (A₀.mulVec ξ) i j := by
  simp_rw [partialF_pullbackComp A₀ hu i]
  have hmul : A₀ * A₀⁻¹ = 1 := Matrix.mul_nonsing_inv A₀ (isUnit_iff_ne_zero.mpr hA₀)
  have hentry : ∀ r c : Fin 2, A₀ r 0 * A₀⁻¹ 0 c + A₀ r 1 * A₀⁻¹ 1 c = if r = c then 1 else 0 := by
    intro r c
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] using congrFun (congrFun hmul r) c
  fin_cases j <;> simp only [Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one]
  · have h00 := hentry 0 0; have h10 := hentry 1 0
    simp only [↓reduceIte, one_ne_zero] at h00 h10
    linear_combination jacobianMatrix2D u (A₀.mulVec ξ) i 0 * h00 +
      jacobianMatrix2D u (A₀.mulVec ξ) i 1 * h10
  · have h01 := hentry 0 1; have h11 := hentry 1 1
    simp only [zero_ne_one, ↓reduceIte] at h01 h11
    linear_combination jacobianMatrix2D u (A₀.mulVec ξ) i 0 * h01 +
      jacobianMatrix2D u (A₀.mulVec ξ) i 1 * h11

/-- Canonical pullback of a $C^1$ $A_0$-periodic vector field $\mathbf{u} : \mathbb{R}^2 \to
\mathbb{R}^2$ to the periodic Sobolev space `PeriodicVecH1` on $[0, 1]^2$. -/
def periodicVecH1OfPeriodic (A₀ : Matrix (Fin 2) (Fin 2) ℝ)
    {u : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hu : ContDiff ℝ 1 u)
    (hper : IsLatticePeriodic A₀ u) : PeriodicVecH1 :=
  WithLp.toLp 2
    (descendPeriodicH1 (contDiff_pullbackComp A₀ hu 0) (periodic_pullbackComp A₀ hper 0),
     descendPeriodicH1 (contDiff_pullbackComp A₀ hu 1) (periodic_pullbackComp A₀ hper 1))

/-- Almost-everywhere pointwise agreement of the first component of `periodicVecH1OfPeriodic`. -/
theorem periodicVecH1OfPeriodic_fst_val_ae (A₀ : Matrix (Fin 2) (Fin 2) ℝ)
    {u : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hu : ContDiff ℝ 1 u)
    (hper : IsLatticePeriodic A₀ u) :
    ∀ᵐ z ∂UnitAddTorus.periodicBoxMeasure 2 1,
      (periodicVecH1OfPeriodic A₀ hu hper).fst.val z =
        u (A₀.mulVec (fun m ↦ (AddCircle.equivIco 1 0 (z m) : ℝ))) 0 :=
  descendPeriodicLp_ae (contDiff_pullbackComp A₀ hu 0).continuous
    (periodic_pullbackComp A₀ hper 0)

/-- Almost-everywhere pointwise agreement of the second component of `periodicVecH1OfPeriodic`. -/
theorem periodicVecH1OfPeriodic_snd_val_ae (A₀ : Matrix (Fin 2) (Fin 2) ℝ)
    {u : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hu : ContDiff ℝ 1 u)
    (hper : IsLatticePeriodic A₀ u) :
    ∀ᵐ z ∂UnitAddTorus.periodicBoxMeasure 2 1,
      (periodicVecH1OfPeriodic A₀ hu hper).snd.val z =
        u (A₀.mulVec (fun m ↦ (AddCircle.equivIco 1 0 (z m) : ℝ))) 1 :=
  descendPeriodicLp_ae (contDiff_pullbackComp A₀ hu 1).continuous
    (periodic_pullbackComp A₀ hper 1)

/-- Almost-everywhere agreement between `latticeGradEntry` of `periodicVecH1OfPeriodic` and
the pulled-back classical Jacobian `jacobianMatrix2D u`. -/
theorem latticeGradEntry_periodicVecH1OfPeriodic_ae (A₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (hA₀ : A₀.det ≠ 0) {u : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hu : ContDiff ℝ 1 u)
    (hper : IsLatticePeriodic A₀ u) (i j : Fin 2) :
    ∀ᵐ z ∂UnitAddTorus.periodicBoxMeasure 2 1,
      latticeGradEntry A₀ (periodicVecH1OfPeriodic A₀ hu hper) i j z =
        jacobianMatrix2D u
          (A₀.mulVec (fun m ↦ (AddCircle.equivIco 1 0 (z m) : ℝ))) i j := by
  let U := periodicVecH1OfPeriodic A₀ hu hper
  let compH1 : UnitAddTorus.PeriodicSobolev 2 1 1 := if i = 0 then U.fst else U.snd
  have hcomp_eq : compH1 =
      descendPeriodicH1 (contDiff_pullbackComp A₀ hu i) (periodic_pullbackComp A₀ hper i) := by
    fin_cases i <;> rfl
  have hderiv : ∀ m : Fin 2, ∀ᵐ z ∂UnitAddTorus.periodicBoxMeasure 2 1,
      periodicPartialDeriv m compH1 z =
        partialF (pullbackComp A₀ u i) m (fun r ↦ (AddCircle.equivIco 1 0 (z r) : ℝ)) := fun m ↦ by
    rw [hcomp_eq, periodicPartialDeriv_descendPeriodicH1]
    exact descendPeriodicLp_ae (continuous_partialF (contDiff_pullbackComp A₀ hu i) m)
      (periodic_partialF (contDiff_pullbackComp A₀ hu i) (periodic_pullbackComp A₀ hper i) m)
  have hsum_ae : ∀ᵐ z ∂UnitAddTorus.periodicBoxMeasure 2 1,
      latticeGradEntry A₀ U i j z =
        A₀⁻¹ 0 j * periodicPartialDeriv 0 compH1 z +
          A₀⁻¹ 1 j * periodicPartialDeriv 1 compH1 z := by
    filter_upwards [Lp.coeFn_add (A₀⁻¹ 0 j • periodicPartialDeriv 0 compH1)
        (A₀⁻¹ 1 j • periodicPartialDeriv 1 compH1),
      Lp.coeFn_smul (A₀⁻¹ 0 j) (periodicPartialDeriv 0 compH1),
      Lp.coeFn_smul (A₀⁻¹ 1 j) (periodicPartialDeriv 1 compH1)] with z ha hs0 hs1
    rw [latticeGradEntry_def, Fin.sum_univ_two]
    change (A₀⁻¹ 0 j • periodicPartialDeriv 0 compH1 +
      A₀⁻¹ 1 j • periodicPartialDeriv 1 compH1) z = _
    rw [ha, Pi.add_apply, hs0, hs1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  filter_upwards [hsum_ae, hderiv 0, hderiv 1] with z hz hd0 hd1
  rw [hz, hd0, hd1]
  simpa only [Fin.sum_univ_two] using
    sum_inv_mul_partialF_pullbackComp hA₀ hu i j (fun r ↦ (AddCircle.equivIco 1 0 (z r) : ℝ))

/-- Almost-everywhere agreement between `latticeDiv` of `periodicVecH1OfPeriodic` and `div2D u`. -/
theorem latticeDiv_periodicVecH1OfPeriodic_ae (A₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (hA₀ : A₀.det ≠ 0) {u : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hu : ContDiff ℝ 1 u)
    (hper : IsLatticePeriodic A₀ u) :
    ∀ᵐ z ∂UnitAddTorus.periodicBoxMeasure 2 1,
      latticeDiv A₀ (periodicVecH1OfPeriodic A₀ hu hper) z =
        div2D u (A₀.mulVec (fun m ↦ (AddCircle.equivIco 1 0 (z m) : ℝ))) := by
  let U := periodicVecH1OfPeriodic A₀ hu hper
  filter_upwards [Lp.coeFn_add (latticeGradEntry A₀ U 0 0) (latticeGradEntry A₀ U 1 1),
    latticeGradEntry_periodicVecH1OfPeriodic_ae A₀ hA₀ hu hper 0 0,
    latticeGradEntry_periodicVecH1OfPeriodic_ae A₀ hA₀ hu hper 1 1] with z hadd h00 h11
  rw [latticeDiv_def, hadd, Pi.add_apply, h00, h11]
  simp [div2D_def, Matrix.trace, Matrix.diag, Fin.sum_univ_two]

/-- Almost-everywhere agreement between `latticeStrainEntry` of `periodicVecH1OfPeriodic` and
`linearStrain2D u`. -/
theorem latticeStrainEntry_periodicVecH1OfPeriodic_ae (A₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (hA₀ : A₀.det ≠ 0) {u : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hu : ContDiff ℝ 1 u)
    (hper : IsLatticePeriodic A₀ u) (i j : Fin 2) :
    ∀ᵐ z ∂UnitAddTorus.periodicBoxMeasure 2 1,
      latticeStrainEntry A₀ (periodicVecH1OfPeriodic A₀ hu hper) i j z =
        linearStrain2D u (A₀.mulVec (fun m ↦ (AddCircle.equivIco 1 0 (z m) : ℝ))) i j := by
  let U := periodicVecH1OfPeriodic A₀ hu hper
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ)
        (latticeGradEntry A₀ U i j + latticeGradEntry A₀ U j i),
      Lp.coeFn_add (latticeGradEntry A₀ U i j) (latticeGradEntry A₀ U j i),
      latticeGradEntry_periodicVecH1OfPeriodic_ae A₀ hA₀ hu hper i j,
      latticeGradEntry_periodicVecH1OfPeriodic_ae A₀ hA₀ hu hper j i] with z hs ha hij hji
  rw [latticeStrainEntry_def, hs, Pi.smul_apply, ha, Pi.add_apply, smul_eq_mul, hij, hji,
    linearStrain2D_def, symmStrainMat_apply]

private lemma integral_unitCell_eq_torus {A₀ : Matrix (Fin 2) (Fin 2) ℝ} (hA₀ : A₀.det ≠ 0)
    {G : (Fin 2 → ℝ) → ℝ} (hG_cont : Continuous G) (hG_per : IsLatticePeriodic A₀ G) :
    ∫ x in unitCell A₀, G x =
      |A₀.det| * ∫ z : UnitAddTorus (Fin 2),
        G (A₀.mulVec (fun m ↦ (AddCircle.equivIco 1 0 (z m) : ℝ))) := by
  let boxIco : Set (Fin 2 → ℝ) := Set.univ.pi fun _ : Fin 2 ↦ Set.Ico (0 : ℝ) 1
  have hboxIco_meas : MeasurableSet boxIco := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hlin : LinearMap.det (Matrix.toLin' A₀) ≠ 0 := by rwa [LinearMap.det_toLin']
  let e : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
    (LinearMap.equivOfDetNeZero (Matrix.toLin' A₀) hlin).toContinuousLinearEquiv
  have hunitCell : unitCell A₀ = e '' boxIco := by
    rw [unitCell_def]; ext x
    exact ⟨fun ⟨s, hs, hx⟩ ↦ ⟨s, fun i _ ↦ hs i, hx.symm⟩,
      fun ⟨s, hs, hx⟩ ↦ ⟨s, fun i ↦ hs i (Set.mem_univ i), hx.symm⟩⟩
  have hcov : ∫ x in unitCell A₀, G x = |A₀.det| * ∫ s in boxIco, G (A₀.mulVec s) := by
    rw [hunitCell, MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hboxIco_meas
      (fun s _ ↦ e.hasFDerivAt.hasFDerivWithinAt) e.injective.injOn G]
    have hdet : |(e : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)).det| = |A₀.det| := by
      congr 1; exact LinearMap.det_toLin' A₀
    simp only [hdet, smul_eq_mul]
    exact MeasureTheory.integral_const_mul _ _
  let H : (Fin 2 → ℝ) → ℝ := fun s ↦ G (A₀.mulVec s)
  have hH_cont : Continuous H := hG_cont.comp (Matrix.toLin' A₀).toContinuousLinearMap.continuous
  have hH_per : ∀ m : Fin 2 → ℤ, Function.Periodic H fun j ↦ (m j : ℝ) := fun m s ↦ by
    simp only [H, Matrix.mulVec_add, (isLatticePeriodic_iff_int A₀ G).mp hG_per]
  let g : UnitAddTorus (Fin 2) → ℝ := descendPeriodicFn hH_cont hH_per
  have hg_cont : Continuous g := continuous_descendPeriodicFn hH_cont hH_per
  let boxIoc : Set (Fin 2 → ℝ) := Set.univ.pi fun _ : Fin 2 ↦ Set.Ioc (0 : ℝ) 1
  have hae_set : boxIoc =ᵐ[volume] boxIco := by
    rw [MeasureTheory.volume_pi]; exact Measure.ae_eq_set_pi fun _ _ ↦ Ico_ae_eq_Ioc.symm
  let q : (Fin 2 → ℝ) → UnitAddTorus (Fin 2) := fun s i ↦ (s i : UnitAddCircle)
  have hq_mp : MeasurePreserving q (volume.restrict boxIco)
      (volume : Measure (UnitAddTorus (Fin 2))) := by
    have hm : MeasurePreserving (fun x : ℝ ↦ (x : UnitAddCircle))
        (volume.restrict (Set.Ioc (0 : ℝ) 1)) volume := by
      simpa only [zero_add] using UnitAddCircle.measurePreserving_mk 0
    have hpi := MeasureTheory.measurePreserving_pi _ _ fun (_ : Fin 2) ↦ hm
    rw [← Measure.restrict_pi_pi, ← MeasureTheory.volume_pi, Measure.restrict_congr_set hae_set,
      ← MeasureTheory.volume_pi] at hpi
    exact hpi
  have hint_torus : ∫ z : UnitAddTorus (Fin 2), g z = ∫ s in boxIco, H s := by
    have hfm : AEStronglyMeasurable g (Measure.map q (volume.restrict boxIco)) :=
      hq_mp.map_eq.symm ▸ hg_cont.aestronglyMeasurable
    rw [← hq_mp.map_eq, MeasureTheory.integral_map hq_mp.aemeasurable hfm]
    exact MeasureTheory.setIntegral_congr_fun hboxIco_meas fun s _ ↦
      descendPeriodicFn_coe hH_cont hH_per s
  have hg_eq : (fun z : UnitAddTorus (Fin 2) ↦
      G (A₀.mulVec (fun m ↦ (AddCircle.equivIco 1 0 (z m) : ℝ)))) = g :=
    funext fun z ↦ (descendPeriodicFn_apply hH_cont hH_per z).symm
  rw [hcov, hg_eq, hint_torus]

private lemma norm_sq_periodicLp_eq_integral
    {fLp : MeasureTheory.Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1)}
    {f : UnitAddTorus (Fin 2) → ℝ}
    (hae : (fLp : UnitAddTorus (Fin 2) → ℝ) =ᵐ[UnitAddTorus.periodicBoxMeasure 2 1] f) :
    ‖fLp‖ ^ 2 = ∫ z : UnitAddTorus (Fin 2), f z ^ 2 := by
  let fVol := UnitAddTorus.periodicL2ToVolCLE 2 zero_lt_one fLp
  have hnorm : ‖fLp‖ ^ 2 = ∫ z : UnitAddTorus (Fin 2), fVol z * fVol z := by
    rw [UnitAddTorus.norm_sq_periodicBoxMeasure_eq zero_lt_one fLp, one_pow, one_mul,
      ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    change ⟪fVol z, fVol z⟫_ℝ = fVol z * fVol z
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hnorm]
  refine integral_congr_ae ?_
  filter_upwards [UnitAddTorus.coeFn_periodicL2ToVolCLE zero_lt_one fLp,
    (UnitAddTorus.ae_periodicBoxMeasure_iff zero_lt_one).1 hae] with z h1 h2
  rw [h1, h2, sq]

private lemma continuous_pullback_jacobian (A₀ : Matrix (Fin 2) (Fin 2) ℝ) (hA₀ : A₀.det ≠ 0)
    {u : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hu : ContDiff ℝ 1 u)
    (hper : IsLatticePeriodic A₀ u) (i j : Fin 2) :
    Continuous (fun z : UnitAddTorus (Fin 2) ↦
      jacobianMatrix2D u (A₀.mulVec (fun m ↦ (AddCircle.equivIco 1 0 (z m) : ℝ))) i j) := by
  let g0 := descendPeriodicFn (continuous_partialF (contDiff_pullbackComp A₀ hu i) 0)
    (periodic_partialF (contDiff_pullbackComp A₀ hu i) (periodic_pullbackComp A₀ hper i) 0)
  let g1 := descendPeriodicFn (continuous_partialF (contDiff_pullbackComp A₀ hu i) 1)
    (periodic_partialF (contDiff_pullbackComp A₀ hu i) (periodic_pullbackComp A₀ hper i) 1)
  have heq : (fun z : UnitAddTorus (Fin 2) ↦
      jacobianMatrix2D u (A₀.mulVec (fun m ↦ (AddCircle.equivIco 1 0 (z m) : ℝ))) i j) =
      fun z ↦ A₀⁻¹ 0 j * g0 z + A₀⁻¹ 1 j * g1 z := by
    ext z; dsimp only [g0, g1]; rw [descendPeriodicFn_apply, descendPeriodicFn_apply]
    simpa only [Fin.sum_univ_two] using
      (sum_inv_mul_partialF_pullbackComp hA₀ hu i j
        (fun m ↦ (AddCircle.equivIco 1 0 (z m) : ℝ))).symm
  rw [heq]
  exact ((continuous_descendPeriodicFn _ _).const_mul _).add
    ((continuous_descendPeriodicFn _ _).const_mul _)

private lemma continuous_intralayerDensity_of_contDiff (lam mu : ℝ)
    {u : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hu : ContDiff ℝ 1 u) :
    Continuous (intralayerDensity lam mu u) := by
  have hu_diff : Differentiable ℝ u := hu.differentiable one_ne_zero
  have hcont_fderiv : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  have hcont_jac : ∀ i j : Fin 2, Continuous fun x ↦ jacobianMatrix2D u x i j := fun i j ↦ by
    have heq : (fun x ↦ jacobianMatrix2D u x i j) = fun x ↦ fderiv ℝ u x (Pi.single j 1) i := by
      ext x
      have hproj : HasFDerivAt (fun y ↦ u y i)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp (fderiv ℝ u x))
          x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt.comp x
          (hu_diff x).hasFDerivAt
      rw [jacobianMatrix2D_apply, hproj.fderiv]; rfl
    rw [heq]
    exact (continuous_apply i).comp
      ((ContinuousLinearMap.apply ℝ (Fin 2 → ℝ) (Pi.single j 1)).continuous.comp hcont_fderiv)
  have hdiv : Continuous (div2D u) := by
    have h : div2D u = fun x ↦ jacobianMatrix2D u x 0 0 + jacobianMatrix2D u x 1 1 := by
      ext x; simp [div2D_def, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    rw [h]; exact (hcont_jac 0 0).add (hcont_jac 1 1)
  have hls : ∀ i j : Fin 2, Continuous fun x ↦ linearStrain2D u x i j := fun i j ↦ by
    simp_rw [linearStrain2D_def, symmStrainMat_apply]
    exact ((hcont_jac i j).add (hcont_jac j i)).const_mul _
  have heq : intralayerDensity lam mu u = fun x ↦
      (lam / 2) * (div2D u x) ^ 2 +
        mu * (((linearStrain2D u x 0 0) ^ 2 + (linearStrain2D u x 0 1) ^ 2) +
          ((linearStrain2D u x 1 0) ^ 2 + (linearStrain2D u x 1 1) ^ 2)) := by
    ext x; rw [intralayerDensity_def, frobInner2D_explicit]; ring
  rw [heq]
  exact ((hdiv.pow 2).const_mul (lam / 2)).add
    (((((hls 0 0).pow 2).add ((hls 0 1).pow 2)).add
      (((hls 1 0).pow 2).add ((hls 1 1).pow 2))).const_mul mu)

private lemma isLatticePeriodic_intralayerDensity_of_contDiff
    (A₀ : Matrix (Fin 2) (Fin 2) ℝ) (lam mu : ℝ)
    {u : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hu : ContDiff ℝ 1 u) (hper : IsLatticePeriodic A₀ u) :
    IsLatticePeriodic A₀ (intralayerDensity lam mu u) := by
  have hu_diff : Differentiable ℝ u := hu.differentiable one_ne_zero
  rw [isLatticePeriodic_iff]
  intro x r hr
  have hjac : jacobianMatrix2D u (x + r) = jacobianMatrix2D u x := by
    ext i j
    rw [jacobianMatrix2D_apply, jacobianMatrix2D_apply]
    have hd : HasFDerivAt (fun y ↦ u y i)
        ((fderiv ℝ (fun y ↦ u y i) (x + r)).comp (ContinuousLinearMap.id ℝ (Fin 2 → ℝ))) x := by
      have hcomp := (differentiableAt_pi.mp (hu_diff (x + r)) i).hasFDerivAt.comp x
        ((hasFDerivAt_id x).add_const r)
      refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
      simpa using (congrFun ((isLatticePeriodic_iff A₀ u).mp hper y r hr) i).symm
    rw [ContinuousLinearMap.comp_id] at hd
    rw [hd.fderiv]
  rw [intralayerDensity_def, intralayerDensity_def, div2D_def, div2D_def,
    linearStrain2D_def, linearStrain2D_def, hjac]

/-- Mean-zero preservation under `periodicVecH1OfPeriodic`. -/
theorem periodicVecH1OfPeriodic_mem_zeroMeanH1 (A₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (hA₀ : A₀.det ≠ 0) {u : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hu : ContDiff ℝ 1 u)
    (hper : IsLatticePeriodic A₀ u) (hmean : ∫ x in unitCell A₀, u x = 0) :
    periodicVecH1OfPeriodic A₀ hu hper ∈ PeriodicVecZeroMeanH1 := by
  rw [mem_periodicVecZeroMeanH1_iff, UnitAddTorus.isPeriodicZeroMean_iff,
    UnitAddTorus.isPeriodicZeroMean_iff]
  have hcomp_mean : ∀ i : Fin 2, ∫ x in unitCell A₀, u x i = 0 := fun i ↦ by
    have hint : IntegrableOn u (unitCell A₀) :=
      (hu.continuous.continuousOn.integrableOn_compact
        ((isCompact_univ_pi fun _ ↦ isCompact_Icc).image
          (Matrix.toLin' A₀).continuous_of_finiteDimensional)).mono_set
        (fun x hx ↦ by
          obtain ⟨s, hs, rfl⟩ := (mem_unitCell A₀ x).mp hx
          exact ⟨s, fun j _ ↦ ⟨(hs j).1, (hs j).2.le⟩, rfl⟩)
    have heval := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).integral_comp_comm
      hint
    change ∫ x in unitCell A₀, u x i = (∫ x in unitCell A₀, u x) i at heval
    rw [heval, hmean, Pi.zero_apply]
  have hdet_pos : 0 < |A₀.det| := abs_pos.mpr hA₀
  have hzero : ∀ i : Fin 2,
      UnitAddTorus.torusCosCoeff
        (if i = 0 then (periodicVecH1OfPeriodic A₀ hu hper).fst.val
         else (periodicVecH1OfPeriodic A₀ hu hper).snd.val) 0 = 0 := fun i ↦ by
    have hae : ((if i = 0 then (periodicVecH1OfPeriodic A₀ hu hper).fst.val
        else (periodicVecH1OfPeriodic A₀ hu hper).snd.val : UnitAddTorus (Fin 2) → ℝ)) =ᵐ[volume]
        fun z ↦ u (A₀.mulVec (fun m ↦ (AddCircle.equivIco 1 0 (z m) : ℝ))) i := by
      fin_cases i
      · exact (UnitAddTorus.ae_periodicBoxMeasure_iff zero_lt_one).1
          (periodicVecH1OfPeriodic_fst_val_ae A₀ hu hper)
      · exact (UnitAddTorus.ae_periodicBoxMeasure_iff zero_lt_one).1
          (periodicVecH1OfPeriodic_snd_val_ae A₀ hu hper)
    rw [UnitAddTorus.torusCosCoeff_congr_ae hae 0, UnitAddTorus.torusCosCoeff_zero]
    have hcov := integral_unitCell_eq_torus hA₀
      ((continuous_apply i).comp hu.continuous) (fun x r hr ↦ by simp [hper x r hr])
    change ∫ x in unitCell A₀, u x i =
        |A₀.det| * ∫ z : UnitAddTorus (Fin 2),
          u (A₀.mulVec (fun m ↦ (AddCircle.equivIco 1 0 (z m) : ℝ))) i at hcov
    rw [hcomp_mean i] at hcov
    exact (mul_eq_zero.mp hcov.symm).resolve_left hdet_pos.ne'
  exact ⟨by simpa using hzero 0, by simpa using hzero 1⟩

/-- Exact intralayer elastic energy equality between `latticeIntralayerEnergy` on
`periodicVecH1OfPeriodic A₀ hu hper` and `intralayerEnergy A₀ lam mu u`. -/
theorem latticeIntralayerEnergy_periodicVecH1OfPeriodic (A₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (hA₀ : A₀.det ≠ 0) (lam mu : ℝ) {u : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hu : ContDiff ℝ 1 u) (hper : IsLatticePeriodic A₀ u) :
    latticeIntralayerEnergy A₀ lam mu (periodicVecH1OfPeriodic A₀ hu hper) =
      intralayerEnergy A₀ lam mu u := by
  let U := periodicVecH1OfPeriodic A₀ hu hper
  let ξz : UnitAddTorus (Fin 2) → Fin 2 → ℝ := fun z m ↦ (AddCircle.equivIco 1 0 (z m) : ℝ)
  let dTorus : UnitAddTorus (Fin 2) → ℝ := fun z ↦ div2D u (A₀.mulVec (ξz z))
  let sTorus : Fin 2 → Fin 2 → UnitAddTorus (Fin 2) → ℝ :=
    fun i j z ↦ linearStrain2D u (A₀.mulVec (ξz z)) i j
  have hjac_cont := fun i j ↦ continuous_pullback_jacobian A₀ hA₀ hu hper i j
  have hd_cont : Continuous dTorus := by
    have heq : dTorus = fun z ↦
        jacobianMatrix2D u (A₀.mulVec (ξz z)) 0 0 +
          jacobianMatrix2D u (A₀.mulVec (ξz z)) 1 1 := by
      ext z; simp [dTorus, div2D_def, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    rw [heq]; exact (hjac_cont 0 0).add (hjac_cont 1 1)
  have hs_cont : ∀ i j : Fin 2, Continuous (sTorus i j) := fun i j ↦ by
    have heq : sTorus i j = fun z ↦
        (1 / 2 : ℝ) * (jacobianMatrix2D u (A₀.mulVec (ξz z)) i j +
          jacobianMatrix2D u (A₀.mulVec (ξz z)) j i) := by
      ext z; simp [sTorus, linearStrain2D_def, symmStrainMat_apply]
    rw [heq]; exact ((hjac_cont i j).add (hjac_cont j i)).const_mul _
  have hdiv_sq : ‖latticeDiv A₀ U‖ ^ 2 = ∫ z : UnitAddTorus (Fin 2), dTorus z ^ 2 :=
    norm_sq_periodicLp_eq_integral (latticeDiv_periodicVecH1OfPeriodic_ae A₀ hA₀ hu hper)
  have hstrain_sq : ∀ i j : Fin 2,
      ‖latticeStrainEntry A₀ U i j‖ ^ 2 = ∫ z : UnitAddTorus (Fin 2), sTorus i j z ^ 2 :=
    fun i j ↦ norm_sq_periodicLp_eq_integral
      (latticeStrainEntry_periodicVecH1OfPeriodic_ae A₀ hA₀ hu hper i j)
  have hd_int : Integrable (fun z : UnitAddTorus (Fin 2) ↦ (lam / 2) * dTorus z ^ 2) :=
    ((hd_cont.pow 2).const_mul (lam / 2)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hs_int : ∀ i j : Fin 2,
      Integrable (fun z : UnitAddTorus (Fin 2) ↦ mu * sTorus i j z ^ 2) := fun i j ↦
    (((hs_cont i j).pow 2).const_mul mu).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hs0 : Integrable (fun z ↦ mu * sTorus 0 0 z ^ 2 + mu * sTorus 0 1 z ^ 2) volume :=
    (hs_int 0 0).add (hs_int 0 1)
  have hs1 : Integrable (fun z ↦ mu * sTorus 1 0 z ^ 2 + mu * sTorus 1 1 z ^ 2) volume :=
    (hs_int 1 0).add (hs_int 1 1)
  have hs01 : Integrable
      (fun z ↦ (mu * sTorus 0 0 z ^ 2 + mu * sTorus 0 1 z ^ 2) +
        (mu * sTorus 1 0 z ^ 2 + mu * sTorus 1 1 z ^ 2)) volume :=
    hs0.add hs1
  have hsum_int :
      (lam / 2) * ‖latticeDiv A₀ U‖ ^ 2 +
          mu * ∑ i : Fin 2, ∑ j : Fin 2, ‖latticeStrainEntry A₀ U i j‖ ^ 2 =
        ∫ z : UnitAddTorus (Fin 2), intralayerDensity lam mu u (A₀.mulVec (ξz z)) := by
    rw [hdiv_sq]
    simp_rw [hstrain_sq, Fin.sum_univ_two, mul_add, ← integral_const_mul]
    rw [← integral_add (hs_int 0 0) (hs_int 0 1), ← integral_add (hs_int 1 0) (hs_int 1 1),
      ← integral_add hs0 hs1, ← integral_add hd_int hs01]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [intralayerDensity_def, frobInner2D_explicit, dTorus, sTorus]
    ring
  rw [latticeIntralayerEnergy_def]
  change |A₀.det| * ((lam / 2) * ‖latticeDiv A₀ U‖ ^ 2 +
      mu * ∑ i : Fin 2, ∑ j : Fin 2, ‖latticeStrainEntry A₀ U i j‖ ^ 2) =
    intralayerEnergy A₀ lam mu u
  rw [hsum_int, ← integral_unitCell_eq_torus hA₀
    (continuous_intralayerDensity_of_contDiff lam mu hu)
    (isLatticePeriodic_intralayerDensity_of_contDiff A₀ lam mu hu hper),
    intralayerEnergy_def]

/-- Existential packaging of the $C^1$ lattice-periodic pullback to `PeriodicVecH1`. -/
theorem exists_periodicVecH1_pullback (A₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (hA₀ : A₀.det ≠ 0) {u : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hu : ContDiff ℝ 1 u)
    (hper : IsLatticePeriodic A₀ u) :
    ∃ U : PeriodicVecH1,
      (∀ᵐ z ∂UnitAddTorus.periodicBoxMeasure 2 1,
        U.fst.val z =
          u (A₀.mulVec (fun m ↦ (AddCircle.equivIco 1 0 (z m) : ℝ))) 0) ∧
      (∀ᵐ z ∂UnitAddTorus.periodicBoxMeasure 2 1,
        U.snd.val z =
          u (A₀.mulVec (fun m ↦ (AddCircle.equivIco 1 0 (z m) : ℝ))) 1) ∧
      (∀ i j : Fin 2, ∀ᵐ z ∂UnitAddTorus.periodicBoxMeasure 2 1,
        latticeGradEntry A₀ U i j z =
          jacobianMatrix2D u
            (A₀.mulVec (fun m ↦ (AddCircle.equivIco 1 0 (z m) : ℝ))) i j) ∧
      ∀ lam mu : ℝ, latticeIntralayerEnergy A₀ lam mu U = intralayerEnergy A₀ lam mu u :=
  ⟨periodicVecH1OfPeriodic A₀ hu hper,
    periodicVecH1OfPeriodic_fst_val_ae A₀ hu hper,
    periodicVecH1OfPeriodic_snd_val_ae A₀ hu hper,
    latticeGradEntry_periodicVecH1OfPeriodic_ae A₀ hA₀ hu hper,
    fun lam mu ↦ latticeIntralayerEnergy_periodicVecH1OfPeriodic A₀ hA₀ lam mu hu hper⟩

end PullbackBridge

end Papers.arxiv_2211_12274

end
