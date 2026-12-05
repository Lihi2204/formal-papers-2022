module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Balaji, Klara Nosan, Mahsa
   Shirmohammadi, James Worrell, "Identity Testing for Radical Expressions", arXiv:2202.07961,
   https://arxiv.org/abs/2202.07961. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.NumberField.Basic
public import Papers.arxiv_2202_07961.Defs
public import Papers.arxiv_2202_07961.ExplicitFormulaContour
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Psi
public import TauCeti.NumberTheory.LFunctions.GammaFactor.Basic

import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import TauCeti.Analysis.Complex.GrowthOrder
import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.DedekindZeta
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Basic
import TauCeti.NumberTheory.LFunctions.DedekindZeta.PartialZeta
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Unfolding
import TauCeti.NumberTheory.LFunctions.Theta.Mellin.Kernel
import TauCeti.NumberTheory.LFunctions.Theta.Mellin.Pair
import TauCeti.NumberTheory.LFunctions.Theta.UnitFundamentalDomain
import TauCeti.NumberTheory.LSeries.MellinGrowth
import TauCeti.NumberTheory.NumberField.Global.RayClass.Basic

/-!
# Dedekind Zeta Functions as `StandardLData` (`arXiv:2202.07961`)

This module constructs `dedekindZetaData K : TauCeti.LFunctions.AnalyticLFunctionData` and
`dedekindStandardLData K : StandardLData` for any number field `K` on top of TauCeti's
Mellin-kernel unfolding (`TauCeti.LFunctions.mellinKernelFEPair`), proving:

- Exact Dirichlet-series agreement `Λ_K(s) = |Δ_K|^(s/2) Γ_ℝ(s)^{r₁} Γ_ℂ(s)^{r₂} ζ_K(s)` on
  `Re s > 1`.
- Meromorphic continuation with simple poles at `0` and `1` and explicit entire completion
  `dedekindEntireCompletion K`.
- Self-dual functional equation `Λ_K(1 - s) = Λ_K(s)`.
- Growth order `≤ 1` via `WeakFEPair.orderLE_Λ₀_of_norm_sub_le_exp_neg_mul_rpow`.
- Nonvanishing on `Re s ≥ 1` via the `3 + 4 cos θ + cos 2θ ≥ 0` inequality on
  `TauCeti.primeVonMangoldtCoeff K Set.univ`.
- Exact correspondence between critical-strip zeros of `dedekindEntireCompletion K` and
  `TauCeti.LFunctions.dedekindZetaC K`.

All declarations live in `namespace Papers.arxiv_2202_07961` under standard Lean axioms.
-/

public section

open Complex Filter Topology Real NumberField NumberField.InfinitePlace TauCeti TauCeti.LFunctions
  TauCeti.GlobalNumberFields TauCeti.NumberField.mixedEmbedding
open scoped BigOperators NumberField nonZeroDivisors ComplexConjugate Pointwise

namespace Papers.arxiv_2202_07961

section DedekindCompletion

variable (K : Type*) [Field K] [NumberField K]

/-- Chosen invertible fractional ideal representative whose ideal class is `c⁻¹`. -/
private noncomputable def rayClassRep
    (c : RayClassGroup (Modulus.one K)) : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  idealsPrimeToEquiv (Modulus.support_one (K := K))
    (Classical.choose (rayClassMk_surjective (Modulus.one K) c⁻¹))

private lemma rayClassMk_rayClassRep (c : RayClassGroup (Modulus.one K)) :
    rayClassMk (Modulus.one K)
      ((idealsPrimeToEquiv (Modulus.support_one (K := K))).symm (rayClassRep K c)) = c⁻¹ := by
  simp only [rayClassRep, MulEquiv.symm_apply_apply]
  exact Classical.choose_spec (rayClassMk_surjective (Modulus.one K) c⁻¹)

/-- Mellin functional-equation pair attached to an ideal class `c` of `K`. -/
private noncomputable def dedekindClassFEPair
    (c : RayClassGroup (Modulus.one K)) : FEPairWithLevel ℂ :=
  mellinKernelFEPair isUnitFundamentalDomain_unitFundamentalDomain
    (NumberField.mixedEmbedding.idealLattice K (rayClassRep K c))

/-- The completed Dedekind zeta function
`Λ_K(s) = |Δ_K|^(s/2) Γ_ℝ(s)^{r₁} Γ_ℂ(s)^{r₂} ζ_K(s)` continued meromorphically to `ℂ`. -/
noncomputable def completedDedekindZeta (s : ℂ) : ℂ :=
  let _ : Fintype (RayClassGroup (Modulus.one K)) := Fintype.ofFinite _
  ∑ c : RayClassGroup (Modulus.one K), (dedekindClassFEPair K c).Λ (s / 2)

/-- The pole-cleared entire completion of the Dedekind zeta function, equal to
`s * (s - 1) * completedDedekindZeta K s` away from `{0, 1}`. -/
noncomputable def dedekindEntireCompletion (s : ℂ) : ℂ :=
  let _ : Fintype (RayClassGroup (Modulus.one K)) := Fintype.ofFinite _
  ∑ c : RayClassGroup (Modulus.one K),
    (s * (s - 1) * (dedekindClassFEPair K c).toWeakFEPair.Λ₀ (s / 2) +
      2 * (mellinConstant K : ℂ))

/-- Key archimedean + covolume algebraic simplification: the prefactor in
`hasMellin_mellinKernel_idealLattice_sub_mellinConstant` collapses identically to
`|discr K|^(s/2) * Γ_ℝ(s)^{r₁} * Γ_ℂ(s)^{r₂}`. -/
private lemma covolume_arch_prefactor_eq (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (s : ℂ) {cov : ℝ}
    (hcov_val : cov =
      (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
        (2⁻¹ : ℝ) ^ nrComplexPlaces K * Real.sqrt |(NumberField.discr K : ℝ)|) :
    (2 : ℂ) ^ nrComplexPlaces K *
      ((cov ^ 2 : ℝ) : ℂ) ^ (s / 2) *
      ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) : ℂ) ^ (-s) *
      (Gammaℝ s ^ nrRealPlaces K * Gammaℝ (2 * s) ^ nrComplexPlaces K) =
    (((NumberField.discr K).natAbs : ℕ) : ℂ) ^ (s / 2) *
      (Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K) := by
  set r₁ := nrRealPlaces K
  set r₂ := nrComplexPlaces K
  set N_I : ℝ := (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ)
  set D : ℝ := ((NumberField.discr K).natAbs : ℝ)
  have hNI_pos : 0 < N_I := by
    have hq : (0 : ℚ) < FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) :=
      lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
        (Ne.symm (mt FractionalIdeal.absNorm_eq_zero_iff.mp I.ne_zero))
    exact Rat.cast_pos.mpr hq
  have hD_pos : 0 < D := Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))
  have hcov : cov ^ 2 = N_I ^ 2 * ((2⁻¹ : ℝ) ^ r₂) ^ 2 * D := by
    rw [hcov_val, mul_pow, mul_pow]
    have hsq : Real.sqrt |(NumberField.discr K : ℝ)| ^ 2 = D := by
      rw [Real.sq_sqrt (abs_nonneg _), ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [hsq]
  have h2pow : ((2⁻¹ : ℝ) ^ r₂) ^ 2 = ((2 : ℝ) ^ (2 * r₂))⁻¹ := by
    rw [inv_pow, inv_pow, ← pow_mul, mul_comm]
  have hpow_split :
      ((cov ^ 2 : ℝ) : ℂ) ^ (s / 2) =
      (N_I : ℂ) ^ s * ((2 : ℂ) ^ (-s)) ^ r₂ * (D : ℂ) ^ (s / 2) := by
    rw [hcov, h2pow, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) hD_pos.le,
      Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
    have h1 : (((N_I ^ 2 : ℝ) : ℂ)) ^ (s / 2) = (N_I : ℂ) ^ s := by
      rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (pow_ne_zero 2 hNI_pos.ne')),
        Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hNI_pos.ne'),
        ← Complex.ofReal_log (by positivity), Real.log_pow, ← Complex.ofReal_log hNI_pos.le]
      congr 1; push_cast; ring
    have h2 : ((((2 : ℝ) ^ (2 * r₂))⁻¹ : ℝ) : ℂ) ^ (s / 2) = ((2 : ℂ) ^ (-s)) ^ r₂ := by
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (2 * r₂) := by positivity
      have hrhs : ((2 : ℂ) ^ (-s)) ^ r₂ = (2 : ℂ) ^ (-s * (r₂ : ℂ)) := by
        rw [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0),
          Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0), ← Complex.exp_nat_mul]
        congr 1; ring
      rw [hrhs, Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (inv_ne_zero hpos2.ne')),
        Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0),
        ← Complex.ofReal_log (inv_nonneg.mpr hpos2.le), Real.log_inv, Real.log_pow,
        show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; push_cast; ring
    rw [h1, h2]
  have hGC : ∀ w : ℂ, (2 : ℂ) * (2 : ℂ) ^ (-w) * Gammaℝ (2 * w) = Gammaℂ w := by
    intro w
    rw [Complex.Gammaℂ_def, Complex.Gammaℝ_def]
    have h2pi : (2 * (Real.pi : ℂ)) ^ (-w) = (2 : ℂ) ^ (-w) * (Real.pi : ℂ) ^ (-w) := by
      have h := Complex.mul_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 2) Real.pi_pos.le (-w)
      simpa using h
    rw [h2pi, show -(2 * w) / 2 = -w by ring, show 2 * w / 2 = w by ring]
    ring
  rw [hpow_split]
  have hNI_cancel : (N_I : ℂ) ^ s * (N_I : ℂ) ^ (-s) = 1 := by
    rw [← Complex.cpow_add _ _ (ofReal_ne_zero.mpr hNI_pos.ne'), add_neg_cancel, Complex.cpow_zero]
  have hmul_pow : (2 : ℂ) ^ r₂ * ((2 : ℂ) ^ (-s)) ^ r₂ * Gammaℝ (2 * s) ^ r₂ = Gammaℂ s ^ r₂ := by
    rw [← mul_pow, ← mul_pow, hGC s]
  calc (2 : ℂ) ^ r₂ * ((N_I : ℂ) ^ s * ((2 : ℂ) ^ (-s)) ^ r₂ * (D : ℂ) ^ (s / 2)) *
        (N_I : ℂ) ^ (-s) * (Gammaℝ s ^ r₁ * Gammaℝ (2 * s) ^ r₂)
      = ((N_I : ℂ) ^ s * (N_I : ℂ) ^ (-s)) * (D : ℂ) ^ (s / 2) *
        (Gammaℝ s ^ r₁ * ((2 : ℂ) ^ r₂ * ((2 : ℂ) ^ (-s)) ^ r₂ * Gammaℝ (2 * s) ^ r₂)) := by ring
    _ = (D : ℂ) ^ (s / 2) * (Gammaℝ s ^ r₁ * Gammaℂ s ^ r₂) := by
        rw [hNI_cancel, one_mul, hmul_pow]

/-- On `Re s > 1`, `(mellinKernelFEPair hD (idealLattice K I)).Λ (s / 2)` depends only on the
ideal class `c` of `I⁻¹` and equals the completed partial zeta function of `c`. -/
private lemma mellinKernelFEPair_Λ_half_eq_of_one_lt_re
    {D : Set (NumberField.mixedEmbedding.realSpace K)}
    (hD : IsUnitFundamentalDomain K D)
    {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    {c : RayClassGroup (Modulus.one K)}
    (hI : rayClassMk (Modulus.one K)
      ((idealsPrimeToEquiv (Modulus.support_one (K := K))).symm I) = c⁻¹)
    {s : ℂ} (hs : 1 < s.re) :
    (mellinKernelFEPair hD (NumberField.mixedEmbedding.idealLattice K I)).Λ (s / 2) =
      (((NumberField.discr K).natAbs : ℕ) : ℂ) ^ (s / 2) *
        (Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K) *
        LSeries (normCoeff K (rayClassCoeff (Modulus.one K) c)) s := by
  classical
  set P := mellinKernelFEPair hD (NumberField.mixedEmbedding.idealLattice K I)
  have hs2 : P.k < (s / 2).re := by
    rw [mellinKernelFEPair_k]; simp only [div_ofNat_re]; linarith
  have h1 := P.hasMellin hs2
  have h1' : HasMellin (fun u => mellinKernel D (NumberField.mixedEmbedding.idealLattice K I) u -
      mellinConstant K) (s / 2) (P.Λ (s / 2)) := by
    have heq : Set.EqOn (fun u => P.f u - P.f₀)
        (fun u => mellinKernel D (NumberField.mixedEmbedding.idealLattice K I) u - mellinConstant K)
        (Set.Ioi 0) := by
      intro u hu
      simp only [P, mellinKernelFEPair_f, mellinKernelFEPair_f₀, Set.indicator_of_mem hu]
    exact (TauCeti.hasMellin_congr heq).mp h1
  have h2 := hasMellin_mellinKernel_idealLattice_sub_mellinConstant I hD hI hs
  rw [h1'.2.symm.trans h2.2]
  have hpre := covolume_arch_prefactor_eq K I s
    (NumberField.mixedEmbedding.covolume_idealLattice K I)
  simpa only [mul_assoc, Complex.ofReal_pow, Complex.ofReal_ratCast] using
    congrArg (· * LSeries (normCoeff K (rayClassCoeff (Modulus.one K) c)) s) hpre

/-- Analytic continuation shows `(mellinKernelFEPair hD (idealLattice K I)).Λ (s / 2)` is
independent of the choice of unit fundamental domain `D` and representative `I` in class `c⁻¹` at
every `s ∉ {0, 1}`. -/
private lemma mellinKernelFEPair_Λ_half_eq_of_rayClassEq
    {D₁ D₂ : Set (NumberField.mixedEmbedding.realSpace K)}
    (hD₁ : IsUnitFundamentalDomain K D₁) (hD₂ : IsUnitFundamentalDomain K D₂)
    {I₁ I₂ : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    {c : RayClassGroup (Modulus.one K)}
    (hI₁ : rayClassMk (Modulus.one K)
      ((idealsPrimeToEquiv (Modulus.support_one (K := K))).symm I₁) = c⁻¹)
    (hI₂ : rayClassMk (Modulus.one K)
      ((idealsPrimeToEquiv (Modulus.support_one (K := K))).symm I₂) = c⁻¹)
    {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    (mellinKernelFEPair hD₁ (NumberField.mixedEmbedding.idealLattice K I₁)).Λ (s / 2) =
      (mellinKernelFEPair hD₂ (NumberField.mixedEmbedding.idealLattice K I₂)).Λ (s / 2) := by
  classical
  let U : Set ℂ := ({0, 1} : Set ℂ)ᶜ
  have hfin : ({0, 1} : Set ℂ).Finite := (Set.finite_singleton _).insert _
  have hUo : IsOpen U := hfin.isClosed.isOpen_compl
  have hUc : IsPreconnected U := (Set.Countable.isConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num) hfin.countable).isPreconnected
  have hA : ∀ (D : Set (NumberField.mixedEmbedding.realSpace K)) (hD : IsUnitFundamentalDomain K D)
      (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ),
      AnalyticOnNhd ℂ (fun z : ℂ =>
        (mellinKernelFEPair hD (NumberField.mixedEmbedding.idealLattice K I)).Λ (z / 2)) U := by
    intro D hD I
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hUo
    have hz0 : z ≠ 0 := fun h => hz (by simp [h])
    have hz1 : z ≠ 1 := fun h => hz (by simp [h])
    have hdiff :=
      (mellinKernelFEPair hD (NumberField.mixedEmbedding.idealLattice K I)).differentiableAt_Λ
        (s := z / 2) (Or.inl (div_ne_zero hz0 two_ne_zero))
        (Or.inl (by
          rw [mellinKernelFEPair_k]; intro h; apply hz1; push_cast at h; linear_combination 2 * h))
    exact (hdiff.comp z (differentiableAt_id.div_const 2)).differentiableWithinAt
  have hev : (fun z : ℂ =>
      (mellinKernelFEPair hD₁ (NumberField.mixedEmbedding.idealLattice K I₁)).Λ (z / 2)) =ᶠ[𝓝 2]
      (fun z : ℂ =>
        (mellinKernelFEPair hD₂ (NumberField.mixedEmbedding.idealLattice K I₂)).Λ (z / 2)) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    rw [mellinKernelFEPair_Λ_half_eq_of_one_lt_re K hD₁ hI₁ hz,
      mellinKernelFEPair_Λ_half_eq_of_one_lt_re K hD₂ hI₂ hz]
  exact (hA D₁ hD₁ I₁).eqOn_of_preconnected_of_eventuallyEq (hA D₂ hD₂ I₂) hUc
    (by simp [U]) hev (by simp [U, hs0, hs1])

/-- Away from `{0, 1}`, `dedekindEntireCompletion K s = s * (s - 1) * completedDedekindZeta K s`. -/
theorem dedekindEntireCompletion_eq_mul {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    dedekindEntireCompletion K s = s * (s - 1) * completedDedekindZeta K s := by
  classical
  let _ : Fintype (RayClassGroup (Modulus.one K)) := Fintype.ofFinite _
  unfold dedekindEntireCompletion completedDedekindZeta
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  set P := dedekindClassFEPair K c
  have hΛ : P.Λ (s / 2) = P.toWeakFEPair.Λ₀ (s / 2) -
      (1 / (s / 2)) • (mellinConstant K : ℂ) -
      ((1 : ℂ) / ((1 / 2 : ℝ) - s / 2)) • (mellinConstant K : ℂ) := by
    rw [← P.toWeakFEPair_Λ, WeakFEPair.Λ, P.toWeakFEPair_f₀, P.toWeakFEPair_g₀, P.toWeakFEPair_k,
      P.toWeakFEPair_ε]
    dsimp only [P, dedekindClassFEPair]
    simp only [mellinKernelFEPair_f₀, mellinKernelFEPair_g₀, mellinKernelFEPair_k,
      mellinKernelFEPair_ε, mellinKernelFEPair_N, one_rpow, ofReal_one, mul_one, smul_eq_mul]
  rw [hΛ]
  simp only [smul_eq_mul, ofReal_div, ofReal_one, ofReal_ofNat]
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hhalf : (1 : ℂ) / 2 - s / 2 ≠ 0 := by
    intro h; apply h1s; linear_combination 2 * h
  field_simp [hs0, h1s, hhalf]
  ring

/-- `dedekindEntireCompletion K` is entire. -/
theorem differentiable_dedekindEntireCompletion : Differentiable ℂ (dedekindEntireCompletion K)
    := by
  let _ : Fintype (RayClassGroup (Modulus.one K)) := Fintype.ofFinite _
  unfold dedekindEntireCompletion
  refine Differentiable.fun_sum fun c _ => ?_
  have hΛ₀ : Differentiable ℂ (fun s : ℂ => (dedekindClassFEPair K c).toWeakFEPair.Λ₀ (s / 2)) :=
    (dedekindClassFEPair K c).toWeakFEPair.differentiable_Λ₀.comp (differentiable_id.div_const 2)
  exact ((differentiable_id.mul (differentiable_id.sub_const 1)).mul hΛ₀).add_const _

/-- At `s = 0` and `s = 1`, `dedekindEntireCompletion K` equals `2 * h_K * mellinConstant K > 0`. -/
private lemma dedekindEntireCompletion_zero_ne_zero : dedekindEntireCompletion K 0 ≠ 0 := by
  let _ : Fintype (RayClassGroup (Modulus.one K)) := Fintype.ofFinite _
  unfold dedekindEntireCompletion
  simp only [zero_mul, zero_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr (mellinConstant_ne_zero K)))

private lemma dedekindEntireCompletion_one_ne_zero : dedekindEntireCompletion K 1 ≠ 0 := by
  let _ : Fintype (RayClassGroup (Modulus.one K)) := Fintype.ofFinite _
  unfold dedekindEntireCompletion
  simp only [sub_self, mul_zero, zero_mul, zero_add, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  refine mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr (mellinConstant_ne_zero K)))

/-- `AnalyticLFunctionData` record for the Dedekind zeta function `ζ_K` of any number field `K`. -/
noncomputable def dedekindZetaData : AnalyticLFunctionData where
  coeff := fun n => (TauCeti.dedekindZetaCoeff K n : ℂ)
  conductor := ⟨(NumberField.discr K).natAbs, Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)⟩
  gammaR := Multiset.replicate (nrRealPlaces K) 0
  gammaC := Multiset.replicate (nrComplexPlaces K) 0
  rootNumber := 1
  completed := completedDedekindZeta K
  polarOrder := Finsupp.single 0 1 + Finsupp.single 1 1

@[simp]
theorem dedekindZetaData_degree : (dedekindZetaData K).degree = Module.finrank ℚ K := by
  rw [AnalyticLFunctionData.degree_def]
  simp only [dedekindZetaData, Multiset.card_replicate]
  exact NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K

@[simp]
theorem dedekindZetaData_conductor :
    ((dedekindZetaData K).conductor : ℕ) = (NumberField.discr K).natAbs := by rfl

theorem dedekindZetaData_gammaFactor (s : ℂ) :
    (dedekindZetaData K).gammaFactor s =
      Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K := by
  rw [AnalyticLFunctionData.gammaFactor_def]
  simp [dedekindZetaData]

theorem dedekindZetaData_polarPolynomial :
    (dedekindZetaData K).polarPolynomial = Polynomial.X * (Polynomial.X - 1) := by
  simp [AnalyticLFunctionData.polarPolynomial_def, dedekindZetaData,
    Finsupp.prod_add_index', pow_add]

theorem dedekindZetaData_hasDirichletAgreement :
    (dedekindZetaData K).HasDirichletAgreement where
  coeff_one := by
    simp only [dedekindZetaData]
    have h1 : TauCeti.dedekindZetaCoeff K 1 = 1 := by
      rw [← TauCeti.card_normFiber_eq_dedekindZetaCoeff K one_ne_zero, TauCeti.normFiber_one,
        Finset.card_singleton]
    simp [h1]
  degree_pos := by
    rw [dedekindZetaData_degree]
    exact Module.finrank_pos
  completed_eq s hs := by
    classical
    let _ : Fintype (RayClassGroup (Modulus.one K)) := Fintype.ofFinite _
    rw [dedekindZetaData_conductor, dedekindZetaData_gammaFactor]
    have hL : LSeries (dedekindZetaData K).coeff s = NumberField.dedekindZeta K s :=
      (TauCeti.dedekindZeta_eq_LSeries_dedekindZetaCoeff K s).symm
    rw [hL, ← sum_LSeries_rayClassCoeff_one hs, Finset.mul_sum]
    change completedDedekindZeta K s = _
    unfold completedDedekindZeta
    refine Finset.sum_congr rfl fun c _ => ?_
    exact mellinKernelFEPair_Λ_half_eq_of_one_lt_re K
      isUnitFundamentalDomain_unitFundamentalDomain (rayClassMk_rayClassRep K c) hs

theorem dedekindZetaData_hasMeromorphicContinuation :
    (dedekindZetaData K).HasMeromorphicContinuation where
  meromorphic s := by
    let _ : Fintype (RayClassGroup (Modulus.one K)) := Fintype.ofFinite _
    have hsum : MeromorphicAt (fun z : ℂ =>
        ∑ c : RayClassGroup (Modulus.one K), (dedekindClassFEPair K c).Λ (z / 2)) s := by
      refine MeromorphicAt.fun_sum fun c _ => ?_
      have hdiv : AnalyticAt ℂ (fun z : ℂ => z / 2) s := by fun_prop
      exact MeromorphicAt.comp_analyticAt (f := (dedekindClassFEPair K c).Λ)
        (g := fun z : ℂ => z / 2) ((dedekindClassFEPair K c).meromorphic_Λ (s / 2)) hdiv
    exact hsum
  meromorphicOrderAt_eq p hp := by
    have hp01 : p = 0 ∨ p = 1 := by
      simp only [dedekindZetaData, Finsupp.add_apply, Finsupp.single_apply] at hp
      by_contra h
      push Not at h
      exact hp (by simp [h.1.symm, h.2.symm])
    have hev : (dedekindZetaData K).completed =ᶠ[𝓝[≠] p]
        fun z => dedekindEntireCompletion K z / (z * (z - 1)) := by
      have hne0 : ∀ᶠ z in 𝓝[≠] p, z ≠ 0 := by
        rcases eq_or_ne p 0 with rfl | h
        · exact self_mem_nhdsWithin
        · exact nhdsWithin_le_nhds (eventually_ne_nhds h)
      have hne1 : ∀ᶠ z in 𝓝[≠] p, z ≠ 1 := by
        rcases eq_or_ne p 1 with rfl | h
        · exact self_mem_nhdsWithin
        · exact nhdsWithin_le_nhds (eventually_ne_nhds h)
      filter_upwards [hne0, hne1] with z hz0 hz1
      change completedDedekindZeta K z = _
      rw [dedekindEntireCompletion_eq_mul K hz0 hz1]
      field_simp [hz0, sub_ne_zero.mpr hz1]
    rw [meromorphicOrderAt_congr hev]
    have hnum_an : AnalyticAt ℂ (dedekindEntireCompletion K) p :=
      (differentiable_dedekindEntireCompletion K).analyticAt p
    have hden_an : AnalyticAt ℂ (fun z : ℂ => z * (z - 1)) p := by fun_prop
    change meromorphicOrderAt (dedekindEntireCompletion K / fun z : ℂ => z * (z - 1)) p = _
    rw [meromorphicOrderAt_div hnum_an.meromorphicAt hden_an.meromorphicAt]
    rcases hp01 with rfl | rfl
    · have hord_num : meromorphicOrderAt (dedekindEntireCompletion K) 0 = (0 : ℤ) :=
        hnum_an.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
          (dedekindEntireCompletion_zero_ne_zero K)
      have hord_den : meromorphicOrderAt (fun z : ℂ => z * (z - 1)) 0 = (1 : ℤ) := by
        change meromorphicOrderAt ((fun z : ℂ => z) * (fun z : ℂ => z - 1)) 0 = (1 : ℤ)
        rw [meromorphicOrderAt_mul (analyticAt_id.meromorphicAt)
          ((analyticAt_id.sub analyticAt_const).meromorphicAt)]
        have h1 : meromorphicOrderAt (fun z : ℂ => z) 0 = (1 : ℤ) := by
          simpa using meromorphicOrderAt_id_sub_const (x := (0 : ℂ))
        have h2 : meromorphicOrderAt (fun z : ℂ => z - 1) 0 = (0 : ℤ) :=
          (analyticAt_id.sub analyticAt_const).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
            (by norm_num)
        rw [h1, h2]; rfl
      rw [hord_num, hord_den]
      simp [dedekindZetaData]
    · have hord_num : meromorphicOrderAt (dedekindEntireCompletion K) 1 = (0 : ℤ) :=
        hnum_an.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
          (dedekindEntireCompletion_one_ne_zero K)
      have hord_den : meromorphicOrderAt (fun z : ℂ => z * (z - 1)) 1 = (1 : ℤ) := by
        change meromorphicOrderAt ((fun z : ℂ => z) * (fun z : ℂ => z - 1)) 1 = (1 : ℤ)
        rw [meromorphicOrderAt_mul (analyticAt_id.meromorphicAt)
          ((analyticAt_id.sub analyticAt_const).meromorphicAt)]
        have h1 : meromorphicOrderAt (fun z : ℂ => z) 1 = (0 : ℤ) :=
          analyticAt_id.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr one_ne_zero
        have h2 : meromorphicOrderAt (fun z : ℂ => z - 1) 1 = (1 : ℤ) :=
          meromorphicOrderAt_id_sub_const
        rw [h1, h2]; rfl
      rw [hord_num, hord_den]
      simp [dedekindZetaData]
  analyticAt p hp := by
    classical
    let _ : Fintype (RayClassGroup (Modulus.one K)) := Fintype.ofFinite _
    have hp0 : p ≠ 0 := fun h => by subst h; simp [dedekindZetaData] at hp
    have hp1 : p ≠ 1 := fun h => by subst h; simp [dedekindZetaData] at hp
    change AnalyticAt ℂ (completedDedekindZeta K) p
    unfold completedDedekindZeta
    have hsum : AnalyticAt ℂ
        (∑ c : RayClassGroup (Modulus.one K), fun z : ℂ => (dedekindClassFEPair K c).Λ (z / 2))
        p := by
      refine Finset.analyticAt_sum Finset.univ fun c _ => ?_
      have hdiff : AnalyticAt ℂ (dedekindClassFEPair K c).Λ (p / 2) := by
        rw [FEPairWithLevel.analyticAt_Λ_iff]
        refine ⟨Or.inl (div_ne_zero hp0 two_ne_zero), Or.inl ?_⟩
        dsimp only [dedekindClassFEPair]
        rw [mellinKernelFEPair_k]; intro h; apply hp1; push_cast at h; linear_combination 2 * h
      let g : ℂ → ℂ := fun z => z / 2
      have hdiv : AnalyticAt ℂ g p :=
        analyticAt_id.div analyticAt_const (by norm_num : (2 : ℂ) ≠ 0)
      have hdiff' : AnalyticAt ℂ (dedekindClassFEPair K c).Λ (g p) := hdiff
      exact hdiff'.comp hdiv
    convert hsum using 1
    ext s; simp

@[simp]
theorem dedekindZetaData_entireCompletion :
    (dedekindZetaData K).entireCompletion = dedekindEntireCompletion K := by
  symm
  apply (dedekindZetaData_hasMeromorphicContinuation K).entireCompletion_unique
    (differentiable_dedekindEntireCompletion K).continuous
  intro s hs
  have hs0 : s ≠ 0 := fun h => by subst h; simp [dedekindZetaData] at hs
  have hs1 : s ≠ 1 := fun h => by subst h; simp [dedekindZetaData] at hs
  rw [dedekindZetaData_polarPolynomial]
  change dedekindEntireCompletion K s =
    ((Polynomial.X : Polynomial ℂ) * (Polynomial.X - 1)).eval s * completedDedekindZeta K s
  simpa using dedekindEntireCompletion_eq_mul K hs0 hs1

/-- Conjugation symmetry `conj (completedDedekindZeta K (conj s)) = completedDedekindZeta K s`
away from `{0, 1}`. -/
private lemma completedDedekindZeta_conj {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    conj (completedDedekindZeta K (conj s)) = completedDedekindZeta K s := by
  let U : Set ℂ := ({0, 1} : Set ℂ)ᶜ
  have hfin : ({0, 1} : Set ℂ).Finite := (Set.finite_singleton _).insert _
  have hUo : IsOpen U := hfin.isClosed.isOpen_compl
  have hUc : IsPreconnected U := (Set.Countable.isConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num) hfin.countable).isPreconnected
  have hA1 : AnalyticOnNhd ℂ (completedDedekindZeta K) U := fun z hz => by
    have hz0 : z ≠ 0 := fun h => hz (by simp [h])
    have hz1 : z ≠ 1 := fun h => hz (by simp [h])
    exact (dedekindZetaData_hasMeromorphicContinuation K).analyticAt z
      (by simp [dedekindZetaData, hz0.symm, hz1.symm])
  have hA2 : AnalyticOnNhd ℂ (fun z : ℂ => conj (completedDedekindZeta K (conj z))) U := by
    intro z hz
    have hcz : conj z ∈ U := by
      simp only [U, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
      rintro (h | h)
      · exact hz (Or.inl (by simpa using congrArg conj h))
      · exact hz (Or.inr (by simpa using congrArg conj h))
    simpa only [Function.comp_def, Complex.conj_conj] using (hA1 (conj z) hcz).conj_conj
  have hev : (fun z : ℂ => conj (completedDedekindZeta K (conj z))) =ᶠ[𝓝 (2 : ℂ)]
      completedDedekindZeta K := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    have hcz : 1 < (conj z).re := by simpa using hz
    have h1 := (dedekindZetaData_hasDirichletAgreement K).completed_eq (conj z) hcz
    have h2 := (dedekindZetaData_hasDirichletAgreement K).completed_eq z hz
    change completedDedekindZeta K (conj z) = _ at h1
    change completedDedekindZeta K z = _ at h2
    rw [h1, h2, map_mul, map_mul]
    have hN : conj ((((dedekindZetaData K).conductor : ℕ) : ℂ) ^ (conj z / 2)) =
        (((dedekindZetaData K).conductor : ℕ) : ℂ) ^ (z / 2) := by
      have h := TauCeti.ofReal_cpow_conj ((dedekindZetaData K).conductor : ℕ).cast_nonneg (z / 2)
      rw [Complex.ofReal_natCast, map_div₀, map_ofNat] at h
      rw [h, Complex.conj_conj]
    have hG : conj ((dedekindZetaData K).gammaFactor (conj z)) =
        (dedekindZetaData K).gammaFactor z := by
      simp only [dedekindZetaData_gammaFactor, map_mul, map_pow, Complex.Gammaℝ_conj,
        Complex.Gammaℂ_conj, Complex.conj_conj]
    have hL : conj (LSeries (dedekindZetaData K).coeff (conj z)) =
        LSeries (dedekindZetaData K).coeff z := by
      have hc : star (dedekindZetaData K).coeff = (dedekindZetaData K).coeff := by
        funext n; simp [dedekindZetaData]
      have h := TauCeti.LSeries.LSeries_star (dedekindZetaData K).coeff z
      rw [hc] at h
      rw [h]; simp
    rw [hN, hG, hL]
  exact hA2.eqOn_of_preconnected_of_eventuallyEq hA1 hUc (by simp [U]) hev (by simp [U, hs0, hs1])

/-- Self-dual functional equation of `dedekindZetaData K`. -/
theorem dedekindZetaData_hasFunctionalEquation :
    (dedekindZetaData K).HasFunctionalEquation where
  norm_rootNumber := by simp [dedekindZetaData]
  polarOrder_one_sub_conj s := by
    simp only [dedekindZetaData, Finsupp.add_apply, Finsupp.single_apply]
    rcases eq_or_ne s 0 with rfl | hs0
    · simp
    · rcases eq_or_ne s 1 with rfl | hs1
      · simp
      · have h0 : (0 : ℂ) ≠ 1 - conj s := fun h => hs1 (by
          have := congrArg conj h; simp at this; linear_combination this)
        have h1 : (1 : ℂ) ≠ 1 - conj s := fun h => hs0 (by
          have := congrArg conj h; simp at this; linear_combination this)
        simp [hs0.symm, hs1.symm, h0, h1]
  completed_eq s hs h1s := by
    classical
    let _ : Fintype (RayClassGroup (Modulus.one K)) := Fintype.ofFinite _
    have hs0 : s ≠ 0 := fun h => by subst h; simp [dedekindZetaData] at hs
    have hs1 : s ≠ 1 := fun h => by subst h; simp [dedekindZetaData] at hs
    have h1s0 : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
    have h1s1 : 1 - s ≠ 1 := by intro h; exact hs0 (by linear_combination -h)
    rw [AnalyticLFunctionData.dual_completed_apply]
    change completedDedekindZeta K s =
      (1 : ℂ) * conj (completedDedekindZeta K (conj (1 - s)))
    rw [one_mul, completedDedekindZeta_conj K h1s0 h1s1]
    -- Trace dual of `1` as an invertible fractional ideal.
    have hdiff_ne : (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
      FractionalIdeal.coeIdeal_ne_zero.mpr (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 K))
    have hdual1_ne : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
      rw [← inv_inv (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)),
        ← coeIdeal_differentIdeal (A := ℤ) (K := ℚ) (L := K) (B := 𝓞 K)]
      exact inv_ne_zero hdiff_ne
    let uDual1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ := Units.mk0 _ hdual1_ne
    let δ : RayClassGroup (Modulus.one K) :=
      rayClassMk (Modulus.one K) ((idealsPrimeToEquiv (Modulus.support_one (K := K))).symm uDual1)
    let e : RayClassGroup (Modulus.one K) ≃ RayClassGroup (Modulus.one K) :=
      (Equiv.inv _).trans (Equiv.mulLeft δ⁻¹)
    unfold completedDedekindZeta
    refine Fintype.sum_equiv e _ _ fun c => ?_
    set I := rayClassRep K c
    set J : (FractionalIdeal (𝓞 K)⁰ K)ˣ := uDual1 * I⁻¹
    have hJ_eq : (J : FractionalIdeal (𝓞 K)⁰ K) =
        FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K) := by
      rw [FractionalIdeal.dual_eq_mul_inv (A := ℤ) (K := ℚ)]
      simp [J, uDual1]
    have hJ_class : rayClassMk (Modulus.one K)
        ((idealsPrimeToEquiv (Modulus.support_one (K := K))).symm J) = (e c)⁻¹ := by
      dsimp only [J, I, e, δ]
      simp only [map_mul, map_inv, rayClassMk_rayClassRep, Equiv.trans_apply, Equiv.inv_apply,
        Equiv.coe_mulLeft, mul_inv_rev, inv_inv, mul_comm]
    have hD : IsUnitFundamentalDomain K (unitFundamentalDomain K) :=
      isUnitFundamentalDomain_unitFundamentalDomain
    set P₁ := mellinKernelFEPair hD.inv
      (mixedDual K (NumberField.mixedEmbedding.idealLattice K I))
    set D' := (traceShift K * ·) '' (unitFundamentalDomain K)⁻¹
    have hD' : IsUnitFundamentalDomain K D' := hD.inv.mul traceShift_mem_normOneSurface
    set P₂ := mellinKernelFEPair hD' (NumberField.mixedEmbedding.idealLattice K J)
    have hstep1 : (dedekindClassFEPair K c).Λ (s / 2) = P₁.Λ ((1 - s) / 2) := by
      have h := mellinKernelFEPair_Λ_eq hD (NumberField.mixedEmbedding.idealLattice K I)
        (s := s / 2) (div_ne_zero hs0 two_ne_zero)
        (by intro h'; apply hs1; linear_combination 2 * h')
      rw [show (1 / 2 : ℂ) - s / 2 = (1 - s) / 2 by ring] at h
      exact h
    have hstep2 : P₁.Λ ((1 - s) / 2) = P₂.Λ ((1 - s) / 2) := by
      let U : Set ℂ := ({0, (1 / 2 : ℂ)} : Set ℂ)ᶜ
      have hfin : ({0, (1 / 2 : ℂ)} : Set ℂ).Finite := (Set.finite_singleton _).insert _
      have hUo : IsOpen U := hfin.isClosed.isOpen_compl
      have hUc : IsPreconnected U := (Set.Countable.isConnected_compl_of_one_lt_rank
        (by rw [Complex.rank_real_complex]; norm_num) hfin.countable).isPreconnected
      have hA : ∀ (P : FEPairWithLevel ℂ), P.k = 1 / 2 → AnalyticOnNhd ℂ P.Λ U := by
        intro P hPk
        refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hUo
        have hz0 : z ≠ 0 := fun h => hz (by simp [h])
        have hz12 : z ≠ (P.k : ℂ) := by
          rw [hPk]; push_cast; exact fun h => hz (by simp [h])
        exact (P.differentiableAt_Λ (Or.inl hz0) (Or.inl hz12)).differentiableWithinAt
      have hev : P₁.Λ =ᶠ[𝓝 (1 : ℂ)] P₂.Λ := by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (by norm_num : (1 / 2 : ℝ) < (1 : ℂ).re)] with z hz
        have h1 := P₁.hasMellin (by rw [mellinKernelFEPair_k]; exact hz)
        have h2 := P₂.hasMellin (by rw [mellinKernelFEPair_k]; exact hz)
        have hfeq : Set.EqOn (fun u => P₁.f u - P₁.f₀) (fun u => P₂.f u - P₂.f₀) (Set.Ioi 0) := by
          intro u hu
          simp only [P₁, P₂, mellinKernelFEPair_f, mellinKernelFEPair_f₀, Set.indicator_of_mem hu]
          rw [mellinKernel_mixedDual_idealLattice hJ_eq]
        exact (((TauCeti.hasMellin_congr hfeq).mp h1).2.symm.trans h2.2)
      have hmem : (1 - s) / 2 ∈ U := by
        simp only [U, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro (h | h)
        · exact h1s0 (by linear_combination 2 * h)
        · exact hs0 (by linear_combination -2 * h)
      have h1U : (1 : ℂ) ∈ U := by simp [U]
      exact (hA P₁ (mellinKernelFEPair_k _ _)).eqOn_of_preconnected_of_eventuallyEq
        (hA P₂ (mellinKernelFEPair_k _ _)) hUc h1U hev hmem
    have hstep3 : P₂.Λ ((1 - s) / 2) = (dedekindClassFEPair K (e c)).Λ ((1 - s) / 2) :=
      mellinKernelFEPair_Λ_half_eq_of_rayClassEq K hD' hD hJ_class
        (rayClassMk_rayClassRep K (e c)) h1s0 h1s1
    rw [hstep1, hstep2, hstep3]

/-- Growth order `≤ 1` for `(dedekindZetaData K).entireCompletion`. -/
theorem dedekindZetaData_orderLE_one :
    OrderLE (dedekindZetaData K).entireCompletion 1 := by
  classical
  have hexp_decay : ∀ {D : Set (NumberField.mixedEmbedding.realSpace K)}
      (_hD : IsUnitFundamentalDomain K D)
      (L : Submodule ℤ (NumberField.mixedEmbedding.mixedSpace K))
      [DiscreteTopology L] [IsZLattice ℝ L],
      ∃ C ≥ 0, ∃ c > 0, ∀ u ∈ Set.Ioi (1 : ℝ),
        ‖mellinKernel D L u - (mellinConstant K : ℂ)‖ ≤
          C * Real.exp (-c * u ^ (Module.finrank ℚ K : ℝ)⁻¹) := by
    intro D hD L _ _
    obtain ⟨c, hc, C₀, hC₀, hev⟩ :=
      exists_norm_mellinKernel_sub_le hD.measurableSet hD.isBounded L
    rw [Filter.eventually_atTop] at hev
    obtain ⟨R, hR⟩ := hev
    let R' := max R 1
    have hmc : (mellinConstant K : ℂ) =
        (2 : ℂ) ^ nrComplexPlaces K / (Units.torsionOrder K : ℂ) *
          ((surfaceHaar K).real (Subtype.val ⁻¹' D) : ℂ) := by
      rw [mellinConstant_eq_mul_surfaceHaar_real hD]; push_cast; rfl
    have hcont : ContinuousOn (fun u : ℝ => ‖mellinKernel D L u - (mellinConstant K : ℂ)‖)
        (Set.Icc 1 R') :=
      ((continuousOn_mellinKernel hD.measurableSet hD.isBounded L).mono
        (fun u (hu : u ∈ Set.Icc (1 : ℝ) R') => lt_of_lt_of_le zero_lt_one hu.1)).sub
        continuousOn_const |>.norm
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    let α : ℝ := (Module.finrank ℚ K : ℝ)⁻¹
    let C₁ : ℝ := max (max C₀ 0) (max M 0 * Real.exp (c * R' ^ α))
    refine ⟨C₁, le_trans (le_max_right C₀ 0) (le_max_left _ _), c, hc, fun u hu => ?_⟩
    by_cases huR : R' ≤ u
    · have h1 := hR u ((le_max_left R 1).trans huR)
      rw [← hmc] at h1
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      exact (le_max_left C₀ 0).trans (le_max_left _ _)
    · push Not at huR
      have hu1 : 1 < u := hu
      have h1 := hM u ⟨hu1.le, huR.le⟩
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
      have hpow : u ^ α ≤ R' ^ α :=
        Real.rpow_le_rpow (by linarith) huR.le (by positivity)
      have hexp : Real.exp (c * u ^ α) ≤ Real.exp (c * R' ^ α) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hpow hc.le)
      calc ‖mellinKernel D L u - (mellinConstant K : ℂ)‖
          ≤ max M 0 := h1.trans (le_max_left _ _)
        _ = (max M 0 * Real.exp (c * u ^ α)) * Real.exp (-c * u ^ α) := by
            rw [mul_assoc, ← Real.exp_add]; simp
        _ ≤ (max M 0 * Real.exp (c * R' ^ α)) * Real.exp (-c * u ^ α) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp (le_max_right M 0)) (Real.exp_pos _).le
        _ ≤ C₁ * Real.exp (-c * u ^ α) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  let _ : Fintype (RayClassGroup (Modulus.one K)) := Fintype.ofFinite _
  rw [dedekindZetaData_entireCompletion]
  unfold dedekindEntireCompletion
  refine OrderLE.sum fun c _ => ?_
  have hpoly : OrderLE (fun s : ℂ => s * (s - 1)) 1 := by
    have hp := ((Polynomial.X : Polynomial ℂ) * (Polynomial.X - 1)).orderLE_eval.mono zero_le_one
    simpa only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
      using hp
  have hD : IsUnitFundamentalDomain K (unitFundamentalDomain K) :=
    isUnitFundamentalDomain_unitFundamentalDomain
  set L := NumberField.mixedEmbedding.idealLattice K (rayClassRep K c)
  obtain ⟨C₁, hC₁, c₁, hc₁, hf⟩ := hexp_decay hD L
  obtain ⟨C₂, hC₂, c₂, hc₂, hg⟩ := hexp_decay hD.inv (mixedDual K L)
  have hα : (0 : ℝ) < (Module.finrank ℚ K : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos)
  set W := (dedekindClassFEPair K c).toWeakFEPair
  have hW_order : OrderLE W.Λ₀ 1 := by
    refine W.orderLE_Λ₀_of_norm_sub_le_exp_neg_mul_rpow hC₁ hc₁ hα hC₂ hc₂ hα ?_ ?_
    · intro u hu
      have hu0 : u ∈ Set.Ioi (0 : ℝ) := lt_trans zero_lt_one hu
      simpa [W, dedekindClassFEPair, Set.indicator_of_mem hu0] using hf u hu
    · intro u hu
      have hu0 : u ∈ Set.Ioi (0 : ℝ) := lt_trans zero_lt_one hu
      simpa [W, dedekindClassFEPair, Set.indicator_of_mem hu0] using hg u hu
  have hcomp : OrderLE (fun s : ℂ => W.Λ₀ (s / 2)) 1 := by
    have h := hW_order.comp_mul_add (1 / 2 : ℂ) 0
    convert h using 1
    funext s; congr 1; ring
  exact (hpoly.mul hcomp).add (orderLE_const _ 1)

/-- On `Re s > 0`, the archimedean gamma factor `(dedekindZetaData K).gammaFactor s` is nonzero. -/
theorem dedekindZetaData_gammaFactor_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    (dedekindZetaData K).gammaFactor s ≠ 0 := by
  rw [dedekindZetaData_gammaFactor]
  exact mul_ne_zero (pow_ne_zero _ (Gammaℝ_ne_zero_of_re_pos hs))
    (pow_ne_zero _ (Complex.Gammaℂ_ne_zero_of_re_pos hs))

/-- Explicit meromorphic formula for `TauCeti.LFunctions.dedekindZetaC K`:
for every `s ∉ {0, 1}`,
`dedekindZetaC K s = dedekindEntireCompletion K s * |Δ_K|^(-s/2) * invGammaFactor s / (s*(s-1))`. -/
theorem dedekindZetaC_eq_of_ne_zero_of_ne_one {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    dedekindZetaC K s =
      dedekindEntireCompletion K s *
        (((NumberField.discr K).natAbs : ℕ) : ℂ) ^ (-(s / 2)) *
        (dedekindZetaData K).invGammaFactor s / (s * (s - 1)) := by
  have hD_ne : (((NumberField.discr K).natAbs : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K))
  let num : ℂ → ℂ := fun z =>
    dedekindEntireCompletion K z *
      (((NumberField.discr K).natAbs : ℕ) : ℂ) ^ (-(z / 2)) *
      (dedekindZetaData K).invGammaFactor z
  let g : ℂ → ℂ := fun z => num z / (z * (z - 1))
  have hnum_diff : Differentiable ℂ num := by
    refine ((differentiable_dedekindEntireCompletion K).mul ?_).mul
      (dedekindZetaData K).differentiable_invGammaFactor
    exact Differentiable.const_cpow (differentiable_id.div_const 2).neg (Or.inl hD_ne)
  have hg_mero : Meromorphic g := fun z =>
    (hnum_diff.analyticAt z).meromorphicAt.div (by fun_prop : AnalyticAt ℂ (fun w => w * (w -
      1)) z).meromorphicAt
  have hg_an : ∀ z : ℂ, z ≠ 0 → z ≠ 1 → AnalyticAt ℂ g z := fun z hz0 hz1 =>
    (hnum_diff.analyticAt z).div (by fun_prop) (mul_ne_zero hz0 (sub_ne_zero.mpr hz1))
  have hg_eqOn : Set.EqOn g (NumberField.dedekindZeta K) {z : ℂ | 1 < z.re} := by
    intro z hz
    have hz0 : z ≠ 0 := fun h => by rw [h] at hz; norm_num at hz
    have hz1 : z ≠ 1 := fun h => by rw [h] at hz; norm_num at hz
    have hDpow_ne : (((NumberField.discr K).natAbs : ℕ) : ℂ) ^ (z / 2) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero hD_ne]; exact Complex.exp_ne_zero _
    have hG_ne : (dedekindZetaData K).gammaFactor z ≠ 0 :=
      dedekindZetaData_gammaFactor_ne_zero_of_re_pos K (zero_lt_one.trans hz)
    have hcomp := (dedekindZetaData_hasDirichletAgreement K).completed_eq z hz
    change completedDedekindZeta K z =
      (((dedekindZetaData K).conductor : ℕ) : ℂ) ^ (z / 2) *
        (dedekindZetaData K).gammaFactor z *
        LSeries (fun n => (TauCeti.dedekindZetaCoeff K n : ℂ)) z at hcomp
    rw [dedekindZetaData_conductor,
      ← TauCeti.dedekindZeta_eq_LSeries_dedekindZetaCoeff K z] at hcomp
    dsimp only [g, num]
    rw [dedekindEntireCompletion_eq_mul K hz0 hz1, hcomp,
      AnalyticLFunctionData.invGammaFactor_def,
      Complex.cpow_neg]
    field_simp [hz0, sub_ne_zero.mpr hz1, hDpow_ne, hG_ne]
  have hcont : dedekindZetaC K = toMeromorphicNFOn g Set.univ := by
    rw [dedekindZetaC_def]
    exact TauCeti.meromorphicContinuation_eq_toMeromorphicNFOn hg_mero
      (fun z hz => hg_an z (fun h => by rw [h] at hz; norm_num at hz)
        (fun h => by rw [h] at hz; norm_num at hz))
      hg_eqOn
  rw [hcont, toMeromorphicNFOn_eq_toMeromorphicNFAt hg_mero.meromorphicOn (Set.mem_univ s)]
  exact congrFun (toMeromorphicNFAt_eq_self.mpr (hg_an s hs0 hs1).meromorphicNFAt) s

/-- On `Re s > 0` (`s ≠ 1`), `dedekindZetaC K s` equals `dedekindEntireCompletion K s` divided by
`s * (s - 1) * |Δ_K|^(s/2) * γ_K(s)`. -/
theorem dedekindZetaC_eq_div_of_re_pos {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    dedekindZetaC K s =
      dedekindEntireCompletion K s /
        (s * (s - 1) * (((NumberField.discr K).natAbs : ℕ) : ℂ) ^ (s / 2) *
          (dedekindZetaData K).gammaFactor s) := by
  have hs0 : s ≠ 0 := fun h => by subst h; simp at hs
  rw [dedekindZetaC_eq_of_ne_zero_of_ne_one K hs0 hs1,
    AnalyticLFunctionData.invGammaFactor_def, Complex.cpow_neg]
  have hD_ne : (((NumberField.discr K).natAbs : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K))
  have hDpow_ne : (((NumberField.discr K).natAbs : ℕ) : ℂ) ^ (s / 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hD_ne]; exact Complex.exp_ne_zero _
  have hG_ne := dedekindZetaData_gammaFactor_ne_zero_of_re_pos K hs
  field_simp [hs0, sub_ne_zero.mpr hs1, hDpow_ne, hG_ne]

/-- On `Re s > 0` (`s ≠ 1`), `dedekindEntireCompletion K s = 0 ↔ dedekindZetaC K s = 0`. -/
theorem dedekindEntireCompletion_eq_zero_iff_dedekindZetaC {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    dedekindEntireCompletion K s = 0 ↔ dedekindZetaC K s = 0 := by
  have hs0 : s ≠ 0 := fun h => by subst h; simp at hs
  have hD_ne : (((NumberField.discr K).natAbs : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K))
  have hDpow_ne : (((NumberField.discr K).natAbs : ℕ) : ℂ) ^ (s / 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hD_ne]; exact Complex.exp_ne_zero _
  have hG_ne : (dedekindZetaData K).gammaFactor s ≠ 0 :=
    dedekindZetaData_gammaFactor_ne_zero_of_re_pos K hs
  have hden_ne : s * (s - 1) * (((NumberField.discr K).natAbs : ℕ) : ℂ) ^ (s / 2) *
      (dedekindZetaData K).gammaFactor s ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) hDpow_ne) hG_ne
  rw [dedekindZetaC_eq_div_of_re_pos K hs hs1, div_eq_zero_iff]
  exact ⟨Or.inl, fun h => h.resolve_right hden_ne⟩

/-- Helper for the 3-4-1 nonvanishing argument: if `f` is meromorphic at `s₀` with integer
meromorphic order `m`, then `σ * (-deriv f (s₀ + σ) / f (s₀ + σ)).re → -m` as `σ → 0⁺`. -/
private lemma tendsto_mul_neg_logDeriv_re_of_meromorphicOrderAt {f : ℂ → ℂ} {s₀ : ℂ} {m : ℤ}
    (hf : MeromorphicAt f s₀) (hord : meromorphicOrderAt f s₀ = (m : WithTop ℤ)) :
    Tendsto (fun σ : ℝ => σ * (-deriv f (s₀ + (σ : ℂ)) / f (s₀ + (σ : ℂ))).re)
      (𝓝[>] (0 : ℝ)) (𝓝 (-(m : ℝ))) := by
  obtain ⟨g, hg_an, hg0, hev⟩ := (meromorphicOrderAt_eq_int_iff hf).mp hord
  have hlim_c : Tendsto (fun z : ℂ => (z - s₀) * (-deriv f z / f z)) (𝓝[≠] s₀) (𝓝 (-(m : ℂ))) := by
    have hld_eq : (fun z : ℂ => (z - s₀) * (-deriv f z / f z)) =ᶠ[𝓝[≠] s₀]
        fun z => -((m : ℂ) + (z - s₀) * (deriv g z / g z)) := by
      have hg_ne_ev : ∀ᶠ z in 𝓝[≠] s₀, g z ≠ 0 :=
        nhdsWithin_le_nhds (hg_an.continuousAt.eventually_ne hg0)
      have hg_diff_ev : ∀ᶠ z in 𝓝[≠] s₀, DifferentiableAt ℂ g z :=
        nhdsWithin_le_nhds (hg_an.eventually_analyticAt.mono fun _ h => h.differentiableAt)
      have hev_nhds : ∀ᶠ z in 𝓝[≠] s₀, f =ᶠ[𝓝 z] fun w => (w - s₀) ^ m * g w := by
        have hopen : ∃ U, IsOpen U ∧ s₀ ∈ U ∧ ∀ w ∈ U, w ≠ s₀ → f w = (w - s₀) ^ m * g w := by
          rw [eventually_nhdsWithin_iff] at hev
          obtain ⟨U, hU_sub, hU_open, hU_mem⟩ := mem_nhds_iff.mp hev
          exact ⟨U, hU_open, hU_mem, fun w hw hne => hU_sub hw hne⟩
        obtain ⟨U, hU_open, hU_mem, hUeq⟩ := hopen
        filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds hU_mem), self_mem_nhdsWithin] with
          z hz hzne
        have hopen_sub : U \ {s₀} ∈ 𝓝 z :=
          (hU_open.sdiff isClosed_singleton).mem_nhds ⟨hz, hzne⟩
        filter_upwards [hopen_sub] with w hw
        exact hUeq w hw.1 hw.2
      filter_upwards [hev, hev_nhds, hg_ne_ev, hg_diff_ev, self_mem_nhdsWithin] with
        z hz_eq hz_loc hgz hgd hzne
      have hsub_ne : z - s₀ ≠ 0 := sub_ne_zero.mpr hzne
      have hpow_diff : DifferentiableAt ℂ (fun w : ℂ => (w - s₀) ^ m) z :=
        (differentiableAt_id.sub (differentiableAt_const s₀)).zpow (Or.inl hsub_ne)
      have hpow_deriv : deriv (fun w : ℂ => (w - s₀) ^ m) z = (m : ℂ) * (z - s₀) ^ (m - 1) := by
        have h1 := (hasDerivAt_zpow m (z - s₀) (Or.inl hsub_ne)).comp z
          ((hasDerivAt_id z).sub_const s₀)
        simpa [Function.comp_def] using h1.deriv
      have hderiv : deriv f z = (m : ℂ) * (z - s₀) ^ (m - 1) * g z + (z - s₀) ^ m * deriv g z := by
        rw [hz_loc.deriv_eq, deriv_fun_mul hpow_diff hgd, hpow_deriv]
      have hpow_ne : (z - s₀) ^ m ≠ 0 := zpow_ne_zero m hsub_ne
      have hpow_mul : (z - s₀) * (z - s₀) ^ (m - 1) = (z - s₀) ^ m := by
        rw [← zpow_one_add₀ hsub_ne]; congr 1; ring
      rw [hderiv, hz_eq]
      simp only [smul_eq_mul]
      calc (z - s₀) *
            (-((m : ℂ) * (z - s₀) ^ (m - 1) * g z + (z - s₀) ^ m * deriv g z) /
              ((z - s₀) ^ m * g z))
          = -(((m : ℂ) * ((z - s₀) * (z - s₀) ^ (m - 1)) * g z +
              (z - s₀) ^ m * ((z - s₀) * deriv g z)) / ((z - s₀) ^ m * g z)) := by ring
        _ = -(((m : ℂ) * (z - s₀) ^ m * g z +
              (z - s₀) ^ m * ((z - s₀) * deriv g z)) / ((z - s₀) ^ m * g z)) := by rw [hpow_mul]
        _ = -((m : ℂ) + (z - s₀) * (deriv g z / g z)) := by field_simp [hpow_ne, hgz]
    have htend_rhs : Tendsto (fun z : ℂ => -((m : ℂ) + (z - s₀) * (deriv g z / g z)))
        (𝓝[≠] s₀) (𝓝 (-(m : ℂ))) := by
      have hdg_cont : ContinuousAt (fun z => deriv g z / g z) s₀ :=
        (hg_an.deriv.continuousAt).div hg_an.continuousAt hg0
      have h0 : Tendsto (fun z : ℂ => (z - s₀) * (deriv g z / g z)) (𝓝 s₀)
          (𝓝 ((s₀ - s₀) * (deriv g s₀ / g s₀))) :=
        ((continuousAt_id.sub continuousAt_const).mul hdg_cont).tendsto
      simp only [sub_self, zero_mul] at h0
      have h1 := ((tendsto_const_nhds (x := (m : ℂ))).add h0).neg
      simp only [add_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    exact htend_rhs.congr' hld_eq.symm
  have hcomp : Tendsto (fun σ : ℝ => s₀ + (σ : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] s₀) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h : Tendsto (fun σ : ℝ => s₀ + (σ : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (s₀ + (0 : ℂ))) :=
        (continuous_const.add Complex.continuous_ofReal).continuousAt.tendsto
      simp only [add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      intro h; exact (ofReal_ne_zero.mpr (ne_of_gt hσ))
        (add_left_cancel (h.trans (add_zero s₀).symm))
  have hre := Complex.continuous_re.continuousAt.tendsto.comp (hlim_c.comp hcomp)
  refine hre.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ _
  simp only [Function.comp_apply, add_sub_cancel_left, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

/-- **Nonvanishing on `Re s ≥ 1`** for the Dedekind zeta entire completion: proved unconditionally
via `3 + 4 cos θ + cos 2θ = 2 (1 + cos θ)² ≥ 0` on `primeVonMangoldtCoeff K Set.univ`. -/
theorem dedekindZetaData_nonvanishing_re_ge_one (s : ℂ) (hs : 1 ≤ s.re) :
    (dedekindZetaData K).entireCompletion s ≠ 0 := by
  rw [dedekindZetaData_entireCompletion]
  rcases eq_or_lt_of_le hs with hre1 | hgt1
  · by_cases hs1 : s = 1
    · subst hs1; exact dedekindEntireCompletion_one_ne_zero K
    · intro hzero
      set t : ℝ := s.im
      have hs_eq : s = 1 + (t : ℂ) * I := by
        apply Complex.ext <;> simp [t, ← hre1]
      have ht_ne : t ≠ 0 := by
        intro ht0; apply hs1; rw [hs_eq, ht0]; simp
      have hζ_zero : dedekindZetaC K s = 0 :=
        (dedekindEntireCompletion_eq_zero_iff_dedekindZetaC K (by linarith) hs1).mp hzero
      -- Meromorphic orders of `dedekindZetaC K` at `1`, `1 + it`, and `1 + 2it`.
      have hD_ne : (((NumberField.discr K).natAbs : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K))
      have hmero : Meromorphic (dedekindZetaC K) :=
        fun z => (meromorphicNFOn_dedekindZetaC K (Set.mem_univ z)).meromorphicAt
      have hord1 : meromorphicOrderAt (dedekindZetaC K) 1 = ((-1 : ℤ) : WithTop ℤ) := by
        have hev : dedekindZetaC K =ᶠ[𝓝[≠] (1 : ℂ)] fun z =>
            (dedekindEntireCompletion K z *
              (((NumberField.discr K).natAbs : ℕ) : ℂ) ^ (-(z / 2)) *
              (dedekindZetaData K).invGammaFactor z / z) / (z - 1) := by
          filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds (eventually_ne_nhds (one_ne_zero : (1 : ℂ) ≠ 0))] with z hz1 hz0
          rw [dedekindZetaC_eq_of_ne_zero_of_ne_one K hz0 hz1]
          field_simp [hz0, sub_ne_zero.mpr hz1]
        rw [meromorphicOrderAt_congr hev]
        let q : ℂ → ℂ := fun z =>
          dedekindEntireCompletion K z *
            (((NumberField.discr K).natAbs : ℕ) : ℂ) ^ (-(z / 2)) *
            (dedekindZetaData K).invGammaFactor z / z
        have hq_an : AnalyticAt ℂ q 1 := by
          have hnum : Differentiable ℂ (fun z =>
              dedekindEntireCompletion K z *
                (((NumberField.discr K).natAbs : ℕ) : ℂ) ^ (-(z / 2)) *
                (dedekindZetaData K).invGammaFactor z) :=
            ((differentiable_dedekindEntireCompletion K).mul
              (Differentiable.const_cpow (differentiable_id.div_const 2).neg (Or.inl hD_ne))).mul
              (dedekindZetaData K).differentiable_invGammaFactor
          exact (hnum.analyticAt 1).div analyticAt_id one_ne_zero
        have hq1_ne : q 1 ≠ 0 := by
          refine div_ne_zero
            (mul_ne_zero (mul_ne_zero (dedekindEntireCompletion_one_ne_zero K) ?_) ?_)
            one_ne_zero
          · rw [Complex.cpow_def_of_ne_zero hD_ne]; exact Complex.exp_ne_zero _
          · rw [AnalyticLFunctionData.invGammaFactor_def]
            exact inv_ne_zero (dedekindZetaData_gammaFactor_ne_zero_of_re_pos K (by simp))
        have hsub1 : meromorphicOrderAt (fun z : ℂ => z - 1) 1 = (1 : ℤ) :=
          meromorphicOrderAt_id_sub_const
        have hsub_an : AnalyticAt ℂ (fun z : ℂ => z - 1) 1 :=
          analyticAt_id.sub analyticAt_const
        change meromorphicOrderAt (q / fun z : ℂ => z - 1) 1 = _
        rw [meromorphicOrderAt_div hq_an.meromorphicAt hsub_an.meromorphicAt,
          hq_an.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hq1_ne, hsub1]
        rfl
      have hnot_top : ∀ y : ℝ, meromorphicOrderAt (dedekindZetaC K) (1 + (y : ℂ) * I) ≠ ⊤ := by
        intro y htop
        have h0_ev : dedekindZetaC K =ᶠ[𝓝[≠] (1 + (y : ℂ) * I)] 0 :=
          meromorphicOrderAt_eq_top_iff.mp htop
        obtain ⟨U, hU_sub, hU_open, hU_mem⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp h0_ev)
        obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU_open (1 + (y : ℂ) * I) hU_mem
        set z₀ : ℂ := 1 + (y : ℂ) * I + ((δ / 2 : ℝ) : ℂ)
        have hz₀_mem : z₀ ∈ U := hball (by
          simp only [Metric.mem_ball, dist_eq_norm, z₀, add_sub_cancel_left, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos (half_pos hδ_pos)]
          linarith)
        have hz₀_ne : z₀ ≠ 1 + (y : ℂ) * I := by
          intro h; exact (ofReal_ne_zero.mpr (half_pos hδ_pos).ne')
            (add_left_cancel (h.trans (add_zero _).symm))
        have hzero_z₀ : dedekindZetaC K z₀ = 0 := hU_sub hz₀_mem hz₀_ne
        have hre_gt : 1 < z₀.re := by simp [z₀]; linarith
        have hagree : dedekindZetaC K z₀ = NumberField.dedekindZeta K z₀ := by
          have hz0 : z₀ ≠ 0 := fun h => by rw [h] at hre_gt; norm_num at hre_gt
          have hz1 : z₀ ≠ 1 := fun h => by rw [h] at hre_gt; norm_num at hre_gt
          rw [dedekindZetaC_eq_of_ne_zero_of_ne_one K hz0 hz1,
            dedekindEntireCompletion_eq_mul K hz0 hz1]
          have hcomp := (dedekindZetaData_hasDirichletAgreement K).completed_eq z₀ hre_gt
          change completedDedekindZeta K z₀ =
            (((dedekindZetaData K).conductor : ℕ) : ℂ) ^ (z₀ / 2) *
              (dedekindZetaData K).gammaFactor z₀ *
              LSeries (fun n => (TauCeti.dedekindZetaCoeff K n : ℂ)) z₀ at hcomp
          rw [dedekindZetaData_conductor,
            ← TauCeti.dedekindZeta_eq_LSeries_dedekindZetaCoeff K z₀] at hcomp
          have hDpow_ne : (((NumberField.discr K).natAbs : ℕ) : ℂ) ^ (z₀ / 2) ≠ 0 := by
            rw [Complex.cpow_def_of_ne_zero hD_ne]; exact Complex.exp_ne_zero _
          have hG_ne := dedekindZetaData_gammaFactor_ne_zero_of_re_pos K (zero_lt_one.trans hre_gt)
          rw [hcomp, AnalyticLFunctionData.invGammaFactor_def, Complex.cpow_neg]
          field_simp [hz0, sub_ne_zero.mpr hz1, hDpow_ne, hG_ne]
        exact TauCeti.dedekindZeta_ne_zero_of_one_lt_re hre_gt (hagree.symm.trans hzero_z₀)
      have han_of_ne : ∀ y : ℝ, y ≠ 0 → AnalyticAt ℂ (dedekindZetaC K) (1 + (y : ℂ) * I) := by
        intro y hy
        set w : ℂ := 1 + (y : ℂ) * I
        have hw0 : w ≠ 0 := fun h => by have := congrArg Complex.re h; simp [w] at this
        have hw1 : w ≠ 1 := fun h => hy (by have := congrArg Complex.im h; simpa [w] using this)
        have hnum_diff : Differentiable ℂ (fun z =>
            dedekindEntireCompletion K z *
              (((NumberField.discr K).natAbs : ℕ) : ℂ) ^ (-(z / 2)) *
              (dedekindZetaData K).invGammaFactor z) :=
          ((differentiable_dedekindEntireCompletion K).mul
            (Differentiable.const_cpow (differentiable_id.div_const 2).neg (Or.inl hD_ne))).mul
            (dedekindZetaData K).differentiable_invGammaFactor
        have hg_an : AnalyticAt ℂ (fun z =>
            dedekindEntireCompletion K z *
              (((NumberField.discr K).natAbs : ℕ) : ℂ) ^ (-(z / 2)) *
              (dedekindZetaData K).invGammaFactor z / (z * (z - 1))) w :=
          (hnum_diff.analyticAt w).div (by fun_prop) (mul_ne_zero hw0 (sub_ne_zero.mpr hw1))
        refine hg_an.congr ?_
        filter_upwards [eventually_ne_nhds hw0, eventually_ne_nhds hw1] with z hz0 hz1
        exact (dedekindZetaC_eq_of_ne_zero_of_ne_one K hz0 hz1).symm
      obtain ⟨m1, hm1_eq⟩ := WithTop.ne_top_iff_exists.mp (hnot_top t)
      obtain ⟨m2, hm2_eq⟩ := WithTop.ne_top_iff_exists.mp (hnot_top (2 * t))
      have hm1_pos : (1 : ℤ) ≤ m1 := by
        have h0lt : (0 : WithTop ℤ) < meromorphicOrderAt (dedekindZetaC K) (1 + (t : ℂ) * I) := by
          have hnn := (han_of_ne t ht_ne).meromorphicOrderAt_nonneg
          have hne0 : meromorphicOrderAt (dedekindZetaC K) (1 + (t : ℂ) * I) ≠ 0 := fun h0 =>
            (han_of_ne t ht_ne).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp h0
              (by rw [← hs_eq]; exact hζ_zero)
          exact lt_of_le_of_ne hnn hne0.symm
        rw [← hm1_eq] at h0lt
        exact_mod_cast (WithTop.coe_lt_coe.mp h0lt)
      have hm2_nn : (0 : ℤ) ≤ m2 := by
        have h0le : (0 : WithTop ℤ) ≤
          meromorphicOrderAt (dedekindZetaC K) (1 + ((2 * t : ℝ) : ℂ) * I) :=
          (han_of_ne (2 * t) (mul_ne_zero two_ne_zero ht_ne)).meromorphicOrderAt_nonneg
        rw [← hm2_eq] at h0le
        exact WithTop.coe_le_coe.mp h0le
      have hlim0 := tendsto_mul_neg_logDeriv_re_of_meromorphicOrderAt (hmero 1) hord1
      have hlim1 := tendsto_mul_neg_logDeriv_re_of_meromorphicOrderAt
        (hmero (1 + (t : ℂ) * I)) hm1_eq.symm
      have hlim2 := tendsto_mul_neg_logDeriv_re_of_meromorphicOrderAt
        (hmero (1 + ((2 * t : ℝ) : ℂ) * I)) hm2_eq.symm
      have hlim_comb : Tendsto (fun σ : ℝ =>
          3 * (σ * (-deriv (dedekindZetaC K) (1 + (σ : ℂ)) / dedekindZetaC K (1 + (σ : ℂ))).re) +
          4 * (σ * (-deriv (dedekindZetaC K) (1 + (t : ℂ) * I + (σ : ℂ)) /
            dedekindZetaC K (1 + (t : ℂ) * I + (σ : ℂ))).re) +
          (σ * (-deriv (dedekindZetaC K) (1 + ((2 * t : ℝ) : ℂ) * I + (σ : ℂ)) /
            dedekindZetaC K (1 + ((2 * t : ℝ) : ℂ) * I + (σ : ℂ))).re))
          (𝓝[>] (0 : ℝ))
          (𝓝 (3 * (-((-1 : ℤ) : ℝ)) + 4 * (-(m1 : ℝ)) + (-(m2 : ℝ)))) :=
        ((hlim0.const_mul 3).add (hlim1.const_mul 4)).add hlim2
      -- On `σ > 0`, `dedekindZetaC K` agrees with `dedekindZeta K` on a neighborhood of `1 + y*I +
      -- σ`,
      -- so the 3-4-1 combination is `≥ 0`.
      have hnonneg : ∀ᶠ σ : ℝ in 𝓝[>] (0 : ℝ),
          0 ≤ 3 * (σ * (-deriv (dedekindZetaC K) (1 + (σ : ℂ)) / dedekindZetaC K (1 +
            (σ : ℂ))).re) +
            4 * (σ * (-deriv (dedekindZetaC K) (1 + (t : ℂ) * I + (σ : ℂ)) /
              dedekindZetaC K (1 + (t : ℂ) * I + (σ : ℂ))).re) +
            (σ * (-deriv (dedekindZetaC K) (1 + ((2 * t : ℝ) : ℂ) * I + (σ : ℂ)) /
              dedekindZetaC K (1 + ((2 * t : ℝ) : ℂ) * I + (σ : ℂ))).re) := by
        filter_upwards [self_mem_nhdsWithin] with σ hσ
        have hagree_ld : ∀ y : ℝ,
            -deriv (dedekindZetaC K) (1 + (y : ℂ) * I + (σ : ℂ)) /
              dedekindZetaC K (1 + (y : ℂ) * I + (σ : ℂ)) =
            -deriv (NumberField.dedekindZeta K) (1 + (y : ℂ) * I + (σ : ℂ)) /
              NumberField.dedekindZeta K (1 + (y : ℂ) * I + (σ : ℂ)) := by
          intro y
          set z : ℂ := 1 + (y : ℂ) * I + (σ : ℂ)
          have hz_re : 1 < z.re := by
            have h1 : z.re = 1 + σ := by simp [z]
            linarith [Set.mem_Ioi.mp hσ]
          have hev_z : dedekindZetaC K =ᶠ[𝓝 z] NumberField.dedekindZeta K := by
            filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz_re]
              with w hw
            have hw0 : w ≠ 0 := fun h => by rw [h] at hw; norm_num at hw
            have hw1 : w ≠ 1 := fun h => by rw [h] at hw; norm_num at hw
            rw [dedekindZetaC_eq_of_ne_zero_of_ne_one K hw0 hw1,
              dedekindEntireCompletion_eq_mul K hw0 hw1]
            have hcomp := (dedekindZetaData_hasDirichletAgreement K).completed_eq w hw
            change completedDedekindZeta K w =
              (((dedekindZetaData K).conductor : ℕ) : ℂ) ^ (w / 2) *
                (dedekindZetaData K).gammaFactor w *
                LSeries (fun n => (TauCeti.dedekindZetaCoeff K n : ℂ)) w at hcomp
            rw [dedekindZetaData_conductor,
              ← TauCeti.dedekindZeta_eq_LSeries_dedekindZetaCoeff K w] at hcomp
            have hDpow_ne : (((NumberField.discr K).natAbs : ℕ) : ℂ) ^ (w / 2) ≠ 0 := by
              rw [Complex.cpow_def_of_ne_zero hD_ne]; exact Complex.exp_ne_zero _
            have hG_ne := dedekindZetaData_gammaFactor_ne_zero_of_re_pos K (zero_lt_one.trans hw)
            rw [hcomp, AnalyticLFunctionData.invGammaFactor_def, Complex.cpow_neg]
            field_simp [hw0, sub_ne_zero.mpr hw1, hDpow_ne, hG_ne]
          rw [hev_z.deriv_eq, hev_z.eq_of_nhds]
        have h0_eq : (1 : ℂ) + (σ : ℂ) = 1 + ((0 : ℝ) : ℂ) * I + (σ : ℂ) := by simp
        rw [h0_eq, hagree_ld 0, hagree_ld t, hagree_ld (2 * t)]
        have hre_gt : ∀ y : ℝ, 1 < (1 + (y : ℂ) * I + (σ : ℂ)).re := fun y => by
          have h1 : (1 + (y : ℂ) * I + (σ : ℂ)).re = 1 + σ := by simp
          linarith [Set.mem_Ioi.mp hσ]
        have hs0 := TauCeti.LSeriesHasSum_primeVonMangoldtCoeff_univ (K := K)
          (s := 1 + ((0 : ℝ) : ℂ) * I + (σ : ℂ)) (hre_gt 0)
        have hs1 := TauCeti.LSeriesHasSum_primeVonMangoldtCoeff_univ (K := K)
          (s := 1 + (t : ℂ) * I + (σ : ℂ)) (hre_gt t)
        have hs2 := TauCeti.LSeriesHasSum_primeVonMangoldtCoeff_univ (K := K)
          (s := 1 + ((2 * t : ℝ) : ℂ) * I + (σ : ℂ)) (hre_gt (2 * t))
        have hr0 := Complex.reCLM.hasSum hs0
        have hr1 := Complex.reCLM.hasSum hs1
        have hr2 := Complex.reCLM.hasSum hs2
        have hcomb_hs := ((hr0.mul_left 3).add (hr1.mul_left 4)).add hr2
        simp only [Complex.reCLM_apply] at hcomb_hs
        have hcomb_nn : 0 ≤ 3 * (-deriv (NumberField.dedekindZeta K)
            (1 + ((0 : ℝ) : ℂ) * I + (σ : ℂ)) /
              NumberField.dedekindZeta K (1 + ((0 : ℝ) : ℂ) * I + (σ : ℂ))).re +
            4 * (-deriv (NumberField.dedekindZeta K) (1 + (t : ℂ) * I + (σ : ℂ)) /
              NumberField.dedekindZeta K (1 + (t : ℂ) * I + (σ : ℂ))).re +
            (-deriv (NumberField.dedekindZeta K) (1 + ((2 * t : ℝ) : ℂ) * I + (σ : ℂ)) /
              NumberField.dedekindZeta K (1 + ((2 * t : ℝ) : ℂ) * I + (σ : ℂ))).re := by
          rw [← hcomb_hs.tsum_eq]
          refine tsum_nonneg fun n => ?_
          by_cases hn : n = 0
          · simp [hn, LSeries.term]
          · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
            have hterm_re : ∀ y : ℝ,
                (LSeries.term (fun m => (TauCeti.primeVonMangoldtCoeff K Set.univ m : ℂ))
                  (1 + (y : ℂ) * I + (σ : ℂ)) n).re =
                TauCeti.primeVonMangoldtCoeff K Set.univ n * (n : ℝ) ^ (-(1 + σ)) *
                  Real.cos (y * Real.log n) := by
              intro y
              simp only [LSeries.term, hn, ↓reduceIte, div_eq_mul_inv]
              have hinv : ((n : ℂ) ^ (1 + (y : ℂ) * I + (σ : ℂ)))⁻¹ =
                  Complex.exp ((-(1 + σ) : ℝ) * Real.log n + (-(y * Real.log n) : ℝ) * I) := by
                rw [← Complex.cpow_neg, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),
                  show (n : ℂ) = ((n : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log hn_pos.le]
                congr 1; push_cast; ring
              rw [hinv, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_mul,
                ← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
              have hexp_r : Real.exp ((-(1 + σ)) * Real.log n) = (n : ℝ) ^ (-(1 + σ)) := by
                rw [Real.rpow_def_of_pos hn_pos]; ring_nf
              rw [hexp_r]
              simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
                Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, mul_one,
                Real.cos_neg]
              ring
            simp only [hterm_re]
            have hcos2 : 3 + 4 * Real.cos (t * Real.log n) +
                Real.cos ((2 * t) * Real.log n) =
                2 * (1 + Real.cos (t * Real.log n)) ^ 2 := by
              rw [show (2 * t) * Real.log n = 2 * (t * Real.log n) by ring, Real.cos_two_mul]
              ring
            have hnn_c : 0 ≤ TauCeti.primeVonMangoldtCoeff K Set.univ n * (n : ℝ) ^ (-(1 + σ)) :=
              mul_nonneg (TauCeti.primeVonMangoldtCoeff_nonneg Set.univ n)
                (Real.rpow_nonneg hn_pos.le _)
            have hfac : 3 * (TauCeti.primeVonMangoldtCoeff K Set.univ n * (n : ℝ) ^ (-(1 + σ)) *
                  Real.cos (0 * Real.log n)) +
                4 * (TauCeti.primeVonMangoldtCoeff K Set.univ n * (n : ℝ) ^ (-(1 + σ)) *
                  Real.cos (t * Real.log n)) +
                (TauCeti.primeVonMangoldtCoeff K Set.univ n * (n : ℝ) ^ (-(1 + σ)) *
                  Real.cos ((2 * t) * Real.log n)) =
                (TauCeti.primeVonMangoldtCoeff K Set.univ n * (n : ℝ) ^ (-(1 + σ))) *
                  (2 * (1 + Real.cos (t * Real.log n)) ^ 2) := by
              rw [zero_mul, Real.cos_zero, mul_one, ← hcos2]; ring
            rw [hfac]
            exact mul_nonneg hnn_c (by positivity)
        have hσ_pos : 0 < σ := hσ
        nlinarith
      have hge : 0 ≤ 3 * (-((-1 : ℤ) : ℝ)) + 4 * (-(m1 : ℝ)) + (-(m2 : ℝ)) :=
        ge_of_tendsto hlim_comb hnonneg
      have hm1_r : (1 : ℝ) ≤ (m1 : ℝ) := by exact_mod_cast hm1_pos
      have hm2_r : (0 : ℝ) ≤ (m2 : ℝ) := by exact_mod_cast hm2_nn
      norm_num at hge
      linarith
  · have hs0 : s ≠ 0 := fun h => by rw [h] at hgt1; norm_num at hgt1
    have hs1 : s ≠ 1 := fun h => by rw [h] at hgt1; norm_num at hgt1
    rw [dedekindEntireCompletion_eq_mul K hs0 hs1]
    have hcomp := (dedekindZetaData_hasDirichletAgreement K).completed_eq s hgt1
    change completedDedekindZeta K s =
      (((dedekindZetaData K).conductor : ℕ) : ℂ) ^ (s / 2) *
        (dedekindZetaData K).gammaFactor s *
        LSeries (fun n => (TauCeti.dedekindZetaCoeff K n : ℂ)) s at hcomp
    rw [dedekindZetaData_conductor,
      ← TauCeti.dedekindZeta_eq_LSeries_dedekindZetaCoeff K s] at hcomp
    rw [hcomp]
    have hD_ne : (((NumberField.discr K).natAbs : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K))
    have hDpow_ne : (((NumberField.discr K).natAbs : ℕ) : ℂ) ^ (s / 2) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero hD_ne]; exact Complex.exp_ne_zero _
    exact mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1))
      (mul_ne_zero (mul_ne_zero hDpow_ne
        (dedekindZetaData_gammaFactor_ne_zero_of_re_pos K (zero_lt_one.trans hgt1)))
        (TauCeti.dedekindZeta_ne_zero_of_one_lt_re hgt1))

/-- Coefficient bound `primeVonMangoldtCoeff K Set.univ n ≤ [K : ℚ] * Λ n` for every `n : ℕ`. -/
theorem primeVonMangoldtCoeff_univ_le_finrank_mul_vonMangoldt (n : ℕ) :
    TauCeti.primeVonMangoldtCoeff K Set.univ n ≤
      (Module.finrank ℚ K : ℝ) * ArithmeticFunction.vonMangoldt n := by
  by_cases hn : IsPrimePow n
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hn
    rw [ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
      ArithmeticFunction.vonMangoldt_apply_prime hp, TauCeti.primeVonMangoldtCoeff_apply]
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hp_max : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hp_int.irreducible
    have hp_ne_bot : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
      simp [hp.ne_zero]
    classical
    let S_pp : Finset ((Ideal (𝓞 K))⁰) :=
      (TauCeti.normFiber K (p ^ k)).filter (fun I => IsPrimePow (I : Ideal (𝓞 K)))
    have hsum_eq : ∑ I ∈ TauCeti.normFiber K (p ^ k),
          TauCeti.primeVonMangoldtWeight K Set.univ I =
        ∑ I ∈ S_pp, TauCeti.primeVonMangoldtWeight K Set.univ I := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun I _ => ?_
      split_ifs with hI
      · rfl
      · exact TauCeti.primeVonMangoldtWeight_eq_zero_of_not_isPrimePow hI
    rw [hsum_eq]
    let baseOf : (Ideal (𝓞 K))⁰ → Ideal (𝓞 K) := fun I =>
      if h : IsPrimePow (I : Ideal (𝓞 K)) then
        (TauCeti.primePowerBase ⟨I, h⟩).asIdeal
      else ⊥
    have hmaps : ∀ I ∈ S_pp,
        baseOf I ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K) ∧
        TauCeti.primeVonMangoldtWeight K Set.univ I =
          (((baseOf I).inertiaDeg ℤ : ℕ) : ℝ) * Real.log (p : ℝ) := by
      intro I hI
      have hI_mem := Finset.mem_filter.mp hI
      have hI_pp : IsPrimePow (I : Ideal (𝓞 K)) := hI_mem.2
      have hI_norm : Ideal.absNorm (I : Ideal (𝓞 K)) = p ^ k :=
        (TauCeti.mem_normFiber K).mp hI_mem.1
      set 𝔭 := TauCeti.primePowerBase ⟨I, hI_pp⟩
      have hbase : baseOf I = 𝔭.asIdeal := by simp [baseOf, hI_pp, 𝔭]
      set j := TauCeti.primePowerExponent ⟨I, hI_pp⟩
      have hj_pos : 0 < j := TauCeti.primePowerExponent_pos ⟨I, hI_pp⟩
      have hj_eq : (I : Ideal (𝓞 K)) = 𝔭.asIdeal ^ j :=
        (TauCeti.primePowerBase_pow_primePowerExponent ⟨I, hI_pp⟩).symm
      have h𝔭_max : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
      obtain ⟨q, f, hf_pos, hq_mem, hq_prime, h𝔭_norm⟩ :=
        Ideal.exists_prime_and_absNorm_eq_pow 𝔭.asIdeal
      have hpow_eq : q ^ (f * j) = p ^ k := by
        rw [pow_mul, ← h𝔭_norm, ← map_pow, ← hj_eq, hI_norm]
      have hqp : q = p := by
        have hdvd : q ∣ p ^ k := by
          rw [← hpow_eq]; exact dvd_pow_self q (Nat.mul_ne_zero hf_pos.ne' hj_pos.ne')
        exact (Nat.prime_dvd_prime_iff_eq hq_prime hp).mp (hq_prime.dvd_of_dvd_pow hdvd)
      rcases hqp with rfl
      have hlo : 𝔭.asIdeal.LiesOver (Ideal.span {(q : ℤ)}) := by
        rw [Ideal.liesOver_iff, Ideal.under_def]
        refine hp_max.eq_of_le (Ideal.comap_ne_top (algebraMap ℤ (𝓞 K)) 𝔭.isPrime.ne_top) ?_
        rw [Ideal.span_singleton_le_iff_mem]
        simpa [Ideal.mem_comap] using hq_mem
      have hmem_ov : 𝔭.asIdeal ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(q : ℤ)}) (𝓞 K)
        := by
        rw [IsDedekindDomain.mem_primesOverFinset_iff hp_ne_bot (𝓞 K)]
        exact ⟨𝔭.isPrime, hlo⟩
      have hf_eq : f = 𝔭.asIdeal.inertiaDeg ℤ := by
        have : 𝔭.asIdeal.IsPrime := 𝔭.isPrime
        have h1 := Ideal.natAbs_pow_inertiaDeg (q : ℤ) 𝔭.asIdeal
        rw [Int.natAbs_natCast, h𝔭_norm] at h1
        exact Nat.pow_right_injective hp.two_le h1.symm
      have hwt : TauCeti.primeVonMangoldtWeight K Set.univ I = (f : ℝ) * Real.log (q : ℝ) := by
        rw [TauCeti.primeVonMangoldtWeight_of_pow_of_mem (S :=
          Set.univ) (Set.mem_univ 𝔭) hj_pos hj_eq.symm,
          h𝔭_norm, Nat.cast_pow, Real.log_pow]
      rw [hbase, ← hf_eq]
      exact ⟨hmem_ov, hwt⟩
    have hinj : Set.InjOn baseOf (S_pp : Set (Ideal (𝓞 K))⁰) := by
      intro I₁ hI₁ I₂ hI₂ hbase_eq
      have h1 := Finset.mem_filter.mp hI₁
      have h2 := Finset.mem_filter.mp hI₂
      set 𝔭₁ := TauCeti.primePowerBase ⟨I₁, h1.2⟩
      set 𝔭₂ := TauCeti.primePowerBase ⟨I₂, h2.2⟩
      have h𝔭_eq : 𝔭₁.asIdeal = 𝔭₂.asIdeal := by
        simpa [baseOf, h1.2, h2.2, 𝔭₁, 𝔭₂] using hbase_eq
      set j₁ := TauCeti.primePowerExponent ⟨I₁, h1.2⟩
      set j₂ := TauCeti.primePowerExponent ⟨I₂, h2.2⟩
      have hj₁_eq : (I₁ : Ideal (𝓞 K)) = 𝔭₁.asIdeal ^ j₁ :=
        (TauCeti.primePowerBase_pow_primePowerExponent ⟨I₁, h1.2⟩).symm
      have hj₂_eq : (I₂ : Ideal (𝓞 K)) = 𝔭₂.asIdeal ^ j₂ :=
        (TauCeti.primePowerBase_pow_primePowerExponent ⟨I₂, h2.2⟩).symm
      have hn1 : Ideal.absNorm 𝔭₁.asIdeal ^ j₁ = p ^ k := by
        rw [← map_pow, ← hj₁_eq, (TauCeti.mem_normFiber K).mp h1.1]
      have hn2 : Ideal.absNorm 𝔭₁.asIdeal ^ j₂ = p ^ k := by
        rw [h𝔭_eq, ← map_pow, ← hj₂_eq, (TauCeti.mem_normFiber K).mp h2.1]
      have hgt1 : 1 < Ideal.absNorm 𝔭₁.asIdeal := by
        obtain ⟨q, f, hf_pos, _, hq_prime, hnorm⟩ :=
          Ideal.exists_prime_and_absNorm_eq_pow 𝔭₁.asIdeal
        rw [hnorm]; exact Nat.one_lt_pow hf_pos.ne' hq_prime.one_lt
      have hj_eq : j₁ = j₂ := Nat.pow_right_injective hgt1 (hn1.trans hn2.symm)
      exact Subtype.ext (by rw [hj₁_eq, hj₂_eq, h𝔭_eq, hj_eq])
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
    calc ∑ I ∈ S_pp, TauCeti.primeVonMangoldtWeight K Set.univ I
        = ∑ I ∈ S_pp, (((baseOf I).inertiaDeg ℤ : ℕ) : ℝ) * Real.log (p : ℝ) :=
          Finset.sum_congr rfl fun I hI => (hmaps I hI).2
      _ = ∑ P ∈ S_pp.image baseOf, (((P.inertiaDeg ℤ : ℕ) : ℝ) * Real.log (p : ℝ)) :=
          (Finset.sum_image (f := fun P : Ideal (𝓞 K) =>
            ((P.inertiaDeg ℤ : ℕ) : ℝ) * Real.log (p : ℝ)) hinj).symm
      _ ≤ ∑ P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K),
            (((P.inertiaDeg ℤ : ℕ) : ℝ) * Real.log (p : ℝ)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun P hP => ?_) (fun _ _ _ => by positivity)
          obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hP
          exact (hmaps I hI).1
      _ ≤ ∑ P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K),
            ((((P.ramificationIdx ℤ * P.inertiaDeg ℤ : ℕ) : ℝ)) * Real.log (p : ℝ)) := by
          refine Finset.sum_le_sum fun P hP => ?_
          have hP' := (IsDedekindDomain.mem_primesOverFinset_iff hp_ne_bot (𝓞 K)).mp hP
          have : P.IsPrime := hP'.1
          have : P.LiesOver (Ideal.span {(p : ℤ)}) := hP'.2
          have he_pos : 1 ≤ P.ramificationIdx ℤ :=
            Ideal.ramificationIdx_pos_of_isDedekindDomain' (R := ℤ) (S := 𝓞 K)
              (p := Ideal.span {(p : ℤ)}) (q := P) hp_ne_bot
          refine mul_le_mul_of_nonneg_right ?_ hlogp_nn
          exact_mod_cast Nat.le_mul_of_pos_left _ he_pos
      _ = (∑ P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K),
            ((P.ramificationIdx ℤ * P.inertiaDeg ℤ : ℕ) : ℝ)) * Real.log (p : ℝ) :=
          (Finset.sum_mul _ _ _).symm
      _ = (Module.finrank ℚ K : ℝ) * Real.log (p : ℝ) := by
          have hsum_nat : ∑ P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K),
              P.ramificationIdx ℤ * P.inertiaDeg ℤ = Module.finrank ℚ K := by
            have hcoe : (IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K) :
                Set (Ideal (𝓞 K))) = (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) :=
              IsDedekindDomain.coe_primesOverFinset hp_ne_bot (𝓞 K)
            have : Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :=
              Fintype.ofFinite _
            have h1 := Ideal.sum_ramification_inertia_eq_finrank (R := ℤ) (S := 𝓞 K)
              (p := Ideal.span {(p : ℤ)})
            rw [NumberField.RingOfIntegers.rank K] at h1
            rw [← h1]
            refine Finset.sum_bij (fun P hP => ⟨P, (IsDedekindDomain.mem_primesOverFinset_iff
              hp_ne_bot (𝓞 K)).mp hP⟩) (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => congrArg Subtype.val h) (fun q _ =>
                ⟨q.1, (IsDedekindDomain.mem_primesOverFinset_iff hp_ne_bot (𝓞 K)).mpr q.2, rfl⟩)
              (fun _ _ => rfl)
          have hcast : ∑ P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K),
              ((P.ramificationIdx ℤ * P.inertiaDeg ℤ : ℕ) : ℝ) = (Module.finrank ℚ K : ℝ) := by
            exact_mod_cast hsum_nat
          rw [hcast]
  · rw [TauCeti.primeVonMangoldtCoeff_eq_zero_of_not_isPrimePow Set.univ hn]
    exact mul_nonneg (Nat.cast_nonneg _) ArithmeticFunction.vonMangoldt_nonneg

/-- Standard analytic `L`-function record for the Dedekind zeta function `ζ_K` of any number field
`K`, plugging `ζ_K` into our Riesz-smoothed explicit formula engine. -/
noncomputable def dedekindStandardLData : StandardLData where
  data := dedekindZetaData K
  hasDirichlet := dedekindZetaData_hasDirichletAgreement K
  hasMeromorphic := dedekindZetaData_hasMeromorphicContinuation K
  hasFE := dedekindZetaData_hasFunctionalEquation K
  orderLE_one := dedekindZetaData_orderLE_one K
  nonvanishing_re_ge_one := dedekindZetaData_nonvanishing_re_ge_one K
  gammaR_mem := fun μ hμ => by
    simp only [dedekindZetaData, Multiset.mem_replicate] at hμ
    exact Or.inl hμ.2
  gammaC_mem := fun ν hν => by
    simp only [dedekindZetaData, Multiset.mem_replicate] at hν
    exact hν.2
  polarOrder_cases := Or.inr rfl
  vonMangoldtCoeff := fun n => (TauCeti.primeVonMangoldtCoeff K Set.univ n : ℂ)
  norm_vonMangoldtCoeff_le := fun n => by
    rw [dedekindZetaData_degree, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (TauCeti.primeVonMangoldtCoeff_nonneg Set.univ n)]
    exact primeVonMangoldtCoeff_univ_le_finrank_mul_vonMangoldt K n
  negLogDerivL_eq_LSeries := fun s hs => by
    rw [TauCeti.LSeries_primeVonMangoldtCoeff_univ_eq_deriv_dedekindZeta_div hs, negLogDerivL_eq,
      dedekindZetaData_entireCompletion, dedekindZetaData_polarPolynomial,
      dedekindZetaData_conductor]
    have hs0 : s ≠ 0 := fun h => by rw [h] at hs; norm_num at hs
    have hs1 : s ≠ 1 := fun h => by rw [h] at hs; norm_num at hs
    have hD_ne : (((NumberField.discr K).natAbs : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K))
    have hDpow_ne : (((NumberField.discr K).natAbs : ℕ) : ℂ) ^ (s / 2) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero hD_ne]; exact Complex.exp_ne_zero _
    have hG_ne : (dedekindZetaData K).gammaFactor s ≠ 0 :=
      dedekindZetaData_gammaFactor_ne_zero_of_re_pos K (zero_lt_one.trans hs)
    have hζ_ne : NumberField.dedekindZeta K s ≠ 0 :=
      TauCeti.dedekindZeta_ne_zero_of_one_lt_re hs
    have hev : dedekindEntireCompletion K =ᶠ[𝓝 s] fun z =>
        (z * (z - 1)) * ((((NumberField.discr K).natAbs : ℕ) : ℂ) ^ (z / 2) *
          ((dedekindZetaData K).gammaFactor z * NumberField.dedekindZeta K z)) := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
      have hz0 : z ≠ 0 := fun h => by rw [h] at hz; norm_num at hz
      have hz1 : z ≠ 1 := fun h => by rw [h] at hz; norm_num at hz
      have hcomp := (dedekindZetaData_hasDirichletAgreement K).completed_eq z hz
      change completedDedekindZeta K z =
        (((dedekindZetaData K).conductor : ℕ) : ℂ) ^ (z / 2) *
          (dedekindZetaData K).gammaFactor z *
          LSeries (fun n => (TauCeti.dedekindZetaCoeff K n : ℂ)) z at hcomp
      rw [dedekindZetaData_conductor,
        ← TauCeti.dedekindZeta_eq_LSeries_dedekindZetaCoeff K z] at hcomp
      rw [dedekindEntireCompletion_eq_mul K hz0 hz1, hcomp]
      ring
    have hDpow_diff : DifferentiableAt ℂ
        (fun z : ℂ => (((NumberField.discr K).natAbs : ℕ) : ℂ) ^ (z / 2)) s :=
      DifferentiableAt.const_cpow (differentiableAt_id.div_const 2) (Or.inl hD_ne)
    have hDpow_ld : logDeriv
        (fun z : ℂ => (((NumberField.discr K).natAbs : ℕ) : ℂ) ^ (z / 2)) s =
        (Real.log ((NumberField.discr K).natAbs : ℕ) : ℂ) / 2 := by
      have hfun : (fun z : ℂ => (((NumberField.discr K).natAbs : ℕ) : ℂ) ^ (z / 2)) =
          fun z => Complex.exp (((Real.log ((NumberField.discr K).natAbs : ℕ) : ℂ) / 2) * z) := by
        funext z
        rw [Complex.cpow_def_of_ne_zero hD_ne,
          (Complex.ofReal_natCast (NumberField.discr K).natAbs).symm,
          ← Complex.ofReal_log (Nat.cast_nonneg _)]
        congr 1; ring
      rw [hfun, logDeriv_apply]
      have hd : HasDerivAt (fun z : ℂ =>
          Complex.exp (((Real.log ((NumberField.discr K).natAbs : ℕ) : ℂ) / 2) * z))
          (Complex.exp (((Real.log ((NumberField.discr K).natAbs : ℕ) : ℂ) / 2) * s) *
            ((Real.log ((NumberField.discr K).natAbs : ℕ) : ℂ) / 2)) s := by
        have hlin : HasDerivAt (fun z : ℂ =>
            ((Real.log ((NumberField.discr K).natAbs : ℕ) : ℂ) / 2) * z)
            ((Real.log ((NumberField.discr K).natAbs : ℕ) : ℂ) / 2) s := by
          simpa using (hasDerivAt_id s).const_mul _
        exact hlin.cexp
      rw [hd.deriv, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
    have hG_diff : DifferentiableAt ℂ (dedekindZetaData K).gammaFactor s :=
      ((dedekindZetaData K).analyticAt_gammaFactor hG_ne).differentiableAt
    have hζ_diff : DifferentiableAt ℂ (NumberField.dedekindZeta K) s :=
      (TauCeti.analyticOnNhd_dedekindZeta K s hs).differentiableAt
    have hpol_fun : (fun z : ℂ =>
          ((Polynomial.X : Polynomial ℂ) * (Polynomial.X - 1)).eval z) =
        fun z => z * (z - 1) := by funext z; simp
    have hld_eq : logDeriv (dedekindEntireCompletion K) s =
        logDeriv (fun z : ℂ => z * (z - 1)) s +
        (Real.log ((NumberField.discr K).natAbs : ℕ) : ℂ) / 2 +
        logDeriv (dedekindZetaData K).gammaFactor s +
        logDeriv (NumberField.dedekindZeta K) s := by
      have hhev : logDeriv (dedekindEntireCompletion K) s =
          logDeriv (fun z : ℂ => (z * (z - 1)) *
            ((((NumberField.discr K).natAbs : ℕ) : ℂ) ^ (z / 2) *
              ((dedekindZetaData K).gammaFactor z * NumberField.dedekindZeta K z))) s := by
        rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
      rw [hhev,
        logDeriv_fun_mul (f := fun z : ℂ => z * (z - 1))
          (g := fun z : ℂ => (((NumberField.discr K).natAbs : ℕ) : ℂ) ^ (z / 2) *
            ((dedekindZetaData K).gammaFactor z * NumberField.dedekindZeta K z)) s
          (mul_ne_zero hs0 (sub_ne_zero.mpr hs1))
          (mul_ne_zero hDpow_ne (mul_ne_zero hG_ne hζ_ne))
          (differentiableAt_id.mul (differentiableAt_id.sub (differentiableAt_const 1)))
          (hDpow_diff.mul (hG_diff.mul hζ_diff)),
        logDeriv_fun_mul
          (f := fun z : ℂ => (((NumberField.discr K).natAbs : ℕ) : ℂ) ^ (z / 2))
          (g := fun z : ℂ => (dedekindZetaData K).gammaFactor z * NumberField.dedekindZeta K z) s
          hDpow_ne (mul_ne_zero hG_ne hζ_ne) hDpow_diff (hG_diff.mul hζ_diff),
        logDeriv_fun_mul (f := (dedekindZetaData K).gammaFactor) (g := NumberField.dedekindZeta K)
          s hG_ne hζ_ne hG_diff hζ_diff,
        hDpow_ld]
      ring
    rw [hpol_fun, hld_eq]
    simp only [logDeriv_apply]
    ring

/-- Under `DedekindRiemannHypothesis K`, every zero of
`(dedekindStandardLData K).data.entireCompletion` lies on the critical line `Re ρ = 1 / 2`. -/
theorem dedekindStandardLData_re_eq_half (hDRH : DedekindRiemannHypothesis K) :
    ∀ ρ : ℂ, (dedekindStandardLData K).data.entireCompletion ρ = 0 → ρ.re = 1 / 2 := by
  intro ρ hρ
  have hstrip := (dedekindStandardLData K).re_mem_Ioo_of_zero hρ
  have hρ1 : ρ ≠ 1 := fun h => by subst h; simp at hstrip
  rw [dedekindStandardLData, dedekindZetaData_entireCompletion] at hρ
  exact hDRH ρ hstrip.1 hstrip.2
    ((dedekindEntireCompletion_eq_zero_iff_dedekindZetaC K hstrip.1 hρ1).mp hρ)

/-- The analytic conductor of `dedekindStandardLData K` is `|Δ_K|`. -/
theorem dedekindStandardLData_conductor :
    ((dedekindStandardLData K).data.conductor : ℕ) = (NumberField.discr K).natAbs := by
  exact dedekindZetaData_conductor K

/-- The analytic degree of `dedekindStandardLData K` is `[K : ℚ]`. -/
theorem dedekindStandardLData_degree :
    (dedekindStandardLData K).data.degree = Module.finrank ℚ K := by
  exact dedekindZetaData_degree K

/-- The pole order at `s = 1` of `dedekindStandardLData K` is `1`. -/
theorem dedekindStandardLData_poleOrderAtOne :
    (dedekindStandardLData K).poleOrderAtOne = 1 := by
  simp [StandardLData.poleOrderAtOne_eq, dedekindStandardLData, dedekindZetaData]

/-- The `n`-th von Mangoldt coefficient of `dedekindStandardLData K` is
`primeVonMangoldtCoeff K Set.univ n`. -/
theorem dedekindStandardLData_vonMangoldtCoeff (n : ℕ) :
    (dedekindStandardLData K).vonMangoldtCoeff n =
      (TauCeti.primeVonMangoldtCoeff K Set.univ n : ℂ) := by
  rfl

end DedekindCompletion

end Papers.arxiv_2202_07961

end
