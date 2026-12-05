module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Li, Hao Cheng, Xiaoxiao Geng, "An
   inverse random source problem for the Helium production-diffusion equation driven by a
   fractional Brownian motion", arXiv:2206.02359, https://arxiv.org/abs/2206.02359. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2206_02359.ModalEstimates

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance
import Papers.arxiv_2206_02359.NumericalScheme
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Moments.Covariance

/-!
# Direct Problem: Mild Solution Well-Posedness and Stability Estimate

This module formalizes Definition 1 (Equations (2.8)–(2.10)) and Section 3 (Assumption 1 and
Theorem 3.1) of Jing Li, Hao Cheng, and Xiaoxiao Geng, *"An inverse random source problem for the
Helium production-diffusion equation driven by a fractional Brownian motion"* (`arXiv:2206.02359`):

1. **Assumption 1**: regularity, uniform ellipticity `0 < a₀ ≤ a(t) ≤ a₁`, non-degeneracy
   `‖g‖ ≠ 0`, and `L^∞(0, T)` regularity with positive lower bound `h ≥ C_h > 0` a.e.
2. **Modal mild solution components**: deterministic modal coefficients `detModalCoeff`
   (`I_{n,1}(t)`), stochastic modal coefficients `stochModalCoeff` (`I_{n,2}(t)`), total modal
   coefficients `modalCoeff` (`uₙ(t) = I_{n,1}(t) + I_{n,2}(t)`), and their expectation, variance,
   and cross-covariance formulas.
3. **Full `Lp (RadialL2 R₀) 2 P` mild solution**: existence via mean-square orthogonal series
   convergence (`mildSolution`), characterization via `IsMildSolution`, and uniqueness
   (`unique_mildSolution`) for all `t ∈ [0, T]`.
4. **Theorem 3.1 (`theorem_3_1_direct_stability`)**: direct energy stability estimate
   `∫₀ᵀ 𝔼[‖u(t)‖²_{L²(D)}] dt ≤ 2 (T³ ‖f‖²_{L²(D)} ‖h‖²_{L^∞(0,T)} + T^{2H+1}/(2H+1) ‖g‖²_{L²(D)})`,
   together with a joint intended-domain witness (`exists_intended_domain_instance`).

## Main declarations

* `Papers.arxiv_2206_02359.Assumption1`: standing assumptions on `H, a, h, a₀, a₁, C_h, f, g`.
* `Papers.arxiv_2206_02359.detModalCoeff`, `Papers.arxiv_2206_02359.stochModalCoeff`,
  `Papers.arxiv_2206_02359.modalCoeff`: modal mild solution components (Equations (2.9)–(2.10)).
* `Papers.arxiv_2206_02359.expectation_modalCoeff`,
  `Papers.arxiv_2206_02359.variance_modalCoeff`,
  `Papers.arxiv_2206_02359.covariance_modalCoeff`: modal expectation, variance, and covariance.
* `Papers.arxiv_2206_02359.modalTerm`, `Papers.arxiv_2206_02359.mildSolutionPartial`,
  `Papers.arxiv_2206_02359.mildSolution`, `Papers.arxiv_2206_02359.IsMildSolution`,
  `Papers.arxiv_2206_02359.hasSum_mildSolution`, `Papers.arxiv_2206_02359.unique_mildSolution`:
  existence and uniqueness of the `Lp (RadialL2 R₀) 2 P` mild solution (Definition 1).
* `Papers.arxiv_2206_02359.theorem_3_1_direct_stability`: Theorem 3.1 direct stability bound.
* `Papers.arxiv_2206_02359.exists_intended_domain_instance`: joint non-vacuity witness for
  `IsFractionalBrownianMotion` and `Assumption1` across `H ∈ (0, 1)`.
-/

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal Real Topology

namespace Papers.arxiv_2206_02359

/-! ### Standing assumptions (Section 3, Assumption 1) -/

/-- Standing regularity, ellipticity, and non-degeneracy hypotheses for the direct and inverse
Helium production-diffusion problems (Section 3, Assumption 1). -/
public structure Assumption1 {R₀ T : ℝ} (H : ℝ) (a h : ℝ → ℝ) (a₀ a₁ C_h : ℝ)
    (f g : RadialL2 R₀) : Prop where
  hH0 : 0 < H
  hH1 : H < 1
  hR₀ : 0 < R₀
  hT : 0 < T
  ha : IsDiffusionCoeff a a₀ a₁ T
  hg_ne : ‖g‖ ≠ 0
  hh_meas : AEStronglyMeasurable h (volume.restrict (Ioc 0 T))
  hh_memLp : MemLp h ⊤ (volume.restrict (Ioc 0 T))
  hCh_pos : 0 < C_h
  hh_lower : ∀ᵐ τ ∂volume.restrict (Ioc 0 T), C_h ≤ h τ

/-! ### Modal mild solution coefficients and second-order moments -/

section ModalComponents

/-- Deterministic modal coefficient `I_{n,1}(t) = fₙ ∫₀ᵗ h(τ) exp (-λₙ ∫_τᵗ a(s) ds) dτ`
(Equation (2.10)). -/
@[expose] public noncomputable def detModalCoeff (a h : ℝ → ℝ) (R₀ : ℝ) (hR₀ : 0 < R₀)
    (t : ℝ) (f : RadialL2 R₀) (n : ℕ) : ℝ :=
  radialCoeff hR₀ f n * ∫ τ in (0 : ℝ)..t, h τ * modeKernel a R₀ t n τ

/-- Stochastic modal coefficient `I_{n,2}(t) = gₙ ∫₀ᵗ exp (-λₙ ∫_τᵗ a(s) ds) dB^H(τ)` in
`Lp ℝ 2 P` (Equation (2.10)). -/
public noncomputable def stochModalCoeff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hX : IsFractionalBrownianMotion H X P) (hH0 : 0 < H)
    (a : ℝ → ℝ) (R₀ : ℝ) (hR₀ : 0 < R₀) (t : ℝ) (ht0 : 0 ≤ t)
    (g : RadialL2 R₀) (n : ℕ) : Lp ℝ 2 P :=
  radialCoeff hR₀ g n •
    wienerIntegralFbm hX hH0 ⟨t, ht0⟩ (modeKernel a R₀ t n) (modeKernelDeriv a R₀ t n)

/-- Total `n`-th modal coefficient `uₙ(t) = I_{n,1}(t) + I_{n,2}(t)` in `Lp ℝ 2 P`
(Equation (2.9)). -/
public noncomputable def modalCoeff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hX : IsFractionalBrownianMotion H X P) (hH0 : 0 < H)
    (a h : ℝ → ℝ) (R₀ : ℝ) (hR₀ : 0 < R₀) (t : ℝ) (ht0 : 0 ≤ t)
    (f g : RadialL2 R₀) (n : ℕ) : Lp ℝ 2 P :=
  have := hX.isProbabilityMeasure
  (MeasureTheory.memLp_const (detModalCoeff a h R₀ hR₀ t f n)).toLp _ +
    stochModalCoeff hX hH0 a R₀ hR₀ t ht0 g n

private lemma coeFn_modalCoeff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hX : IsFractionalBrownianMotion H X P) (hH0 : 0 < H)
    (a h : ℝ → ℝ) (R₀ : ℝ) (hR₀ : 0 < R₀) (t : ℝ) (ht0 : 0 ≤ t)
    (f g : RadialL2 R₀) (n : ℕ) :
    (modalCoeff hX hH0 a h R₀ hR₀ t ht0 f g n : Ω → ℝ) =ᵐ[P]
      fun ω ↦ detModalCoeff a h R₀ hR₀ t f n +
        radialCoeff hR₀ g n *
          wienerIntegralFbm hX hH0 ⟨t, ht0⟩ (modeKernel a R₀ t n) (modeKernelDeriv a R₀ t n) ω := by
  have := hX.isProbabilityMeasure
  dsimp only [modalCoeff, stochModalCoeff]
  filter_upwards [Lp.coeFn_add
      ((MeasureTheory.memLp_const (detModalCoeff a h R₀ hR₀ t f n)).toLp _)
      (radialCoeff hR₀ g n •
        wienerIntegralFbm hX hH0 ⟨t, ht0⟩ (modeKernel a R₀ t n) (modeKernelDeriv a R₀ t n)),
    (MeasureTheory.memLp_const (detModalCoeff a h R₀ hR₀ t f n)).coeFn_toLp,
    Lp.coeFn_smul (radialCoeff hR₀ g n)
      (wienerIntegralFbm hX hH0 ⟨t, ht0⟩ (modeKernel a R₀ t n) (modeKernelDeriv a R₀ t n))]
    with ω hadd hconst hsmul
  rw [hadd, Pi.add_apply, hconst, hsmul, Pi.smul_apply, smul_eq_mul]

/-- Expectation of the `n`-th modal coefficient equals its deterministic component:
`𝔼[uₙ(t)] = fₙ ∫₀ᵗ h(τ) exp (-λₙ ∫_τᵗ a(s) ds) dτ`. -/
public theorem expectation_modalCoeff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hX : IsFractionalBrownianMotion H X P) (hH0 : 0 < H)
    {a : ℝ → ℝ} {a₀ a₁ T R₀ t : ℝ}
    (ha : IsDiffusionCoeff a a₀ a₁ T) (hR₀ : 0 < R₀) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (h : ℝ → ℝ) (f g : RadialL2 R₀) (n : ℕ) :
    ∫ ω, modalCoeff hX hH0 a h R₀ hR₀ t ht0 f g n ω ∂P =
      detModalCoeff a h R₀ hR₀ t f n := by
  have := hX.isProbabilityMeasure
  let I := wienerIntegralFbm hX hH0 ⟨t, ht0⟩ (modeKernel a R₀ t n) (modeKernelDeriv a R₀ t n)
  have hint_I : Integrable (fun ω ↦ radialCoeff hR₀ g n * I ω) P :=
    ((Lp.memLp I).integrable one_le_two).const_mul _
  rw [integral_congr_ae (coeFn_modalCoeff hX hH0 a h R₀ hR₀ t ht0 f g n),
    integral_add (integrable_const _) hint_I, integral_const, probReal_univ, one_smul,
    integral_const_mul,
    integral_wienerIntegralFbm_eq_zero hX hH0 ⟨t, ht0⟩
      (intervalIntegrable_modeKernelDeriv ha ht0 htT n),
    mul_zero, add_zero]

/-- Cross-covariance of the `m`-th and `n`-th modal coefficients at time `t`:
`Cov[uₘ(t), uₙ(t); P] = gₘ gₙ Cov[I_t(φₘ), I_t(φₙ); P]`. -/
public theorem covariance_modalCoeff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hX : IsFractionalBrownianMotion H X P) (hH0 : 0 < H)
    (a h : ℝ → ℝ) (R₀ : ℝ) (hR₀ : 0 < R₀) (t : ℝ) (ht0 : 0 ≤ t)
    (f g : RadialL2 R₀) (m n : ℕ) :
    cov[modalCoeff hX hH0 a h R₀ hR₀ t ht0 f g m,
        modalCoeff hX hH0 a h R₀ hR₀ t ht0 f g n; P] =
      radialCoeff hR₀ g m * radialCoeff hR₀ g n *
        cov[wienerIntegralFbm hX hH0 ⟨t, ht0⟩
            (modeKernel a R₀ t m) (modeKernelDeriv a R₀ t m),
          wienerIntegralFbm hX hH0 ⟨t, ht0⟩
            (modeKernel a R₀ t n) (modeKernelDeriv a R₀ t n); P] := by
  have := hX.isProbabilityMeasure
  let tt : ℝ≥0 := ⟨t, ht0⟩
  let Im := wienerIntegralFbm hX hH0 tt (modeKernel a R₀ t m) (modeKernelDeriv a R₀ t m)
  let In := wienerIntegralFbm hX hH0 tt (modeKernel a R₀ t n) (modeKernelDeriv a R₀ t n)
  have hint_m : Integrable ((radialCoeff hR₀ g m) • (Im : Ω → ℝ)) P :=
    ((Lp.memLp Im).integrable one_le_two).smul _
  have hint_n : Integrable ((radialCoeff hR₀ g n) • (In : Ω → ℝ)) P :=
    ((Lp.memLp In).integrable one_le_two).smul _
  change cov[modalCoeff hX hH0 a h R₀ hR₀ t ht0 f g m,
      modalCoeff hX hH0 a h R₀ hR₀ t ht0 f g n; P] =
    radialCoeff hR₀ g m * radialCoeff hR₀ g n * cov[Im, In; P]
  rw [TauCeti.covariance_congr_ae
      (coeFn_modalCoeff hX hH0 a h R₀ hR₀ t ht0 f g m)
      (coeFn_modalCoeff hX hH0 a h R₀ hR₀ t ht0 f g n)]
  change cov[fun ω ↦ detModalCoeff a h R₀ hR₀ t f m + (radialCoeff hR₀ g m • (Im : Ω → ℝ)) ω,
      fun ω ↦ detModalCoeff a h R₀ hR₀ t f n + (radialCoeff hR₀ g n • (In : Ω → ℝ)) ω; P] = _
  rw [covariance_const_add_left hint_m _, covariance_const_add_right hint_n _,
    covariance_smul_left, covariance_smul_right, mul_assoc]

/-- Variance of the `n`-th modal coefficient at time `t`:
`Var[uₙ(t); P] = gₙ² Var[I_t(φₙ); P]`. -/
public theorem variance_modalCoeff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hX : IsFractionalBrownianMotion H X P) (hH0 : 0 < H)
    (a h : ℝ → ℝ) (R₀ : ℝ) (hR₀ : 0 < R₀) (t : ℝ) (ht0 : 0 ≤ t)
    (f g : RadialL2 R₀) (n : ℕ) :
    Var[modalCoeff hX hH0 a h R₀ hR₀ t ht0 f g n; P] =
      (radialCoeff hR₀ g n) ^ 2 *
        Var[wienerIntegralFbm hX hH0 ⟨t, ht0⟩
          (modeKernel a R₀ t n) (modeKernelDeriv a R₀ t n); P] := by
  let un := modalCoeff hX hH0 a h R₀ hR₀ t ht0 f g n
  let In := wienerIntegralFbm hX hH0 ⟨t, ht0⟩ (modeKernel a R₀ t n) (modeKernelDeriv a R₀ t n)
  rw [← covariance_self (Lp.stronglyMeasurable un).aemeasurable,
    ← covariance_self (Lp.stronglyMeasurable In).aemeasurable,
    covariance_modalCoeff hX hH0 a h R₀ hR₀ t ht0 f g n n, sq]

end ModalComponents

/-! ### Elementary `Lp (RadialL2 R₀) 2 P` modal terms and orthogonality -/

section ModalSeries

/-- Elementary rank-one random field `ω ↦ c(ω) • e` in `Lp (RadialL2 R₀) 2 P` constructed from a
scalar random variable `c : Lp ℝ 2 P` and a deterministic radial profile `e : RadialL2 R₀`. -/
@[expose] public noncomputable def modalTerm {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (c : Lp ℝ 2 P) {R₀ : ℝ} (e : RadialL2 R₀) : Lp (RadialL2 R₀) 2 P :=
  (ContinuousLinearMap.toSpanSingleton ℝ e).compLp c

/-- Definitional expansion of `modalTerm`. -/
public theorem modalTerm_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (c : Lp ℝ 2 P) {R₀ : ℝ} (e : RadialL2 R₀) :
    modalTerm c e = (ContinuousLinearMap.toSpanSingleton ℝ e).compLp c :=
  rfl

/-- Almost-everywhere pointwise evaluation of `modalTerm c e`. -/
public theorem coeFn_modalTerm {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (c : Lp ℝ 2 P) {R₀ : ℝ} (e : RadialL2 R₀) :
    (modalTerm c e : Ω → RadialL2 R₀) =ᵐ[P] fun ω ↦ c ω • e := by
  dsimp only [modalTerm]
  filter_upwards [ContinuousLinearMap.coeFn_compLp
    (ContinuousLinearMap.toSpanSingleton ℝ e) c] with ω hω
  simpa using hω

/-- Inner product of two elementary modal terms in `Lp (RadialL2 R₀) 2 P`. -/
public theorem inner_modalTerm {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (c₁ c₂ : Lp ℝ 2 P) {R₀ : ℝ} (e₁ e₂ : RadialL2 R₀) :
    ⟪modalTerm c₁ e₁, modalTerm c₂ e₂⟫_ℝ = ⟪c₁, c₂⟫_ℝ * ⟪e₁, e₂⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def, ← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_modalTerm c₁ e₁, coeFn_modalTerm c₂ e₂] with ω h1 h2
  rw [h1, h2, inner_smul_left, inner_smul_right, RCLike.inner_apply]
  simp only [starRingEnd_apply, star_trivial]
  ring

/-- Squared norm of an elementary modal term in `Lp (RadialL2 R₀) 2 P`. -/
@[simp]
public theorem norm_modalTerm_sq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (c : Lp ℝ 2 P) {R₀ : ℝ} (e : RadialL2 R₀) :
    ‖modalTerm c e‖ ^ 2 = ‖c‖ ^ 2 * ‖e‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_modalTerm, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

private lemma inner_modalTerm_basis {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (c₁ c₂ : Lp ℝ 2 P) {R₀ : ℝ} (hR₀ : 0 < R₀) (m n : ℕ) :
    ⟪modalTerm c₁ (radialHilbertBasis hR₀ m), modalTerm c₂ (radialHilbertBasis hR₀ n)⟫_ℝ =
      if m = n then ⟪c₁, c₂⟫_ℝ else 0 := by
  rw [inner_modalTerm, orthonormal_iff_ite.mp (radialHilbertBasis hR₀).orthonormal m n]
  split_ifs <;> ring

private lemma norm_modalTerm_basis_sq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (c : Lp ℝ 2 P) {R₀ : ℝ} (hR₀ : 0 < R₀) (n : ℕ) :
    ‖modalTerm c (radialHilbertBasis hR₀ n)‖ ^ 2 = ‖c‖ ^ 2 := by
  rw [norm_modalTerm_sq, (radialHilbertBasis hR₀).orthonormal.1 n, one_pow, mul_one]

private lemma norm_sum_modalTerm_basis_sq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (c : ℕ → Lp ℝ 2 P) {R₀ : ℝ} (hR₀ : 0 < R₀) (s : Finset ℕ) :
    ‖∑ n ∈ s, modalTerm (c n) (radialHilbertBasis hR₀ n)‖ ^ 2 = ∑ n ∈ s, ‖c n‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, ← ih, ← real_inner_self_eq_norm_sq,
      inner_add_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, norm_modalTerm_basis_sq, inner_sum, sum_inner]
    have hzero1 : ∑ n ∈ s,
        ⟪modalTerm (c k) (radialHilbertBasis hR₀ k),
          modalTerm (c n) (radialHilbertBasis hR₀ n)⟫_ℝ = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have hkn : k ≠ n := fun h ↦ hk (h ▸ hn)
      rw [inner_modalTerm_basis _ _ hR₀, ite_eq_right hkn]
    have hzero2 : ∑ n ∈ s,
        ⟪modalTerm (c n) (radialHilbertBasis hR₀ n),
          modalTerm (c k) (radialHilbertBasis hR₀ k)⟫_ℝ = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have hnk : n ≠ k := fun h ↦ hk (h ▸ hn)
      rw [inner_modalTerm_basis _ _ hR₀, ite_eq_right hnk]
    rw [hzero1, hzero2]
    ring

private lemma proj_modalTerm {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (c : Lp ℝ 2 P) {R₀ : ℝ} (e₁ e₂ : RadialL2 R₀) :
    (innerSL ℝ e₁).compLp (modalTerm c e₂) = ⟪e₁, e₂⟫_ℝ • c := by
  apply Lp.ext
  filter_upwards [ContinuousLinearMap.coeFn_compLp (innerSL ℝ e₁) (modalTerm c e₂),
    coeFn_modalTerm c e₂, Lp.coeFn_smul (⟪e₁, e₂⟫_ℝ) c] with ω h1 h2 h3
  rw [h1, h2, h3, innerSL_apply_apply, inner_smul_right, Pi.smul_apply, smul_eq_mul, mul_comm]

private lemma norm_add_sq_le_two_mul {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) :
    ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h : 0 ≤ ‖x - y‖ ^ 2 := sq_nonneg _
  rw [← real_inner_self_eq_norm_sq] at h ⊢
  rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm y x]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm y x] at h
  linarith [real_inner_self_eq_norm_sq x, real_inner_self_eq_norm_sq y]

private lemma abs_detModalCoeff_le {H a₀ a₁ C_h R₀ T t : ℝ} {a h : ℝ → ℝ} {f g : RadialL2 R₀}
    (hA : Assumption1 (T := T) H a h a₀ a₁ C_h f g) (ht0 : 0 ≤ t) (htT : t ≤ T) (n : ℕ) :
    |detModalCoeff a h R₀ hA.hR₀ t f n| ≤
      |radialCoeff hA.hR₀ f n| * T * (eLpNorm h ⊤ (volume.restrict (Ioc 0 T))).toReal := by
  let Mh : ℝ := (eLpNorm h ⊤ (volume.restrict (Ioc 0 T))).toReal
  have hMh_nonneg : 0 ≤ Mh := ENNReal.toReal_nonneg
  have hae_h : ∀ᵐ τ ∂volume.restrict (Ioc 0 T), |h τ| ≤ Mh := by
    filter_upwards [ae_le_eLpNormEssSup (f := h) (μ := volume.restrict (Ioc 0 T))] with τ hτ
    have htop := hτ.trans eLpNormEssSup_le_eLpNorm_top
    have hreal := ENNReal.toReal_mono hA.hh_memLp.eLpNorm_ne_top htop
    simpa [Mh, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using hreal
  have hsub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right htT
  have hae_ht : ∀ᵐ τ ∂volume.restrict (Ioc 0 t), |h τ| ≤ Mh :=
    ae_restrict_of_ae_restrict_of_subset hsub hae_h
  have hae_prod : ∀ᵐ τ ∂volume.restrict (Ioc 0 t),
      ‖h τ * modeKernel a R₀ t n τ‖ ≤ Mh := by
    filter_upwards [hae_ht, ae_restrict_mem measurableSet_Ioc] with τ hτ hmem
    have hpos := (modeKernel_pos a R₀ t n τ).le
    have hle1 := modeKernel_le_one hA.ha hA.hR₀ hmem.1.le hmem.2 htT n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos]
    calc |h τ| * modeKernel a R₀ t n τ ≤ Mh * 1 := mul_le_mul hτ hle1 hpos hMh_nonneg
      _ = Mh := mul_one _
  have hint_le : |∫ τ in (0 : ℝ)..t, h τ * modeKernel a R₀ t n τ| ≤ Mh * t := by
    rw [intervalIntegral.integral_of_le ht0, ← Real.norm_eq_abs]
    have hint_dom : IntegrableOn (fun _ : ℝ ↦ Mh) (Ioc 0 t) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hint_f : IntegrableOn (fun τ ↦ h τ * modeKernel a R₀ t n τ) (Ioc 0 t) :=
      hint_dom.mono'
        ((hA.hh_meas.mono_measure (Measure.restrict_mono hsub le_rfl)).mul
          ((continuousOn_modeKernel hA.ha ht0 htT n).mono Ioc_subset_Icc_self
            |>.aestronglyMeasurable measurableSet_Ioc))
        hae_prod
    calc ‖∫ τ in Ioc 0 t, h τ * modeKernel a R₀ t n τ‖
        ≤ ∫ τ in Ioc 0 t, ‖h τ * modeKernel a R₀ t n τ‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Ioc 0 t, Mh := integral_mono_ae hint_f.norm hint_dom hae_prod
      _ = Mh * t := by simp [ht0, sub_zero, mul_comm]
  dsimp only [detModalCoeff]
  rw [abs_mul]
  calc |radialCoeff hA.hR₀ f n| * |∫ τ in (0 : ℝ)..t, h τ * modeKernel a R₀ t n τ|
      ≤ |radialCoeff hA.hR₀ f n| * (Mh * t) :=
        mul_le_mul_of_nonneg_left hint_le (abs_nonneg _)
    _ ≤ |radialCoeff hA.hR₀ f n| * (Mh * T) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htT hMh_nonneg) (abs_nonneg _)
    _ = |radialCoeff hA.hR₀ f n| * T * Mh := by ring

private lemma norm_modalCoeff_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hX : IsFractionalBrownianMotion H X P)
    {a₀ a₁ C_h R₀ T t : ℝ} {a h : ℝ → ℝ} {f g : RadialL2 R₀}
    (hA : Assumption1 (T := T) H a h a₀ a₁ C_h f g) (ht0 : 0 ≤ t) (htT : t ≤ T) (n : ℕ) :
    ‖modalCoeff hX hA.hH0 a h R₀ hA.hR₀ t ht0 f g n‖ ^ 2 ≤
      2 * ((radialCoeff hA.hR₀ f n) ^ 2 * T ^ 2 *
          (eLpNorm h ⊤ (volume.restrict (Ioc 0 T))).toReal ^ 2 +
        (radialCoeff hA.hR₀ g n) ^ 2 * t ^ (2 * H)) := by
  have := hX.isProbabilityMeasure
  let cDet : Lp ℝ 2 P := (MeasureTheory.memLp_const (detModalCoeff a h R₀ hA.hR₀ t f n)).toLp _
  let cStoch : Lp ℝ 2 P := stochModalCoeff hX hA.hH0 a R₀ hA.hR₀ t ht0 g n
  have hdet_sq : ‖cDet‖ ^ 2 ≤ (radialCoeff hA.hR₀ f n) ^ 2 * T ^ 2 *
      (eLpNorm h ⊤ (volume.restrict (Ioc 0 T))).toReal ^ 2 := by
    have hnorm_det : ‖cDet‖ ^ 2 = (detModalCoeff a h R₀ hA.hR₀ t f n) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hae : (fun ω ↦ ⟪(cDet : Ω → ℝ) ω, (cDet : Ω → ℝ) ω⟫_ℝ) =ᵐ[P]
          fun _ ↦ (detModalCoeff a h R₀ hA.hR₀ t f n) ^ 2 := by
        filter_upwards [(MeasureTheory.memLp_const
          (detModalCoeff a h R₀ hA.hR₀ t f n)).coeFn_toLp] with ω hω
        rw [hω, RCLike.inner_apply, conj_trivial, sq]
      rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
    rw [hnorm_det, ← sq_abs]
    have hbound := abs_detModalCoeff_le hA ht0 htT n
    have hsq : |detModalCoeff a h R₀ hA.hR₀ t f n| ^ 2 ≤
        (|radialCoeff hA.hR₀ f n| * T *
          (eLpNorm h ⊤ (volume.restrict (Ioc 0 T))).toReal) ^ 2 := by
      gcongr
    calc |detModalCoeff a h R₀ hA.hR₀ t f n| ^ 2
        ≤ (|radialCoeff hA.hR₀ f n| * T *
            (eLpNorm h ⊤ (volume.restrict (Ioc 0 T))).toReal) ^ 2 := hsq
      _ = (radialCoeff hA.hR₀ f n) ^ 2 * T ^ 2 *
            (eLpNorm h ⊤ (volume.restrict (Ioc 0 T))).toReal ^ 2 := by
          rw [mul_pow, mul_pow, sq_abs]
  let I := wienerIntegralFbm hX hA.hH0 ⟨t, ht0⟩ (modeKernel a R₀ t n) (modeKernelDeriv a R₀ t n)
  have hvar_I : ‖I‖ ^ 2 = Var[I; P] := by
    rw [variance_eq_sub (Lp.memLp I),
      integral_wienerIntegralFbm_eq_zero hX hA.hH0 ⟨t, ht0⟩
        (intervalIntegrable_modeKernelDeriv hA.ha ht0 htT n),
      zero_pow two_ne_zero, sub_zero, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp [sq]
  have hstoch_sq : ‖cStoch‖ ^ 2 ≤ (radialCoeff hA.hR₀ g n) ^ 2 * t ^ (2 * H) := by
    dsimp only [cStoch, stochModalCoeff]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hvar_I]
    exact mul_le_mul_of_nonneg_left
      (variance_wienerIntegralFbm_modeKernel_le hX hA.hH0 hA.ha hA.hR₀ ht0 htT n) (sq_nonneg _)
  calc ‖modalCoeff hX hA.hH0 a h R₀ hA.hR₀ t ht0 f g n‖ ^ 2
      = ‖cDet + cStoch‖ ^ 2 := rfl
    _ ≤ 2 * (‖cDet‖ ^ 2 + ‖cStoch‖ ^ 2) := norm_add_sq_le_two_mul cDet cStoch
    _ ≤ 2 * ((radialCoeff hA.hR₀ f n) ^ 2 * T ^ 2 *
          (eLpNorm h ⊤ (volume.restrict (Ioc 0 T))).toReal ^ 2 +
        (radialCoeff hA.hR₀ g n) ^ 2 * t ^ (2 * H)) := by
        gcongr

private lemma summable_radialCoeff_sq {R₀ : ℝ} (hR₀ : 0 < R₀) (φ : RadialL2 R₀) :
    Summable fun n : ℕ ↦ (radialCoeff hR₀ φ n) ^ 2 := by
  by_contra hnot
  have hzero : ∑' n : ℕ, (radialCoeff hR₀ φ n) ^ 2 = 0 := tsum_eq_zero_of_not_summable hnot
  rw [tsum_radialCoeff_sq hR₀ φ, sq_eq_zero_iff, norm_eq_zero] at hzero
  subst hzero
  have hall0 : (fun n : ℕ ↦ (radialCoeff hR₀ (0 : RadialL2 R₀) n) ^ 2) = fun _ ↦ 0 := by
    ext n
    rw [radialCoeff_eq_integral]
    have hac : volume.restrict (Ioc 0 R₀) ≪ radialMeasure R₀ := by
      refine absolutelyContinuous_withDensity_ofReal (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact sq_pos_of_pos hr.1
    have hae : (fun r : ℝ ↦ r ^ 2 * (0 : RadialL2 R₀) r * eigenfun R₀ n r) =ᵐ[
        volume.restrict (Ioc 0 R₀)] 0 := by
      filter_upwards [(Lp.coeFn_zero ℝ 2 (radialMeasure R₀)).filter_mono hac.ae_le] with r hr
      rw [hr]
      simp
    rw [integral_congr_ae hae]
    simp
  exact hnot (hall0 ▸ summable_zero)

private lemma inner_radialHilbertBasis_eq_radialCoeff {R₀ : ℝ} (hR₀ : 0 < R₀)
    (φ : RadialL2 R₀) (m : ℕ) :
    ⟪radialHilbertBasis hR₀ m, φ⟫_ℝ = radialCoeff hR₀ φ m := by
  rw [radialCoeff_eq_integral, inner_radialL2_eq_integral]
  have hac : volume.restrict (Ioc 0 R₀) ≪ radialMeasure R₀ := by
    refine absolutelyContinuous_withDensity_ofReal (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact sq_pos_of_pos hr.1
  refine integral_congr_ae ?_
  filter_upwards [(coeFn_radialHilbertBasis hR₀ m).filter_mono hac.ae_le] with r hr
  rw [hr]
  ring

private lemma summable_norm_modalCoeff_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hX : IsFractionalBrownianMotion H X P)
    {a₀ a₁ C_h R₀ T t : ℝ} {a h : ℝ → ℝ} {f g : RadialL2 R₀}
    (hA : Assumption1 (T := T) H a h a₀ a₁ C_h f g) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    Summable fun n : ℕ ↦ ‖modalCoeff hX hA.hH0 a h R₀ hA.hR₀ t ht0 f g n‖ ^ 2 := by
  let c₁ : ℝ := T ^ 2 * (eLpNorm h ⊤ (volume.restrict (Ioc 0 T))).toReal ^ 2
  let c₂ : ℝ := t ^ (2 * H)
  have hdom : Summable fun n : ℕ ↦
      2 * ((radialCoeff hA.hR₀ f n) ^ 2 * c₁ + (radialCoeff hA.hR₀ g n) ^ 2 * c₂) :=
    (((summable_radialCoeff_sq hA.hR₀ f).mul_right c₁).add
      ((summable_radialCoeff_sq hA.hR₀ g).mul_right c₂)).mul_left 2
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hdom
  simpa only [c₁, c₂, mul_assoc] using norm_modalCoeff_sq_le hX hA ht0 htT n

private lemma hasSum_of_orthogonal_summable_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (v : ℕ → E)
    (horth : ∀ {m n : ℕ}, m ≠ n → ⟪v m, v n⟫_ℝ = 0)
    (hsumm : Summable fun n : ℕ ↦ ‖v n‖ ^ 2) :
    ∃ u : E, HasSum v u ∧ Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, v n) atTop (𝓝 u) := by
  have hpyth (s : Finset ℕ) : ‖∑ n ∈ s, v n‖ ^ 2 = ∑ n ∈ s, ‖v n‖ ^ 2 := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk, ← ih, ← real_inner_self_eq_norm_sq,
        inner_add_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, inner_sum, sum_inner]
      have hz1 : ∑ n ∈ s, ⟪v k, v n⟫_ℝ = 0 :=
        Finset.sum_eq_zero fun n hn ↦ horth fun h ↦ hk (h ▸ hn)
      have hz2 : ∑ n ∈ s, ⟪v n, v k⟫_ℝ = 0 :=
        Finset.sum_eq_zero fun n hn ↦ horth fun h ↦ hk (h ▸ hn)
      rw [hz1, hz2]
      ring
  have hcauchy_sq : CauchySeq fun N : ℕ ↦ ∑ n ∈ Finset.range N, ‖v n‖ ^ 2 :=
    hsumm.tendsto_sum_tsum_nat.cauchySeq
  have hcauchy : CauchySeq fun N : ℕ ↦ ∑ n ∈ Finset.range N, v n := by
    rw [Metric.cauchySeq_iff] at hcauchy_sq ⊢
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hcauchy_sq (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N₀, fun m hm n hn ↦ ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]
      exact this n hn m hm (le_of_not_ge hmn)
    have hdiff : (∑ k ∈ Finset.range n, v k) - (∑ k ∈ Finset.range m, v k) =
        ∑ k ∈ Finset.Ico m n, v k :=
      (Finset.sum_Ico_eq_sub _ hmn).symm
    have hdiff_sq : (∑ k ∈ Finset.range n, ‖v k‖ ^ 2) - (∑ k ∈ Finset.range m, ‖v k‖ ^ 2) =
        ∑ k ∈ Finset.Ico m n, ‖v k‖ ^ 2 :=
      (Finset.sum_Ico_eq_sub _ hmn).symm
    have hdist_sq : dist (∑ k ∈ Finset.range m, v k) (∑ k ∈ Finset.range n, v k) ^ 2 < ε ^ 2 := by
      rw [dist_comm, dist_eq_norm, hdiff, hpyth, ← hdiff_sq,
        ← Real.norm_of_nonneg (sub_nonneg.mpr
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
            fun _ _ _ ↦ sq_nonneg _))]
      exact hN₀ n hn m hm
    nlinarith [dist_nonneg (x := ∑ k ∈ Finset.range m, v k) (y := ∑ k ∈ Finset.range n, v k)]
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨u, ?_, hu⟩
  change Tendsto (fun s ↦ ∑ b ∈ s, v b) atTop (𝓝 u)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hu (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp hcauchy_sq ((ε / 2) ^ 2) (sq_pos_of_pos (half_pos hε))
  let N₀ := max N₁ N₂
  refine ⟨Finset.range N₀, fun s hs ↦ ?_⟩
  let M := max N₀ (s.sup id + 1)
  have hsM : s ⊆ Finset.range M := by
    intro k hk
    rw [Finset.mem_range]
    have hle : k ≤ s.sup id := Finset.le_sup (f := id) hk
    exact lt_of_le_of_lt hle (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
  have hsdiff_sub : s \ Finset.range N₀ ⊆ Finset.Ico N₀ M := by
    intro k hk
    rw [Finset.mem_sdiff, Finset.mem_range] at hk
    rw [Finset.mem_Ico]
    exact ⟨not_lt.mp hk.2, Finset.mem_range.mp (hsM hk.1)⟩
  have hrem_sq : ‖∑ k ∈ s \ Finset.range N₀, v k‖ ^ 2 < (ε / 2) ^ 2 := by
    rw [hpyth]
    have hle_ico : ∑ k ∈ s \ Finset.range N₀, ‖v k‖ ^ 2 ≤ ∑ k ∈ Finset.Ico N₀ M, ‖v k‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsdiff_sub fun _ _ _ ↦ sq_nonneg _
    have hico_eq : ∑ k ∈ Finset.Ico N₀ M, ‖v k‖ ^ 2 =
        (∑ k ∈ Finset.range M, ‖v k‖ ^ 2) - (∑ k ∈ Finset.range N₀, ‖v k‖ ^ 2) :=
      Finset.sum_Ico_eq_sub _ (le_max_left _ _)
    have hlt := hN₂ M ((le_max_right N₁ N₂).trans (le_max_left _ _)) N₀ (le_max_right N₁ N₂)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left _ _))
        fun _ _ _ ↦ sq_nonneg _))] at hlt
    linarith
  have hrem_lt : ‖∑ k ∈ s \ Finset.range N₀, v k‖ < ε / 2 := by
    nlinarith [norm_nonneg (∑ k ∈ s \ Finset.range N₀, v k)]
  have hhead_lt : dist (∑ k ∈ Finset.range N₀, v k) u < ε / 2 :=
    hN₁ N₀ (le_max_left N₁ N₂)
  rw [← Finset.sum_sdiff hs, dist_eq_norm]
  calc ‖(∑ k ∈ s \ Finset.range N₀, v k) + (∑ k ∈ Finset.range N₀, v k) - u‖
      = ‖(∑ k ∈ s \ Finset.range N₀, v k) + ((∑ k ∈ Finset.range N₀, v k) - u)‖ := by
        congr 1; abel
    _ ≤ ‖∑ k ∈ s \ Finset.range N₀, v k‖ + ‖(∑ k ∈ Finset.range N₀, v k) - u‖ :=
        norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hrem_lt (by simpa [dist_eq_norm] using hhead_lt)
    _ = ε := add_halves ε

end ModalSeries

/-! ### Mild solution definition, existence, and uniqueness (Definition 1) -/

section MildSolution

/-- `N`-term modal Galerkin partial sum of the mild solution in `Lp (RadialL2 R₀) 2 P`. -/
public noncomputable def mildSolutionPartial {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hX : IsFractionalBrownianMotion H X P) (hH0 : 0 < H)
    (a h : ℝ → ℝ) (R₀ : ℝ) (hR₀ : 0 < R₀) (t : ℝ) (ht0 : 0 ≤ t)
    (f g : RadialL2 R₀) (N : ℕ) : Lp (RadialL2 R₀) 2 P :=
  ∑ n ∈ Finset.range N,
    modalTerm (modalCoeff hX hH0 a h R₀ hR₀ t ht0 f g n) (radialHilbertBasis hR₀ n)

/-- Mild solution `u(t) ∈ Lp (RadialL2 R₀) 2 P` of the Helium production-diffusion SPDE
defined as the mean-square limit of its modal expansion (Definition 1, Equation (2.8)). -/
public noncomputable def mildSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hX : IsFractionalBrownianMotion H X P) (hH0 : 0 < H)
    (a h : ℝ → ℝ) (R₀ : ℝ) (hR₀ : 0 < R₀) (t : ℝ) (ht0 : 0 ≤ t)
    (f g : RadialL2 R₀) : Lp (RadialL2 R₀) 2 P :=
  limUnder atTop (mildSolutionPartial hX hH0 a h R₀ hR₀ t ht0 f g)

/-- A process `u : ℝ → Lp (RadialL2 R₀) 2 P` is a mild solution on `[0, T]` if for every
`t ∈ [0, T]`, `u(t)` is the unconditional sum in `Lp (RadialL2 R₀) 2 P` of its modal series
(Definition 1, Equation (2.8)). -/
public def IsMildSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hX : IsFractionalBrownianMotion H X P) (hH0 : 0 < H)
    (a h : ℝ → ℝ) (R₀ : ℝ) (hR₀ : 0 < R₀) (T : ℝ)
    (f g : RadialL2 R₀) (u : ℝ → Lp (RadialL2 R₀) 2 P) : Prop :=
  ∀ t : ℝ, ∀ ht0 : 0 ≤ t, t ≤ T →
    HasSum (fun n : ℕ ↦
      modalTerm (modalCoeff hX hH0 a h R₀ hR₀ t ht0 f g n) (radialHilbertBasis hR₀ n)) (u t)

/-- Under Assumption 1, the modal series converges unconditionally in `Lp (RadialL2 R₀) 2 P`
to `mildSolution` for every `t ∈ [0, T]`. -/
public theorem hasSum_mildSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hX : IsFractionalBrownianMotion H X P)
    {a₀ a₁ C_h R₀ T t : ℝ} {a h : ℝ → ℝ} {f g : RadialL2 R₀}
    (hA : Assumption1 (T := T) H a h a₀ a₁ C_h f g) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    HasSum (fun n : ℕ ↦
      modalTerm (modalCoeff hX hA.hH0 a h R₀ hA.hR₀ t ht0 f g n) (radialHilbertBasis hA.hR₀ n))
      (mildSolution hX hA.hH0 a h R₀ hA.hR₀ t ht0 f g) := by
  let v : ℕ → Lp (RadialL2 R₀) 2 P := fun n ↦
    modalTerm (modalCoeff hX hA.hH0 a h R₀ hA.hR₀ t ht0 f g n) (radialHilbertBasis hA.hR₀ n)
  have horth : ∀ {m n : ℕ}, m ≠ n → ⟪v m, v n⟫_ℝ = 0 := by
    intro m n hmn
    dsimp only [v]
    rw [inner_modalTerm_basis _ _ hA.hR₀, ite_eq_right hmn]
  have hsumm : Summable fun n : ℕ ↦ ‖v n‖ ^ 2 := by
    simpa only [v, norm_modalTerm_basis_sq _ hA.hR₀] using
      summable_norm_modalCoeff_sq hX hA ht0 htT
  obtain ⟨u, hu_sum, hu_tend⟩ := hasSum_of_orthogonal_summable_sq v horth hsumm
  have hlim : mildSolution hX hA.hH0 a h R₀ hA.hR₀ t ht0 f g = u := hu_tend.limUnder_eq
  rwa [hlim]

/-- Under Assumption 1, `mildSolution` defines a mild solution on `[0, T]`. -/
public theorem isMildSolution_mildSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hX : IsFractionalBrownianMotion H X P)
    {a₀ a₁ C_h R₀ T : ℝ} {a h : ℝ → ℝ} {f g : RadialL2 R₀}
    (hA : Assumption1 (T := T) H a h a₀ a₁ C_h f g) :
    IsMildSolution hX hA.hH0 a h R₀ hA.hR₀ T f g
      (fun t ↦ if ht0 : 0 ≤ t then mildSolution hX hA.hH0 a h R₀ hA.hR₀ t ht0 f g else 0) := by
  intro t ht0 htT
  dsimp only
  rw [dite_eq_left ht0]
  exact hasSum_mildSolution hX hA ht0 htT

/-- **Uniqueness of the mild solution**: any two processes in `Lp (RadialL2 R₀) 2 P` satisfying
`IsMildSolution` on `[0, T]` are equal at every `t ∈ [0, T]`. -/
public theorem unique_mildSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hX : IsFractionalBrownianMotion H X P) (hH0 : 0 < H)
    (a h : ℝ → ℝ) (R₀ : ℝ) (hR₀ : 0 < R₀) (T : ℝ)
    (f g : RadialL2 R₀) {u₁ u₂ : ℝ → Lp (RadialL2 R₀) 2 P}
    (hu₁ : IsMildSolution hX hH0 a h R₀ hR₀ T f g u₁)
    (hu₂ : IsMildSolution hX hH0 a h R₀ hR₀ T f g u₂)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    u₁ t = u₂ t := by
  have hproj (u : ℝ → Lp (RadialL2 R₀) 2 P)
      (hu : IsMildSolution hX hH0 a h R₀ hR₀ T f g u) (m : ℕ) :
      (innerSL ℝ (radialHilbertBasis hR₀ m)).compLp (u t) =
        modalCoeff hX hH0 a h R₀ hR₀ t ht0 f g m := by
    let Φ : Lp (RadialL2 R₀) 2 P →L[ℝ] Lp ℝ 2 P :=
      (innerSL ℝ (radialHilbertBasis hR₀ m)).compLpL 2 P
    have hsum := Φ.hasSum (hu t ht0 htT)
    have hterm : (fun n : ℕ ↦ Φ (modalTerm (modalCoeff hX hH0 a h R₀ hR₀ t ht0 f g n)
        (radialHilbertBasis hR₀ n))) =
        fun n : ℕ ↦ if n = m then modalCoeff hX hH0 a h R₀ hR₀ t ht0 f g m else 0 := by
      refine funext fun n ↦ ?_
      dsimp only [Φ]
      change (innerSL ℝ (radialHilbertBasis hR₀ m)).compLp
        (modalTerm (modalCoeff hX hH0 a h R₀ hR₀ t ht0 f g n) (radialHilbertBasis hR₀ n)) = _
      rw [proj_modalTerm, orthonormal_iff_ite.mp (radialHilbertBasis hR₀).orthonormal m n]
      by_cases hnm : n = m
      · subst hnm; simp
      · have hmn : m ≠ n := Ne.symm hnm
        rw [ite_eq_right hmn, ite_eq_right hnm, zero_smul]
    rw [hterm] at hsum
    have hsingle : HasSum
        (fun n : ℕ ↦ if n = m then modalCoeff hX hH0 a h R₀ hR₀ t ht0 f g m else 0)
        (modalCoeff hX hH0 a h R₀ hR₀ t ht0 f g m) := by
      simpa using hasSum_single m fun n hnm ↦ ite_eq_right hnm
    exact hsum.unique hsingle
  have hae_all : ∀ᵐ ω ∂P, ∀ m : ℕ, radialCoeff hR₀ (u₁ t ω) m = radialCoeff hR₀ (u₂ t ω) m := by
    rw [ae_all_iff]
    intro m
    have hm : (innerSL ℝ (radialHilbertBasis hR₀ m)).compLp (u₁ t) =
        (innerSL ℝ (radialHilbertBasis hR₀ m)).compLp (u₂ t) :=
      (hproj u₁ hu₁ m).trans (hproj u₂ hu₂ m).symm
    filter_upwards [Lp.ext_iff.mp hm,
      ContinuousLinearMap.coeFn_compLp (innerSL ℝ (radialHilbertBasis hR₀ m)) (u₁ t),
      ContinuousLinearMap.coeFn_compLp (innerSL ℝ (radialHilbertBasis hR₀ m)) (u₂ t)]
      with ω h12 h1 h2
    rw [innerSL_apply_apply] at h1 h2
    rw [← inner_radialHilbertBasis_eq_radialCoeff hR₀,
      ← inner_radialHilbertBasis_eq_radialCoeff hR₀]
    exact h1.symm.trans (h12.trans h2)
  apply Lp.ext
  filter_upwards [hae_all] with ω hω
  exact radialL2_ext_of_radialCoeff hR₀ hω

end MildSolution

/-! ### Theorem 3.1: Direct problem stability estimate and intended-domain witness -/

section DirectStability

private lemma norm_mildSolution_sq_eq_tsum {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hX : IsFractionalBrownianMotion H X P)
    {a₀ a₁ C_h R₀ T t : ℝ} {a h : ℝ → ℝ} {f g : RadialL2 R₀}
    (hA : Assumption1 (T := T) H a h a₀ a₁ C_h f g) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ‖mildSolution hX hA.hH0 a h R₀ hA.hR₀ t ht0 f g‖ ^ 2 =
      ∑' n : ℕ, ‖modalCoeff hX hA.hH0 a h R₀ hA.hR₀ t ht0 f g n‖ ^ 2 := by
  have htend : Tendsto (mildSolutionPartial hX hA.hH0 a h R₀ hA.hR₀ t ht0 f g) atTop
      (𝓝 (mildSolution hX hA.hH0 a h R₀ hA.hR₀ t ht0 f g)) :=
    (hasSum_mildSolution hX hA ht0 htT).tendsto_sum_nat
  have h1 : Tendsto (fun N : ℕ ↦ ‖mildSolutionPartial hX hA.hH0 a h R₀ hA.hR₀ t ht0 f g N‖ ^ 2)
      atTop (𝓝 (‖mildSolution hX hA.hH0 a h R₀ hA.hR₀ t ht0 f g‖ ^ 2)) :=
    ((continuous_norm.pow 2).tendsto _).comp htend
  have h2 : Tendsto (fun N : ℕ ↦ ‖mildSolutionPartial hX hA.hH0 a h R₀ hA.hR₀ t ht0 f g N‖ ^ 2)
      atTop (𝓝 (∑' n : ℕ, ‖modalCoeff hX hA.hH0 a h R₀ hA.hR₀ t ht0 f g n‖ ^ 2)) := by
    have heq : (fun N : ℕ ↦ ‖mildSolutionPartial hX hA.hH0 a h R₀ hA.hR₀ t ht0 f g N‖ ^ 2) =
        fun N : ℕ ↦ ∑ n ∈ Finset.range N, ‖modalCoeff hX hA.hH0 a h R₀ hA.hR₀ t ht0 f g n‖ ^ 2 := by
      ext N
      dsimp only [mildSolutionPartial]
      exact norm_sum_modalTerm_basis_sq _ hA.hR₀ _
    rw [heq]
    exact (summable_norm_modalCoeff_sq hX hA ht0 htT).tendsto_sum_tsum_nat
  exact tendsto_nhds_unique h1 h2

private lemma norm_mildSolution_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hX : IsFractionalBrownianMotion H X P)
    {a₀ a₁ C_h R₀ T t : ℝ} {a h : ℝ → ℝ} {f g : RadialL2 R₀}
    (hA : Assumption1 (T := T) H a h a₀ a₁ C_h f g) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ‖mildSolution hX hA.hH0 a h R₀ hA.hR₀ t ht0 f g‖ ^ 2 ≤
      2 * (‖f‖ ^ 2 * T ^ 2 * (eLpNorm h ⊤ (volume.restrict (Ioc 0 T))).toReal ^ 2 +
        ‖g‖ ^ 2 * t ^ (2 * H)) := by
  rw [norm_mildSolution_sq_eq_tsum hX hA ht0 htT]
  let c₁ : ℝ := T ^ 2 * (eLpNorm h ⊤ (volume.restrict (Ioc 0 T))).toReal ^ 2
  let c₂ : ℝ := t ^ (2 * H)
  have hs1 : Summable fun n : ℕ ↦ (radialCoeff hA.hR₀ f n) ^ 2 * c₁ :=
    (summable_radialCoeff_sq hA.hR₀ f).mul_right c₁
  have hs2 : Summable fun n : ℕ ↦ (radialCoeff hA.hR₀ g n) ^ 2 * c₂ :=
    (summable_radialCoeff_sq hA.hR₀ g).mul_right c₂
  calc ∑' n : ℕ, ‖modalCoeff hX hA.hH0 a h R₀ hA.hR₀ t ht0 f g n‖ ^ 2
      ≤ ∑' n : ℕ, 2 * ((radialCoeff hA.hR₀ f n) ^ 2 * c₁ + (radialCoeff hA.hR₀ g n) ^ 2 * c₂) :=
        (summable_norm_modalCoeff_sq hX hA ht0 htT).tsum_le_tsum
          (fun n ↦ by simpa only [c₁, c₂, mul_assoc] using norm_modalCoeff_sq_le hX hA ht0 htT n)
          ((hs1.add hs2).mul_left 2)
    _ = 2 * ((∑' n : ℕ, (radialCoeff hA.hR₀ f n) ^ 2) * c₁ +
          (∑' n : ℕ, (radialCoeff hA.hR₀ g n) ^ 2) * c₂) := by
        rw [Summable.tsum_mul_left 2 (hs1.add hs2), hs1.tsum_add hs2,
          Summable.tsum_mul_right c₁ (summable_radialCoeff_sq hA.hR₀ f),
          Summable.tsum_mul_right c₂ (summable_radialCoeff_sq hA.hR₀ g)]
    _ = 2 * (‖f‖ ^ 2 * T ^ 2 * (eLpNorm h ⊤ (volume.restrict (Ioc 0 T))).toReal ^ 2 +
          ‖g‖ ^ 2 * t ^ (2 * H)) := by
        rw [tsum_radialCoeff_sq hA.hR₀ f, tsum_radialCoeff_sq hA.hR₀ g]
        dsimp only [c₁, c₂]
        ring

private lemma modeKernel_eq_exp_sub {a : ℝ → ℝ} {a₀ a₁ T R₀ t τ : ℝ}
    (ha : IsDiffusionCoeff a a₀ a₁ T) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) (n : ℕ) :
    modeKernel a R₀ t n τ =
      Real.exp (-eigenvalue R₀ n * ∫ s in (0 : ℝ)..t, a s) *
        Real.exp (eigenvalue R₀ n * ∫ s in (0 : ℝ)..τ, a s) := by
  have hint_a : IntervalIntegrable a volume 0 t :=
    (ha.2.2.1.mono (Icc_subset_Icc le_rfl htT)).intervalIntegrable_of_Icc ht0
  have h1 : IntervalIntegrable a volume 0 τ :=
    hint_a.mono_set (uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le hτ0 hτt))
  have h2 : IntervalIntegrable a volume τ t :=
    hint_a.mono_set (uIcc_subset_uIcc (Set.mem_uIcc_of_le hτ0 hτt) Set.right_mem_uIcc)
  have hadj := intervalIntegral.integral_add_adjacent_intervals h1 h2
  change Real.exp (-eigenvalue R₀ n * ∫ s in τ..t, a s) = _
  rw [← Real.exp_add]
  congr 1
  linear_combination -eigenvalue R₀ n * hadj

private lemma continuousOn_detModalCoeff {H a₀ a₁ C_h R₀ T : ℝ} {a h : ℝ → ℝ} {f g : RadialL2 R₀}
    (hA : Assumption1 (T := T) H a h a₀ a₁ C_h f g) (n : ℕ) :
    ContinuousOn (fun t : ℝ ↦ detModalCoeff a h R₀ hA.hR₀ t f n) (Icc 0 T) := by
  let A : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, a s
  have hint_a : IntervalIntegrable a volume 0 T :=
    hA.ha.2.2.1.intervalIntegrable_of_Icc hA.hT.le
  have hA_cont : ContinuousOn A (Icc 0 T) :=
    (intervalIntegral.continuousOn_primitive_interval' hint_a Set.left_mem_uIcc).mono
      (by rw [uIcc_of_le hA.hT.le])
  have hE_cont : ContinuousOn (fun τ : ℝ ↦ Real.exp (eigenvalue R₀ n * A τ)) (Icc 0 T) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hA_cont)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hE_cont
  let Mh : ℝ := (eLpNorm h ⊤ (volume.restrict (Ioc 0 T))).toReal
  have hae_h : ∀ᵐ τ ∂volume.restrict (Ioc 0 T), |h τ| ≤ Mh := by
    filter_upwards [ae_le_eLpNormEssSup (f := h) (μ := volume.restrict (Ioc 0 T))] with τ hτ
    have hreal := ENNReal.toReal_mono hA.hh_memLp.eLpNorm_ne_top
      (hτ.trans eLpNormEssSup_le_eLpNorm_top)
    simpa [Mh, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using hreal
  have hint_hE :
      IntervalIntegrable (fun τ : ℝ ↦ h τ * Real.exp (eigenvalue R₀ n * A τ)) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hA.hT.le]
    have hint_dom : IntegrableOn (fun _ : ℝ ↦ Mh * max C 0) (Ioc 0 T) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    refine hint_dom.mono'
      (hA.hh_meas.mul
        ((hE_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)) ?_
    filter_upwards [hae_h, ae_restrict_mem measurableSet_Ioc] with τ hτ hmem
    have hE_le : |Real.exp (eigenvalue R₀ n * A τ)| ≤ max C 0 :=
      le_trans (by simpa [Real.norm_eq_abs] using hC τ ⟨hmem.1.le, hmem.2⟩) (le_max_left _ _)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hτ hE_le (abs_nonneg _) ENNReal.toReal_nonneg
  have hP_cont :
      ContinuousOn (fun t : ℝ ↦ ∫ τ in (0 : ℝ)..t, h τ * Real.exp (eigenvalue R₀ n * A τ))
        (Icc 0 T) :=
    (intervalIntegral.continuousOn_primitive_interval' hint_hE Set.left_mem_uIcc).mono
      (by rw [uIcc_of_le hA.hT.le])
  have hprod_cont :
      ContinuousOn (fun t : ℝ ↦ radialCoeff hA.hR₀ f n *
        (Real.exp (-eigenvalue R₀ n * A t) *
          ∫ τ in (0 : ℝ)..t, h τ * Real.exp (eigenvalue R₀ n * A τ))) (Icc 0 T) :=
    continuousOn_const.mul
      ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hA_cont)).mul hP_cont)
  refine hprod_cont.congr fun t ht ↦ ?_
  dsimp only [detModalCoeff]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le ht.1] at hτ
  rw [modeKernel_eq_exp_sub hA.ha ht.1 ht.2 hτ.1 hτ.2 n]
  ring

private lemma continuousOn_wienerIntegralFbm_modeKernel {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hX : IsFractionalBrownianMotion H X P) (hH0 : 0 < H)
    {a : ℝ → ℝ} {a₀ a₁ T : ℝ} (ha : IsDiffusionCoeff a a₀ a₁ T) (hT : 0 < T)
    (R₀ : ℝ) (n : ℕ) :
    ContinuousOn (fun t : ℝ ↦
      wienerIntegralFbm hX hH0 t.toNNReal (modeKernel a R₀ t n) (modeKernelDeriv a R₀ t n))
      (Icc 0 T) := by
  let A : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, a s
  have hint_a : IntervalIntegrable a volume 0 T := ha.2.2.1.intervalIntegrable_of_Icc hT.le
  have hA_cont : ContinuousOn A (Icc 0 T) :=
    (intervalIntegral.continuousOn_primitive_interval' hint_a Set.left_mem_uIcc).mono
      (by rw [uIcc_of_le hT.le])
  have hphi_cont :
      ContinuousOn (fun u : ℝ ↦ eigenvalue R₀ n * a u * Real.exp (eigenvalue R₀ n * A u))
        (Icc 0 T) :=
    (continuousOn_const.mul ha.2.2.1).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hA_cont))
  have hint_boch :
      IntervalIntegrable (fun u : ℝ ↦
        (eigenvalue R₀ n * a u * Real.exp (eigenvalue R₀ n * A u)) • fbmToL2 hX hH0 u.toNNReal)
        volume 0 T :=
    (hphi_cont.intervalIntegrable_of_Icc hT.le).smul_continuousOn
      (continuous_fbmToL2_toNNReal hX hH0).continuousOn
  have hprim_cont :
      ContinuousOn (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t,
        (eigenvalue R₀ n * a u * Real.exp (eigenvalue R₀ n * A u)) • fbmToL2 hX hH0 u.toNNReal)
        (Icc 0 T) :=
    (intervalIntegral.continuousOn_primitive_interval' hint_boch Set.left_mem_uIcc).mono
      (by rw [uIcc_of_le hT.le])
  have hrhs_cont :
      ContinuousOn (fun t : ℝ ↦ fbmToL2 hX hH0 t.toNNReal -
        Real.exp (-eigenvalue R₀ n * A t) •
          ∫ u in (0 : ℝ)..t,
            (eigenvalue R₀ n * a u * Real.exp (eigenvalue R₀ n * A u)) •
              fbmToL2 hX hH0 u.toNNReal) (Icc 0 T) :=
    (continuous_fbmToL2_toNNReal hX hH0).continuousOn.sub
      ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hA_cont)).smul hprim_cont)
  refine hrhs_cont.congr fun t ht ↦ ?_
  change modeKernel a R₀ t n (t.toNNReal : ℝ) • fbmToL2 hX hH0 t.toNNReal -
    ∫ u in (0 : ℝ)..(t.toNNReal : ℝ), modeKernelDeriv a R₀ t n u • fbmToL2 hX hH0 u.toNNReal = _
  rw [Real.coe_toNNReal t ht.1, modeKernel_self, one_smul]
  congr 1
  rw [← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [uIcc_of_le ht.1] at hu
  change (eigenvalue R₀ n * a u * modeKernel a R₀ t n u) • fbmToL2 hX hH0 u.toNNReal = _
  rw [modeKernel_eq_exp_sub ha ht.1 ht.2 hu.1 hu.2 n, ← mul_smul]
  congr 1
  ring

private lemma continuousOn_norm_modalCoeff_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hX : IsFractionalBrownianMotion H X P)
    {a₀ a₁ C_h R₀ T : ℝ} {a h : ℝ → ℝ} {f g : RadialL2 R₀}
    (hA : Assumption1 (T := T) H a h a₀ a₁ C_h f g) (n : ℕ) :
    ContinuousOn (fun t : ℝ ↦
      if ht0 : 0 ≤ t then ‖modalCoeff hX hA.hH0 a h R₀ hA.hR₀ t ht0 f g n‖ ^ 2 else 0)
      (Icc 0 T) := by
  have := hX.isProbabilityMeasure
  let oneLp : Lp ℝ 2 P := (MeasureTheory.memLp_const (1 : ℝ)).toLp _
  have hconst_eq (c : ℝ) : (MeasureTheory.memLp_const c).toLp _ = c • oneLp := by
    apply Lp.ext
    filter_upwards [(MeasureTheory.memLp_const c).coeFn_toLp, Lp.coeFn_smul c oneLp,
      (MeasureTheory.memLp_const (1 : ℝ)).coeFn_toLp] with ω hc hsmul h1
    rw [hc, hsmul, Pi.smul_apply, h1, smul_eq_mul, mul_one]
  have hrhs_cont :
      ContinuousOn (fun t : ℝ ↦
        ‖detModalCoeff a h R₀ hA.hR₀ t f n • oneLp +
          radialCoeff hA.hR₀ g n •
            wienerIntegralFbm hX hA.hH0 t.toNNReal
              (modeKernel a R₀ t n) (modeKernelDeriv a R₀ t n)‖ ^ 2) (Icc 0 T) :=
    (continuous_norm.pow 2).comp_continuousOn
      (((continuousOn_detModalCoeff hA n).smul continuousOn_const).add
        ((continuousOn_const (c := radialCoeff hA.hR₀ g n)).smul
          (continuousOn_wienerIntegralFbm_modeKernel hX hA.hH0 hA.ha hA.hT R₀ n)))
  refine hrhs_cont.congr fun t ht ↦ ?_
  rw [dite_eq_left ht.1]
  have ht_nn : (⟨t, ht.1⟩ : ℝ≥0) = t.toNNReal :=
    Subtype.ext (Real.coe_toNNReal t ht.1).symm
  dsimp only [modalCoeff, stochModalCoeff]
  rw [hconst_eq, ht_nn]

/-- **Theorem 3.1 (Direct problem stability estimate, `new.tex:163-166`)**:
under Assumption 1, the mean-square space-time energy of the mild solution satisfies
`∫₀ᵀ 𝔼[‖u(t)‖²_{L²(D)}] dt ≤ 2 (T³ ‖f‖²_{L²(D)} ‖h‖²_{L^∞(0,T)} + T^{2H+1}/(2H+1) ‖g‖²_{L²(D)})`. -/
public theorem theorem_3_1_direct_stability {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hX : IsFractionalBrownianMotion H X P)
    {a₀ a₁ C_h R₀ T : ℝ} {a h : ℝ → ℝ} {f g : RadialL2 R₀}
    (hA : Assumption1 (T := T) H a h a₀ a₁ C_h f g) :
    ∫ t in (0 : ℝ)..T,
      ∫ ω, ‖(if ht0 : 0 ≤ t then
        mildSolution hX hA.hH0 a h R₀ hA.hR₀ t ht0 f g else 0 : Ω → RadialL2 R₀) ω‖ ^ 2 ∂P ≤
      2 * (T ^ 3 * ‖f‖ ^ 2 * (eLpNorm h ⊤ (volume.restrict (Ioc 0 T))).toReal ^ 2 +
        (T ^ (2 * H + 1) / (2 * H + 1)) * ‖g‖ ^ 2) := by
  let Mh : ℝ := (eLpNorm h ⊤ (volume.restrict (Ioc 0 T))).toReal
  let lhs : ℝ → ℝ := fun t ↦ ∫ ω, ‖(if ht0 : 0 ≤ t then
    mildSolution hX hA.hH0 a h R₀ hA.hR₀ t ht0 f g else 0 : Ω → RadialL2 R₀) ω‖ ^ 2 ∂P
  let rhs : ℝ → ℝ := fun t ↦ 2 * (‖f‖ ^ 2 * T ^ 2 * Mh ^ 2 + ‖g‖ ^ 2 * t ^ (2 * H))
  let bound : ℝ :=
    2 * (T ^ 3 * ‖f‖ ^ 2 * Mh ^ 2 + (T ^ (2 * H + 1) / (2 * H + 1)) * ‖g‖ ^ 2)
  have hlhs_nonneg : ∀ {t : ℝ} (ht0 : 0 ≤ t),
      lhs t = ‖mildSolution hX hA.hH0 a h R₀ hA.hR₀ t ht0 f g‖ ^ 2 := by
    intro t ht0
    dsimp only [lhs]
    rw [dite_eq_left ht0]
    set u := mildSolution hX hA.hH0 a h R₀ hA.hR₀ t ht0 f g
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [real_inner_self_eq_norm_sq]
  let F : ℕ → ℝ → ℝ := fun n t ↦
    if ht0 : 0 ≤ t then ‖modalCoeff hX hA.hH0 a h R₀ hA.hR₀ t ht0 f g n‖ ^ 2 else 0
  let u : ℕ → ℝ := fun n ↦
    2 * ((radialCoeff hA.hR₀ f n) ^ 2 * (T ^ 2 * Mh ^ 2) +
      (radialCoeff hA.hR₀ g n) ^ 2 * T ^ (2 * H))
  have hu_summ : Summable u :=
    (((summable_radialCoeff_sq hA.hR₀ f).mul_right (T ^ 2 * Mh ^ 2)).add
      ((summable_radialCoeff_sq hA.hR₀ g).mul_right (T ^ (2 * H)))).mul_left 2
  have hFu_le : ∀ (n : ℕ) (t : ℝ), t ∈ Icc 0 T → ‖F n t‖ ≤ u n := by
    intro n t ht
    dsimp only [F, u]
    rw [dite_eq_left ht.1, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hpow_le : t ^ (2 * H) ≤ T ^ (2 * H) :=
      Real.rpow_le_rpow ht.1 ht.2 (by linarith [hA.hH0])
    have hle := norm_modalCoeff_sq_le hX hA ht.1 ht.2 n
    have hg_nonneg : 0 ≤ (radialCoeff hA.hR₀ g n) ^ 2 := sq_nonneg _
    nlinarith
  have hsum_cont : ContinuousOn (fun t : ℝ ↦ ∑' n : ℕ, F n t) (Icc 0 T) :=
    continuousOn_tsum (fun n ↦ continuousOn_norm_modalCoeff_sq hX hA n) hu_summ hFu_le
  have hlhs_cont : ContinuousOn lhs (Icc 0 T) := by
    refine hsum_cont.congr fun t ht ↦ ?_
    rw [hlhs_nonneg ht.1, norm_mildSolution_sq_eq_tsum hX hA ht.1 ht.2]
    exact tsum_congr fun n ↦ by dsimp only [F]; rw [dite_eq_left ht.1]
  have hlhs_int : IntervalIntegrable lhs volume 0 T :=
    (uIcc_of_le hA.hT.le ▸ hlhs_cont).intervalIntegrable
  have hpow_int : IntervalIntegrable (fun t : ℝ ↦ t ^ (2 * H)) volume 0 T :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith [hA.hH0])
  have hrhs_int : IntervalIntegrable rhs volume 0 T :=
    (intervalIntegrable_const.add (hpow_int.const_mul _)).const_mul 2
  have hmono : ∫ t in (0 : ℝ)..T, lhs t ≤ ∫ t in (0 : ℝ)..T, rhs t := by
    refine intervalIntegral.integral_mono_on hA.hT.le hlhs_int hrhs_int fun t ht ↦ ?_
    rw [hlhs_nonneg ht.1]
    exact norm_mildSolution_sq_le hX hA ht.1 ht.2
  have hrhs_eq : ∫ t in (0 : ℝ)..T, rhs t = bound := by
    dsimp only [rhs, bound]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add intervalIntegrable_const (hpow_int.const_mul _),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith [hA.hH0])),
      Real.zero_rpow (by linarith [hA.hH0]), sub_zero]
    ring
  exact hmono.trans_eq hrhs_eq

/-- **Joint intended-domain non-vacuity witness**: for every Hurst exponent `H ∈ (0, 1)` and any
elliptic diffusion coefficient `a` on `[0, 1]`, there exist a probability space `(Ω, mΩ, P)`
supporting a fractional Brownian motion `X` with Hurst parameter `H` and smooth source profiles
`h(t) = 1`, `f(r) = sin(3r)`, `g(r) = sin(2r)` on `(0, π) × [0, 1]` satisfying `Assumption1`. -/
public theorem exists_intended_domain_instance {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    {a : ℝ → ℝ} {a₀ a₁ : ℝ} (ha : IsDiffusionCoeff a a₀ a₁ 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℝ≥0 → Ω → ℝ) (h : ℝ → ℝ) (C_h : ℝ) (f g : RadialL2 Real.pi),
      IsFractionalBrownianMotion H X P ∧
        Assumption1 (R₀ := Real.pi) (T := 1) H a h a₀ a₁ C_h f g := by
  obtain ⟨P, hP, X, hX, _, _, _⟩ := exists_continuous_isFractionalBrownianMotion hH0 hH1.le
  let fFun : ℝ → ℝ := fun r ↦ Real.sin (3 * r)
  have hf_mem : MemLp fFun 2 (radialMeasure Real.pi) :=
    MemLp.of_bound
      (Real.measurable_sin.comp (measurable_const.mul measurable_id)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun r ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
  refine ⟨ℝ≥0 → ℝ, inferInstance, P, hP, X, fun _ ↦ 1, 1,
    hf_mem.toLp fFun, memLp_example1Source.toLp example1Source, hX, ?_⟩
  refine
    { hH0 := hH0
      hH1 := hH1
      hR₀ := Real.pi_pos
      hT := zero_lt_one
      ha := ha
      hg_ne := norm_toLp_example1Source_ne_zero
      hh_meas := aestronglyMeasurable_const
      hh_memLp := memLp_top_const (1 : ℝ)
      hCh_pos := zero_lt_one
      hh_lower := Filter.Eventually.of_forall fun _ ↦ le_rfl }

end DirectStability

end Papers.arxiv_2206_02359
