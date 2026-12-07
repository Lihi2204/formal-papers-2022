module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Fečkan, Marko Kostić, Daniel
   Velinov, "$(\omega,{\rho})$-Periodic solutions of abstract integro-differential impulsive
   equations on Banach space", arXiv:2203.05110, https://arxiv.org/abs/2203.05110. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_05110.Defs
public import TauCeti.Analysis.Semigroups.GrowthBound
public import TauCeti.Analysis.Semigroups.Generator.ComplexLinear

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Semigroups.ExponentialShift
import TauCeti.Analysis.Semigroups.Identity

/-!
# Concrete Counterexamples for Source Discrepancies

This module proves seven concrete, non-vacuous counterexamples under standard Lean axioms
documenting source discrepancies in `arXiv:2203.05110`:

1. `counterexample_lem24_noncomm_B`: without pairwise commutativity of the impulse operators
   $B_i$, the simplified Green's kernel `greenKernelComm` can differ from `greenKernel` even
   when $(T(t))$, $\rho$, and $R_\omega^{-1}$ satisfy all stated commutativity hypotheses.
2. `counterexample_est1_subproduct`: the unpatched subproduct operator-norm factor
   $\max\{\|\prod (E + B_k)^2\|, 1\}$ fails when individual factors satisfy $\|E + B_k\| > 1$
   and $\|E + B_j\| < 1$ with cancelling full product $\prod (E + B_k) = I$.
3. `counterexample_A4_injective_not_surjective`: on the infinite-dimensional Banach space
   $\ell^\infty(\mathbb{N}, \mathbb{C}) = C_b(\mathbb{N}, \mathbb{C})$, injectivity of the
   monodromy operator $R_\omega$ does not imply surjectivity or bounded invertibility.
4. `counterexample_lem1_A6_domain`: restricting the periodicity identity for
   $g(t + \omega, s, \rho y)$ to $0 \le s \le t$ is insufficient to conclude
   $(\omega, \rho)$-periodicity of a classical solution from $y(\omega) = \rho y(0)$.
5. `counterexample_thm1_local_radius`: local Lipschitz continuity on a ball of radius $\nu$ with
   contraction condition $0 < L(\nu) C_2 < 1$ does not guarantee global uniqueness of
   $(\omega, \rho)$-periodic mild solutions without either a global Lipschitz bound or an a priori
   ball constraint $\|y\| \le \nu$.
6. `counterexample_thm2_discontinuous_f`: without continuity of $f$, Theorem 3.2 (Schauder
   fixed-point existence) fails even on $X = \mathbb{C}$ when all stated assumptions
   `(A1)`–`(A6)` and `(A8)`–`(A10)` together with $0 < \beta C_2 < 1$ hold.
7. `counterexample_lem1_nonlip_g`: without local Lipschitz continuity of $g$ in $y$, Peano
   non-uniqueness allows a classical solution on $[0, \infty)$ satisfying $y(\omega) = \rho y(0)$
   and both `(A5)` and `(A6)` to fail to be $(\omega, \rho)$-periodic.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators NNReal

namespace Papers.arxiv_2203_05110

/-! ### Shared Helper Constructions -/

/-- Periodic grid with $\omega = 1$ and two impulses at $\tau_0 = 1/4$, $\tau_1 = 3/4$. -/
private def twoImpulseGrid : ImpulsiveGrid where
  omega := 1
  omega_pos := by norm_num
  numImpulses := 2
  tau := fun i ↦ if i.val = 0 then 1 / 4 else 3 / 4
  tau_strictMono := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact absurd hab (lt_irrefl _)
    · norm_num
    · exact absurd hab (by decide)
    · exact absurd hab (lt_irrefl _)
  tau_pos := fun i ↦ by fin_cases i <;> norm_num
  tau_lt_omega := fun i ↦ by fin_cases i <;> norm_num

/-- Periodic grid with $\omega = 1$ and a single impulse at $\tau_0 = 1/2$. -/
private def oneImpulseGrid : ImpulsiveGrid where
  omega := 1
  omega_pos := by norm_num
  numImpulses := 1
  tau := fun _ ↦ 1 / 2
  tau_strictMono := by
    intro a b hab
    fin_cases a
    fin_cases b
    exact absurd hab (lt_irrefl _)
  tau_pos := fun _ ↦ by norm_num
  tau_lt_omega := fun _ ↦ by norm_num

/-- Complex continuous linear equivalence given by scaling by a nonzero complex number `z`. -/
private def smulCLE {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (z : ℂ) (hz : z ≠ 0) : X ≃L[ℂ] X where
  toFun x := z • x
  map_add' x y := smul_add z x y
  map_smul' a x := smul_comm z a x
  invFun x := z⁻¹ • x
  left_inv x := inv_smul_smul₀ hz x
  right_inv x := smul_inv_smul₀ hz x
  continuous_toFun := continuous_const_smul z
  continuous_invFun := continuous_const_smul z⁻¹

private lemma id_realOperator {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (t : ℝ) :
    (TauCeti.Semigroups.StronglyContinuousSemigroup.id X).realOperator t =
      ContinuousLinearMap.id ℝ X := by
  by_cases ht : 0 ≤ t
  · rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]
    simp
  · push Not at ht
    exact TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_of_nonpos _ ht.le

private lemma id_isComplexLinear {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] :
    (TauCeti.Semigroups.StronglyContinuousSemigroup.id X).IsComplexLinear := by
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.isComplexLinear_iff]
  intro t z x
  simp

private lemma id_commutesSemigroupImpulse {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (G : ImpulsiveGrid) (B : Fin G.numImpulses → X →L[ℂ] X) :
    CommutesSemigroupImpulse G (TauCeti.Semigroups.StronglyContinuousSemigroup.id X) B :=
  fun _ _ _ ↦ by
    rw [id_realOperator, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]

private lemma id_commutesSemigroupRho {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (ρ : X ≃L[ℂ] X) :
    CommutesSemigroupRho (TauCeti.Semigroups.StronglyContinuousSemigroup.id X) ρ :=
  fun _ _ ↦ by
    rw [id_realOperator, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]

private lemma norm_real_smul_id (c : ℝ) :
    ‖c • ContinuousLinearMap.id ℝ ℂ‖ = |c| := by
  rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]

private lemma foldl_comp_id {ι X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (step : ι → X →L[ℝ] X) (hstep : ∀ i, step i = ContinuousLinearMap.id ℝ X)
    (L : List ι) (acc : X →L[ℝ] X) :
    L.foldl (fun a i ↦ a.comp (step i)) acc = acc := by
  induction L generalizing acc with
  | nil => rfl
  | cons hd tl ih => simp [hstep hd, ih]

private lemma impulseProd_zero_B {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (G : ImpulsiveGrid) (B : Fin G.numImpulses → X →L[ℂ] X) (hB : ∀ i, B i = 0)
    (P : Fin G.numImpulses → Prop) [DecidablePred P] :
    impulseProd G B P = ContinuousLinearMap.id ℝ X := by
  rw [impulseProd_def]
  exact foldl_comp_id _ (fun i ↦ by simp [hB i]) _ _

private lemma periodicImpulseProd_zero_B {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (G : ImpulsiveGrid) (B : Fin G.numImpulses → X →L[ℂ] X) (hB : ∀ i, B i = 0)
    (M : ℕ) (Q : ℕ → Prop) [DecidablePred Q] :
    periodicImpulseProd G B M Q = ContinuousLinearMap.id ℝ X := by
  rw [periodicImpulseProd_def, foldOps_def]
  refine foldl_comp_id _ (fun k ↦ ?_) _ _
  rw [periodicImpulseOp_def]
  split_ifs <;> simp [hB]

private lemma periodicImpulseJump_zero_d {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (G : ImpulsiveGrid) (d : Fin G.numImpulses → X) (hd : ∀ i, d i = 0)
    (ρ : X ≃L[ℂ] X) (k : ℕ) :
    periodicImpulseJump G d ρ k = 0 := by
  rw [periodicImpulseJump_def]
  split_ifs <;> simp [hd]

private lemma impulseProd_oneImpulseGrid {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (B : Fin oneImpulseGrid.numImpulses → X →L[ℂ] X)
    (P : Fin oneImpulseGrid.numImpulses → Prop) [DecidablePred P] :
    impulseProd oneImpulseGrid B P =
      if P ⟨0, Nat.zero_lt_one⟩ then
        ContinuousLinearMap.id ℝ X + (B ⟨0, Nat.zero_lt_one⟩).restrictScalars ℝ
      else ContinuousLinearMap.id ℝ X := by
  rw [impulseProd_def]
  have hfr : List.finRange oneImpulseGrid.numImpulses = [⟨0, Nat.zero_lt_one⟩] := rfl
  rw [hfr]
  by_cases h0 : P ⟨0, Nat.zero_lt_one⟩
  · simp [h0]
  · simp [h0]

private lemma impulseProd_twoImpulseGrid {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (B : Fin twoImpulseGrid.numImpulses → X →L[ℂ] X)
    (P : Fin twoImpulseGrid.numImpulses → Prop) [DecidablePred P] :
    impulseProd twoImpulseGrid B P =
      (if P ⟨1, by decide⟩ then
        ContinuousLinearMap.id ℝ X + (B ⟨1, by decide⟩).restrictScalars ℝ
      else ContinuousLinearMap.id ℝ X).comp
      (if P ⟨0, by decide⟩ then
        ContinuousLinearMap.id ℝ X + (B ⟨0, by decide⟩).restrictScalars ℝ
      else ContinuousLinearMap.id ℝ X) := by
  rw [impulseProd_def]
  have hfr : (List.finRange twoImpulseGrid.numImpulses).reverse =
      [⟨1, by decide⟩, ⟨0, by decide⟩] := rfl
  rw [hfr]
  by_cases h1 : P ⟨1, by decide⟩ <;> by_cases h0 : P ⟨0, by decide⟩ <;> simp [h1, h0]

/-! ### 1. Noncommuting Impulse Operators in Lemma 2.4 -/

/-- First shear operator on `Fin 2 → ℂ`: `(x₀, x₁) ↦ (x₁, 0)`. -/
private def shearB0 : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) where
  toFun x i := if i = 0 then x 1 else 0
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp
  cont := continuous_pi fun i ↦ by
    split_ifs
    · exact continuous_apply 1
    · exact continuous_const

/-- Second shear operator on `Fin 2 → ℂ`: `(x₀, x₁) ↦ (0, x₀)`. -/
private def shearB1 : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) where
  toFun x i := if i = 1 then x 0 else 0
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp
  cont := continuous_pi fun i ↦ by
    split_ifs
    · exact continuous_apply 0
    · exact continuous_const

/-- Explicit inverse of `[[9, -1], [-1, 8]]` on `Fin 2 → ℂ`: `(1/71) [[8, 1], [1, 9]]`. -/
private def shearRinv : (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) where
  toFun x i :=
    if i = 0 then (8 / 71 : ℂ) * x 0 + (1 / 71 : ℂ) * x 1
    else (1 / 71 : ℂ) * x 0 + (9 / 71 : ℂ) * x 1
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp [Complex.real_smul] <;> ring
  cont := continuous_pi fun i ↦ by
    split_ifs
    · exact (continuous_const.mul (continuous_apply 0)).add
        (continuous_const.mul (continuous_apply 1))
    · exact (continuous_const.mul (continuous_apply 0)).add
        (continuous_const.mul (continuous_apply 1))

/-- Counterexample showing that Lemma 2.4 requires pairwise commutativity of the impulse
operators $B_i$: on $X = \mathbb{C}^2$ with $\omega = 1$, $m = 2$, $\tau = (1/4, 3/4)$,
$T(t) = I$, $\rho = 10 I$, $B_0(x_0, x_1) = (x_1, 0)$, and $B_1(x_0, x_1) = (0, x_0)$, all
standing commutativity and invertibility hypotheses hold, yet `greenKernel` and
`greenKernelComm` disagree at $(t, \tau) = (1/2, 1/8)$. -/
theorem counterexample_lem24_noncomm_B :
    ∃ (G : ImpulsiveGrid)
      (S : TauCeti.Semigroups.StronglyContinuousSemigroup (Fin 2 → ℂ))
      (B : Fin G.numImpulses → (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ))
      (ρ : (Fin 2 → ℂ) ≃L[ℂ] (Fin 2 → ℂ))
      (Rinv : (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ)),
      G.omega = 1 ∧
      G.numImpulses = 2 ∧
      S.IsComplexLinear ∧
      CommutesSemigroupImpulse G S B ∧
      CommutesSemigroupRho S ρ ∧
      CommutesImpulseRho G B ρ ∧
      Rinv.comp (monodromyOp G S B ρ) = ContinuousLinearMap.id ℝ (Fin 2 → ℂ) ∧
      (monodromyOp G S B ρ).comp Rinv = ContinuousLinearMap.id ℝ (Fin 2 → ℂ) ∧
      (∀ t : ℝ, 0 ≤ t → Rinv.comp (S.realOperator t) = (S.realOperator t).comp Rinv) ∧
      greenKernel G S B Rinv (1 / 2) (1 / 8) ≠
        greenKernelComm G S B ρ Rinv (1 / 2) (1 / 8) := by
  let G := twoImpulseGrid
  let S := TauCeti.Semigroups.StronglyContinuousSemigroup.id (Fin 2 → ℂ)
  let B : Fin G.numImpulses → (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
    fun i ↦ if i.val = 0 then shearB0 else shearB1
  let ρ : (Fin 2 → ℂ) ≃L[ℂ] (Fin 2 → ℂ) := smulCLE (10 : ℂ) (by norm_num)
  let Rinv := shearRinv
  have hB0 : B ⟨0, by decide⟩ = shearB0 := rfl
  have hB1 : B ⟨1, by decide⟩ = shearB1 := rfl
  have hmon_apply : ∀ x : Fin 2 → ℂ,
      monodromyOp G S B ρ x 0 = 9 * x 0 - x 1 ∧
      monodromyOp G S B ρ x 1 = -x 0 + 8 * x 1 := by
    intro x
    have hp := impulseProd_twoImpulseGrid B (fun _ ↦ True)
    simp only [↓reduceIte, hB0, hB1] at hp
    rw [monodromyOp_apply, id_realOperator, hp]
    constructor <;>
      simp [ρ, smulCLE, shearB0, shearB1] <;> ring
  have hleft : Rinv.comp (monodromyOp G S B ρ) = ContinuousLinearMap.id ℝ (Fin 2 → ℂ) := by
    ext x i
    obtain ⟨h0, h1⟩ := hmon_apply x
    fin_cases i <;>
      simp [Rinv, shearRinv, h0, h1] <;> ring
  have hright : (monodromyOp G S B ρ).comp Rinv = ContinuousLinearMap.id ℝ (Fin 2 → ℂ) := by
    ext x i
    obtain ⟨h0, h1⟩ := hmon_apply (Rinv x)
    fin_cases i
    · change monodromyOp G S B ρ (Rinv x) 0 = x 0
      rw [h0]
      simp [Rinv, shearRinv]
      ring
    · change monodromyOp G S B ρ (Rinv x) 1 = x 1
      rw [h1]
      simp [Rinv, shearRinv]
      ring
  have hcomm_Bρ : CommutesImpulseRho G B ρ := fun i ↦ by
    ext x j
    simp [ρ, smulCLE, B, shearB0, shearB1]
  have hcomm_RS : ∀ t : ℝ, 0 ≤ t → Rinv.comp (S.realOperator t) = (S.realOperator t).comp Rinv :=
    fun t _ ↦ by rw [id_realOperator, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
  have hne : greenKernel G S B Rinv (1 / 2) (1 / 8) ≠
      greenKernelComm G S B ρ Rinv (1 / 2) (1 / 8) := by
    intro heq
    let e0 : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else 0
    have hval := congrArg (fun T ↦ T e0 0) heq
    have hlt : (1 / 8 : ℝ) < 1 / 2 := by norm_num
    have htau0 : G.tau ⟨0, by decide⟩ = 1 / 4 := rfl
    have htau1 : G.tau ⟨1, by decide⟩ = 3 / 4 := rfl
    have hp_lt : impulseProd G B (fun i ↦ G.tau i < 1 / 2) =
        ContinuousLinearMap.id ℝ (Fin 2 → ℂ) + shearB0.restrictScalars ℝ := by
      rw [impulseProd_twoImpulseGrid]
      have h0 : G.tau ⟨0, by decide⟩ < 1 / 2 := by rw [htau0]; norm_num
      have h1 : ¬ (G.tau ⟨1, by decide⟩ < 1 / 2) := by rw [htau1]; norm_num
      simp only [h0, h1, hB0, ↓reduceIte, ContinuousLinearMap.id_comp]
    have hp_ge : impulseProd G B (fun i ↦ (1 / 2 : ℝ) ≤ G.tau i) =
        ContinuousLinearMap.id ℝ (Fin 2 → ℂ) + shearB1.restrictScalars ℝ := by
      rw [impulseProd_twoImpulseGrid]
      have h0 : ¬ ((1 / 2 : ℝ) ≤ G.tau ⟨0, by decide⟩) := by rw [htau0]; norm_num
      have h1 : (1 / 2 : ℝ) ≤ G.tau ⟨1, by decide⟩ := by rw [htau1]; norm_num
      simp only [h0, h1, hB1, ↓reduceIte, ContinuousLinearMap.comp_id]
    have hp_mid : impulseProd G B (fun i ↦ (1 / 8 : ℝ) < G.tau i ∧ G.tau i < 1 / 2) =
        ContinuousLinearMap.id ℝ (Fin 2 → ℂ) + shearB0.restrictScalars ℝ := by
      rw [impulseProd_twoImpulseGrid]
      have h0 : (1 / 8 : ℝ) < G.tau ⟨0, by decide⟩ ∧ G.tau ⟨0, by decide⟩ < 1 / 2 := by
        rw [htau0]; norm_num
      have h1 : ¬ ((1 / 8 : ℝ) < G.tau ⟨1, by decide⟩ ∧ G.tau ⟨1, by decide⟩ < 1 / 2) := by
        rw [htau1]; norm_num
      simp only [h0, h1, hB0, and_self, ↓reduceIte, ContinuousLinearMap.id_comp]
    rw [greenKernel_def, greenKernelComm_def,
      ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
      id_realOperator, id_realOperator, id_realOperator, hp_lt, hp_ge, hp_mid] at hval
    have hLHS : (((ContinuousLinearMap.id ℝ (Fin 2 → ℂ)).comp
        ((ContinuousLinearMap.id ℝ (Fin 2 → ℂ) + shearB0.restrictScalars ℝ).comp
          (Rinv.comp ((ContinuousLinearMap.id ℝ (Fin 2 → ℂ)).comp
            (ContinuousLinearMap.id ℝ (Fin 2 → ℂ) + shearB1.restrictScalars ℝ)))) +
        ContinuousLinearMap.id ℝ (Fin 2 → ℂ)).comp
        ((ContinuousLinearMap.id ℝ (Fin 2 → ℂ)).comp
          (ContinuousLinearMap.id ℝ (Fin 2 → ℂ) + shearB0.restrictScalars ℝ))) e0 0 =
        (90 / 71 : ℂ) := by
      simp [e0, Rinv, shearRinv, shearB0, shearB1]
      norm_num
    have hRHS : ((ρ.toContinuousLinearMap.restrictScalars ℝ).comp
        (Rinv.comp ((ContinuousLinearMap.id ℝ (Fin 2 → ℂ)).comp
          (ContinuousLinearMap.id ℝ (Fin 2 → ℂ) + shearB0.restrictScalars ℝ)))) e0 0 =
        (80 / 71 : ℂ) := by
      simp [e0, ρ, smulCLE, Rinv, shearRinv, shearB0]
      norm_num
    rw [hLHS, hRHS] at hval
    norm_num at hval
  exact ⟨G, S, B, ρ, Rinv, rfl, rfl, id_isComplexLinear,
    id_commutesSemigroupImpulse G B, id_commutesSemigroupRho ρ, hcomm_Bρ,
    hleft, hright, hcomm_RS, hne⟩

/-! ### 2. Subproduct Norm Bound in Lemmas 2.5 and 2.7 -/

/-- Counterexample showing that replacing the subproduct norm bound
`impulseProdBound G B = ∏ max ‖E + B_k‖ 1` by `max ‖(∏ (E + B_k))²‖ 1` fails in Lemmas 2.5 and
2.7: on $X = \mathbb{C}$ with $\omega = 1$, $m = 2$, $\tau = (1/4, 3/4)$, $T(t) = I$,
$B_0 = 3I$, $B_1 = -\frac{3}{4}I$, $\rho = 2I$, $R_\omega^{-1} = I$, and $d = (0, 1)$, the full
product cancels to $\prod (E + B_k) = I$, yielding unpatched upper bound $2 < 4 =
\sum_i \|H(1/2, \tau_i)\| \|d_i\|$. -/
theorem counterexample_est1_subproduct :
    ∃ (G : ImpulsiveGrid)
      (S : TauCeti.Semigroups.StronglyContinuousSemigroup ℂ)
      (B : Fin G.numImpulses → ℂ →L[ℂ] ℂ)
      (d : Fin G.numImpulses → ℂ)
      (ρ : ℂ ≃L[ℂ] ℂ)
      (Rinv : ℂ →L[ℝ] ℂ),
      G.omega = 1 ∧
      G.numImpulses = 2 ∧
      (∀ k : ℕ, G.seqTime (k + G.numImpulses) = G.seqTime k + G.omega) ∧
      S.IsComplexLinear ∧
      S.HasGrowthBound 0 1 ∧
      CommutesSemigroupImpulse G S B ∧
      CommutesSemigroupRho S ρ ∧
      CommutesImpulseRho G B ρ ∧
      (monodromyOp G S B ρ).comp Rinv = ContinuousLinearMap.id ℝ ℂ ∧
      Rinv.comp (monodromyOp G S B ρ) = ContinuousLinearMap.id ℝ ℂ ∧
      impulseProd G B (fun _ ↦ True) = ContinuousLinearMap.id ℝ ℂ ∧
      1 * max ‖(impulseProd G B (fun _ ↦ True)).comp (impulseProd G B (fun _ ↦ True))‖ 1 *
          (1 * ‖Rinv‖ + 1) * (∑ i : Fin G.numImpulses, ‖d i‖) <
        ∑ i : Fin G.numImpulses, ‖greenKernel G S B Rinv (1 / 2) (G.tau i)‖ * ‖d i‖ := by
  let G := twoImpulseGrid
  let S := TauCeti.Semigroups.StronglyContinuousSemigroup.id ℂ
  let B : Fin G.numImpulses → ℂ →L[ℂ] ℂ :=
    fun i ↦ if i.val = 0 then (3 : ℂ) • ContinuousLinearMap.id ℂ ℂ
      else (-3 / 4 : ℂ) • ContinuousLinearMap.id ℂ ℂ
  let d : Fin G.numImpulses → ℂ := fun i ↦ if i.val = 0 then 0 else 1
  let ρ : ℂ ≃L[ℂ] ℂ := smulCLE (2 : ℂ) (by norm_num)
  let Rinv : ℂ →L[ℝ] ℂ := ContinuousLinearMap.id ℝ ℂ
  have hfull : impulseProd G B (fun _ ↦ True) = ContinuousLinearMap.id ℝ ℂ := by
    rw [impulseProd_twoImpulseGrid]
    ext z
    simp [B]
    ring
  have hmon : monodromyOp G S B ρ = ContinuousLinearMap.id ℝ ℂ := by
    rw [monodromyOp_def, id_realOperator, hfull, ContinuousLinearMap.comp_id]
    ext z
    simp [ρ, smulCLE]
    ring
  have hright : (monodromyOp G S B ρ).comp Rinv = ContinuousLinearMap.id ℝ ℂ := by
    rw [hmon]; rfl
  have hleft : Rinv.comp (monodromyOp G S B ρ) = ContinuousLinearMap.id ℝ ℂ := by
    rw [hmon]; rfl
  have hcomm_Bρ : CommutesImpulseRho G B ρ := fun i ↦ by
    ext z
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearEquiv.coe_coe, ρ, smulCLE, B]
    split_ifs <;> simp <;> ring
  have hH1 : greenKernel G S B Rinv (1 / 2) (G.tau ⟨1, by decide⟩) =
      (4 : ℝ) • ContinuousLinearMap.id ℝ ℂ := by
    have htau0 : G.tau ⟨0, by decide⟩ = 1 / 4 := rfl
    have htau1 : G.tau ⟨1, by decide⟩ = 3 / 4 := rfl
    have hnotlt : ¬ (G.tau ⟨1, by decide⟩ < (1 / 2 : ℝ)) := by rw [htau1]; norm_num
    rw [greenKernel_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnotlt),
      id_realOperator, id_realOperator,
      impulseProd_twoImpulseGrid, impulseProd_twoImpulseGrid]
    have h0lt : G.tau ⟨0, by decide⟩ < 1 / 2 := by rw [htau0]; norm_num
    have h1lt : ¬ (G.tau ⟨1, by decide⟩ < 1 / 2) := hnotlt
    have h0gt : ¬ (G.tau ⟨1, by decide⟩ < G.tau ⟨0, by decide⟩) := by rw [htau0, htau1]; norm_num
    have h1gt : ¬ (G.tau ⟨1, by decide⟩ < G.tau ⟨1, by decide⟩) := lt_irrefl _
    simp only [h0lt, h1lt, h0gt, h1gt, ↓reduceIte]
    ext z
    simp [Rinv, B, Complex.real_smul]
    ring
  refine ⟨G, S, B, d, ρ, Rinv, rfl, rfl, G.seqTime_add_numImpulses (by decide),
    id_isComplexLinear, TauCeti.Semigroups.StronglyContinuousSemigroup.id_hasGrowthBound,
    id_commutesSemigroupImpulse G B, id_commutesSemigroupRho ρ, hcomm_Bρ, hright, hleft, hfull,
    ?_⟩
  have hsum_d : ∑ i : Fin G.numImpulses, ‖d i‖ = 1 := by
    change ∑ i : Fin 2, ‖d i‖ = 1
    rw [Fin.sum_univ_two]
    simp [d]
  have hsum_H : ∑ i : Fin G.numImpulses, ‖greenKernel G S B Rinv (1 / 2) (G.tau i)‖ * ‖d i‖ =
    4 := by
    change ∑ i : Fin 2, ‖greenKernel G S B Rinv (1 / 2) (G.tau i)‖ * ‖d i‖ = 4
    rw [Fin.sum_univ_two]
    have hd0 : ‖d ⟨0, by decide⟩‖ = 0 := by simp [d]
    have hd1 : ‖d ⟨1, by decide⟩‖ = 1 := by simp [d]
    change ‖greenKernel G S B Rinv (1 / 2) (G.tau ⟨0, by decide⟩)‖ * ‖d ⟨0, by decide⟩‖ +
      ‖greenKernel G S B Rinv (1 / 2) (G.tau ⟨1, by decide⟩)‖ * ‖d ⟨1, by decide⟩‖ = 4
    rw [hd0, mul_zero, zero_add, hd1, mul_one, hH1, norm_real_smul_id]
    norm_num
  rw [hfull, ContinuousLinearMap.comp_id, ContinuousLinearMap.norm_id, hsum_d, hsum_H]
  norm_num [Rinv, ContinuousLinearMap.norm_id]

/-! ### 3. Injectivity vs. Invertibility in Assumption (A4) -/

/-- Right-shift bounded linear operator on $\ell^\infty(\mathbb{N}, \mathbb{C}) =
C_b(\mathbb{N}, \mathbb{C})$: $(R x)(0) = 0$ and $(R x)(n + 1) = x(n)$. -/
private def rightShiftFun (x : BoundedContinuousFunction ℕ ℂ) :
    BoundedContinuousFunction ℕ ℂ where
  toFun n := match n with | 0 => 0 | k + 1 => x k
  continuous_toFun := continuous_of_discreteTopology
  map_bounded' := by
    refine ⟨2 * ‖x‖, fun n m ↦ ?_⟩
    have hle : ∀ k : ℕ, ‖(match k with | 0 => (0 : ℂ) | j + 1 => x j)‖ ≤ ‖x‖ := by
      intro k
      cases k with
      | zero => simp [norm_nonneg]
      | succ j => exact BoundedContinuousFunction.norm_coe_le_norm x j
    calc dist (match n with | 0 => (0 : ℂ) | j + 1 => x j)
          (match m with | 0 => (0 : ℂ) | j + 1 => x j)
        ≤ ‖(match n with | 0 => (0 : ℂ) | j + 1 => x j)‖ +
          ‖(match m with | 0 => (0 : ℂ) | j + 1 => x j)‖ := dist_le_norm_add_norm _ _
      _ ≤ ‖x‖ + ‖x‖ := add_le_add (hle n) (hle m)
      _ = 2 * ‖x‖ := by ring

private def rightShiftOp :
    BoundedContinuousFunction ℕ ℂ →L[ℂ] BoundedContinuousFunction ℕ ℂ :=
  LinearMap.mkContinuous
    { toFun := rightShiftFun
      map_add' := fun x y ↦ by
        ext n
        cases n <;> simp [rightShiftFun]
      map_smul' := fun c x ↦ by
        ext n
        cases n <;> simp [rightShiftFun] }
    1
    (fun x ↦ by
      rw [one_mul]
      refine (BoundedContinuousFunction.norm_le (norm_nonneg x)).2 fun n ↦ ?_
      cases n with
      | zero => simp [rightShiftFun, norm_nonneg]
      | succ k => exact BoundedContinuousFunction.norm_coe_le_norm x k)

/-- Counterexample showing that Assumption `(A4)` (injectivity of $R_\omega$) does not imply
surjectivity or existence of a bounded right inverse in infinite-dimensional complex Banach spaces:
on $X = C_b(\mathbb{N}, \mathbb{C})$ with $\omega = 1$, $m = 1$, $\tau_0 = 1/2$, $T(t) = I$,
$\rho = I$, and $B_0 = -R_{\mathrm{shift}}$, the monodromy operator is the right shift
$R_\omega = R_{\mathrm{shift}}$, which is injective but not surjective. -/
theorem counterexample_A4_injective_not_surjective :
    ∃ (G : ImpulsiveGrid)
      (S : TauCeti.Semigroups.StronglyContinuousSemigroup (BoundedContinuousFunction ℕ ℂ))
      (B : Fin G.numImpulses →
        BoundedContinuousFunction ℕ ℂ →L[ℂ] BoundedContinuousFunction ℕ ℂ)
      (ρ : BoundedContinuousFunction ℕ ℂ ≃L[ℂ] BoundedContinuousFunction ℕ ℂ),
      G.omega = 1 ∧
      G.numImpulses = 1 ∧
      (∀ k : ℕ, G.seqTime (k + G.numImpulses) = G.seqTime k + G.omega) ∧
      S.IsComplexLinear ∧
      CommutesSemigroupImpulse G S B ∧
      CommutesSemigroupRho S ρ ∧
      CommutesImpulseRho G B ρ ∧
      Function.Injective (monodromyOp G S B ρ) ∧
      ¬ Function.Surjective (monodromyOp G S B ρ) ∧
      ¬ ∃ Rinv : BoundedContinuousFunction ℕ ℂ →L[ℝ] BoundedContinuousFunction ℕ ℂ,
        (monodromyOp G S B ρ).comp Rinv =
          ContinuousLinearMap.id ℝ (BoundedContinuousFunction ℕ ℂ) := by
  let X := BoundedContinuousFunction ℕ ℂ
  let G := oneImpulseGrid
  let S := TauCeti.Semigroups.StronglyContinuousSemigroup.id X
  let B : Fin G.numImpulses → X →L[ℂ] X := fun _ ↦ -rightShiftOp
  let ρ : X ≃L[ℂ] X := ContinuousLinearEquiv.refl ℂ X
  have hmon : monodromyOp G S B ρ = rightShiftOp.restrictScalars ℝ := by
    rw [monodromyOp_def, id_realOperator, impulseProd_oneImpulseGrid]
    simp only [↓reduceIte, ContinuousLinearMap.id_comp]
    ext x n
    simp [ρ, B]
  have hcomm_Bρ : CommutesImpulseRho G B ρ := fun i ↦ by
    ext x n
    simp [ρ]
  have hinj : Function.Injective (monodromyOp G S B ρ) := by
    rw [hmon]
    intro x y hxy
    ext n
    exact congrArg (fun f : X ↦ f (n + 1)) hxy
  have hnsurj : ¬ Function.Surjective (monodromyOp G S B ρ) := by
    rw [hmon]
    intro hsurj
    obtain ⟨x, hx⟩ := hsurj (BoundedContinuousFunction.const ℕ (1 : ℂ))
    have h0 := congrArg (fun f : X ↦ f 0) hx
    change (0 : ℂ) = 1 at h0
    norm_num at h0
  have hninv : ¬ ∃ Rinv : X →L[ℝ] X,
      (monodromyOp G S B ρ).comp Rinv = ContinuousLinearMap.id ℝ X := by
    rintro ⟨Rinv, hRinv⟩
    apply hnsurj
    intro y
    refine ⟨Rinv y, ?_⟩
    have h := congrArg (fun T : X →L[ℝ] X ↦ T y) hRinv
    simpa using h
  exact ⟨G, S, B, ρ, rfl, rfl, G.seqTime_add_numImpulses (by decide), id_isComplexLinear,
    id_commutesSemigroupImpulse G B, id_commutesSemigroupRho ρ, hcomm_Bρ, hinj, hnsurj, hninv⟩

/-! ### 4. Integration Domain of Assumption (A6) in Lemma 2.1 -/

/-- Counterexample showing that restricting Assumption `(A6)` to $0 \le s \le t$ is insufficient
for Lemma 2.1: on $X = \mathbb{C}$ with $\omega = 1$, $\rho = I$,
$f(t, x, z) = (t - 1/2) - 2z$, $g(t, s, y) = \max(0, s - t)$, and $y(t) = t^2 / 2 - t / 2$,
the functions $f$ and $g$ are continuous and globally Lipschitz, `(A6)` holds on $0 \le s \le t$,
`(A5)` holds for all $t \ge 0$, $y$ is a continuous classical solution of the integro-differential
ODE on $[0, \infty)$ satisfying $y(1) = \rho y(0)$, yet $y$ is not $(1, \rho)$-periodic because
$y(2) = 1 \neq 0 = \rho y(1)$. -/
theorem counterexample_lem1_A6_domain :
    ∃ (ρ : ℂ ≃L[ℂ] ℂ) (f : ℝ → ℂ → ℂ → ℂ) (g : ℝ → ℝ → ℂ → ℂ) (y : ℝ → ℂ),
      Continuous (fun p : ℝ × ℂ × ℂ ↦ f p.1 p.2.1 p.2.2) ∧
      (∀ t x₁ x₂ z₁ z₂, ‖f t x₁ z₁ - f t x₂ z₂‖ ≤ 2 * (‖x₁ - x₂‖ + ‖z₁ - z₂‖)) ∧
      Continuous (fun p : ℝ × ℝ × ℂ ↦ g p.1 p.2.1 p.2.2) ∧
      (∀ t s y₁ y₂, ‖g t s y₁ - g t s y₂‖ ≤ 0 * ‖y₁ - y₂‖) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ s ∈ Icc 0 t, ∀ z : ℂ, g (t + 1) s (ρ z) = ρ (g t s z)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ z : ℂ,
        f (t + 1) (ρ z) (ρ (∫ s in (0 : ℝ)..(t + 1), g t s z)) =
          ρ (f t z (∫ s in (0 : ℝ)..t, g t s z))) ∧
      IsIntegroDiffOdeSol f g y ∧
      ContinuousOn y (Ici 0) ∧
      y 1 = ρ (y 0) ∧
      ¬ IsOmegaRhoPeriodic 1 ρ y := by
  let ρ : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.refl ℂ ℂ
  let f : ℝ → ℂ → ℂ → ℂ := fun t _x z ↦ ((t - 1 / 2 : ℝ) : ℂ) - (2 : ℂ) * z
  let g : ℝ → ℝ → ℂ → ℂ := fun t s _y ↦ ((max 0 (s - t) : ℝ) : ℂ)
  let y : ℝ → ℂ := fun t ↦ ((t ^ 2 / 2 - t / 2 : ℝ) : ℂ)
  have hint_zero : ∀ t : ℝ, 0 ≤ t → ∀ z : ℂ, ∫ s in (0 : ℝ)..t, g t s z = 0 := by
    intro t ht z
    have hcongr : ∫ s in (0 : ℝ)..t, g t s z = ∫ _s in (0 : ℝ)..t, (0 : ℂ) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht] at hs
      have hmax : max (0 : ℝ) (s - t) = 0 := max_eq_left (by linarith [hs.2])
      simp [g, hmax]
    rw [hcongr, intervalIntegral.integral_zero]
  have hint_one : ∀ t : ℝ, 0 ≤ t → ∀ z : ℂ,
      ∫ s in (0 : ℝ)..(t + 1), g t s z = (1 / 2 : ℂ) := by
    intro t ht z
    have hg_cont : Continuous (fun s : ℝ ↦ g t s z) := by
      dsimp only [g]
      fun_prop
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) 0 t)
      (hg_cont.intervalIntegrable (μ := volume) t (t + 1))
    rw [← hsplit, hint_zero t ht z, zero_add]
    have hcongr : ∫ s in t..(t + 1), g t s z =
        ∫ s in t..(t + 1), (((s - t : ℝ) : ℂ)) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le (by linarith)] at hs
      have hmax : max (0 : ℝ) (s - t) = s - t := max_eq_right (by linarith [hs.1])
      simp [g, hmax]
    rw [hcongr]
    let F : ℝ → ℂ := fun s ↦ (((s - t) ^ 2 / 2 : ℝ) : ℂ)
    have hderiv : ∀ s ∈ uIcc t (t + 1), HasDerivAt F ((s - t : ℝ) : ℂ) s := by
      intro s _
      have hreal : HasDerivAt (fun u : ℝ ↦ (u - t) ^ 2 / 2) (s - t) s := by
        have h1 : HasDerivAt (fun u : ℝ ↦ u - t) 1 s := (hasDerivAt_id s).sub_const t
        have h2 := (h1.pow 2).div_const 2
        convert h2 using 1
        ring
      exact hreal.ofReal_comp
    have hint : IntervalIntegrable (fun s : ℝ ↦ ((s - t : ℝ) : ℂ)) volume t (t + 1) :=
      (by fun_prop : Continuous (fun s : ℝ ↦ ((s - t : ℝ) : ℂ))).intervalIntegrable t (t + 1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [F]
    norm_num
  have hf_cont : Continuous (fun p : ℝ × ℂ × ℂ ↦ f p.1 p.2.1 p.2.2) := by
    dsimp only [f]
    fun_prop
  have hf_lip : ∀ t x₁ x₂ z₁ z₂,
      ‖f t x₁ z₁ - f t x₂ z₂‖ ≤ 2 * (‖x₁ - x₂‖ + ‖z₁ - z₂‖) := by
    intro t x₁ x₂ z₁ z₂
    have hdiff : f t x₁ z₁ - f t x₂ z₂ = -(2 : ℂ) * (z₁ - z₂) := by
      dsimp only [f]
      ring
    rw [hdiff, norm_mul, norm_neg, Complex.norm_ofNat]
    nlinarith [norm_nonneg (x₁ - x₂)]
  have hg_cont : Continuous (fun p : ℝ × ℝ × ℂ ↦ g p.1 p.2.1 p.2.2) := by
    dsimp only [g]
    fun_prop
  have hg_lip : ∀ t s y₁ y₂, ‖g t s y₁ - g t s y₂‖ ≤ 0 * ‖y₁ - y₂‖ := by
    intro t s y₁ y₂
    simp [g]
  have hA6 : ∀ t : ℝ, 0 ≤ t → ∀ s ∈ Icc 0 t, ∀ z : ℂ, g (t + 1) s (ρ z) = ρ (g t s z) := by
    intro t _ s hs z
    have h1 : max (0 : ℝ) (s - (t + 1)) = 0 := max_eq_left (by linarith [hs.2])
    have h2 : max (0 : ℝ) (s - t) = 0 := max_eq_left (by linarith [hs.2])
    simp [g, ρ, h1, h2]
  have hA5 : ∀ t : ℝ, 0 ≤ t → ∀ z : ℂ,
      f (t + 1) (ρ z) (ρ (∫ s in (0 : ℝ)..(t + 1), g t s z)) =
        ρ (f t z (∫ s in (0 : ℝ)..t, g t s z)) := by
    intro t ht z
    rw [hint_one t ht z, hint_zero t ht z]
    simp only [f, ρ, ContinuousLinearEquiv.refl_apply]
    push_cast
    ring
  have hode : IsIntegroDiffOdeSol f g y := by
    intro t ht
    rw [hint_zero t ht (y t)]
    have hreal : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2 - u / 2) (t - 1 / 2) t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := by
        convert ((hasDerivAt_pow 2 t).div_const 2) using 1
        ring
      have h2 : HasDerivAt (fun u : ℝ ↦ u / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
      exact h1.sub h2
    have hderiv : HasDerivAt y ((t - 1 / 2 : ℝ) : ℂ) t := hreal.ofReal_comp
    have hrhs : f t (y t) 0 = ((t - 1 / 2 : ℝ) : ℂ) := by simp [f]
    rw [hrhs]
    exact hderiv.hasDerivWithinAt
  have hcont_y : ContinuousOn y (Ici 0) :=
    (by dsimp only [y]; fun_prop : Continuous y).continuousOn
  have hbdry : y 1 = ρ (y 0) := by
    simp [y, ρ]
  have hnotper : ¬ IsOmegaRhoPeriodic 1 ρ y := by
    intro hper
    have h1 := hper 1 (by norm_num)
    simp only [y, ρ, ContinuousLinearEquiv.refl_apply] at h1
    norm_num at h1
  exact ⟨ρ, f, g, y, hf_cont, hf_lip, hg_cont, hg_lip, hA6, hA5, hode, hcont_y, hbdry, hnotper⟩

/-! ### 5. Local vs. Global Lipschitz Uniqueness in Theorem 3.1 -/

private abbrev expShiftOneSemigroup : TauCeti.Semigroups.StronglyContinuousSemigroup ℂ :=
  (TauCeti.Semigroups.StronglyContinuousSemigroup.id ℂ).expShift 1

private def expShiftOneRinv : ℂ →L[ℝ] ℂ :=
  (1 - Real.exp (-1))⁻¹ • ContinuousLinearMap.id ℝ ℂ

private def oneImpulseB : Fin oneImpulseGrid.numImpulses → ℂ →L[ℂ] ℂ := fun _ ↦ 0

private def oneImpulseD : Fin oneImpulseGrid.numImpulses → ℂ := fun _ ↦ 0

private lemma expShift_one_realOperator (t : ℝ) :
    expShiftOneSemigroup.realOperator t =
      (if 0 ≤ t then Real.exp (-t) else 1) • ContinuousLinearMap.id ℝ ℂ := by
  split_ifs with ht
  · rw [TauCeti.Semigroups.StronglyContinuousSemigroup.expShift_realOperator_of_nonneg _ _ t ht,
      TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def,
      TauCeti.Semigroups.StronglyContinuousSemigroup.id_apply]
    simp
  · push Not at ht
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_of_nonpos _ ht.le, one_smul]

private lemma expShift_one_isComplexLinear : expShiftOneSemigroup.IsComplexLinear := by
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.isComplexLinear_iff]
  intro t z x
  simp only [TauCeti.Semigroups.StronglyContinuousSemigroup.expShift_apply_apply,
    TauCeti.Semigroups.StronglyContinuousSemigroup.id_apply_apply]
  exact smul_comm _ _ _

private lemma expShift_one_hasGrowthBound : expShiftOneSemigroup.HasGrowthBound (-1) 1 := by
  have hb :=
    (TauCeti.Semigroups.StronglyContinuousSemigroup.id_hasGrowthBound (X := ℂ)).expShift
      (lambda := (1 : ℝ))
  simpa using hb

private lemma expShiftOne_monodromyOp :
    monodromyOp oneImpulseGrid expShiftOneSemigroup oneImpulseB
        (ContinuousLinearEquiv.refl ℂ ℂ) =
      (1 - Real.exp (-1)) • ContinuousLinearMap.id ℝ ℂ := by
  rw [monodromyOp_def, impulseProd_zero_B oneImpulseGrid oneImpulseB (fun _ ↦ rfl),
    ContinuousLinearMap.comp_id]
  have hω : oneImpulseGrid.omega = 1 := rfl
  rw [hω, expShift_one_realOperator 1, ite_eq_left_iff.mpr (fun h ↦ absurd (by norm_num) h)]
  ext z
  simp [sub_smul]

private lemma expShiftOne_monodromy_right_inv :
    (monodromyOp oneImpulseGrid expShiftOneSemigroup oneImpulseB
        (ContinuousLinearEquiv.refl ℂ ℂ)).comp expShiftOneRinv =
      ContinuousLinearMap.id ℝ ℂ := by
  have hdenom_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  rw [expShiftOne_monodromyOp, expShiftOneRinv, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.id_comp, smul_smul,
    mul_inv_cancel₀ hdenom_pos.ne', one_smul]

private lemma expShiftOne_monodromy_left_inv :
    expShiftOneRinv.comp
        (monodromyOp oneImpulseGrid expShiftOneSemigroup oneImpulseB
          (ContinuousLinearEquiv.refl ℂ ℂ)) =
      ContinuousLinearMap.id ℝ ℂ := by
  have hdenom_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  rw [expShiftOne_monodromyOp, expShiftOneRinv, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.id_comp, smul_smul,
    inv_mul_cancel₀ hdenom_pos.ne', one_smul]

private lemma expShiftOne_commutesSemigroupRho :
    CommutesSemigroupRho expShiftOneSemigroup (ContinuousLinearEquiv.refl ℂ ℂ) := fun t _ ↦ by
  ext z
  simp

private lemma expShiftOne_boundC2 :
    boundC2 oneImpulseGrid oneImpulseB expShiftOneRinv 1 (-1) = 2 - Real.exp (-1) := by
  have hexp_lt_one : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hdenom_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr hexp_lt_one
  rw [boundC2_def, ite_eq_left_iff.mpr (fun h ↦ absurd (by norm_num : (-1 : ℝ) ≠ 0) h)]
  have hpb : impulseProdBound oneImpulseGrid oneImpulseB = 1 := by
    rw [impulseProdBound_def]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp [oneImpulseB, ContinuousLinearMap.norm_id]
  have hRnorm : ‖expShiftOneRinv‖ = (1 - Real.exp (-1))⁻¹ := by
    rw [expShiftOneRinv, norm_real_smul_id, abs_of_pos (inv_pos.mpr hdenom_pos)]
  have hω : oneImpulseGrid.omega = 1 := rfl
  have hmax : max (Real.exp (-1 * 1)) 1 = 1 := by
    rw [neg_one_mul]
    exact max_eq_right hexp_lt_one.le
  rw [hpb, hRnorm, hω, hmax]
  have hne0 : 1 - Real.exp (-1) ≠ 0 := hdenom_pos.ne'
  field_simp [hne0]
  ring

private lemma const_isSemilinearMildSol_expShift
    (c : ℂ) (hc : (1 / 10 : ℂ) * c + c ^ 2 = c) :
    IsSemilinearImpulsiveMildSol oneImpulseGrid expShiftOneSemigroup
      oneImpulseB oneImpulseD (ContinuousLinearEquiv.refl ℂ ℂ)
      (fun _t x _z ↦ (1 / 10 : ℂ) * x + x ^ 2)
      (fun _t _s _y ↦ (0 : ℂ))
      (fun _ ↦ c) := by
  have hmem : (fun _ : ℝ ↦ c) ∈ PhiOmegaRho oneImpulseGrid (ContinuousLinearEquiv.refl ℂ ℂ) := by
    refine ⟨fun _n ↦ ?_, fun _t _ht ↦ rfl⟩
    refine ⟨PiecewiseContOn.ofPiecewise (fun _ ↦ c) (fun _ ↦ continuousOn_const)
      (fun _ _ ↦ ⟨c, tendsto_const_nhds⟩), fun t ht ↦ ?_⟩
    rw [PiecewiseContOn.ofPiecewise_apply_of_mem _ _ _ ht]
  refine ⟨hmem, fun t ht ↦ ?_⟩
  rw [periodicImpulseProd_zero_B oneImpulseGrid oneImpulseB (fun _ ↦ rfl)]
  have hsum :
      (∑ k ∈ (Finset.range (periodicBoundIdx oneImpulseGrid t)).filter
          (fun k ↦ hasPeriodicImpulse oneImpulseGrid k t),
        expShiftOneSemigroup.realOperator (t - periodicImpulseTime oneImpulseGrid k)
          (periodicImpulseProd oneImpulseGrid oneImpulseB
            (periodicBoundIdx oneImpulseGrid t)
            (fun l ↦
              hasPeriodicImpulse oneImpulseGrid k (periodicImpulseTime oneImpulseGrid l) ∧
                hasPeriodicImpulse oneImpulseGrid l t)
            (periodicImpulseJump oneImpulseGrid oneImpulseD
              (ContinuousLinearEquiv.refl ℂ ℂ) k))) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [periodicImpulseJump_zero_d oneImpulseGrid oneImpulseD (fun _ ↦ rfl), map_zero, map_zero]
  rw [hsum, add_zero]
  have hint_congr :
      (∫ τ in (0 : ℝ)..t,
        expShiftOneSemigroup.realOperator (t - τ)
          (periodicImpulseProd oneImpulseGrid oneImpulseB
            (periodicBoundIdx oneImpulseGrid t)
            (fun l ↦ τ < periodicImpulseTime oneImpulseGrid l ∧
              hasPeriodicImpulse oneImpulseGrid l t)
            ((1 / 10 : ℂ) * c + c ^ 2))) =
        ∫ τ in (0 : ℝ)..t, Real.exp (-(t - τ)) • c := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le ht] at hτ
    rw [periodicImpulseProd_zero_B oneImpulseGrid oneImpulseB (fun _ ↦ rfl), hc,
      expShift_one_realOperator (t - τ),
      ite_eq_left_iff.mpr (fun h ↦ absurd (sub_nonneg.mpr hτ.2) h)]
    simp
  rw [hint_congr]
  have hint_eval : ∫ τ in (0 : ℝ)..t, Real.exp (-(t - τ)) • c =
      (1 - Real.exp (-t)) • c := by
    let F : ℝ → ℂ := fun τ ↦ Real.exp (-(t - τ)) • c
    have hderiv : ∀ τ ∈ uIcc (0 : ℝ) t, HasDerivAt F (Real.exp (-(t - τ)) • c) τ := by
      intro τ _
      have h1 : HasDerivAt (fun u : ℝ ↦ -(t - u)) 1 τ := by
        have hfn : (fun u : ℝ ↦ -(t - u)) = (fun u : ℝ ↦ u - t) := by ext u; ring
        rw [hfn]
        exact (hasDerivAt_id τ).sub_const t
      have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-(t - u))) (Real.exp (-(t - τ))) τ := by
        simpa using h1.exp
      exact h2.smul_const c
    have hint : IntervalIntegrable (fun τ : ℝ ↦ Real.exp (-(t - τ)) • c) volume 0 t :=
      (by fun_prop : Continuous (fun τ : ℝ ↦ Real.exp (-(t - τ)) • c)).intervalIntegrable 0 t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [F, sub_self, neg_zero, Real.exp_zero, sub_zero, one_smul, sub_smul]
  rw [hint_eval, expShift_one_realOperator t, ite_eq_left_iff.mpr (fun h ↦ absurd ht h)]
  simp only [smul_apply, ContinuousLinearMap.id_apply, ← add_smul]
  rw [show Real.exp (-t) + (1 - Real.exp (-t)) = 1 by ring, one_smul]

/-- Counterexample showing that local Lipschitz continuity `(A7)` with contraction condition
$0 < L(\nu) C_2 < 1$ on a ball of radius $\nu$ does not yield global uniqueness of
$(\omega, \rho)$-periodic mild solutions in Theorem 3.1 without either global Lipschitz continuity
or a ball restriction $\|y\| \le \nu$: on $X = \mathbb{C}$ with $\omega = 1$, $m = 1$,
$\tau_0 = 1/2$, $B_0 = 0$, $d_0 = 0$, $T(t)z = e^{-t}z$ ($M = 1$, $\gamma = -1$), $\rho = I$,
$R_\omega^{-1} = (1 - e^{-1})^{-1} I$, $f(t, x, z) = \frac{1}{10} x + x^2$, and $g = 0$, all
assumptions `(A1)`–`(A7)` hold with local Lipschitz constants $L_f(\nu) = \frac{1}{10} + 2\nu$ and
$L_g(\nu) = \frac{1}{1000}$, and at $\nu = 1/100$ we have $L_f = 3/25$, $L_g = 1/1000$ with
$0 < L_f (1 + \omega L_g) C_2 < 1$ and $(L_f + L_g) C_2 < 1$, yet both constant functions
$y_1 \equiv 0$ and $y_2 \equiv 9/10$ are $(1, I)$-periodic mild solutions. -/
theorem counterexample_thm1_local_radius :
    ∃ (G : ImpulsiveGrid)
      (S : TauCeti.Semigroups.StronglyContinuousSemigroup ℂ)
      (B : Fin G.numImpulses → ℂ →L[ℂ] ℂ)
      (d : Fin G.numImpulses → ℂ)
      (ρ : ℂ ≃L[ℂ] ℂ)
      (Rinv : ℂ →L[ℝ] ℂ)
      (f : ℝ → ℂ → ℂ → ℂ)
      (g : ℝ → ℝ → ℂ → ℂ)
      (y₁ y₂ : ℝ → ℂ),
      G.omega = 1 ∧
      G.numImpulses = 1 ∧
      (∀ k : ℕ, G.seqTime (k + G.numImpulses) = G.seqTime k + G.omega) ∧
      S.IsComplexLinear ∧
      S.HasGrowthBound (-1) 1 ∧
      CommutesSemigroupImpulse G S B ∧
      CommutesSemigroupRho S ρ ∧
      CommutesImpulseRho G B ρ ∧
      (monodromyOp G S B ρ).comp Rinv = ContinuousLinearMap.id ℝ ℂ ∧
      Rinv.comp (monodromyOp G S B ρ) = ContinuousLinearMap.id ℝ ℂ ∧
      (∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, ∀ z : ℂ, g (t + 1) s (ρ z) = ρ (g t s z)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ z : ℂ,
        f (t + 1) (ρ z) (ρ (∫ s in (0 : ℝ)..(t + 1), g t s z)) =
          ρ (f t z (∫ s in (0 : ℝ)..t, g t s z))) ∧
      (∀ x z : ℂ,
        AEStronglyMeasurable (fun t ↦ f t x z) (volume.restrict (Icc 0 G.omega))) ∧
      Continuous (fun q : (ℝ × ℝ) × ℂ ↦ g q.1.1 q.1.2 q.2) ∧
      (∀ ν : ℝ, 0 < ν → ∃ Lf : ℝ, 0 < Lf ∧
        ∀ t x₁ x₂ z₁ z₂,
          ‖x₁‖ ≤ ν → ‖x₂‖ ≤ ν → ‖z₁‖ ≤ ν → ‖z₂‖ ≤ ν →
          ‖f t x₁ z₁ - f t x₂ z₂‖ ≤ Lf * (‖x₁ - x₂‖ + ‖z₁ - z₂‖)) ∧
      (∀ ν : ℝ, 0 < ν → ∃ Lg : ℝ, 0 < Lg ∧
        ∀ t s y₁' y₂', ‖y₁'‖ ≤ ν → ‖y₂'‖ ≤ ν →
          ‖g t s y₁' - g t s y₂'‖ ≤ Lg * ‖y₁' - y₂'‖) ∧
      (∀ t x₁ x₂ z₁ z₂,
        ‖x₁‖ ≤ 1 / 100 → ‖x₂‖ ≤ 1 / 100 → ‖z₁‖ ≤ 1 / 100 → ‖z₂‖ ≤ 1 / 100 →
        ‖f t x₁ z₁ - f t x₂ z₂‖ ≤ (3 / 25 : ℝ) * (‖x₁ - x₂‖ + ‖z₁ - z₂‖)) ∧
      (∀ t s y₁' y₂', ‖g t s y₁' - g t s y₂'‖ ≤ (1 / 1000 : ℝ) * ‖y₁' - y₂'‖) ∧
      0 < (3 / 25 : ℝ) * (1 + 1 * (1 / 1000)) * boundC2 G B Rinv 1 (-1) ∧
      (3 / 25 : ℝ) * (1 + 1 * (1 / 1000)) * boundC2 G B Rinv 1 (-1) < 1 ∧
      ((3 / 25 : ℝ) + 1 / 1000) * boundC2 G B Rinv 1 (-1) < 1 ∧
      IsSemilinearImpulsiveMildSol G S B d ρ f g y₁ ∧
      IsSemilinearImpulsiveMildSol G S B d ρ f g y₂ ∧
      y₁ 0 ≠ y₂ 0 := by
  let f : ℝ → ℂ → ℂ → ℂ := fun _t x _z ↦ (1 / 10 : ℂ) * x + x ^ 2
  let g : ℝ → ℝ → ℂ → ℂ := fun _t _s _y ↦ 0
  have hf_lip_gen : ∀ ν : ℝ, 0 < ν → ∀ t x₁ x₂ z₁ z₂,
      ‖x₁‖ ≤ ν → ‖x₂‖ ≤ ν → ‖z₁‖ ≤ ν → ‖z₂‖ ≤ ν →
      ‖f t x₁ z₁ - f t x₂ z₂‖ ≤ (1 / 10 + 2 * ν) * (‖x₁ - x₂‖ + ‖z₁ - z₂‖) := by
    intro ν hν t x₁ x₂ z₁ z₂ hx₁ hx₂ _ _
    have hfactor : f t x₁ z₁ - f t x₂ z₂ = ((1 / 10 : ℂ) + x₁ + x₂) * (x₁ - x₂) := by
      dsimp only [f]
      ring
    have hbound : ‖(1 / 10 : ℂ) + x₁ + x₂‖ ≤ 1 / 10 + 2 * ν := by
      have h10 : ‖(1 / 10 : ℂ)‖ = 1 / 10 := by
        rw [show (1 / 10 : ℂ) = ((1 / 10 : ℝ) : ℂ) by norm_num, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by norm_num)]
      linarith [norm_add_le (1 / 10 : ℂ) x₁, norm_add_le ((1 / 10 : ℂ) + x₁) x₂]
    rw [hfactor, norm_mul]
    calc ‖(1 / 10 : ℂ) + x₁ + x₂‖ * ‖x₁ - x₂‖
        ≤ (1 / 10 + 2 * ν) * ‖x₁ - x₂‖ := mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
      _ ≤ (1 / 10 + 2 * ν) * (‖x₁ - x₂‖ + ‖z₁ - z₂‖) := by nlinarith [norm_nonneg (z₁ - z₂)]
  have hf_lip : ∀ t x₁ x₂ z₁ z₂,
      ‖x₁‖ ≤ 1 / 100 → ‖x₂‖ ≤ 1 / 100 → ‖z₁‖ ≤ 1 / 100 → ‖z₂‖ ≤ 1 / 100 →
      ‖f t x₁ z₁ - f t x₂ z₂‖ ≤ (3 / 25 : ℝ) * (‖x₁ - x₂‖ + ‖z₁ - z₂‖) := by
    intro t x₁ x₂ z₁ z₂ hx₁ hx₂ hz₁ hz₂
    have h := hf_lip_gen (1 / 100) (by norm_num) t x₁ x₂ z₁ z₂ hx₁ hx₂ hz₁ hz₂
    norm_num at h ⊢
    exact h
  have hg_lip : ∀ t s y₁' y₂', ‖g t s y₁' - g t s y₂'‖ ≤ (1 / 1000 : ℝ) * ‖y₁' - y₂'‖ := by
    intro _ _ _ _
    simp only [g, sub_self, norm_zero]
    positivity
  have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hC2_pos :
      0 < (3 / 25 : ℝ) * (1 + 1 * (1 / 1000)) *
        boundC2 oneImpulseGrid oneImpulseB expShiftOneRinv 1 (-1) := by
    rw [expShiftOne_boundC2]
    linarith
  have hC2_lt :
      (3 / 25 : ℝ) * (1 + 1 * (1 / 1000)) *
        boundC2 oneImpulseGrid oneImpulseB expShiftOneRinv 1 (-1) < 1 := by
    rw [expShiftOne_boundC2]
    linarith [Real.exp_pos (-1)]
  have hC2_add_lt :
      ((3 / 25 : ℝ) + 1 / 1000) *
        boundC2 oneImpulseGrid oneImpulseB expShiftOneRinv 1 (-1) < 1 := by
    rw [expShiftOne_boundC2]
    linarith [Real.exp_pos (-1)]
  exact ⟨oneImpulseGrid, expShiftOneSemigroup, oneImpulseB, oneImpulseD,
    ContinuousLinearEquiv.refl ℂ ℂ, expShiftOneRinv, f, g, (fun _ ↦ 0), (fun _ ↦ 9 / 10),
    rfl, rfl, fun k ↦ oneImpulseGrid.seqTime_add_numImpulses Nat.zero_lt_one k,
    expShift_one_isComplexLinear, expShift_one_hasGrowthBound,
    (fun _ _ _ ↦ by simp [oneImpulseB]), expShiftOne_commutesSemigroupRho,
    (fun _ ↦ by simp [oneImpulseB]),
    expShiftOne_monodromy_right_inv, expShiftOne_monodromy_left_inv,
    fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
    fun _ _ ↦ aestronglyMeasurable_const, continuous_const,
    fun ν hν ↦ ⟨1 / 10 + 2 * ν, by linarith, hf_lip_gen ν hν⟩,
    fun _ _ ↦ ⟨1 / 1000, by norm_num, fun t s y₁' y₂' _ _ ↦ hg_lip t s y₁' y₂'⟩,
    hf_lip, hg_lip, hC2_pos, hC2_lt, hC2_add_lt,
    const_isSemilinearMildSol_expShift 0 (by norm_num),
    const_isSemilinearMildSol_expShift (9 / 10) (by norm_num), by norm_num⟩

/-! ### 6. Continuity of $f$ in Theorem 3.2 -/

private lemma no_mildSol_discontinuous_f :
    ¬ ∃ y : ℝ → ℂ,
      IsSemilinearImpulsiveMildSol oneImpulseGrid expShiftOneSemigroup
        oneImpulseB oneImpulseD (ContinuousLinearEquiv.refl ℂ ℂ)
        (fun _t x _z ↦ if x = 0 then (1 : ℂ) else 0)
        (fun _t _s _y ↦ (0 : ℂ)) y := by
  rintro ⟨y, hy_mem, hy_mild⟩
  have hy_per : y 1 = y 0 := by
    have h0 := hy_mem.2 0 le_rfl
    simpa [oneImpulseGrid] using h0
  let E : Set ℝ := Icc (0 : ℝ) 1 ∩ y ⁻¹' ({0} : Set ℂ)
  have hE_meas : MeasurableSet E := by
    obtain ⟨z, hz⟩ := hy_mem.1 0
    have hz_eq : ∀ t ∈ Icc (0 : ℝ) 1, y t = z t := fun t ht ↦ by
      simpa [oneImpulseGrid] using hz t ht
    have hpiece0 : oneImpulseGrid.pieceSet 0 = Icc (0 : ℝ) (1 / 2) := by
      rw [oneImpulseGrid.pieceSet_zero, oneImpulseGrid.node_zero]
      have h1 : oneImpulseGrid.node 1 = 1 / 2 := rfl
      rw [h1]
    have hpiece1 : oneImpulseGrid.pieceSet 1 = Ioc (1 / 2 : ℝ) 1 := by
      rw [oneImpulseGrid.pieceSet_of_ne_zero (by decide)]
      have h1 : oneImpulseGrid.node (1 : Fin (oneImpulseGrid.numImpulses + 1)).castSucc = 1 / 2 :=
        rfl
      have h2 : oneImpulseGrid.node (1 : Fin (oneImpulseGrid.numImpulses + 1)).succ = 1 := rfl
      rw [h1, h2]
    have hE_eq_union :
        E = (Icc (0 : ℝ) (1 / 2) ∩ z ⁻¹' ({0} : Set ℂ)) ∪
          (Ioc (1 / 2 : ℝ) 1 ∩ (Icc (1 / 2 : ℝ) 1 ∩ (z.pieceExt 1) ⁻¹' ({0} : Set ℂ))) := by
      ext t
      simp only [E, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_Icc, Set.mem_Ioc]
      constructor
      · rintro ⟨⟨ht0, ht1⟩, hyt⟩
        have hzt : z t = 0 := (hz_eq t ⟨ht0, ht1⟩).symm.trans hyt
        by_cases hhalf : t ≤ 1 / 2
        · exact Or.inl ⟨⟨ht0, hhalf⟩, hzt⟩
        · push Not at hhalf
          have hmem1 : t ∈ oneImpulseGrid.pieceSet 1 := by rw [hpiece1]; exact ⟨hhalf, ht1⟩
          exact Or.inr ⟨⟨hhalf, ht1⟩, ⟨hhalf.le, ht1⟩,
            (z.pieceExt_eq_of_mem_pieceSet 1 hmem1).trans hzt⟩
      · rintro (⟨⟨ht0, hhalf⟩, hzt⟩ | ⟨⟨hhalf, ht1⟩, _, hpe⟩)
        · have ht_icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht0, by linarith⟩
          exact ⟨ht_icc, (hz_eq t ht_icc).trans hzt⟩
        · have ht_icc : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, ht1⟩
          have hmem1 : t ∈ oneImpulseGrid.pieceSet 1 := by rw [hpiece1]; exact ⟨hhalf, ht1⟩
          exact ⟨ht_icc, (hz_eq t ht_icc).trans
            ((z.pieceExt_eq_of_mem_pieceSet 1 hmem1).symm.trans hpe)⟩
    have hE0_meas : MeasurableSet (Icc (0 : ℝ) (1 / 2) ∩ z ⁻¹' ({0} : Set ℂ)) := by
      have hcz : ContinuousOn z (Icc (0 : ℝ) (1 / 2)) := hpiece0 ▸ z.continuousOn_piece 0
      exact (hcz.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton).measurableSet
    have hE1_meas : MeasurableSet
        (Ioc (1 / 2 : ℝ) 1 ∩ (Icc (1 / 2 : ℝ) 1 ∩ (z.pieceExt 1) ⁻¹' ({0} : Set ℂ))) := by
      have hcz1 : ContinuousOn (z.pieceExt 1) (Icc (1 / 2 : ℝ) 1) := by
        have h1 : oneImpulseGrid.node (1 : Fin (oneImpulseGrid.numImpulses + 1)).castSucc = 1 / 2 :=
          rfl
        have h2 : oneImpulseGrid.node (1 : Fin (oneImpulseGrid.numImpulses + 1)).succ = 1 := rfl
        have hcont := z.continuousOn_pieceExt 1
        rwa [h1, h2] at hcont
      exact measurableSet_Ioc.inter
        (hcz1.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton).measurableSet
    exact hE_eq_union ▸ hE0_meas.union hE1_meas
  have hmild_eq : ∀ t ∈ Icc (0 : ℝ) 1,
      y t = Real.exp (-t) • y 0 +
        ((∫ τ in Ioc (0 : ℝ) t ∩ E, Real.exp (-(t - τ)) : ℝ) : ℂ) := by
    intro t ht
    have hmt := hy_mild t ht.1
    rw [periodicImpulseProd_zero_B oneImpulseGrid oneImpulseB (fun _ ↦ rfl)] at hmt
    have hsum :
        (∑ k ∈ (Finset.range (periodicBoundIdx oneImpulseGrid t)).filter
            (fun k ↦ hasPeriodicImpulse oneImpulseGrid k t),
          expShiftOneSemigroup.realOperator (t - periodicImpulseTime oneImpulseGrid k)
            (periodicImpulseProd oneImpulseGrid oneImpulseB
              (periodicBoundIdx oneImpulseGrid t)
              (fun l ↦
                hasPeriodicImpulse oneImpulseGrid k (periodicImpulseTime oneImpulseGrid l) ∧
                  hasPeriodicImpulse oneImpulseGrid l t)
              (periodicImpulseJump oneImpulseGrid oneImpulseD
                (ContinuousLinearEquiv.refl ℂ ℂ) k))) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [periodicImpulseJump_zero_d oneImpulseGrid oneImpulseD (fun _ ↦ rfl), map_zero, map_zero]
    rw [hsum, add_zero, expShift_one_realOperator t,
      ite_eq_left_iff.mpr (fun h ↦ absurd ht.1 h)] at hmt
    simp only [smul_apply, ContinuousLinearMap.id_apply] at hmt
    have hint_eq :
        (∫ τ in (0 : ℝ)..t,
          expShiftOneSemigroup.realOperator (t - τ)
            (periodicImpulseProd oneImpulseGrid oneImpulseB
              (periodicBoundIdx oneImpulseGrid t)
              (fun l ↦ τ < periodicImpulseTime oneImpulseGrid l ∧
                hasPeriodicImpulse oneImpulseGrid l t)
              (if y τ = 0 then (1 : ℂ) else 0))) =
        ((∫ τ in Ioc (0 : ℝ) t ∩ E, Real.exp (-(t - τ)) : ℝ) : ℂ) := by
      rw [intervalIntegral.integral_of_le ht.1]
      have hcongr :
          (∫ τ in Ioc (0 : ℝ) t,
            expShiftOneSemigroup.realOperator (t - τ)
              (periodicImpulseProd oneImpulseGrid oneImpulseB
                (periodicBoundIdx oneImpulseGrid t)
                (fun l ↦ τ < periodicImpulseTime oneImpulseGrid l ∧
                  hasPeriodicImpulse oneImpulseGrid l t)
                (if y τ = 0 then (1 : ℂ) else 0))) =
          ∫ τ in Ioc (0 : ℝ) t,
            ((E.indicator (fun u ↦ Real.exp (-(t - u))) τ : ℝ) : ℂ) := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
        have hτ_icc : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2.trans ht.2⟩
        rw [periodicImpulseProd_zero_B oneImpulseGrid oneImpulseB (fun _ ↦ rfl),
          expShift_one_realOperator (t - τ),
          ite_eq_left_iff.mpr (fun h ↦ absurd (sub_nonneg.mpr hτ.2) h)]
        simp only [smul_apply, ContinuousLinearMap.id_apply]
        by_cases hy0 : y τ = 0
        · have hmemE : τ ∈ E := ⟨hτ_icc, hy0⟩
          simp [hy0, Set.indicator_of_mem hmemE, Complex.real_smul]
        · have hnotE : τ ∉ E := fun h ↦ hy0 h.2
          simp [hy0, Set.indicator_of_notMem hnotE]
      have hofReal :
          (∫ τ in Ioc (0 : ℝ) t, ((E.indicator (fun u ↦ Real.exp (-(t - u))) τ : ℝ) : ℂ)) =
            ((∫ τ in Ioc (0 : ℝ) t, E.indicator (fun u ↦ Real.exp (-(t - u))) τ : ℝ) : ℂ) :=
        integral_ofReal
      rw [hcongr, hofReal, MeasureTheory.setIntegral_indicator hE_meas]
    rw [hint_eq] at hmt
    exact hmt
  have hdenom_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  by_cases hE0 : volume E = 0
  · have hzero_int : ∀ t ∈ Icc (0 : ℝ) 1,
        (∫ τ in Ioc (0 : ℝ) t ∩ E, Real.exp (-(t - τ))) = 0 := by
      intro t _
      have hvol : volume (Ioc (0 : ℝ) t ∩ E) = 0 :=
        measure_mono_null Set.inter_subset_right hE0
      exact MeasureTheory.setIntegral_measure_zero _ hvol
    have hy0_zero : y 0 = 0 := by
      have h1 := hmild_eq 1 ⟨by norm_num, le_rfl⟩
      rw [hy_per, hzero_int 1 ⟨by norm_num, le_rfl⟩, Complex.ofReal_zero, add_zero] at h1
      have hdiff : (1 - Real.exp (-1)) • y 0 = 0 := by
        rw [sub_smul, one_smul, ← h1, sub_self]
      exact (smul_eq_zero.mp hdiff).resolve_left hdenom_pos.ne'
    have hE_eq : E = Icc (0 : ℝ) 1 := by
      refine Set.Subset.antisymm Set.inter_subset_left fun t ht ↦ ⟨ht, ?_⟩
      have hyt := hmild_eq t ht
      rw [hzero_int t ht, hy0_zero, smul_zero, Complex.ofReal_zero, add_zero] at hyt
      exact hyt
    rw [hE_eq, Real.volume_Icc] at hE0
    norm_num at hE0
  · let E' : Set ℝ := Ioc (0 : ℝ) 1 ∩ E
    have hE'_meas : MeasurableSet E' := measurableSet_Ioc.inter hE_meas
    have hE'_sub : E' ⊆ Icc (0 : ℝ) 1 := Set.inter_subset_right.trans Set.inter_subset_left
    have hE'_ne_top : volume E' ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (measure_mono hE'_sub)
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_ne_top
    have hE'_ne0 : volume E' ≠ 0 := by
      intro h0
      apply hE0
      have hsub : E ⊆ E' ∪ ({0} : Set ℝ) := by
        intro τ hτ
        rcases eq_or_lt_of_le hτ.1.1 with hτ0 | hτ_pos
        · exact Or.inr hτ0.symm
        · exact Or.inl ⟨⟨hτ_pos, hτ.1.2⟩, hτ⟩
      have hle : volume E ≤ volume E' + volume ({0} : Set ℝ) :=
        (measure_mono hsub).trans (measure_union_le E' {0})
      rw [h0, Real.volume_singleton, add_zero] at hle
      exact nonpos_iff_eq_zero.mp hle
    have hE'_toReal_pos : 0 < (volume E').toReal := ENNReal.toReal_pos hE'_ne0 hE'_ne_top
    have hint_pos : 0 < ∫ τ in E', Real.exp (-(1 - τ)) := by
      have hconst_int : IntegrableOn (fun _ : ℝ ↦ Real.exp (-1)) E' volume :=
        integrableOn_const hE'_ne_top
      have hexp_int : IntegrableOn (fun τ : ℝ ↦ Real.exp (-(1 - τ))) E' volume :=
        ((by fun_prop : Continuous fun τ : ℝ ↦ Real.exp (-(1 - τ))).integrableOn_Icc).mono_set
          hE'_sub
      have hle_int : ∫ _τ in E', Real.exp (-1) ≤ ∫ τ in E', Real.exp (-(1 - τ)) := by
        refine MeasureTheory.setIntegral_mono_on hconst_int hexp_int hE'_meas fun τ hτ ↦ ?_
        exact Real.exp_le_exp.mpr (by linarith [hτ.1.1])
      have hconst_val : (∫ _τ in E', Real.exp (-1)) = (volume E').toReal * Real.exp (-1) := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def]
      rw [hconst_val] at hle_int
      exact lt_of_lt_of_le (mul_pos hE'_toReal_pos (Real.exp_pos (-1))) hle_int
    have hy0_re_pos : 0 < (y 0).re := by
      have h1 := hmild_eq 1 ⟨by norm_num, le_rfl⟩
      rw [hy_per] at h1
      have hre := congrArg Complex.re h1
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero] at hre
      have hprod : (1 - Real.exp (-1)) * (y 0).re = ∫ τ in E', Real.exp (-(1 - τ)) := by
        linarith
      nlinarith
    have hE_empty : E = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun t ht ↦ ?_
      have hyt := hmild_eq t ht.1
      have hre := congrArg Complex.re hyt
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero] at hre
      have hint_nn : 0 ≤ ∫ τ in Ioc (0 : ℝ) t ∩ E, Real.exp (-(t - τ)) :=
        MeasureTheory.integral_nonneg fun τ ↦ (Real.exp_pos _).le
      have hyt_re_pos : 0 < (y t).re := by
        have hpos : 0 < Real.exp (-t) * (y 0).re := mul_pos (Real.exp_pos (-t)) hy0_re_pos
        linarith
      have hzero : y t = 0 := ht.2
      rw [hzero, Complex.zero_re] at hyt_re_pos
      exact lt_irrefl 0 hyt_re_pos
    rw [hE_empty, measure_empty] at hE0
    exact hE0 rfl

/-- Counterexample showing that Theorem 3.2 (Schauder fixed-point existence) fails without
continuity of $f$ even on $X = \mathbb{C}$ when all stated assumptions `(A1)`–`(A6)` and
`(A8)`–`(A10)` together with $0 < \beta C_2 < 1$ hold: with $\omega = 1$, $m = 1$,
$\tau_0 = 1/2$, $B_0 = 0$, $d_0 = 0$, $T(t) z = e^{-t} z$ ($M = 1$, $\gamma = -1$), $\rho = I$,
$R_\omega^{-1} = (1 - e^{-1})^{-1} I$, $g = 0$, $f(t, x, z) = \mathbf{1}_{\{0\}}(x)$, $\alpha = 1$,
and $\beta = 1/10$, we have $0 < \beta C_2 < 1$, yet no $(1, I)$-periodic mild solution exists. -/
theorem counterexample_thm2_discontinuous_f :
    ∃ (G : ImpulsiveGrid)
      (S : TauCeti.Semigroups.StronglyContinuousSemigroup ℂ)
      (B : Fin G.numImpulses → ℂ →L[ℂ] ℂ)
      (d : Fin G.numImpulses → ℂ)
      (ρ : ℂ ≃L[ℂ] ℂ)
      (Rinv : ℂ →L[ℝ] ℂ)
      (f : ℝ → ℂ → ℂ → ℂ)
      (g : ℝ → ℝ → ℂ → ℂ),
      G.omega = 1 ∧
      G.numImpulses = 1 ∧
      (∀ k : ℕ, G.seqTime (k + G.numImpulses) = G.seqTime k + G.omega) ∧
      S.IsComplexLinear ∧
      S.HasGrowthBound (-1) 1 ∧
      CommutesSemigroupImpulse G S B ∧
      CommutesSemigroupRho S ρ ∧
      CommutesImpulseRho G B ρ ∧
      (monodromyOp G S B ρ).comp Rinv = ContinuousLinearMap.id ℝ ℂ ∧
      Rinv.comp (monodromyOp G S B ρ) = ContinuousLinearMap.id ℝ ℂ ∧
      (∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, ∀ z : ℂ, g (t + 1) s (ρ z) = ρ (g t s z)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ z : ℂ,
        f (t + 1) (ρ z) (ρ (∫ s in (0 : ℝ)..(t + 1), g t s z)) =
          ρ (f t z (∫ s in (0 : ℝ)..t, g t s z))) ∧
      (∀ (y : PiecewiseContOn G ℂ) (t : ℝ), 0 ≤ t →
        ‖f t (y t) (∫ s in (0 : ℝ)..t, g t s (y t))‖ ≤ 1 + (1 / 10 : ℝ) * ‖y‖) ∧
      0 < (1 / 10 : ℝ) * boundC2 G B Rinv 1 (-1) ∧
      (1 / 10 : ℝ) * boundC2 G B Rinv 1 (-1) < 1 ∧
      ¬ ∃ y : ℝ → ℂ, IsSemilinearImpulsiveMildSol G S B d ρ f g y := by
  let f : ℝ → ℂ → ℂ → ℂ := fun _t x _z ↦ if x = 0 then (1 : ℂ) else 0
  let g : ℝ → ℝ → ℂ → ℂ := fun _t _s _y ↦ 0
  have hgrowth : ∀ (y : PiecewiseContOn oneImpulseGrid ℂ) (t : ℝ), 0 ≤ t →
      ‖f t (y t) (∫ s in (0 : ℝ)..t, g t s (y t))‖ ≤ 1 + (1 / 10 : ℝ) * ‖y‖ := by
    intro y t _
    have hnorm : ‖f t (y t) (∫ s in (0 : ℝ)..t, g t s (y t))‖ ≤ 1 := by
      dsimp only [f]
      split_ifs <;> norm_num
    have hnn : 0 ≤ (1 / 10 : ℝ) * ‖y‖ := mul_nonneg (by norm_num) (norm_nonneg y)
    linarith
  have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hC2_pos :
      0 < (1 / 10 : ℝ) * boundC2 oneImpulseGrid oneImpulseB expShiftOneRinv 1 (-1) := by
    rw [expShiftOne_boundC2]
    linarith
  have hC2_lt :
      (1 / 10 : ℝ) * boundC2 oneImpulseGrid oneImpulseB expShiftOneRinv 1 (-1) < 1 := by
    rw [expShiftOne_boundC2]
    linarith [Real.exp_pos (-1)]
  exact ⟨oneImpulseGrid, expShiftOneSemigroup, oneImpulseB, oneImpulseD,
    ContinuousLinearEquiv.refl ℂ ℂ, expShiftOneRinv, f, g, rfl, rfl,
    fun k ↦ oneImpulseGrid.seqTime_add_numImpulses Nat.zero_lt_one k,
    expShift_one_isComplexLinear, expShift_one_hasGrowthBound,
    (fun _ _ _ ↦ by simp [oneImpulseB]), expShiftOne_commutesSemigroupRho,
    (fun _ ↦ by simp [oneImpulseB]),
    expShiftOne_monodromy_right_inv, expShiftOne_monodromy_left_inv,
    fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, hgrowth,
    hC2_pos, hC2_lt, no_mildSol_discontinuous_f⟩

/-! ### 7. Peano Non-Uniqueness Without Local Lipschitzness of $g$ in Lemma 2.1 -/

/-- Counterexample showing that without local Lipschitz continuity of $g$ in $y$, Lemma 2.1 fails
even when $f$ is globally Lipschitz and both `(A5)` and the full-domain `(A6)` hold: on
$X = \mathbb{C}$ with $\omega = 1$, $\rho = I$, $f(t, x, z) = z$, and
$g(t, s, y) = 2 \sin(2 \pi s) \sqrt{\max\{\mathrm{Re}\, y, 0\}}$, the Peano solution
$y(t) = 0$ for $t \le 1$ and $y(t) = H(t)^2$ for $t > 1$ (with
$H(t) = \frac{t - 1}{2\pi} - \frac{\sin(2\pi t)}{4\pi^2}$) is a classical solution on
$[0, \infty)$ satisfying $y(1) = \rho(y(0))$ that is not $(1, I)$-periodic since
$y(2) = \frac{1}{4\pi^2} \neq 0 = \rho(y(1))$. -/
theorem counterexample_lem1_nonlip_g :
    ∃ (ρ : ℂ ≃L[ℂ] ℂ) (f : ℝ → ℂ → ℂ → ℂ) (g : ℝ → ℝ → ℂ → ℂ) (y : ℝ → ℂ),
      Continuous (fun p : ℝ × ℂ × ℂ ↦ f p.1 p.2.1 p.2.2) ∧
      (∀ t x₁ x₂ z₁ z₂, dist (f t x₁ z₁) (f t x₂ z₂) ≤ 1 * (dist x₁ x₂ + dist z₁ z₂)) ∧
      Continuous (fun p : ℝ × ℝ × ℂ ↦ g p.1 p.2.1 p.2.2) ∧
      (∀ t ≥ 0, ∀ z : ℂ,
        f (t + 1) (ρ z) (ρ (∫ s in (0 : ℝ)..(t + 1), g t s z)) =
          ρ (f t z (∫ s in (0 : ℝ)..t, g t s z))) ∧
      (∀ t ≥ 0, ∀ s : ℝ, ∀ z : ℂ, g (t + 1) s (ρ z) = ρ (g t s z)) ∧
      IsIntegroDiffOdeSol f g y ∧
      y 1 = ρ (y 0) ∧
      ¬ IsOmegaRhoPeriodic 1 ρ y := by
  let ρ : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.refl ℂ ℂ
  let f : ℝ → ℂ → ℂ → ℂ := fun _t _x z ↦ z
  let g : ℝ → ℝ → ℂ → ℂ := fun _t s y ↦
    ((Real.sin (2 * Real.pi * s) * (2 * Real.sqrt (max y.re 0)) : ℝ) : ℂ)
  let H : ℝ → ℝ := fun t ↦ (t - 1) / (2 * Real.pi) - Real.sin (2 * Real.pi * t) / (4 * Real.pi ^ 2)
  let y : ℝ → ℂ := fun t ↦ if t ≤ 1 then 0 else ((H t ^ 2 : ℝ) : ℂ)
  have hf_cont : Continuous (fun p : ℝ × ℂ × ℂ ↦ f p.1 p.2.1 p.2.2) := by
    dsimp only [f]
    fun_prop
  have hf_lip : ∀ t x₁ x₂ z₁ z₂, dist (f t x₁ z₁) (f t x₂ z₂) ≤ 1 * (dist x₁ x₂ + dist z₁ z₂) := by
    intro _ x₁ x₂ z₁ z₂
    dsimp only [f]
    linarith [dist_nonneg (x := x₁) (y := x₂)]
  have hg_cont : Continuous (fun p : ℝ × ℝ × ℂ ↦ g p.1 p.2.1 p.2.2) := by
    dsimp only [g]
    fun_prop
  have hsin_int : ∀ u : ℝ,
      (∫ s in (0 : ℝ)..u, Real.sin (2 * Real.pi * s)) =
        (1 - Real.cos (2 * Real.pi * u)) / (2 * Real.pi) := by
    intro u
    let F : ℝ → ℝ := fun s ↦ -Real.cos (2 * Real.pi * s) / (2 * Real.pi)
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) u, HasDerivAt F (Real.sin (2 * Real.pi * s)) s := by
      intro s _
      have hlin : HasDerivAt (fun r : ℝ ↦ 2 * Real.pi * r) (2 * Real.pi) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
      have hF : HasDerivAt F (-(-Real.sin (2 * Real.pi * s) * (2 * Real.pi)) / (2 * Real.pi)) s :=
        (hlin.cos.neg).div_const (2 * Real.pi)
      convert hF using 1
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi]
    have hint : IntervalIntegrable (fun s : ℝ ↦ Real.sin (2 * Real.pi * s)) volume 0 u :=
      (by fun_prop : Continuous fun s : ℝ ↦ Real.sin (2 * Real.pi * s)).intervalIntegrable 0 u
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [F, mul_zero, Real.cos_zero]
    ring
  have hg_int : ∀ t u : ℝ, ∀ z : ℂ,
      (∫ s in (0 : ℝ)..u, g t s z) =
        (((1 - Real.cos (2 * Real.pi * u)) / (2 * Real.pi) *
          (2 * Real.sqrt (max z.re 0)) : ℝ) : ℂ) := by
    intro t u z
    dsimp only [g]
    rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_mul_const, hsin_int u]
  have hA5 : ∀ t ≥ 0, ∀ z : ℂ,
      f (t + 1) (ρ z) (ρ (∫ s in (0 : ℝ)..(t + 1), g t s z)) =
        ρ (f t z (∫ s in (0 : ℝ)..t, g t s z)) := by
    intro t _ z
    simp only [f, ρ, ContinuousLinearEquiv.refl_apply, hg_int]
    rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring, Real.cos_add_two_pi]
  have hH_deriv : ∀ t : ℝ, HasDerivAt H ((1 - Real.cos (2 * Real.pi * t)) / (2 * Real.pi)) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ ↦ (u - 1) / (2 * Real.pi)) (1 / (2 * Real.pi)) t :=
      ((hasDerivAt_id t).sub_const 1).div_const (2 * Real.pi)
    have hlin : HasDerivAt (fun u : ℝ ↦ 2 * Real.pi * u) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.sin (2 * Real.pi * u) / (4 * Real.pi ^ 2))
        (Real.cos (2 * Real.pi * t) * (2 * Real.pi) / (4 * Real.pi ^ 2)) t :=
      (hlin.sin).div_const (4 * Real.pi ^ 2)
    convert h1.sub h2 using 1
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    ring
  have hH_bounds : ∀ t : ℝ, 1 ≤ t → 0 ≤ H t ∧ H t ≤ (t - 1) / Real.pi := by
    intro t ht
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsin_eq : Real.sin (2 * Real.pi * t) = Real.sin (2 * Real.pi * (t - 1)) := by
      rw [show 2 * Real.pi * t = 2 * Real.pi * (t - 1) + 2 * Real.pi by ring, Real.sin_add_two_pi]
    have hu_nn : 0 ≤ 2 * Real.pi * (t - 1) := mul_nonneg (by positivity) (sub_nonneg.mpr ht)
    have habs : |Real.sin (2 * Real.pi * t)| ≤ 2 * Real.pi * (t - 1) := by
      rw [hsin_eq]
      simpa [abs_of_nonneg hu_nn] using Real.abs_sin_le_abs (x := 2 * Real.pi * (t - 1))
    have hle1 : Real.sin (2 * Real.pi * t) ≤ 2 * Real.pi * (t - 1) := (abs_le.mp habs).2
    have hle2 : -(2 * Real.pi * (t - 1)) ≤ Real.sin (2 * Real.pi * t) := (abs_le.mp habs).1
    have h4pi : 0 < 4 * Real.pi ^ 2 := by positivity
    have h1 : Real.sin (2 * Real.pi * t) / (4 * Real.pi ^ 2) ≤ (t - 1) / (2 * Real.pi) := by
      rw [div_le_div_iff₀ h4pi (by positivity : 0 < 2 * Real.pi)]
      nlinarith
    have h2 : -((t - 1) / (2 * Real.pi)) ≤ Real.sin (2 * Real.pi * t) / (4 * Real.pi ^ 2) := by
      rw [← neg_div, div_le_div_iff₀ (by positivity : 0 < 2 * Real.pi) h4pi]
      nlinarith
    have hsum : (t - 1) / (2 * Real.pi) + (t - 1) / (2 * Real.pi) = (t - 1) / Real.pi := by ring
    exact ⟨by dsimp only [H]; linarith, by dsimp only [H]; linarith⟩
  have hode : IsIntegroDiffOdeSol f g y := by
    intro t _
    suffices h : HasDerivAt y (f t (y t) (∫ s in (0 : ℝ)..t, g t s (y t))) t from
      h.hasDerivWithinAt
    dsimp only [f]
    rw [hg_int t t (y t)]
    rcases lt_trichotomy t 1 with ht_lt | rfl | ht_gt
    · have hy0 : y t = 0 := by simp [y, ht_lt.le]
      rw [hy0]
      have hrhs : (((1 - Real.cos (2 * Real.pi * t)) / (2 * Real.pi) *
          (2 * Real.sqrt (max (0 : ℂ).re 0)) : ℝ) : ℂ) = 0 := by simp
      rw [hrhs]
      refine (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds ht_lt] with u hu
      simp [y, hu.le]
    · have hrhs : (((1 - Real.cos (2 * Real.pi * 1)) / (2 * Real.pi) *
          (2 * Real.sqrt (max (y 1).re 0)) : ℝ) : ℂ) = 0 := by simp [y]
      rw [hrhs, hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro c hc
      have hδ : 0 < c * Real.pi ^ 2 := mul_pos hc (pow_pos Real.pi_pos 2)
      filter_upwards [Metric.ball_mem_nhds (1 : ℝ) hδ] with u hu
      have hdist : |u - 1| < c * Real.pi ^ 2 := by
        simpa [Metric.mem_ball, Real.dist_eq] using hu
      simp only [y, le_refl, ↓reduceIte, sub_zero, smul_zero]
      split_ifs with hu1
      · rw [norm_zero]
        exact mul_nonneg hc.le (norm_nonneg _)
      · push Not at hu1
        have hH := hH_bounds u hu1.le
        have hnorm_y : ‖((H u ^ 2 : ℝ) : ℂ)‖ = H u ^ 2 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hnorm_u : ‖u - 1‖ = u - 1 := by
          rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hu1)]
        rw [hnorm_y, hnorm_u]
        have hsq : H u ^ 2 ≤ ((u - 1) / Real.pi) ^ 2 := by nlinarith [hH.1, hH.2]
        have hlt : u - 1 < c * Real.pi ^ 2 := by
          rwa [abs_of_pos (sub_pos.mpr hu1)] at hdist
        have hdiv : ((u - 1) / Real.pi) ^ 2 ≤ c * (u - 1) := by
          rw [div_pow, div_le_iff₀ (pow_pos Real.pi_pos 2)]
          nlinarith [sub_pos.mpr hu1]
        exact hsq.trans hdiv
    · have hHnn : 0 ≤ H t := (hH_bounds t ht_gt.le).1
      have hyt : y t = ((H t ^ 2 : ℝ) : ℂ) := by simp [y, not_le_of_gt ht_gt]
      have hsqrt : Real.sqrt (max (y t).re 0) = H t := by
        rw [hyt, Complex.ofReal_re, max_eq_left (sq_nonneg _), Real.sqrt_sq hHnn]
      rw [hsqrt]
      have hsq_deriv : HasDerivAt (fun u : ℝ ↦ H u ^ 2)
          ((1 - Real.cos (2 * Real.pi * t)) / (2 * Real.pi) * (2 * H t)) t := by
        convert (hH_deriv t).pow 2 using 1
        ring
      refine hsq_deriv.ofReal_comp.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht_gt] with u hu
      simp [y, not_le_of_gt hu]
  have hnotper : ¬ IsOmegaRhoPeriodic 1 ρ y := by
    intro hper
    have h1 := hper 1 (by norm_num)
    have h2 : H (1 + 1) = 1 / (2 * Real.pi) := by
      dsimp only [H]
      rw [show 2 * Real.pi * (1 + 1) = 2 * Real.pi + 2 * Real.pi by ring,
        Real.sin_add_two_pi, Real.sin_two_pi]
      ring
    simp only [y, ρ, ContinuousLinearEquiv.refl_apply, show ¬ (1 + 1 : ℝ) ≤ 1 by norm_num,
      le_refl, ↓reduceIte, h2, Complex.ofReal_eq_zero, sq_eq_zero_iff] at h1
    exact (div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)) h1
  exact ⟨ρ, f, g, y, hf_cont, hf_lip, hg_cont, hA5, fun _ _ _ _ ↦ rfl, hode,
    by simp [y, ρ], hnotper⟩

end Papers.arxiv_2203_05110

end
