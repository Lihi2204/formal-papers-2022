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
public import Papers.arxiv_2203_05110.NonlinearExistence
public import TauCeti.Analysis.Semigroups.Generator.ComplexLinear

import Papers.arxiv_2203_05110.GreenRepresentation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Semigroups.ExponentialShift
import TauCeti.Analysis.Semigroups.Identity

/-!
# Intended-Domain Non-Vacuity Witnesses and Source Discrepancy Counterexamples

This module establishes two concrete verification results on $X = \mathbb{C}$ under standard Lean
axioms:
1. **Intended-domain non-vacuity witnesses**: an explicit non-degenerate $(\omega, \rho)$-periodic
   impulsive integro-differential system with period $\omega = 1$, single impulse time
   $\tau_0 = 1/2$, contraction semigroup $T(t)z = e^{-t}z$ (growth bound $M = 1$, $\gamma = -1$),
   nonzero impulse operator $B_0 = \frac{1}{4}I$, nonzero jump $d_0 = 1$, anti-periodic
   isomorphism $\rho = -I$, explicit bounded two-sided monodromy inverse
   $R_\omega^{-1} = -(1 + \frac{5}{4}e^{-1})^{-1}I$, and nonlinear Volterra terms
   $f(t, x, z) = \frac{1}{10}(x + (1 + \|z\|)^{-1}z)$ and
   $g(t, s, y) = \frac{1}{10}\sin(2\pi s)y$, satisfying all standing assumptions including `(A5)`
   and `(A6)` as well as the Banach contraction bound $0 < L C_2 < 1$ ($L = 11/100$) and the
   Schauder sublinear growth bound $0 < \beta C_2 < 1$ ($\beta = 11/100$). End-to-end certificates
   directly instantiate the linear, contraction, and Schauder existence theorems.
2. **Formalization-note counterexamples**:
   - `counterexample_est2_neg_gamma`: demonstrates that when $\gamma < 0$ ($\gamma = -10$), the
     factor $e^{\gamma \omega}$ in Lemma 2.7 must be replaced by
     $\max\{e^{\gamma \omega}, 1\}$.
   - `counterexample_est1_sum_range`: demonstrates that the impulse sum in Lemmas 2.5 and 2.6
     must range over all $i \in \{1, \dots, m\}$ rather than
     $1 < i < m$.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators NNReal

namespace Papers.arxiv_2203_05110

/-! ### 1. Helper Constructions on $\mathbb{C}$ -/

/-- Complex continuous linear equivalence given by multiplication by a nonzero complex scalar. -/
private def smulCLE (z : ℂ) (hz : z ≠ 0) : ℂ ≃L[ℂ] ℂ where
  toFun w := z * w
  map_add' w₁ w₂ := mul_add z w₁ w₂
  map_smul' a w := by simp [smul_eq_mul, mul_left_comm]
  invFun w := z⁻¹ * w
  left_inv w := by simp [hz]
  right_inv w := by simp [hz]
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

private lemma smulCLE_toCLM_real (c : ℝ) (hc : (c : ℂ) ≠ 0) :
    (smulCLE (c : ℂ) hc).toContinuousLinearMap.restrictScalars ℝ =
      c • ContinuousLinearMap.id ℝ ℂ := by
  ext w
  simp [smulCLE, Complex.real_smul]

private lemma norm_real_smul_id (c : ℝ) :
    ‖c • ContinuousLinearMap.id ℝ ℂ‖ = |c| := by
  rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]

private lemma expShift_id_realOperator (γ t : ℝ) :
    ((TauCeti.Semigroups.StronglyContinuousSemigroup.id ℂ).expShift (-γ)).realOperator t =
      (if 0 ≤ t then Real.exp (γ * t) else 1) • ContinuousLinearMap.id ℝ ℂ := by
  split_ifs with ht
  · rw [TauCeti.Semigroups.StronglyContinuousSemigroup.expShift_realOperator_of_nonneg _ _ t ht,
      TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def,
      TauCeti.Semigroups.StronglyContinuousSemigroup.id_apply]
    congr 2
    ring
  · push Not at ht
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_of_nonpos _ ht.le, one_smul]

private lemma expShift_id_isComplexLinear (γ : ℝ) :
    ((TauCeti.Semigroups.StronglyContinuousSemigroup.id ℂ).expShift (-γ)).IsComplexLinear := by
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.isComplexLinear_iff]
  intro t z x
  simp only [TauCeti.Semigroups.StronglyContinuousSemigroup.expShift_apply_apply,
    TauCeti.Semigroups.StronglyContinuousSemigroup.id_apply_apply]
  exact smul_comm _ _ _

private lemma expShift_id_hasGrowthBound (γ : ℝ) :
    ((TauCeti.Semigroups.StronglyContinuousSemigroup.id ℂ).expShift (-γ)).HasGrowthBound γ 1 := by
  have hb :=
    (TauCeti.Semigroups.StronglyContinuousSemigroup.id_hasGrowthBound (X := ℂ)).expShift
      (lambda := -γ)
  simpa using hb

private lemma impulseProd_of_finRange_singleton {G : ImpulsiveGrid}
    (i₀ : Fin G.numImpulses) (hfr : List.finRange G.numImpulses = [i₀])
    (B : Fin G.numImpulses → ℂ →L[ℂ] ℂ) (P : Fin G.numImpulses → Prop) [DecidablePred P] :
    impulseProd G B P =
      if P i₀ then ContinuousLinearMap.id ℝ ℂ + (B i₀).restrictScalars ℝ
      else ContinuousLinearMap.id ℝ ℂ := by
  rw [impulseProd_def, hfr]
  by_cases hP : P i₀
  · simp [hP]
  · simp [hP]

private lemma impulseProdBound_of_univ_singleton {G : ImpulsiveGrid}
    (i₀ : Fin G.numImpulses) (huniv : (Finset.univ : Finset (Fin G.numImpulses)) = {i₀})
    (B : Fin G.numImpulses → ℂ →L[ℂ] ℂ) :
    impulseProdBound G B =
      max ‖ContinuousLinearMap.id ℝ ℂ + (B i₀).restrictScalars ℝ‖ 1 := by
  rw [impulseProdBound_def, huniv, Finset.prod_singleton]

private lemma norm_radialShrink_sub_le (z₁ z₂ : ℂ) :
    ‖((1 + ‖z₁‖ : ℝ)⁻¹ : ℝ) • z₁ - ((1 + ‖z₂‖ : ℝ)⁻¹ : ℝ) • z₂‖ ≤ ‖z₁ - z₂‖ := by
  set a := ‖z₁‖
  set b := ‖z₂‖
  set d := ‖z₁ - z₂‖
  set u := ((1 + a)⁻¹ : ℝ) • z₁
  set v := ((1 + b)⁻¹ : ℝ) • z₂
  have ha : 0 ≤ a := norm_nonneg z₁
  have hb : 0 ≤ b := norm_nonneg z₂
  have hd : 0 ≤ d := norm_nonneg (z₁ - z₂)
  have ha1 : 0 < 1 + a := by linarith
  have hb1 : 0 < 1 + b := by linarith
  have hu_norm : ‖u‖ = (1 + a)⁻¹ * a := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha1.le)]
  have hv_norm : ‖v‖ = (1 + b)⁻¹ * b := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb1.le)]
  have huv_inner : inner ℝ u v = (1 + a)⁻¹ * (1 + b)⁻¹ * inner ℝ z₁ z₂ := by
    simp only [u, v, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    ring
  have hd_sq : d ^ 2 = a ^ 2 - 2 * inner ℝ z₁ z₂ + b ^ 2 := norm_sub_sq_real z₁ z₂
  have huv_sq : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * inner ℝ u v + ‖v‖ ^ 2 := norm_sub_sq_real u v
  have hscaled :
      (1 + a) ^ 2 * (1 + b) ^ 2 * ‖u - v‖ ^ 2 =
        d ^ 2 * (1 + a) * (1 + b) - (a - b) ^ 2 * (a + b + a * b) := by
    rw [huv_sq, hu_norm, hv_norm, huv_inner]
    have hinner : 2 * inner ℝ z₁ z₂ = a ^ 2 + b ^ 2 - d ^ 2 := by linarith
    have hne_a : 1 + a ≠ 0 := ha1.ne'
    have hne_b : 1 + b ≠ 0 := hb1.ne'
    calc
      (1 + a) ^ 2 * (1 + b) ^ 2 *
          (((1 + a)⁻¹ * a) ^ 2 - 2 * ((1 + a)⁻¹ * (1 + b)⁻¹ * inner ℝ z₁ z₂) +
            ((1 + b)⁻¹ * b) ^ 2)
        = a ^ 2 * (1 + b) ^ 2 - (1 + a) * (1 + b) * (2 * inner ℝ z₁ z₂) +
            b ^ 2 * (1 + a) ^ 2 := by
          field_simp
      _ = a ^ 2 * (1 + b) ^ 2 - (1 + a) * (1 + b) * (a ^ 2 + b ^ 2 - d ^ 2) +
            b ^ 2 * (1 + a) ^ 2 := by
          rw [hinner]
      _ = d ^ 2 * (1 + a) * (1 + b) - (a - b) ^ 2 * (a + b + a * b) := by
          ring
  have hnonneg_sub : 0 ≤ (a - b) ^ 2 * (a + b + a * b) := by positivity
  have hle1 : d ^ 2 * (1 + a) * (1 + b) ≤ (1 + a) ^ 2 * (1 + b) ^ 2 * d ^ 2 := by
    have h1a : 1 + a ≤ (1 + a) ^ 2 := by nlinarith
    have h1b : 1 + b ≤ (1 + b) ^ 2 := by nlinarith
    have hd2 : 0 ≤ d ^ 2 := sq_nonneg d
    calc
      d ^ 2 * (1 + a) * (1 + b)
        ≤ d ^ 2 * (1 + a) ^ 2 * (1 + b) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1a hd2) hb1.le
      _ ≤ d ^ 2 * (1 + a) ^ 2 * (1 + b) ^ 2 :=
          mul_le_mul_of_nonneg_left h1b (mul_nonneg hd2 (sq_nonneg _))
      _ = (1 + a) ^ 2 * (1 + b) ^ 2 * d ^ 2 := by ring
  have hpos_den : 0 < (1 + a) ^ 2 * (1 + b) ^ 2 := by positivity
  have hsq_le : ‖u - v‖ ^ 2 ≤ d ^ 2 :=
    le_of_mul_le_mul_left (by linarith) hpos_den
  nlinarith [norm_nonneg (u - v)]

/-! ### 2. Concrete Intended-Domain Non-Vacuity Witness on $X = \mathbb{C}$ -/

/-- Concrete periodic impulsive grid with period $\omega = 1$ and single impulse time
$\tau_0 = 1/2$. -/
def exampleGrid : ImpulsiveGrid where
  omega := 1
  omega_pos := zero_lt_one
  numImpulses := 1
  tau := fun _ ↦ 1 / 2
  tau_strictMono := fun a b hab ↦ absurd hab (by omega)
  tau_pos := fun _ ↦ by norm_num
  tau_lt_omega := fun _ ↦ by norm_num

/-- Concrete complex-linear $C_0$-semigroup $T(t)z = e^{-t}z$ on $\mathbb{C}$. -/
def exampleSemigroup : TauCeti.Semigroups.StronglyContinuousSemigroup ℂ :=
  (TauCeti.Semigroups.StronglyContinuousSemigroup.id ℂ).expShift 1

/-- Nonzero impulsive operator $B_0 = \frac{1}{4} I$ on $\mathbb{C}$. -/
def exampleB : Fin exampleGrid.numImpulses → ℂ →L[ℂ] ℂ :=
  fun _ ↦ (1 / 4 : ℂ) • ContinuousLinearMap.id ℂ ℂ

/-- Nonzero impulsive jump $d_0 = 1 \in \mathbb{C}$. -/
def exampleD : Fin exampleGrid.numImpulses → ℂ :=
  fun _ ↦ 1

/-- Anti-periodicity isomorphism $\rho = -\mathrm{id} \neq \mathrm{id}$ on $\mathbb{C}$. -/
def exampleRho : ℂ ≃L[ℂ] ℂ :=
  ContinuousLinearEquiv.neg ℂ

/-- Explicit bounded two-sided inverse
$R_\omega^{-1} = -(1 + \frac{5}{4} e^{-1})^{-1} I$ of the monodromy operator on $\mathbb{C}$. -/
def exampleRinv : ℂ →L[ℝ] ℂ :=
  (-(1 + (5 / 4 : ℝ) * Real.exp (-1)))⁻¹ • ContinuousLinearMap.id ℝ ℂ

/-- Concrete nonlinear forcing $f(t, x, z) = \frac{1}{10}(x + (1 + \|z\|)^{-1}z)$ on
$\mathbb{C}$. -/
def exampleF (_t : ℝ) (x z : ℂ) : ℂ :=
  (1 / 10 : ℂ) • (x + ((1 + ‖z‖ : ℝ)⁻¹ : ℝ) • z)

/-- Concrete Volterra kernel $g(t, s, y) = \frac{1}{10} \sin(2\pi s) y$ on $\mathbb{C}$. -/
def exampleG (_t s : ℝ) (y : ℂ) : ℂ :=
  (1 / 10 : ℂ) • ((Real.sin (2 * Real.pi * s) : ℝ) • y)

lemma exampleSemigroup_isComplexLinear : exampleSemigroup.IsComplexLinear := by
  simpa [exampleSemigroup] using expShift_id_isComplexLinear (-1)

lemma exampleSemigroup_hasGrowthBound : exampleSemigroup.HasGrowthBound (-1) 1 := by
  simpa [exampleSemigroup] using expShift_id_hasGrowthBound (-1)

lemma exampleSemigroup_realOperator_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    exampleSemigroup.realOperator t = Real.exp (-t) • ContinuousLinearMap.id ℝ ℂ := by
  have h := expShift_id_realOperator (-1) t
  simp only [neg_neg, ht, ↓reduceIte, neg_one_mul] at h
  exact h

lemma exampleSemigroup_comm_exampleB (i : Fin exampleGrid.numImpulses) (t : ℝ) :
    (exampleSemigroup.realOperator t).comp ((exampleB i).restrictScalars ℝ) =
      ((exampleB i).restrictScalars ℝ).comp (exampleSemigroup.realOperator t) := by
  ext
  have h := expShift_id_realOperator (-1) t
  simp only [neg_neg, neg_one_mul] at h
  rw [exampleSemigroup, h]
  split_ifs <;> simp

lemma exampleRho_ne_refl : exampleRho ≠ ContinuousLinearEquiv.refl ℂ ℂ := by
  intro h
  have h1 := congrArg (fun e : ℂ ≃L[ℂ] ℂ ↦ e 1) h
  norm_num [exampleRho] at h1

lemma exampleRho_comm_semigroup (t : ℝ) :
    (exampleRho.toContinuousLinearMap.restrictScalars ℝ).comp (exampleSemigroup.realOperator t) =
      (exampleSemigroup.realOperator t).comp
        (exampleRho.toContinuousLinearMap.restrictScalars ℝ) := by
  ext
  simp [exampleRho]

lemma exampleRho_comm_exampleB (i : Fin exampleGrid.numImpulses) :
    exampleRho.toContinuousLinearMap.comp (exampleB i) =
      (exampleB i).comp exampleRho.toContinuousLinearMap := by
  ext
  simp [exampleRho, exampleB]

lemma impulseProd_example_univ :
    impulseProd exampleGrid exampleB (fun _ ↦ True) =
      (5 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℂ := by
  have hfr : List.finRange exampleGrid.numImpulses = [⟨0, Nat.zero_lt_one⟩] := rfl
  rw [impulseProd_of_finRange_singleton ⟨0, Nat.zero_lt_one⟩ hfr exampleB]
  simp only [↓reduceIte]
  ext z
  simp [exampleB, Complex.real_smul]
  ring

lemma impulseProdBound_example : impulseProdBound exampleGrid exampleB = 5 / 4 := by
  have huniv :
      (Finset.univ : Finset (Fin exampleGrid.numImpulses)) = {⟨0, Nat.zero_lt_one⟩} := rfl
  have hid :
      ContinuousLinearMap.id ℝ ℂ +
          (exampleB ⟨0, Nat.zero_lt_one⟩).restrictScalars ℝ =
        (5 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℂ := by
    ext z
    simp [exampleB, Complex.real_smul]
    ring
  rw [impulseProdBound_of_univ_singleton ⟨0, Nat.zero_lt_one⟩ huniv exampleB, hid,
    norm_real_smul_id, abs_of_pos (by norm_num)]
  exact max_eq_left (by norm_num)

lemma monodromyOp_example :
    monodromyOp exampleGrid exampleSemigroup exampleB exampleRho =
      (-(1 + (5 / 4 : ℝ) * Real.exp (-1))) • ContinuousLinearMap.id ℝ ℂ := by
  have hω : exampleGrid.omega = 1 := rfl
  rw [monodromyOp_def, hω, exampleSemigroup_realOperator_of_nonneg zero_le_one,
    impulseProd_example_univ]
  ext z
  simp [exampleRho, Complex.real_smul]
  ring

lemma monodromyOp_example_leftInv :
    exampleRinv.comp (monodromyOp exampleGrid exampleSemigroup exampleB exampleRho) =
      ContinuousLinearMap.id ℝ ℂ := by
  rw [monodromyOp_example, exampleRinv]
  have hne : -(1 + (5 / 4 : ℝ) * Real.exp (-1)) ≠ 0 := by
    have hexp : 0 < Real.exp (-1) := Real.exp_pos _
    linarith
  ext z
  rw [ContinuousLinearMap.comp_apply, smul_apply, smul_apply, ContinuousLinearMap.id_apply,
    smul_smul, inv_mul_cancel₀ hne, one_smul]

lemma monodromyOp_example_rightInv :
    (monodromyOp exampleGrid exampleSemigroup exampleB exampleRho).comp exampleRinv =
      ContinuousLinearMap.id ℝ ℂ := by
  rw [monodromyOp_example, exampleRinv]
  have hne : -(1 + (5 / 4 : ℝ) * Real.exp (-1)) ≠ 0 := by
    have hexp : 0 < Real.exp (-1) := Real.exp_pos _
    linarith
  ext z
  rw [ContinuousLinearMap.comp_apply, smul_apply, smul_apply, ContinuousLinearMap.id_apply,
    smul_smul, mul_inv_cancel₀ hne, one_smul]

lemma monodromyOp_example_injective :
    Function.Injective (monodromyOp exampleGrid exampleSemigroup exampleB exampleRho) := by
  intro x y hxy
  have h := congrArg exampleRinv hxy
  have hl := DFunLike.congr_fun monodromyOp_example_leftInv x
  have hr := DFunLike.congr_fun monodromyOp_example_leftInv y
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hl hr
  rw [← hl, ← hr, h]

lemma exampleRinv_comm_semigroup (t : ℝ) :
    exampleRinv.comp (exampleSemigroup.realOperator t) =
      (exampleSemigroup.realOperator t).comp exampleRinv := by
  ext
  simp [exampleRinv]

lemma norm_exampleRinv :
    ‖exampleRinv‖ = (1 + (5 / 4 : ℝ) * Real.exp (-1))⁻¹ := by
  have hpos : 0 < 1 + (5 / 4 : ℝ) * Real.exp (-1) := by
    have := Real.exp_pos (-1)
    linarith
  rw [exampleRinv, norm_real_smul_id, abs_inv, abs_neg, abs_of_pos hpos]

lemma exampleG_ne_zero : exampleG 0 (1 / 4) 1 ≠ 0 := by
  have harg : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
  simp only [exampleG, harg, Real.sin_pi_div_two, one_smul, smul_eq_mul, mul_one]
  norm_num

lemma exampleF_equivariant_period (t : ℝ) (y : ℂ) :
    exampleF (t + exampleGrid.omega) (exampleRho y)
        (exampleRho (∫ s in (0 : ℝ)..(t + exampleGrid.omega), exampleG t s y)) =
      exampleRho (exampleF t y (∫ s in (0 : ℝ)..t, exampleG t s y)) := by
  have hcont : Continuous (fun s : ℝ ↦ exampleG t s y) := by
    unfold exampleG
    fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable 0 t) (hcont.intervalIntegrable t (t + exampleGrid.omega))
  have htail : ∫ s in t..(t + exampleGrid.omega), exampleG t s y = 0 := by
    have hω : exampleGrid.omega = 1 := rfl
    rw [hω]
    let F : ℝ → ℂ := fun s ↦
      (-(Real.cos (2 * Real.pi * s) / (2 * Real.pi)) : ℝ) • ((1 / 10 : ℂ) • y)
    have hderiv : ∀ s ∈ uIcc t (t + 1), HasDerivAt F (exampleG t s y) s := by
      intro s _
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
      have hlin : HasDerivAt (fun u : ℝ ↦ 2 * Real.pi * u) (2 * Real.pi) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
      have hcos : HasDerivAt (fun u : ℝ ↦ Real.cos (2 * Real.pi * u))
          (-Real.sin (2 * Real.pi * s) * (2 * Real.pi)) s :=
        (Real.hasDerivAt_cos (2 * Real.pi * s)).comp s hlin
      have hscalar : HasDerivAt (fun u : ℝ ↦ -(Real.cos (2 * Real.pi * u) / (2 * Real.pi)))
          (Real.sin (2 * Real.pi * s)) s := by
        have h1 := (hcos.div_const (2 * Real.pi)).neg
        convert h1 using 1
        field_simp [h2pi]
      have hF := hscalar.smul_const ((1 / 10 : ℂ) • y)
      convert hF using 1
      simp only [exampleG, smul_comm (1 / 10 : ℂ) (Real.sin (2 * Real.pi * s)) y]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable t (t + 1))
    rw [hftc]
    have hcos_per : Real.cos (2 * Real.pi * (t + 1)) = Real.cos (2 * Real.pi * t) := by
      rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring,
        Real.cos_add_two_pi]
    simp only [F, hcos_per, sub_self]
  have hint_eq :
      (∫ s in (0 : ℝ)..(t + exampleGrid.omega), exampleG t s y) =
        ∫ s in (0 : ℝ)..t, exampleG t s y := by
    rw [← hsplit, htail, add_zero]
  rw [hint_eq]
  set I := ∫ s in (0 : ℝ)..t, exampleG t s y
  simp [exampleF, exampleRho]
  ring

lemma exampleG_equivariant (t s : ℝ) (y : ℂ) :
    exampleG (t + exampleGrid.omega) s (exampleRho y) = exampleRho (exampleG t s y) := by
  simp [exampleG, exampleRho]

lemma exampleF_lipschitz (t : ℝ) (x₁ x₂ z₁ z₂ : ℂ) :
    ‖exampleF t x₁ z₁ - exampleF t x₂ z₂‖ ≤ (1 / 10 : ℝ) * (‖x₁ - x₂‖ + ‖z₁ - z₂‖) := by
  have hrew :
      exampleF t x₁ z₁ - exampleF t x₂ z₂ =
        (1 / 10 : ℂ) • ((x₁ - x₂) +
          (((1 + ‖z₁‖ : ℝ)⁻¹ : ℝ) • z₁ - ((1 + ‖z₂‖ : ℝ)⁻¹ : ℝ) • z₂)) := by
    simp only [exampleF]
    module
  rw [hrew, norm_smul]
  have h10 : ‖(1 / 10 : ℂ)‖ = (1 / 10 : ℝ) := by
    norm_num [Complex.norm_div]
  rw [h10]
  gcongr
  exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_radialShrink_sub_le z₁ z₂))

lemma exampleG_lipschitz (t s : ℝ) (y₁ y₂ : ℂ) :
    ‖exampleG t s y₁ - exampleG t s y₂‖ ≤ (1 / 10 : ℝ) * ‖y₁ - y₂‖ := by
  have hrew :
      exampleG t s y₁ - exampleG t s y₂ =
        (1 / 10 : ℂ) • ((Real.sin (2 * Real.pi * s) : ℝ) • (y₁ - y₂)) := by
    simp only [exampleG]
    module
  rw [hrew, norm_smul, norm_smul, Real.norm_eq_abs]
  have h10 : ‖(1 / 10 : ℂ)‖ = (1 / 10 : ℝ) := by norm_num [Complex.norm_div]
  rw [h10]
  have hsin : |Real.sin (2 * Real.pi * s)| ≤ 1 := Real.abs_sin_le_one _
  nlinarith [norm_nonneg (y₁ - y₂)]

lemma exampleF_sublinear_on_period (y : PiecewiseContOn exampleGrid ℂ)
    {t : ℝ} (ht : t ∈ Icc 0 exampleGrid.omega) :
    ‖exampleF t (y t) (∫ s in (0 : ℝ)..t, exampleG t s (y t))‖ ≤ (11 / 100 : ℝ) * ‖y‖ := by
  have hF0 : exampleF t 0 0 = 0 := by simp [exampleF]
  have hF := exampleF_lipschitz t (y t) 0 (∫ s in (0 : ℝ)..t, exampleG t s (y t)) 0
  rw [hF0, sub_zero, sub_zero, sub_zero] at hF
  have hyt : ‖y t‖ ≤ ‖y‖ := y.norm_apply_le ht
  have hG_bound : ∀ s ∈ uIoc 0 t, ‖exampleG t s (y t)‖ ≤ (1 / 10 : ℝ) * ‖y‖ := by
    intro s _
    have hG0 : exampleG t s 0 = 0 := by simp [exampleG]
    have hG := exampleG_lipschitz t s (y t) 0
    rw [hG0, sub_zero, sub_zero] at hG
    linarith
  have hint_le : ‖∫ s in (0 : ℝ)..t, exampleG t s (y t)‖ ≤ (1 / 10 : ℝ) * ‖y‖ := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hG_bound
    rw [sub_zero, abs_of_nonneg ht.1] at h1
    have ht1 : t ≤ 1 := ht.2
    have hy_nn : 0 ≤ ‖y‖ := norm_nonneg y
    nlinarith
  linarith

lemma boundC2_example_bounds :
    0 < boundC2 exampleGrid exampleB exampleRinv 1 (-1) ∧
      boundC2 exampleGrid exampleB exampleRinv 1 (-1) < 3 := by
  rw [boundC2_def]
  simp only [ne_eq, neg_eq_zero, one_ne_zero, not_false_eq_true, ↓reduceIte,
    impulseProdBound_example, norm_exampleRinv]
  have hω : exampleGrid.omega = 1 := rfl
  rw [hω, neg_one_mul]
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hexp_lt_one : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  rw [max_eq_right hexp_lt_one.le]
  have hden_gt : 1 < 1 + (5 / 4 : ℝ) * Real.exp (-1) := by linarith
  have hinv_pos : 0 < (1 + (5 / 4 : ℝ) * Real.exp (-1))⁻¹ := inv_pos.mpr (by linarith)
  have hinv_lt : (1 + (5 / 4 : ℝ) * Real.exp (-1))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hden_gt
  have hquot : (Real.exp (-1) - 1) / (-1 : ℝ) = 1 - Real.exp (-1) := by ring
  rw [hquot]
  constructor <;> nlinarith

lemma example_contraction_and_schauder_cond :
    (0 < (11 / 100 : ℝ) * boundC2 exampleGrid exampleB exampleRinv 1 (-1) ∧
      (11 / 100 : ℝ) * boundC2 exampleGrid exampleB exampleRinv 1 (-1) < 1) ∧
    (0 < (1 / 10 : ℝ) * boundC2 exampleGrid exampleB exampleRinv 1 (-1) ∧
      (1 / 10 : ℝ) * boundC2 exampleGrid exampleB exampleRinv 1 (-1) < 1) := by
  obtain ⟨hpos, hlt⟩ := boundC2_example_bounds
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Combined intended-domain non-vacuity certificate for the concrete system on $X = \mathbb{C}$. -/
theorem exampleSystem_intended_domain_nonvacuous :
    exampleSemigroup.IsComplexLinear ∧
    exampleSemigroup.HasGrowthBound (-1) 1 ∧
    (∀ (i : Fin exampleGrid.numImpulses) (t : ℝ),
      (exampleSemigroup.realOperator t).comp ((exampleB i).restrictScalars ℝ) =
        ((exampleB i).restrictScalars ℝ).comp (exampleSemigroup.realOperator t)) ∧
    (∀ k : ℕ, exampleGrid.seqTime (k + exampleGrid.numImpulses) =
      exampleGrid.seqTime k + exampleGrid.omega) ∧
    exampleRho ≠ ContinuousLinearEquiv.refl ℂ ℂ ∧
    (monodromyOp exampleGrid exampleSemigroup exampleB exampleRho).comp exampleRinv =
      ContinuousLinearMap.id ℝ ℂ ∧
    exampleRinv.comp (monodromyOp exampleGrid exampleSemigroup exampleB exampleRho) =
      ContinuousLinearMap.id ℝ ℂ ∧
    (∀ t : ℝ, exampleRinv.comp (exampleSemigroup.realOperator t) =
      (exampleSemigroup.realOperator t).comp exampleRinv) ∧
    (0 < (11 / 100 : ℝ) * boundC2 exampleGrid exampleB exampleRinv 1 (-1) ∧
      (11 / 100 : ℝ) * boundC2 exampleGrid exampleB exampleRinv 1 (-1) < 1) ∧
    (0 < (1 / 10 : ℝ) * boundC2 exampleGrid exampleB exampleRinv 1 (-1) ∧
      (1 / 10 : ℝ) * boundC2 exampleGrid exampleB exampleRinv 1 (-1) < 1) ∧
    (∀ (t : ℝ) (y : ℂ),
      exampleF (t + exampleGrid.omega) (exampleRho y)
          (exampleRho (∫ s in (0 : ℝ)..(t + exampleGrid.omega), exampleG t s y)) =
        exampleRho (exampleF t y (∫ s in (0 : ℝ)..t, exampleG t s y))) ∧
    (∀ (t s : ℝ) (y : ℂ),
      exampleG (t + exampleGrid.omega) s (exampleRho y) = exampleRho (exampleG t s y)) ∧
    exampleG 0 (1 / 4) 1 ≠ 0 :=
  ⟨exampleSemigroup_isComplexLinear,
   exampleSemigroup_hasGrowthBound,
   exampleSemigroup_comm_exampleB,
   exampleGrid.seqTime_add_numImpulses Nat.zero_lt_one,
   exampleRho_ne_refl,
   monodromyOp_example_rightInv,
   monodromyOp_example_leftInv,
   exampleRinv_comm_semigroup,
   example_contraction_and_schauder_cond.1,
   example_contraction_and_schauder_cond.2,
   exampleF_equivariant_period,
   exampleG_equivariant,
   exampleG_ne_zero⟩

private lemma exampleF_continuous :
    Continuous (fun p : ℝ × ℂ × ℂ ↦ exampleF p.1 p.2.1 p.2.2) := by
  unfold exampleF
  have hden : Continuous (fun p : ℝ × ℂ × ℂ ↦ (1 + ‖p.2.2‖ : ℝ)⁻¹) :=
    Continuous.inv₀ (continuous_const.add continuous_snd.snd.norm)
      fun p ↦ by linarith [norm_nonneg p.2.2]
  exact (continuous_const (y := (1 / 10 : ℂ))).smul
    (continuous_snd.fst.add (hden.smul continuous_snd.snd))

private lemma exampleG_continuous :
    Continuous (fun q : (ℝ × ℝ) × ℂ ↦ exampleG q.1.1 q.1.2 q.2) := by
  unfold exampleG
  fun_prop

private lemma exampleB_comm_rho : CommutesImpulseRho exampleGrid exampleB exampleRho := by
  intro i
  ext z
  simp [exampleRho, exampleB]

/-- End-to-end joint-hypothesis non-vacuity certificate for the linear impulsive existence and
Green's representation theorems (`existsUnique_omegaRhoPeriodic_linear` and
`existsUnique_omegaRhoPeriodic_linear_comm`) on the concrete non-degenerate system with
anti-periodic forcing $f(t) = \cos(\pi t)$. -/
theorem exampleSystem_linear_solution_exists :
    let f : ℝ → ℂ := fun t ↦ ((Real.cos (Real.pi * t) : ℝ) : ℂ)
    f 0 ≠ 0 ∧
    (∃ y : ℝ → ℂ,
      (y ∈ PhiOmegaRho exampleGrid exampleRho ∧
        IsLinearImpulsiveMildSol exampleGrid exampleSemigroup exampleB exampleD exampleRho f y ∧
        ∀ t ∈ Icc 0 exampleGrid.omega,
          y t = (∫ τ in (0 : ℝ)..exampleGrid.omega,
              greenKernel exampleGrid exampleSemigroup exampleB exampleRinv t τ (f τ)) +
            ∑ i : Fin exampleGrid.numImpulses,
              greenKernel exampleGrid exampleSemigroup exampleB exampleRinv t
                (exampleGrid.tau i) (exampleD i)) ∧
      ∀ y' : ℝ → ℂ, y' ∈ PhiOmegaRho exampleGrid exampleRho →
        IsLinearImpulsiveMildSol exampleGrid exampleSemigroup exampleB exampleD exampleRho f y' →
        ∀ t : ℝ, 0 ≤ t → y' t = y t) ∧
    (∃ y : ℝ → ℂ,
      (y ∈ PhiOmegaRho exampleGrid exampleRho ∧
        IsLinearImpulsiveMildSol exampleGrid exampleSemigroup exampleB exampleD exampleRho f y ∧
        ∀ t ∈ Icc 0 exampleGrid.omega,
          y t = (∫ τ in (0 : ℝ)..exampleGrid.omega,
              greenKernelComm exampleGrid exampleSemigroup exampleB exampleRho exampleRinv
                t τ (f τ)) +
            ∑ i : Fin exampleGrid.numImpulses,
              greenKernelComm exampleGrid exampleSemigroup exampleB exampleRho exampleRinv t
                (exampleGrid.tau i) (exampleD i)) ∧
      ∀ y' : ℝ → ℂ, y' ∈ PhiOmegaRho exampleGrid exampleRho →
        IsLinearImpulsiveMildSol exampleGrid exampleSemigroup exampleB exampleD exampleRho f y' →
        ∀ t : ℝ, 0 ≤ t → y' t = y t) := by
  intro f
  have hf0 : f 0 ≠ 0 := by simp [f]
  have hf_cont : ContinuousOn f (Icc 0 exampleGrid.omega) := by
    have hcont : Continuous f := by
      unfold f
      fun_prop
    exact hcont.continuousOn
  have hf_per : IsOmegaRhoPeriodic exampleGrid.omega exampleRho f := by
    intro t _
    have hω : exampleGrid.omega = 1 := rfl
    rw [hω]
    simp only [f, exampleRho, ContinuousLinearEquiv.neg_apply]
    have harg : Real.pi * (t + 1) = Real.pi * t + Real.pi := by ring
    rw [harg, Real.cos_add_pi, Complex.ofReal_neg]
  refine ⟨hf0,
    existsUnique_omegaRhoPeriodic_linear exampleGrid exampleSemigroup exampleB exampleD exampleRho
      exampleRinv (fun t _ i ↦ exampleSemigroup_comm_exampleB i t)
      (fun t _ ↦ exampleRho_comm_semigroup t) exampleB_comm_rho
      monodromyOp_example_leftInv monodromyOp_example_rightInv hf_cont hf_per,
    existsUnique_omegaRhoPeriodic_linear_comm exampleGrid exampleSemigroup exampleB exampleD
      exampleRho exampleRinv (fun t _ i ↦ exampleSemigroup_comm_exampleB i t)
      (fun t _ ↦ exampleRho_comm_semigroup t) exampleB_comm_rho
      monodromyOp_example_leftInv monodromyOp_example_rightInv
      (fun t _ ↦ exampleRinv_comm_semigroup t) (fun _ _ ↦ rfl) hf_cont hf_per⟩

/-- End-to-end joint-hypothesis non-vacuity certificate for Theorem 3.1
(`existsUnique_omegaRhoPeriodic_contraction_global` and
`existsUnique_omegaRhoPeriodic_contraction`) on the concrete non-degenerate system. -/
theorem exampleSystem_contraction_solution_exists :
    let L : ℝ := (1 / 10 : ℝ) * (1 + exampleGrid.omega * (1 / 10 : ℝ))
    let C1 := boundC1 exampleGrid exampleB exampleRinv exampleD 1 (-1)
    let C2 := boundC2 exampleGrid exampleB exampleRinv 1 (-1)
    let r := ((0 : ℝ) * C2 + C1) / (1 - L * C2)
    (∃ y : ℝ → ℂ,
      IsSemilinearImpulsiveMildSol exampleGrid exampleSemigroup exampleB exampleD exampleRho
        exampleF exampleG y ∧
      (∀ t ∈ Icc 0 exampleGrid.omega, ‖y t‖ ≤ r) ∧
      ∀ y' : ℝ → ℂ,
        IsSemilinearImpulsiveMildSol exampleGrid exampleSemigroup exampleB exampleD exampleRho
          exampleF exampleG y' →
        ∀ t : ℝ, 0 ≤ t → y' t = y t) ∧
    (∃ y : ℝ → ℂ,
      IsSemilinearImpulsiveMildSol exampleGrid exampleSemigroup exampleB exampleD exampleRho
        exampleF exampleG y ∧
      (∀ t ∈ Icc 0 exampleGrid.omega, ‖y t‖ ≤ r) ∧
      ∀ y' : ℝ → ℂ,
        IsSemilinearImpulsiveMildSol exampleGrid exampleSemigroup exampleB exampleD exampleRho
          exampleF exampleG y' →
        (∀ t ∈ Icc 0 exampleGrid.omega, ‖y' t‖ ≤ r) → ∀ t : ℝ, 0 ≤ t → y' t = y t) := by
  intro L C1 C2 r
  have hL_eq : L = (11 / 100 : ℝ) := by
    change (1 / 10 : ℝ) * (1 + 1 * (1 / 10 : ℝ)) = 11 / 100
    norm_num
  have hLC2_pos : 0 < L * C2 := by
    rw [hL_eq]
    exact example_contraction_and_schauder_cond.1.1
  have hLC2_lt : L * C2 < 1 := by
    rw [hL_eq]
    exact example_contraction_and_schauder_cond.1.2
  have hf_meas : ∀ x z : ℂ,
      AEStronglyMeasurable (fun t ↦ exampleF t x z) (volume.restrict (Icc 0 exampleGrid.omega)) :=
    fun _ _ ↦ aestronglyMeasurable_const
  have hf0_bnd : ∀ t ∈ Icc 0 exampleGrid.omega,
      ‖exampleF t 0 (∫ s in (0 : ℝ)..t, exampleG t s 0)‖ ≤ (0 : ℝ) := by
    intro t _
    have hg0 : (fun s : ℝ ↦ exampleG t s 0) = fun _ ↦ (0 : ℂ) := by
      funext s; simp [exampleG]
    rw [hg0, intervalIntegral.integral_zero]
    simp [exampleF]
  have hg0_bnd : ∀ t ∈ Icc 0 exampleGrid.omega, ∀ s ∈ Icc 0 t, ‖exampleG t s 0‖ ≤ (0 : ℝ) := by
    intro t _ s _
    simp [exampleG]
  have hr_nonneg : 0 ≤ r := by
    have hC1 : 0 ≤ C1 := boundC1_nonneg exampleGrid exampleB exampleRinv exampleD zero_le_one (-1)
    have h1m : 0 < 1 - L * C2 := sub_pos.mpr hLC2_lt
    exact div_nonneg (by linarith) h1m.le
  have hrg_le : exampleGrid.omega * ((1 / 10 : ℝ) * r + 0) ≤ r := by
    have hω : exampleGrid.omega = 1 := rfl
    rw [hω]
    linarith
  refine ⟨existsUnique_omegaRhoPeriodic_contraction_global exampleGrid exampleSemigroup exampleB
      exampleD exampleRho exampleRinv exampleF exampleG exampleSemigroup_hasGrowthBound
      (fun t _ i ↦ exampleSemigroup_comm_exampleB i t) (fun t _ ↦ exampleRho_comm_semigroup t)
      exampleB_comm_rho monodromyOp_example_leftInv monodromyOp_example_rightInv
      (fun t _ z ↦ exampleF_equivariant_period t z) (fun t _ s _ z ↦ exampleG_equivariant t s z)
      hf_meas exampleG_continuous.continuousOn (by norm_num) (by norm_num)
      (ae_of_all _ fun t x₁ x₂ z₁ z₂ ↦ exampleF_lipschitz t x₁ x₂ z₁ z₂)
      (fun t _ s _ x₁ x₂ ↦ exampleG_lipschitz t s x₁ x₂)
      le_rfl hf0_bnd hLC2_pos hLC2_lt,
    existsUnique_omegaRhoPeriodic_contraction exampleGrid exampleSemigroup exampleB exampleD
      exampleRho exampleRinv exampleF exampleG (ν := r) exampleSemigroup_hasGrowthBound
      (fun t _ i ↦ exampleSemigroup_comm_exampleB i t) (fun t _ ↦ exampleRho_comm_semigroup t)
      exampleB_comm_rho monodromyOp_example_leftInv monodromyOp_example_rightInv
      (fun t _ z ↦ exampleF_equivariant_period t z) (fun t _ s _ z ↦ exampleG_equivariant t s z)
      hf_meas exampleG_continuous.continuousOn (by norm_num) (by norm_num)
      (ae_of_all _ fun t x₁ x₂ z₁ z₂ _ _ _ _ ↦ exampleF_lipschitz t x₁ x₂ z₁ z₂)
      (fun t _ s _ x₁ x₂ _ _ ↦ exampleG_lipschitz t s x₁ x₂)
      le_rfl hf0_bnd hg0_bnd hLC2_pos hLC2_lt le_rfl hrg_le⟩

/-- End-to-end joint-hypothesis non-vacuity certificate for Theorem 3.2
(`exists_omegaRhoPeriodic_schauder`) on the concrete non-degenerate system with
$\alpha = 0$ and $\beta = 11 / 100$. -/
theorem exampleSystem_schauder_solution_exists :
    let C1 := boundC1 exampleGrid exampleB exampleRinv exampleD 1 (-1)
    let C2 := boundC2 exampleGrid exampleB exampleRinv 1 (-1)
    let l := ((0 : ℝ) * C2 + C1) / (1 - (11 / 100 : ℝ) * C2)
    ∃ y : ℝ → ℂ,
      IsSemilinearImpulsiveMildSol exampleGrid exampleSemigroup exampleB exampleD exampleRho
        exampleF exampleG y ∧
      ∀ t ∈ Icc 0 exampleGrid.omega, ‖y t‖ ≤ l := by
  exact exists_omegaRhoPeriodic_schauder exampleGrid exampleSemigroup exampleB exampleD exampleRho
    exampleRinv exampleF exampleG exampleSemigroup_hasGrowthBound
    (fun t _ i ↦ exampleSemigroup_comm_exampleB i t) (fun t _ ↦ exampleRho_comm_semigroup t)
    exampleB_comm_rho monodromyOp_example_rightInv
    (fun t _ z ↦ exampleF_equivariant_period t z) (fun t _ s _ z ↦ exampleG_equivariant t s z)
    exampleF_continuous.continuousOn exampleG_continuous.continuousOn le_rfl (by norm_num)
    example_contraction_and_schauder_cond.1.2
    (fun y t ht ↦ by
      simpa only [nemytskiiIntegro_def, zero_add] using exampleF_sublinear_on_period y ht)

/-! ### 3. Compiling Counterexamples for Source Discrepancies on $X = \mathbb{C}$ -/

/-- Counterexample to the unpatched Lemma 2.7 (line 482) constant when
$\gamma < 0$: on $X = \mathbb{C}$ with $\omega = 1$, $m = 1$, $\tau_0 = 1/2$, $B_0 = 0$,
$T(t)z = e^{-10t}z$ ($M = 1$, $\gamma = -10$), $\rho = (\frac{1}{2} + e^{-10})\,\mathrm{id}$,
$R_\omega^{-1} = 2\,\mathrm{id}$, and $t = 1/1000 \in (0, 1)$, all standing assumptions `(A1)–(A4)`
and `(A9)` hold (including periodic impulse grid `(A2)` and operator commutativity `(A3)`), yet
the paper's unpatched formula using the actual `impulseProd G B` factors is strictly smaller than
$\int_0^1 \|H(1/1000, \tau)\|\,d\tau$. -/
theorem counterexample_est2_neg_gamma :
    ∃ (G : ImpulsiveGrid) (S : TauCeti.Semigroups.StronglyContinuousSemigroup ℂ)
      (B : Fin G.numImpulses → ℂ →L[ℂ] ℂ) (ρ : ℂ ≃L[ℂ] ℂ) (Rinv : ℂ →L[ℝ] ℂ),
      G.omega = 1 ∧
      G.numImpulses = 1 ∧
      (∀ k : ℕ, G.seqTime (k + G.numImpulses) = G.seqTime k + G.omega) ∧
      S.IsComplexLinear ∧
      S.HasGrowthBound (-10) 1 ∧
      CommutesSemigroupImpulse G S B ∧
      CommutesSemigroupRho S ρ ∧
      CommutesImpulseRho G B ρ ∧
      (monodromyOp G S B ρ).comp Rinv = ContinuousLinearMap.id ℝ ℂ ∧
      Rinv.comp (monodromyOp G S B ρ) = ContinuousLinearMap.id ℝ ℂ ∧
      (1 * max ‖(impulseProd G B (fun _ ↦ True)).comp (impulseProd G B (fun _ ↦ True))‖ 1 *
          ‖Rinv‖ * Real.exp (-10 * 1) +
        max ‖impulseProd G B (fun _ ↦ True)‖ 1) * 1 * ((Real.exp (-10 * 1) - 1) / (-10)) <
        ∫ τ in (0 : ℝ)..1, ‖greenKernel G S B Rinv (1 / 1000) τ‖ := by
  let G : ImpulsiveGrid :=
    { omega := 1
      omega_pos := zero_lt_one
      numImpulses := 1
      tau := fun _ ↦ 1 / 2
      tau_strictMono := fun a b h ↦ absurd (Subsingleton.elim a b) (ne_of_lt h)
      tau_pos := fun _ ↦ by norm_num
      tau_lt_omega := fun _ ↦ by norm_num }
  let S : TauCeti.Semigroups.StronglyContinuousSemigroup ℂ :=
    (TauCeti.Semigroups.StronglyContinuousSemigroup.id ℂ).expShift 10
  let B : Fin G.numImpulses → ℂ →L[ℂ] ℂ := fun _ ↦ 0
  have hc_pos : 0 < (1 / 2 : ℝ) + Real.exp (-10) := by
    have := Real.exp_pos (-10)
    linarith
  have hc_ne : (((1 / 2 : ℝ) + Real.exp (-10) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hc_pos.ne'
  let ρ : ℂ ≃L[ℂ] ℂ := smulCLE (((1 / 2 : ℝ) + Real.exp (-10) : ℝ) : ℂ) hc_ne
  let Rinv : ℂ →L[ℝ] ℂ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℂ
  have hS_op : ∀ t : ℝ, S.realOperator t =
      (if 0 ≤ t then Real.exp (-10 * t) else 1) • ContinuousLinearMap.id ℝ ℂ := by
    intro t
    have h := expShift_id_realOperator (-10) t
    simp only [neg_neg] at h
    exact h
  have impulseProd_zero_B : ∀ (P : Fin G.numImpulses → Prop) [DecidablePred P],
      impulseProd G B P = ContinuousLinearMap.id ℝ ℂ := by
    intro P _
    have hfr1 : List.finRange G.numImpulses = [⟨0, Nat.zero_lt_one⟩] := rfl
    rw [impulseProd_of_finRange_singleton ⟨0, Nat.zero_lt_one⟩ hfr1 B P]
    simp [B]
  have hmon : monodromyOp G S B ρ = (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℂ := by
    have hGω : G.omega = 1 := rfl
    rw [monodromyOp_def, smulCLE_toCLM_real, hGω, hS_op, impulseProd_zero_B]
    simp only [zero_le_one, ↓reduceIte, mul_one, ContinuousLinearMap.comp_id, ← sub_smul]
    norm_num
  have hright : (monodromyOp G S B ρ).comp Rinv = ContinuousLinearMap.id ℝ ℂ := by
    rw [hmon]
    ext z
    simp [Rinv, smul_smul]
  have hleft : Rinv.comp (monodromyOp G S B ρ) = ContinuousLinearMap.id ℝ ℂ := by
    rw [hmon]
    ext z
    simp [Rinv, smul_smul]
  have hcommSB : CommutesSemigroupImpulse G S B := fun _ _ _ ↦ by
    ext z
    simp [B]
  have hcommSρ : CommutesSemigroupRho S ρ := fun t _ ↦ by
    rw [smulCLE_toCLM_real, hS_op]
    ext z
    simp [smul_smul, mul_comm]
  have hcommBρ : CommutesImpulseRho G B ρ := fun _ ↦ by
    ext z
    simp [B]
  have hRinv_norm : ‖Rinv‖ = 2 := by
    rw [norm_real_smul_id, abs_of_pos (by norm_num)]
  set t0 : ℝ := 1 / 1000
  have hH_formula : ∀ {τ : ℝ}, τ ≤ 1 →
      ‖greenKernel G S B Rinv t0 τ‖ =
        if τ < t0 then (2 * Real.exp (-10) + 1) * Real.exp (-10 * (t0 - τ))
        else 2 * Real.exp (-10 * (1 + t0 - τ)) := by
    intro τ hτ1
    have hGω : G.omega = 1 := rfl
    have ht0 : 0 ≤ t0 := by norm_num [t0]
    by_cases hτ : τ < t0
    · have h1t0 : 0 ≤ 1 - t0 := by norm_num [t0]
      have htτ : 0 ≤ t0 - τ := sub_nonneg.mpr hτ.le
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hτ h),
        greenKernel_def, ite_eq_left_iff.mpr (fun h ↦ absurd hτ h),
        hGω, hS_op t0, hS_op (1 - t0), hS_op (t0 - τ)]
      simp only [ht0, h1t0, htτ, ↓reduceIte]
      have hop :
          (((Real.exp (-10 * t0) • ContinuousLinearMap.id ℝ ℂ).comp
              ((impulseProd G B (fun i ↦ G.tau i < t0)).comp
                (Rinv.comp ((Real.exp (-10 * (1 - t0)) • ContinuousLinearMap.id ℝ ℂ).comp
                  (impulseProd G B (fun i ↦ t0 ≤ G.tau i)))))) +
              ContinuousLinearMap.id ℝ ℂ).comp
            ((Real.exp (-10 * (t0 - τ)) • ContinuousLinearMap.id ℝ ℂ).comp
              (impulseProd G B (fun i ↦ τ < G.tau i ∧ G.tau i < t0))) =
          ((2 * Real.exp (-10) + 1) * Real.exp (-10 * (t0 - τ))) •
            ContinuousLinearMap.id ℝ ℂ := by
        rw [impulseProd_zero_B, impulseProd_zero_B, impulseProd_zero_B]
        ext z
        simp only [ContinuousLinearMap.comp_id, ContinuousLinearMap.comp_apply,
          add_apply, smul_apply, ContinuousLinearMap.id_apply, Rinv]
        rw [smul_smul, smul_smul]
        nth_rw 2 [← one_smul ℝ (Real.exp (-10 * (t0 - τ)) • z)]
        rw [← add_smul, smul_smul]
        congr 1
        have hexp_prod : Real.exp (-10 * t0) * Real.exp (-10 * (1 - t0)) = Real.exp (-10) := by
          rw [← Real.exp_add]
          congr 1
          ring
        calc
          (Real.exp (-10 * t0) * 2 * Real.exp (-10 * (1 - t0)) + 1) * Real.exp (-10 * (t0 - τ))
            = (2 * (Real.exp (-10 * t0) * Real.exp (-10 * (1 - t0))) + 1) *
                Real.exp (-10 * (t0 - τ)) := by ring
          _ = (2 * Real.exp (-10) + 1) * Real.exp (-10 * (t0 - τ)) := by rw [hexp_prod]
      rw [hop, norm_real_smul_id, abs_of_pos (by positivity)]
    · have h1τ : 0 ≤ 1 - τ := sub_nonneg.mpr hτ1
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hτ),
        greenKernel_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hτ),
        hGω, hS_op t0, hS_op (1 - τ)]
      simp only [ht0, h1τ, ↓reduceIte]
      have hop :
          (Real.exp (-10 * t0) • ContinuousLinearMap.id ℝ ℂ).comp
            ((impulseProd G B (fun i ↦ G.tau i < t0)).comp
              (Rinv.comp ((Real.exp (-10 * (1 - τ)) • ContinuousLinearMap.id ℝ ℂ).comp
                (impulseProd G B (fun i ↦ τ < G.tau i))))) =
          (2 * Real.exp (-10 * (1 + t0 - τ))) • ContinuousLinearMap.id ℝ ℂ := by
        rw [impulseProd_zero_B, impulseProd_zero_B]
        ext z
        simp only [ContinuousLinearMap.comp_id, ContinuousLinearMap.comp_apply,
          smul_apply, ContinuousLinearMap.id_apply, Rinv]
        rw [smul_smul, smul_smul]
        congr 1
        calc
          Real.exp (-10 * t0) * 2 * Real.exp (-10 * (1 - τ))
            = 2 * (Real.exp (-10 * t0) * Real.exp (-10 * (1 - τ))) := by ring
          _ = 2 * Real.exp (-10 * t0 + -10 * (1 - τ)) := by rw [Real.exp_add]
          _ = 2 * Real.exp (-10 * (1 + t0 - τ)) := by congr 2; ring
      rw [hop, norm_real_smul_id, abs_of_pos (by positivity)]
  have hint_left :
      ∫ τ in (0 : ℝ)..t0, ‖greenKernel G S B Rinv t0 τ‖ =
        ((2 * Real.exp (-10) + 1) / 10) * (1 - Real.exp (-10 * t0)) := by
    have hcongr :
        ∫ τ in (0 : ℝ)..t0, ‖greenKernel G S B Rinv t0 τ‖ =
          ∫ τ in (0 : ℝ)..t0, (2 * Real.exp (-10) + 1) * Real.exp (-10 * (t0 - τ)) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ τ ∂volume, τ ≠ t0 := compl_mem_ae_iff.mpr (measure_singleton t0)
      filter_upwards [hne] with τ hτ_ne hτ
      rw [uIoc_of_le (show (0 : ℝ) ≤ t0 by norm_num [t0])] at hτ
      have hτ_lt : τ < t0 := lt_of_le_of_ne hτ.2 hτ_ne
      rw [hH_formula (hτ.2.trans (by norm_num [t0])),
        ite_eq_left_iff.mpr (fun h ↦ absurd hτ_lt h)]
    rw [hcongr]
    let F : ℝ → ℝ := fun τ ↦ ((2 * Real.exp (-10) + 1) / 10) * Real.exp (-10 * (t0 - τ))
    have hderiv : ∀ τ ∈ uIcc (0 : ℝ) t0,
        HasDerivAt F ((2 * Real.exp (-10) + 1) * Real.exp (-10 * (t0 - τ))) τ := by
      intro τ _
      have h1 : HasDerivAt (fun x : ℝ ↦ -10 * (t0 - x)) 10 τ := by
        simpa using (((hasDerivAt_const τ t0).sub (hasDerivAt_id τ)).const_mul (-10 : ℝ))
      have h2 := (h1.exp).const_mul ((2 * Real.exp (-10) + 1) / 10)
      convert h2 using 1
      ring
    have hint : IntervalIntegrable
        (fun τ ↦ (2 * Real.exp (-10) + 1) * Real.exp (-10 * (t0 - τ))) volume 0 t0 :=
      (by continuity : Continuous (fun τ ↦
        (2 * Real.exp (-10) + 1) * Real.exp (-10 * (t0 - τ)))).intervalIntegrable 0 t0
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [F, sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero]
    ring
  have hint_right :
      ∫ τ in t0..(1 : ℝ), ‖greenKernel G S B Rinv t0 τ‖ =
        (1 / 5 : ℝ) * (Real.exp (-10 * t0) - Real.exp (-10)) := by
    have hcongr :
        ∫ τ in t0..(1 : ℝ), ‖greenKernel G S B Rinv t0 τ‖ =
          ∫ τ in t0..(1 : ℝ), 2 * Real.exp (-10 * (1 + t0 - τ)) := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le (show t0 ≤ (1 : ℝ) by norm_num [t0])] at hτ
      rw [hH_formula hτ.2, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_ge hτ.1))]
    rw [hcongr]
    let F : ℝ → ℝ := fun τ ↦ (1 / 5 : ℝ) * Real.exp (-10 * (1 + t0 - τ))
    have hderiv : ∀ τ ∈ uIcc t0 (1 : ℝ),
        HasDerivAt F (2 * Real.exp (-10 * (1 + t0 - τ))) τ := by
      intro τ _
      have h1 : HasDerivAt (fun x : ℝ ↦ -10 * (1 + t0 - x)) 10 τ := by
        simpa using (((hasDerivAt_const τ (1 + t0)).sub (hasDerivAt_id τ)).const_mul (-10 : ℝ))
      have h2 := (h1.exp).const_mul (1 / 5 : ℝ)
      convert h2 using 1
      ring
    have hint : IntervalIntegrable
        (fun τ ↦ 2 * Real.exp (-10 * (1 + t0 - τ))) volume t0 1 :=
      (by continuity : Continuous (fun τ ↦
        2 * Real.exp (-10 * (1 + t0 - τ)))).intervalIntegrable t0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [F]
    have h1 : -10 * (1 + t0 - 1) = -10 * t0 := by ring
    have h2 : -10 * (1 + t0 - t0) = -10 := by ring
    rw [h1, h2]
    ring
  have hint_left_int :
      IntervalIntegrable (fun τ : ℝ ↦ ‖greenKernel G S B Rinv t0 τ‖) volume 0 t0 := by
    have hcont :
        Continuous (fun τ : ℝ ↦ (2 * Real.exp (-10) + 1) * Real.exp (-10 * (t0 - τ))) := by
      fun_prop
    refine (hcont.intervalIntegrable 0 t0).congr_ae ?_
    have hne : ∀ᵐ τ ∂volume, τ ≠ t0 := compl_mem_ae_iff.mpr (measure_singleton t0)
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_uIoc] with τ hτ_ne hτ
    rw [uIoc_of_le (show (0 : ℝ) ≤ t0 by norm_num [t0])] at hτ
    have hτ_lt : τ < t0 := lt_of_le_of_ne hτ.2 hτ_ne
    rw [hH_formula (hτ.2.trans (by norm_num [t0])),
      ite_eq_left_iff.mpr (fun h ↦ absurd hτ_lt h)]
  have hint_right_int :
      IntervalIntegrable (fun τ : ℝ ↦ ‖greenKernel G S B Rinv t0 τ‖) volume t0 1 := by
    have hcont : Continuous (fun τ : ℝ ↦ 2 * Real.exp (-10 * (1 + t0 - τ))) := by
      fun_prop
    refine (hcont.intervalIntegrable t0 1).congr ?_
    intro τ hτ
    dsimp only
    rw [uIoc_of_le (show t0 ≤ (1 : ℝ) by norm_num [t0])] at hτ
    rw [hH_formula hτ.2, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_gt hτ.1))]
  have hint_total :
      ∫ τ in (0 : ℝ)..1, ‖greenKernel G S B Rinv t0 τ‖ =
        ((2 * Real.exp (-10) + 1) / 10) * (1 - Real.exp (-10 * t0)) +
          (1 / 5 : ℝ) * (Real.exp (-10 * t0) - Real.exp (-10)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_left_int hint_right_int,
      hint_left, hint_right]
  refine ⟨G, S, B, ρ, Rinv, rfl, rfl, G.seqTime_add_numImpulses (by decide),
    by simpa [S] using expShift_id_isComplexLinear (-10),
    by simpa [S] using expShift_id_hasGrowthBound (-10),
    hcommSB, hcommSρ, hcommBρ, hright, hleft, ?_⟩
  rw [impulseProd_zero_B, ContinuousLinearMap.comp_id, ContinuousLinearMap.norm_id, max_self,
    hRinv_norm, hint_total]
  have hexp_lt : Real.exp (-10) < Real.exp (-10 * t0) :=
    Real.exp_lt_exp.mpr (by norm_num [t0])
  have hexp_small : Real.exp (-10) < 1 / 2 := by
    have h1 : (11 : ℝ) < Real.exp 10 := by
      linarith [Real.add_one_lt_exp (by norm_num : (10 : ℝ) ≠ 0)]
    have h2 : Real.exp (-10) = (Real.exp 10)⁻¹ := Real.exp_neg 10
    rw [h2]
    exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
  have hdiff :
      (((2 * Real.exp (-10) + 1) / 10) * (1 - Real.exp (-10 * t0)) +
          (1 / 5 : ℝ) * (Real.exp (-10 * t0) - Real.exp (-10))) -
        ((1 * 1 * 2 * Real.exp (-10 * 1) + 1) * 1 * ((Real.exp (-10 * 1) - 1) / (-10))) =
      ((Real.exp (-10 * t0) - Real.exp (-10)) / 10) * (1 - 2 * Real.exp (-10)) := by
    simp only [mul_one]
    ring
  have hpos_diff :
      0 < ((Real.exp (-10 * t0) - Real.exp (-10)) / 10) * (1 - 2 * Real.exp (-10)) := by
    have hsub_pos : 0 < Real.exp (-10 * t0) - Real.exp (-10) := sub_pos.mpr hexp_lt
    have h1 : 0 < (Real.exp (-10 * t0) - Real.exp (-10)) / 10 := div_pos hsub_pos (by norm_num)
    have h2 : 0 < 1 - 2 * Real.exp (-10) := by linarith
    exact mul_pos h1 h2
  linarith

/-- Counterexample to the strict impulse index range $1 < i < m$ in Lemmas 2.5 and 2.6: on $X =
\mathbb{C}$ with $\omega = 1$, $m = 1$,
$\tau_0 = 1/2$, $T(t) = I$ ($M = 1$, $\gamma = 0$), $B_0 = 0$, $d_0 = 1$, $\rho = 2I$, and
$R_\omega^{-1} = I$, all standing assumptions `(A1)–(A4)` and `(A9)` hold (including periodic
impulse grid `(A2)` and operator commutativity `(A3)`), yet the strict range $1 < i < m$
(`0 < i.val ∧ i.val + 1 < 1`) is empty and sums to $0$, whereas
$\|H(1/4, \tau_0)\| \cdot \|d_0\| = 1 > 0$. -/
theorem counterexample_est1_sum_range :
    ∃ (G : ImpulsiveGrid) (S : TauCeti.Semigroups.StronglyContinuousSemigroup ℂ)
      (B : Fin G.numImpulses → ℂ →L[ℂ] ℂ) (d : Fin G.numImpulses → ℂ)
      (ρ : ℂ ≃L[ℂ] ℂ) (Rinv : ℂ →L[ℝ] ℂ),
      G.omega = 1 ∧
      G.numImpulses = 1 ∧
      (∀ k : ℕ, G.seqTime (k + G.numImpulses) = G.seqTime k + G.omega) ∧
      S.IsComplexLinear ∧
      S.HasGrowthBound 0 1 ∧
      CommutesSemigroupImpulse G S B ∧
      CommutesSemigroupRho S ρ ∧
      CommutesImpulseRho G B ρ ∧
      (monodromyOp G S B ρ).comp Rinv = ContinuousLinearMap.id ℝ ℂ ∧
      Rinv.comp (monodromyOp G S B ρ) = ContinuousLinearMap.id ℝ ℂ ∧
      (∑ i ∈ Finset.univ.filter (fun i : Fin G.numImpulses ↦ 0 < i.val ∧ i.val + 1 < G.numImpulses),
        ‖d i‖) = 0 ∧
      0 < ∑ i : Fin G.numImpulses, ‖greenKernel G S B Rinv (1 / 4) (G.tau i)‖ * ‖d i‖ := by
  let S := TauCeti.Semigroups.StronglyContinuousSemigroup.id ℂ
  let B : Fin exampleGrid.numImpulses → ℂ →L[ℂ] ℂ := fun _ ↦ 0
  let d : Fin exampleGrid.numImpulses → ℂ := fun _ ↦ 1
  let ρ : ℂ ≃L[ℂ] ℂ := smulCLE (2 : ℂ) (by norm_num)
  let Rinv : ℂ →L[ℝ] ℂ := ContinuousLinearMap.id ℝ ℂ
  have hfr1 : List.finRange exampleGrid.numImpulses = [⟨0, Nat.zero_lt_one⟩] := rfl
  have hS_lin : S.IsComplexLinear := by
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.isComplexLinear_iff]
    intro _ _ _
    simp only [S, TauCeti.Semigroups.StronglyContinuousSemigroup.id_apply_apply]
  have hS_gb : S.HasGrowthBound 0 1 :=
    TauCeti.Semigroups.StronglyContinuousSemigroup.id_hasGrowthBound (X := ℂ)
  have hcommSB : CommutesSemigroupImpulse exampleGrid S B := fun _ _ _ ↦ by
    ext z
    simp [B]
  have hcommSρ : CommutesSemigroupRho S ρ := fun _ _ ↦ by
    ext z
    simp [S, TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]
  have hcommBρ : CommutesImpulseRho exampleGrid B ρ := fun _ ↦ by
    ext z
    simp [B]
  have hmon : monodromyOp exampleGrid S B ρ = ContinuousLinearMap.id ℝ ℂ := by
    have hω : exampleGrid.omega = 1 := rfl
    rw [monodromyOp_def, hω, impulseProd_of_finRange_singleton ⟨0, Nat.zero_lt_one⟩ hfr1 B]
    simp only [↓reduceIte]
    ext z
    simp [S, B, ρ, smulCLE, TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]
    ring
  have hright : (monodromyOp exampleGrid S B ρ).comp Rinv = ContinuousLinearMap.id ℝ ℂ := by
    rw [hmon]
    rfl
  have hleft : Rinv.comp (monodromyOp exampleGrid S B ρ) = ContinuousLinearMap.id ℝ ℂ := by
    rw [hmon]
    rfl
  have hempty :
      (Finset.univ.filter
        (fun i : Fin exampleGrid.numImpulses ↦
          0 < i.val ∧ i.val + 1 < exampleGrid.numImpulses)) = ∅ := by
    ext i
    have hi : i.val < 1 := i.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_and, not_lt]
    intro _
    change 1 ≤ i.val + 1
    omega
  have hH : greenKernel exampleGrid S B Rinv (1 / 4) (exampleGrid.tau ⟨0, Nat.zero_lt_one⟩) =
      ContinuousLinearMap.id ℝ ℂ := by
    have htau0 : exampleGrid.tau ⟨0, Nat.zero_lt_one⟩ = 1 / 2 := rfl
    have hnotlt : ¬ (exampleGrid.tau ⟨0, Nat.zero_lt_one⟩ < (1 / 4 : ℝ)) := by
      rw [htau0]
      norm_num
    rw [greenKernel_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnotlt),
      impulseProd_of_finRange_singleton ⟨0, Nat.zero_lt_one⟩ hfr1 B,
      impulseProd_of_finRange_singleton ⟨0, Nat.zero_lt_one⟩ hfr1 B,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnotlt),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by rw [htau0]; exact lt_irrefl _))]
    ext z
    simp [S, Rinv, TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]
  refine ⟨exampleGrid, S, B, d, ρ, Rinv, rfl, rfl,
    exampleGrid.seqTime_add_numImpulses (by decide),
    hS_lin, hS_gb, hcommSB, hcommSρ, hcommBρ, hright, hleft, ?_, ?_⟩
  · rw [hempty, Finset.sum_empty]
  · have huniv :
        (Finset.univ : Finset (Fin exampleGrid.numImpulses)) = {⟨0, Nat.zero_lt_one⟩} := rfl
    rw [huniv, Finset.sum_singleton, hH, ContinuousLinearMap.norm_id]
    simp [d]

end Papers.arxiv_2203_05110

end
