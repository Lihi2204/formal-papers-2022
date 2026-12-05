module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Guo, Duong H. Phong, "Uniform entropy
   and energy bounds for fully non-linear equations", arXiv:2207.08983 (v1),
   https://arxiv.org/abs/2207.08983. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08983.AuxiliaryEstimates

import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Auxiliary Sublevel Monge–Ampère Barrier Comparison (Steps 1–2 of Theorem 1)

Formalization of the concave auxiliary barrier differential inequality and sublevel
Monge–Ampère comparison estimate (`\label{eqn:aux}`–`\label{eqn:2.10}`) in Bin Guo and
Duong H. Phong, *Uniform entropy and energy bounds for fully non-linear equations*
(`arXiv:2207.08983v1`, Section 3):

* `Papers.arxiv_2207_08983.holder_rpow_one`: finite-measure Hölder inequality
  $\int u \, d\mu \le (\int u^r \, d\mu)^{1/r} \mu(X)^{1 - 1/r}$ for $u \ge 0$ and $r > 1$.
* `Papers.arxiv_2207_08983.boxOp_neg_rpow_shift_ge`: differential inequality
  $\varepsilon b (-\psi(x_0) + \Lambda)^{b - 1} \Box_{\omega_\varphi} \psi(x_0) \le
  \Box_{\omega_\varphi}(-\varepsilon (-\psi + \Lambda)^b)(x_0)$ for $0 < b < 1$.
* `Papers.arxiv_2207_08983.exists_aux_mongeAmpere_sublevel_bound`: smooth approximation of the
  auxiliary Monge–Ampère equation $(\omega + i\partial\bar{\partial}\psi_{s,k})^n =
  \frac{\rho_k}{A_{s,k}} \omega_X^n$ on $\{-\varphi - s > 0\}$ and pointwise barrier bound
  $-\varphi - s \le C_\varepsilon A_{s,k}^{1/(n+a)} (-\psi_{s,k} + C_\Lambda A_{s,k}^{1/a})^b$.

## Source correspondence

* `main.tex`: Section 3, Steps 1–2.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Bundle Filter Finset MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold RealInnerProductSpace Topology TauCeti.ComplexManifold

namespace Papers.arxiv_2207_08983

private lemma continuous_integrable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- Finite-measure Hölder inequality for $u \ge 0$ and exponent $r > 1$:
$$\int_X u \, d\mu \le \left(\int_X u^r \, d\mu\right)^{1/r} \mu(X)^{1 - 1/r}.$$ -/
lemma holder_rpow_one {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {u : X → ℝ} (hu_nn : ∀ x, 0 ≤ u x) (hu_int : Integrable u μ)
    {r : ℝ} (hr1 : 1 < r) (hur_int : Integrable (fun x ↦ u x ^ r) μ) :
    ∫ x, u x ∂μ ≤ (∫ x, u x ^ r ∂μ) ^ (1 / r) * (μ Set.univ).toReal ^ (1 - 1 / r) := by
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hr_sub : 0 < r - 1 := sub_pos.mpr hr1
  let r' : ℝ := r / (r - 1)
  have hr_conj : r.HolderConjugate r' := by
    rw [Real.holderConjugate_iff]
    refine ⟨hr1, ?_⟩
    dsimp only [r']
    rw [inv_div]
    field_simp [hr0.ne', hr_sub.ne']
    ring
  have hr'0 : 0 < r' := div_pos hr0 hr_sub
  have h1r' : 1 - 1 / r = 1 / r' := by
    dsimp only [r']
    rw [one_div_div]
    field_simp [hr0.ne', hr_sub.ne']
  rw [h1r']
  let A : ℝ := (∫ x, u x ^ r ∂μ) ^ (1 / r)
  let B : ℝ := (μ Set.univ).toReal ^ (1 / r')
  have hIr_nn : 0 ≤ ∫ x, u x ^ r ∂μ :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (hu_nn x) r
  have hV_nn : 0 ≤ (μ Set.univ).toReal := ENNReal.toReal_nonneg
  have hA_nn : 0 ≤ A := Real.rpow_nonneg hIr_nn _
  have hB_nn : 0 ≤ B := Real.rpow_nonneg hV_nn _
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hIr0 : ∫ x, u x ^ r ∂μ = 0 := by
      by_contra hne
      have hpos : 0 < ∫ x, u x ^ r ∂μ := lt_of_le_of_ne hIr_nn (Ne.symm hne)
      have hA_pos' : 0 < A := Real.rpow_pos_of_pos hpos (1 / r)
      linarith
    have hae : (fun x ↦ u x ^ r) =ᶠ[ae μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x ↦ Real.rpow_nonneg (hu_nn x) r) hur_int).mp hIr0
    have hae_u : u =ᶠ[ae μ] 0 := by
      filter_upwards [hae] with x hx
      simp only [Pi.zero_apply] at hx ⊢
      by_contra hux
      have hpos : 0 < u x := lt_of_le_of_ne (hu_nn x) (Ne.symm hux)
      linarith [Real.rpow_pos_of_pos hpos r]
    rw [integral_congr_ae hae_u]
    simp only [Pi.zero_apply, integral_zero]
    exact mul_nonneg hA_nn hB_nn
  · rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
    · have hV0 : (μ Set.univ).toReal = 0 := by
        by_contra hne
        have hpos : 0 < (μ Set.univ).toReal := lt_of_le_of_ne hV_nn (Ne.symm hne)
        have hB_pos' : 0 < B := Real.rpow_pos_of_pos hpos (1 / r')
        linarith
      have hμ0 : μ Set.univ = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp hV0 |>.resolve_right (measure_ne_top _ _)
      have hμ_zero : μ = 0 := Measure.measure_univ_eq_zero.mp hμ0
      rw [hμ_zero, integral_zero_measure]
      exact mul_nonneg (Real.rpow_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg (hu_nn x) r) _)
        (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    · have hIr_pos : 0 < ∫ x, u x ^ r ∂μ := by
        by_contra hle
        push Not at hle
        have hIr0 : ∫ x, u x ^ r ∂μ = 0 := le_antisymm hle hIr_nn
        have : A = 0 := by
          dsimp only [A]; rw [hIr0]; exact Real.zero_rpow (one_div_ne_zero hr0.ne')
        linarith
      have hV_pos : 0 < (μ Set.univ).toReal := by
        by_contra hle
        push Not at hle
        have hV0 : (μ Set.univ).toReal = 0 := le_antisymm hle hV_nn
        have : B = 0 := by
          dsimp only [B]; rw [hV0]; exact Real.zero_rpow (one_div_ne_zero hr'0.ne')
        linarith
      have hpt : ∀ x, u x / (A * B) ≤ (u x ^ r / A ^ r) / r + (1 / B ^ r') / r' := fun x ↦ by
        have hy := Real.young_inequality_of_nonneg (div_nonneg (hu_nn x) hA_nn)
          (one_div_nonneg.mpr hB_nn) hr_conj
        rw [Real.div_rpow (hu_nn x) hA_nn, Real.div_rpow zero_le_one hB_nn,
          Real.one_rpow] at hy
        calc u x / (A * B) = (u x / A) * (1 / B) := by ring
          _ ≤ (u x ^ r / A ^ r) / r + (1 / B ^ r') / r' := hy
      have hAr : A ^ r = ∫ x, u x ^ r ∂μ := by
        dsimp only [A]
        rw [← Real.rpow_mul hIr_nn, one_div_mul_cancel hr0.ne', Real.rpow_one]
      have hBr' : B ^ r' = (μ Set.univ).toReal := by
        dsimp only [B]
        rw [← Real.rpow_mul hV_nn, one_div_mul_cancel hr'0.ne', Real.rpow_one]
      have hint_le : (∫ x, u x ∂μ) / (A * B) ≤ 1 := by
        calc (∫ x, u x ∂μ) / (A * B)
            = ∫ x, u x / (A * B) ∂μ := (integral_div (A * B) u).symm
          _ ≤ ∫ x, ((u x ^ r / A ^ r) / r + (1 / B ^ r') / r') ∂μ :=
              integral_mono (hu_int.div_const _)
                (((hur_int.div_const _).div_const _).add (integrable_const _)) hpt
          _ = ((∫ x, u x ^ r ∂μ) / A ^ r) / r +
                ((μ Set.univ).toReal * (1 / B ^ r')) / r' := by
              rw [integral_add ((hur_int.div_const _).div_const _) (integrable_const _),
                integral_div, integral_div, integral_const, smul_eq_mul]
              simp only [Measure.real]
              ring
          _ = 1 / r + 1 / r' := by
              rw [hAr, hBr', div_self hIr_pos.ne', mul_one_div, div_self hV_pos.ne']
          _ = 1 := by simpa [one_div] using hr_conj.inv_add_inv_eq_one
      exact (div_le_one (mul_pos hA_pos hB_pos)).mp hint_le

/-! ### Part 1: Auxiliary Concave Barrier Differential Inequality -/

section ConcaveBarrier

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

/-- **Concave barrier lower bound for $\Box_{\omega_\varphi}$**: for any $C^2$ potential $\psi$
with $\psi(x_0) < \Lambda$ and parameters $\varepsilon > 0$, $0 < b < 1$, the function
$\eta(y) = -\varepsilon (-\psi(y) + \Lambda)^b$ satisfies
$$\varepsilon b (-\psi(x_0) + \Lambda)^{b - 1} \Box_{\omega_\varphi} \psi(x_0) \le
\Box_{\omega_\varphi} \eta(x_0)$$
whenever $\lambda[h_\varphi](x_0) \in \Gamma$. -/
theorem boxOp_neg_rpow_shift_ge
    {ωX : SmoothTwoForm 𝓘(ℝ, E) X} (hωX : ωX.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} {γ : ℝ}
    (hOp : IsAdmissibleConeOperator n Γ f γ) (x₀ : X)
    (H : TangentSpace 𝓘(ℝ, E) x₀ [⋀^Fin 2]→L[ℝ] ℝ)
    (hH : ∀ u w, H ![SmoothAlmostComplexStructure.ofComplexManifold E X x₀ u,
      SmoothAlmostComplexStructure.ofComplexManifold E X x₀ w] = H ![u, w])
    (hlam : relEigenvalues hωX hn x₀ H hH ∈ Γ)
    {ψ : X → ℝ} (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 ψ)
    {ε Λ b : ℝ} (hε : 0 < ε) (hb0 : 0 < b) (hb1 : b < 1) (hshift : 0 < -ψ x₀ + Λ) :
    ε * b * (-ψ x₀ + Λ) ^ (b - 1) * boxOp hωX hn hOp x₀ H hH (c2IDelDelBarAt E ψ x₀) ≤
      boxOp hωX hn hOp x₀ H hH
        (c2IDelDelBarAt E (fun y ↦ -ε * (-ψ y + Λ) ^ b) x₀) := by
  let h : ℝ → ℝ := fun t ↦ -ε * (-t + Λ) ^ b
  have hh_c2 : ContDiffAt ℝ 2 h (ψ x₀) := by
    have h2 : ContDiffAt ℝ 2 (fun y : ℝ ↦ y ^ b) (-ψ x₀ + Λ) :=
      Real.contDiffAt_rpow_const_of_ne hshift.ne'
    have h3 : ContDiffAt ℝ 2 (fun t : ℝ ↦ (-t + Λ) ^ b) (ψ x₀) :=
      h2.comp (ψ x₀) (contDiffAt_id.neg.add contDiffAt_const)
    exact contDiffAt_const.mul h3
  have hderiv1 : deriv h =ᶠ[𝓝 (ψ x₀)] fun t : ℝ ↦ ε * b * (-t + Λ) ^ (b - 1) := by
    filter_upwards [(isOpen_lt continuous_const (continuous_id.neg.add continuous_const)).mem_nhds
      hshift] with t ht
    have hd1 : HasDerivAt (fun y : ℝ ↦ -y + Λ) (-1) t := by
      simpa using (hasDerivAt_id t).neg.add_const Λ
    have hd2 : HasDerivAt (fun y : ℝ ↦ y ^ b) (b * (-t + Λ) ^ (b - 1)) (-t + Λ) :=
      Real.hasDerivAt_rpow_const (Or.inl ht.ne')
    have hd3 : HasDerivAt h (-ε * (b * (-t + Λ) ^ (b - 1) * (-1))) t :=
      (hd2.comp t hd1).const_mul (-ε)
    rw [hd3.deriv]
    ring
  have hd1_val : deriv h (ψ x₀) = ε * b * (-ψ x₀ + Λ) ^ (b - 1) := hderiv1.self_of_nhds
  have hd2_nonneg : 0 ≤ iteratedDeriv 2 h (ψ x₀) := by
    rw [iteratedDeriv_succ]
    simp_rw [iteratedDeriv_one]
    rw [hderiv1.deriv_eq]
    have hd1 : HasDerivAt (fun y : ℝ ↦ -y + Λ) (-1) (ψ x₀) := by
      simpa using (hasDerivAt_id (ψ x₀)).neg.add_const Λ
    have hd2 : HasDerivAt (fun y : ℝ ↦ y ^ (b - 1)) ((b - 1) * (-ψ x₀ + Λ) ^ (b - 1 - 1))
        (-ψ x₀ + Λ) :=
      Real.hasDerivAt_rpow_const (Or.inl hshift.ne')
    have hd3 : HasDerivAt (fun t : ℝ ↦ ε * b * (-t + Λ) ^ (b - 1))
        (ε * b * ((b - 1) * (-ψ x₀ + Λ) ^ (b - 1 - 1) * (-1))) (ψ x₀) :=
      (hd2.comp (ψ x₀) hd1).const_mul (ε * b)
    rw [hd3.deriv]
    have h1b : 0 < 1 - b := by linarith
    have hpow_nn : 0 ≤ (-ψ x₀ + Λ) ^ (b - 1 - 1) := Real.rpow_nonneg hshift.le _
    have heq : ε * b * ((b - 1) * (-ψ x₀ + Λ) ^ (b - 1 - 1) * (-1)) =
        ε * b * (1 - b) * (-ψ x₀ + Λ) ^ (b - 1 - 1) := by ring
    rw [heq]
    positivity
  have hcomp := le_c2IDelDelBarAt_scalar_comp (E := E) hh_c2 hψ hd2_nonneg
  rw [hd1_val] at hcomp
  rw [← boxOp_smul]
  refine boxOp_mono hωX hn hOp x₀ H hH hlam fun v ↦ ?_
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  exact hcomp v

end ConcaveBarrier

/-! ### Part 2: Auxiliary Monge–Ampère Barrier Estimate (Steps 1–2 of Theorem 1) -/

section AuxiliaryBarrier

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [MeasurableSpace X] [CompactSpace X]

/-- **Steps 1–2 of Theorem 1**: for any $s \in \mathbb{R}$, $a > 0$, and $k \in \mathbb{N}$,
solving the smoothly approximated auxiliary Monge–Ampère equation
$$(\omega + i\partial\bar{\partial}\psi_{s,k})^n = \frac{\rho_k}{A_{s,k}} \omega_X^n, \quad
\sup_X \psi_{s,k} = 0$$
yields a smooth Kähler potential $\psi_{s,k} \in \omega.\mathrm{kahlerPotentials}$ and normalizing
integral $A_{s,k} > 0$ such that:
1. $A_{s,k} \to A_s = \frac{c_\omega^n}{V_\omega} \int_{\Omega_s} (-\varphi - s)^a e^{nF}
   \omega_X^n$ as $k \to \infty$, and
2. $-\varphi(x) - s \le C_\varepsilon A_{s,k}^{1/(n+a)} (-\psi_{s,k}(x) + C_\Lambda
   A_{s,k}^{1/a})^{n/(n+a)}$ everywhere on $X$. -/
theorem exists_aux_mongeAmpere_sublevel_bound [BorelSpace X] [T2Space X] [ConnectedSpace X]
    {ωX : SmoothTwoForm 𝓘(ℝ, E) X} (hωX : ωX.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (hn0 : 0 < n) {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} {γ : ℝ}
    (hOp : IsAdmissibleConeOperator n Γ f γ)
    {ω₀ : SmoothTwoForm 𝓘(ℝ, E) X} (hω : ω₀.IsKahler E)
    {cω : ℝ} {F : X → ℝ} (hF : Continuous F)
    {φ : X → ℝ} (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 φ)
    (hlam : ∀ x : X, relEigenvalues hωX hn x (c2PerturbedFormAt E ω₀ φ x)
      (fun u w ↦ c2PerturbedFormAt_invariant hω.invariant φ x u w) ∈ Γ)
    (heqn : ∀ x : X, f (relEigenvalues hωX hn x (c2PerturbedFormAt E ω₀ φ x)
      (fun u w ↦ c2PerturbedFormAt_invariant hω.invariant φ x u w)) = cω * Real.exp (F x))
    {a s : ℝ} (ha : 0 < a) :
    let b : ℝ := (n : ℝ) / ((n : ℝ) + a)
    let Cε : ℝ := (γ ^ ((1 : ℝ) / (n : ℝ)) * ((n : ℝ) * b)) ^ (-b)
    let CΛ : ℝ := (Cε * b) ^ ((1 : ℝ) / (1 - b))
    let Vω : ℝ := (hω.kahlerVolMeasure Set.univ).toReal
    let As : ℝ := (cω ^ n / Vω) * ∫ x in {z : X | 0 < -φ z - s},
      (-φ x - s) ^ a * Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure
    ∃ (ψ : ℕ → C^∞⟮𝓘(ℝ, E), X; 𝓘(ℝ, ℝ), ℝ⟯) (Ask : ℕ → ℝ),
      (∀ k : ℕ, ψ k ∈ ω₀.kahlerPotentials) ∧
      (∀ k : ℕ, sSup (Set.range (ψ k)) = 0) ∧
      (∀ k : ℕ, 0 < Ask k) ∧
      Tendsto Ask atTop (𝓝 As) ∧
      (∀ (k : ℕ) (x : X),
        -φ x - s ≤ Cε * Ask k ^ ((1 : ℝ) / ((n : ℝ) + a)) *
          (-ψ k x + CΛ * Ask k ^ ((1 : ℝ) / a)) ^ b) := by
  intro b Cε CΛ Vω As
  have hcω : 0 < cω := by
    let x₀ : X := Classical.arbitrary X
    have hpos : 0 < cω * Real.exp (F x₀) := heqn x₀ ▸ hOp.pos_on (hlam x₀)
    exact pos_of_mul_pos_left hpos (Real.exp_pos (F x₀)).le
  let hH := fun x u w ↦ c2PerturbedFormAt_invariant hω.invariant φ x u w
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hna_pos : 0 < (n : ℝ) + a := by linarith
  have hb_pos : 0 < b := div_pos hn_pos hna_pos
  have hb_lt1 : b < 1 := (div_lt_one hna_pos).mpr (by linarith)
  have h1b_pos : 0 < 1 - b := by linarith
  have h1b_eq : 1 - b = a / ((n : ℝ) + a) := by
    dsimp only [b]; field_simp [hna_pos.ne']; ring
  have hCε_pos : 0 < Cε := Real.rpow_pos_of_pos
    (mul_pos (Real.rpow_pos_of_pos hOp.gamma_pos _) (mul_pos hn_pos hb_pos)) (-b)
  have hCΛ_pos : 0 < CΛ := Real.rpow_pos_of_pos (mul_pos hCε_pos hb_pos) _
  have hVω_pos : 0 < Vω :=
    ENNReal.toReal_pos (hω.kahlerVolMeasure_univ_pos).ne' (measure_ne_top _ _)
  let h : X → ℝ := fun x ↦
    (max (-φ x - s) 0) ^ a * (cω ^ n * Real.exp ((n : ℝ) * F x))
  have hh_cont : Continuous h :=
    ((hφ.continuous.neg.sub continuous_const).max continuous_const).rpow_const
      (fun _ ↦ Or.inr ha.le) |>.mul
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul hF)))
  have hh_nn : ∀ x : X, 0 ≤ h x := fun x ↦ by
    dsimp only [h]
    exact mul_nonneg (Real.rpow_nonneg (le_max_right _ _) a) (by positivity)
  let maω : X → ℝ := hωX.maRatio ω₀ hn
  have hmaω_cont : Continuous maω := (hωX.contMDiff_maRatio ω₀ hn).continuous
  have hmaω_pos : ∀ x : X, 0 < maω x := fun x ↦ hωX.maRatio_pos hω hn x
  let h₀ : X → ℝ := fun x ↦ h x * (maω x)⁻¹
  have hh₀_cont : Continuous h₀ := hh_cont.mul (hmaω_cont.inv₀ fun x ↦ (hmaω_pos x).ne')
  have hh₀_nn : ∀ x : X, 0 ≤ h₀ x := fun x ↦ mul_nonneg (hh_nn x) (inv_nonneg.mpr (hmaω_pos x).le)
  choose gk hgk_pos hgk_gt hgk_le using fun k : ℕ ↦
    exists_smooth_pos_density_approx (E := E) hh₀_cont hh₀_nn k
  let ρk : ℕ → X → ℝ := fun k x ↦ maω x * gk k x
  have hρk_cont : ∀ k : ℕ, Continuous (ρk k) := fun k ↦ hmaω_cont.mul (gk k).contMDiff.continuous
  have hρk_pos : ∀ k : ℕ, ∀ x : X, 0 < ρk k x := fun k x ↦ mul_pos (hmaω_pos x) (hgk_pos k x)
  have hρk_gt : ∀ k : ℕ, ∀ x : X, h x < ρk k x := fun k x ↦ by
    have h1 := mul_lt_mul_of_pos_left (hgk_gt k x) (hmaω_pos x)
    have heq : maω x * h₀ x = h x := by
      dsimp only [h₀]; field_simp [(hmaω_pos x).ne']
    rwa [heq] at h1
  have hρk_le : ∀ k : ℕ, ∀ x : X, ρk k x ≤ h x + maω x * (2 : ℝ)⁻¹ ^ (k + 1) := fun k x ↦ by
    have h1 := mul_le_mul_of_nonneg_left (hgk_le k x) (hmaω_pos x).le
    have heq : maω x * (h₀ x + (2 : ℝ)⁻¹ ^ (k + 1)) = h x + maω x * (2 : ℝ)⁻¹ ^ (k + 1) := by
      dsimp only [h₀]; field_simp [(hmaω_pos x).ne']
    rwa [heq] at h1
  let Ask : ℕ → ℝ := fun k ↦ Vω⁻¹ * ∫ x : X, ρk k x ∂hωX.kahlerVolMeasure
  have hAsk_pos : ∀ k : ℕ, 0 < Ask k := fun k ↦ by
    have hint_pos : 0 < ∫ x : X, ρk k x ∂hωX.kahlerVolMeasure := by
      have := hωX.isOpenPosMeasure_kahlerVolMeasure
      exact (integral_pos_iff_support_of_nonneg (fun x ↦ (hρk_pos k x).le)
        (continuous_integrable (hρk_cont k))).mpr (by
          have hsupp : Function.support (ρk k) = Set.univ := by
            ext x; simp [(hρk_pos k x).ne']
          rw [hsupp]
          exact hωX.kahlerVolMeasure_univ_pos)
    exact mul_pos (inv_pos.mpr hVω_pos) hint_pos
  have hgk_int : ∀ k : ℕ, ∫ x : X, gk k x ∂hω.kahlerVolMeasure = Vω * Ask k := fun k ↦ by
    have hdens : (fun x : X ↦ ENNReal.ofReal (hωX.maRatio ω₀ hn x)) =
        fun x : X ↦ ((hωX.maRatio ω₀ hn x).toNNReal : ℝ≥0∞) := rfl
    rw [hωX.kahlerVolMeasure_eq_withDensity_maRatio hω hn, hdens,
      integral_withDensity_eq_integral_smul hmaω_cont.measurable.real_toNNReal]
    simp only [NNReal.smul_def, smul_eq_mul]
    simp_rw [Real.coe_toNNReal _ (hmaω_pos _).le]
    change ∫ x : X, ρk k x ∂hωX.kahlerVolMeasure = _
    dsimp only [Ask]
    rw [← mul_assoc, mul_inv_cancel₀ hVω_pos.ne', one_mul]
  let fk : ℕ → C^∞⟮𝓘(ℝ, E), X; 𝓘(ℝ, ℝ), ℝ⟯ := fun k ↦ (Ask k)⁻¹ • gk k
  have hfk_pos : ∀ k : ℕ, ∀ x : X, 0 < fk k x := fun k x ↦
    mul_pos (inv_pos.mpr (hAsk_pos k)) (hgk_pos k x)
  have hfk_int : ∀ k : ℕ,
      ∫ x : X, fk k x ∂hω.kahlerVolMeasure = (hω.kahlerVolMeasure Set.univ).toReal := fun k ↦ by
    change ∫ x : X, (Ask k)⁻¹ * gk k x ∂hω.kahlerVolMeasure = Vω
    rw [integral_const_mul, hgk_int k]
    field_simp [(hAsk_pos k).ne']
  choose ψ hψ_mem hψ_sup hψ_ma using fun k : ℕ ↦
    hω.smoothYau_exists hn hn0 (fk k) (hfk_pos k) (hfk_int k)
  refine ⟨ψ, Ask, hψ_mem, hψ_sup, hAsk_pos, ?_, ?_⟩
  · have hdom_int : Integrable (fun x : X ↦ h x + maω x) hωX.kahlerVolMeasure :=
      continuous_integrable (hh_cont.add hmaω_cont)
    have htend : Tendsto (fun k ↦ ∫ x : X, ρk k x ∂hωX.kahlerVolMeasure) atTop
        (𝓝 (∫ x : X, h x ∂hωX.kahlerVolMeasure)) := by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ h x + maω x)
        (fun k ↦ (hρk_cont k).aestronglyMeasurable) hdom_int
        (fun k ↦ Eventually.of_forall fun x ↦ ?_)
        (Eventually.of_forall fun x ↦ ?_)
      · rw [Real.norm_of_nonneg (hρk_pos k x).le]
        have hpow_le : (2 : ℝ)⁻¹ ^ (k + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
        linarith [hρk_le k x, mul_le_mul_of_nonneg_left hpow_le (hmaω_pos x).le]
      · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by
            have h0 : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1)) atTop (𝓝 0) :=
              (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
                (tendsto_add_atTop_nat 1)
            simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul h0))
          (fun k ↦ (hρk_gt k x).le) (fun k ↦ hρk_le k x)
    let Ωs : Set X := {z : X | 0 < -φ z - s}
    have hΩs_open : IsOpen Ωs := isOpen_lt continuous_const (hφ.continuous.neg.sub continuous_const)
    have hset_eq : ∫ x : X, h x ∂hωX.kahlerVolMeasure =
        ∫ x in Ωs, (-φ x - s) ^ a * (cω ^ n * Real.exp ((n : ℝ) * F x)) ∂hωX.kahlerVolMeasure := by
      rw [← setIntegral_univ, ← Set.union_compl_self Ωs,
        setIntegral_union disjoint_compl_right hΩs_open.measurableSet.compl
          (continuous_integrable hh_cont).integrableOn
          (continuous_integrable hh_cont).integrableOn]
      have h1 : ∫ x in Ωs, h x ∂hωX.kahlerVolMeasure =
          ∫ x in Ωs, (-φ x - s) ^ a * (cω ^ n * Real.exp ((n : ℝ) * F x))
            ∂hωX.kahlerVolMeasure := by
        refine setIntegral_congr_fun hΩs_open.measurableSet fun x hx ↦ ?_
        have hpos : 0 < -φ x - s := hx
        simp [h, max_eq_left hpos.le]
      have h2 : ∫ x in Ωsᶜ, h x ∂hωX.kahlerVolMeasure = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
        have hle : -φ x - s ≤ 0 := not_lt.mp hx
        simp [h, max_eq_right hle, Real.zero_rpow ha.ne']
      rw [h1, h2, add_zero]
    have hAs_eq : As = Vω⁻¹ * ∫ x : X, h x ∂hωX.kahlerVolMeasure := by
      rw [hset_eq]
      dsimp only [As]
      have hmul_fn : (fun x : X ↦ (-φ x - s) ^ a * (cω ^ n * Real.exp ((n : ℝ) * F x))) =
          fun x : X ↦ cω ^ n * ((-φ x - s) ^ a * Real.exp ((n : ℝ) * F x)) := by
        funext x; ring
      rw [hmul_fn, MeasureTheory.integral_const_mul]
      ring
    rw [hAs_eq]
    exact tendsto_const_nhds.mul htend
  · intro k x
    let ε : ℝ := Cε * Ask k ^ ((1 : ℝ) / ((n : ℝ) + a))
    let Λ : ℝ := CΛ * Ask k ^ ((1 : ℝ) / a)
    have hε_pos : 0 < ε := mul_pos hCε_pos (Real.rpow_pos_of_pos (hAsk_pos k) _)
    have hΛ_pos : 0 < Λ := mul_pos hCΛ_pos (Real.rpow_pos_of_pos (hAsk_pos k) _)
    have hψ_np : ∀ y : X, ψ k y ≤ 0 := by
      intro y
      have hbdd : BddAbove (Set.range (ψ k)) := by
        rw [← Set.image_univ]
        exact (isCompact_univ.image (ψ k).contMDiff.continuous).bddAbove
      rw [← hψ_sup k]
      exact le_csSup hbdd ⟨y, rfl⟩
    let Φ : X → ℝ := fun y ↦ -ε * (-ψ k y + Λ) ^ b - φ y - s
    suffices hΦ_np : ∀ y : X, Φ y ≤ 0 by
      have hy := hΦ_np x
      dsimp only [Φ, ε, Λ] at hy
      linarith
    have hΦ_cont : Continuous Φ :=
      (continuous_const.mul (((ψ k).contMDiff.continuous.neg.add continuous_const).rpow_const
        fun y ↦ Or.inl (by
          simp only [Pi.add_apply, Pi.neg_apply]
          dsimp only [Λ] at hΛ_pos
          linarith [hψ_np y]))).sub
        hφ.continuous |>.sub continuous_const
    obtain ⟨x₀, _, hx₀_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hΦ_cont.continuousOn
    have hmax_all : ∀ y : X, Φ y ≤ Φ x₀ := fun y ↦ isMaxOn_iff.1 hx₀_max y (mem_univ y)
    by_cases hx₀_s : -φ x₀ - s ≤ 0
    · intro y
      have hterm1 : -ε * (-ψ k x₀ + Λ) ^ b ≤ 0 := by
        have : 0 ≤ ε * (-ψ k x₀ + Λ) ^ b :=
          mul_nonneg hε_pos.le (Real.rpow_nonneg (by linarith [hψ_np x₀]) b)
        linarith
      exact (hmax_all y).trans (by dsimp only [Φ]; linarith)
    · push Not at hx₀_s
      have hΦ_c2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 Φ := by
        have h1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 (fun y : X ↦ -ψ k y + Λ) :=
          ((ψ k).contMDiff.of_le (by simp)).neg.add contMDiff_const
        have h2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 (fun y : X ↦ (-ψ k y + Λ) ^ b) := by
          intro y
          have hy_pos : 0 < -ψ k y + Λ := by linarith [hψ_np y]
          exact ((Real.contDiffAt_rpow_const_of_ne hy_pos.ne').contMDiffAt).comp y (h1 y)
        exact ((contMDiff_const.mul h2).sub hφ).sub contMDiff_const
      have hbox_Φ_nonpos :
          boxOp hωX hn hOp x₀ (c2PerturbedFormAt E ω₀ φ x₀) (hH x₀)
            (c2IDelDelBarAt E Φ x₀) ≤ 0 := by
        have hzero : boxOp hωX hn hOp x₀ (c2PerturbedFormAt E ω₀ φ x₀) (hH x₀) 0 = 0 := by
          simp
        rw [← hzero]
        exact boxOp_mono hωX hn hOp x₀ _ (hH x₀) (hlam x₀) fun v ↦
          c2IDelDelBarAt_nonpos_of_isMax (E := E) hΦ_c2 hmax_all v
      let η : X → ℝ := fun y ↦ -ε * (-ψ k y + Λ) ^ b
      have hη_c2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 η := by
        have h1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 (fun y : X ↦ -ψ k y + Λ) :=
          ((ψ k).contMDiff.of_le (by simp)).neg.add contMDiff_const
        have h2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 (fun y : X ↦ (-ψ k y + Λ) ^ b) := by
          intro y
          have hy_pos : 0 < -ψ k y + Λ := by linarith [hψ_np y]
          exact ((Real.contDiffAt_rpow_const_of_ne hy_pos.ne').contMDiffAt).comp y (h1 y)
        exact contMDiff_const.mul h2
      have hΦ_split : c2IDelDelBarAt E Φ x₀ =
          c2IDelDelBarAt E η x₀ - c2IDelDelBarAt E φ x₀ := by
        have h1 : Φ = fun y ↦ (η y - φ y) - s := rfl
        rw [h1, c2IDelDelBarAt_sub (hη_c2.sub hφ) contMDiff_const x₀,
          c2IDelDelBarAt_const s x₀, sub_zero, c2IDelDelBarAt_sub hη_c2 hφ x₀]
      have hshift_x₀ : 0 < -ψ k x₀ + Λ := by linarith [hψ_np x₀]
      have hbar := boxOp_neg_rpow_shift_ge hωX hn hOp x₀ (c2PerturbedFormAt E ω₀ φ x₀) (hH x₀)
        (hlam x₀) ((ψ k).contMDiff.of_le (by simp)) hε_pos hb_pos hb_lt1 hshift_x₀
      have hself := boxOp_perturbed_self_eq_one hωX hn hOp x₀ (hH x₀) (hlam x₀)
      have hpot := boxOp_smooth_potential_ge hωX hn hn0 hOp hω x₀ (hH x₀) (hlam x₀)
        (heqn x₀) (hψ_mem k)
      have hma_comp : hωX.maRatio (ω₀.perturbedForm (ψ k)) hn x₀ = ρk k x₀ / Ask k := by
        refine hωX.maRatio_eq_of_wedgePow_eq hn (f := fun y ↦ ρk k y / Ask k) (fun y ↦ ?_) x₀
        rw [hω.wedgePow_eq_maRatio_smul (ω₀.perturbedForm (ψ k)) hn y, hψ_ma k y,
          hωX.wedgePow_eq_maRatio_smul ω₀ hn y, smul_smul]
        congr 1
        dsimp only [fk, ρk, maω]
        change (Ask k)⁻¹ * gk k y * hωX.maRatio ω₀ hn y = hωX.maRatio ω₀ hn y * gk k y / Ask k
        ring
      have hratio_ge : (-φ x₀ - s) ^ a / Ask k ≤
          hωX.maRatio (ω₀.perturbedForm (ψ k)) hn x₀ / (cω ^ n * Real.exp ((n : ℝ) * F x₀)) := by
        rw [hma_comp]
        have hnum : (-φ x₀ - s) ^ a * (cω ^ n * Real.exp ((n : ℝ) * F x₀)) ≤ ρk k x₀ := by
          have hh_x₀ : h x₀ = (-φ x₀ - s) ^ a * (cω ^ n * Real.exp ((n : ℝ) * F x₀)) := by
            simp [h, max_eq_left hx₀_s.le]
          rw [← hh_x₀]
          exact (hρk_gt k x₀).le
        have hden_pos : 0 < cω ^ n * Real.exp ((n : ℝ) * F x₀) :=
          mul_pos (pow_pos hcω n) (Real.exp_pos _)
        rw [div_div, div_le_div_iff₀ (hAsk_pos k) (mul_pos (hAsk_pos k) hden_pos)]
        calc (-φ x₀ - s) ^ a * (Ask k * (cω ^ n * Real.exp ((n : ℝ) * F x₀)))
            = ((-φ x₀ - s) ^ a * (cω ^ n * Real.exp ((n : ℝ) * F x₀))) * Ask k := by ring
          _ ≤ ρk k x₀ * Ask k := mul_le_mul_of_nonneg_right hnum (hAsk_pos k).le
      have hpot' : (n : ℝ) * γ ^ ((1 : ℝ) / (n : ℝ)) *
            ((-φ x₀ - s) ^ a / Ask k) ^ ((1 : ℝ) / (n : ℝ)) -
            boxOp hωX hn hOp x₀ (c2PerturbedFormAt E ω₀ φ x₀) (hH x₀) (ω₀.1 x₀) ≤
          boxOp hωX hn hOp x₀ (c2PerturbedFormAt E ω₀ φ x₀) (hH x₀)
            (c2IDelDelBarAt E (ψ k) x₀) := by
        refine le_trans ?_ hpot
        have hcoef_nn : 0 ≤ (n : ℝ) * γ ^ ((1 : ℝ) / (n : ℝ)) :=
          mul_nonneg hn_pos.le (Real.rpow_nonneg hOp.gamma_pos.le _)
        have hpow_le := Real.rpow_le_rpow
          (div_nonneg (Real.rpow_nonneg hx₀_s.le a) (hAsk_pos k).le) hratio_ge
          (div_nonneg zero_le_one hn_pos.le)
        linarith [mul_le_mul_of_nonneg_left hpow_le hcoef_nn]
      have hcoef_le1 : ε * b * (-ψ k x₀ + Λ) ^ (b - 1) ≤ 1 := by
        have hshift_ge : Λ ≤ -ψ k x₀ + Λ := by linarith [hψ_np x₀]
        have hpow_le : (-ψ k x₀ + Λ) ^ (b - 1) ≤ Λ ^ (b - 1) :=
          Real.rpow_le_rpow_of_nonpos hΛ_pos hshift_ge (by linarith)
        have hΛ_id : ε * b * Λ ^ (b - 1) = 1 := by
          dsimp only [Λ]
          rw [Real.mul_rpow hCΛ_pos.le (Real.rpow_nonneg (hAsk_pos k).le _),
            ← Real.rpow_mul (hAsk_pos k).le]
          dsimp only [CΛ, ε]
          rw [← Real.rpow_mul (mul_nonneg hCε_pos.le hb_pos.le)]
          have hb_sub : b - 1 = -(1 - b) := by ring
          have he1 : (1 : ℝ) / (1 - b) * (b - 1) = -1 := by
            rw [hb_sub]; field_simp [h1b_pos.ne']
          have he2 : (1 : ℝ) / a * (b - 1) = -(1 : ℝ) / ((n : ℝ) + a) := by
            rw [hb_sub, h1b_eq]; field_simp [ha.ne', hna_pos.ne']
          rw [he1, he2, neg_div, Real.rpow_neg_one, Real.rpow_neg (hAsk_pos k).le]
          have hεb_ne : Cε * b ≠ 0 := (mul_pos hCε_pos hb_pos).ne'
          have hAsk_ne : Ask k ^ ((1 : ℝ) / ((n : ℝ) + a)) ≠ 0 :=
            (Real.rpow_pos_of_pos (hAsk_pos k) _).ne'
          field_simp [hεb_ne, hAsk_ne]
        calc ε * b * (-ψ k x₀ + Λ) ^ (b - 1)
            ≤ ε * b * Λ ^ (b - 1) :=
              mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hε_pos.le hb_pos.le)
          _ = 1 := hΛ_id
      have hbox_ω_pos :
          0 < boxOp hωX hn hOp x₀ (c2PerturbedFormAt E ω₀ φ x₀) (hH x₀) (ω₀.1 x₀) :=
        boxOp_pos_of_tames hωX hn hn0 hOp x₀ _ (hH x₀) (hlam x₀)
          (fun v hv ↦ by
            simpa only [SmoothBundleForm.eval₂_apply] using
              SmoothTwoForm.tames_iff.mp hω.tames x₀ v hv)
      rw [hΦ_split, boxOp_sub, hself] at hbox_Φ_nonpos
      have hcomb : (n : ℝ) * γ ^ ((1 : ℝ) / (n : ℝ)) * (ε * b) * (-ψ k x₀ + Λ) ^ (b - 1) *
          ((-φ x₀ - s) ^ a / Ask k) ^ ((1 : ℝ) / (n : ℝ)) ≤ 1 := by
        have hmul_pot := mul_le_mul_of_nonneg_left hpot'
          (mul_nonneg (mul_nonneg hε_pos.le hb_pos.le) (Real.rpow_nonneg hshift_x₀.le (b - 1)))
        have hω_nn : 0 ≤ (1 - ε * b * (-ψ k x₀ + Λ) ^ (b - 1)) *
            boxOp hωX hn hOp x₀ (c2PerturbedFormAt E ω₀ φ x₀) (hH x₀) (ω₀.1 x₀) :=
          mul_nonneg (by linarith) hbox_ω_pos.le
        linarith
      have hna_ratio_pos : 0 < (n : ℝ) / a := div_pos hn_pos ha
      have hcomb_nn : 0 ≤ (n : ℝ) * γ ^ ((1 : ℝ) / (n : ℝ)) * (ε * b) * (-ψ k x₀ + Λ) ^ (b - 1) *
          ((-φ x₀ - s) ^ a / Ask k) ^ ((1 : ℝ) / (n : ℝ)) :=
        mul_nonneg
          (mul_nonneg
            (mul_nonneg (mul_nonneg hn_pos.le (Real.rpow_nonneg hOp.gamma_pos.le _))
              (mul_nonneg hε_pos.le hb_pos.le))
            (Real.rpow_nonneg hshift_x₀.le _))
          (Real.rpow_nonneg (div_nonneg (Real.rpow_nonneg hx₀_s.le a) (hAsk_pos k).le) _)
      have hpow_comb := Real.rpow_le_rpow hcomb_nn hcomb hna_ratio_pos.le
      rw [Real.one_rpow] at hpow_comb
      let K_const : ℝ := (n : ℝ) * γ ^ ((1 : ℝ) / (n : ℝ)) * b
      have hK_pos : 0 < K_const :=
        mul_pos (mul_pos hn_pos (Real.rpow_pos_of_pos hOp.gamma_pos _)) hb_pos
      have hrew_lhs : ((n : ℝ) * γ ^ ((1 : ℝ) / (n : ℝ)) * (ε * b) * (-ψ k x₀ + Λ) ^ (b - 1) *
          ((-φ x₀ - s) ^ a / Ask k) ^ ((1 : ℝ) / (n : ℝ))) ^ ((n : ℝ) / a) =
          (K_const * ε) ^ ((n : ℝ) / a) * (-ψ k x₀ + Λ) ^ (-b) *
            ((-φ x₀ - s) * Ask k ^ (-(1 : ℝ) / a)) := by
        have hsplit1 : (n : ℝ) * γ ^ ((1 : ℝ) / (n : ℝ)) * (ε * b) * (-ψ k x₀ + Λ) ^ (b - 1) *
            ((-φ x₀ - s) ^ a / Ask k) ^ ((1 : ℝ) / (n : ℝ)) =
            ((K_const * ε) * (-ψ k x₀ + Λ) ^ (b - 1)) *
              (((-φ x₀ - s) ^ a / Ask k) ^ ((1 : ℝ) / (n : ℝ))) := by
          dsimp only [K_const]; ring
        have hfac1_nn : 0 ≤ (K_const * ε) * (-ψ k x₀ + Λ) ^ (b - 1) :=
          mul_nonneg (mul_nonneg hK_pos.le hε_pos.le) (Real.rpow_nonneg hshift_x₀.le _)
        have hfac2_nn : 0 ≤ ((-φ x₀ - s) ^ a / Ask k) ^ ((1 : ℝ) / (n : ℝ)) :=
          Real.rpow_nonneg (div_nonneg (Real.rpow_nonneg hx₀_s.le a) (hAsk_pos k).le) _
        rw [hsplit1, Real.mul_rpow hfac1_nn hfac2_nn,
          Real.mul_rpow (mul_nonneg hK_pos.le hε_pos.le) (Real.rpow_nonneg hshift_x₀.le _),
          ← Real.rpow_mul hshift_x₀.le, ← Real.rpow_mul
            (div_nonneg (Real.rpow_nonneg hx₀_s.le a) (hAsk_pos k).le),
          Real.div_rpow (Real.rpow_nonneg hx₀_s.le a) (hAsk_pos k).le,
          ← Real.rpow_mul hx₀_s.le]
        have hb_sub : b - 1 = -(1 - b) := by ring
        have he1 : (b - 1) * ((n : ℝ) / a) = -b := by
          rw [hb_sub, h1b_eq]; dsimp only [b]; field_simp [ha.ne', hna_pos.ne']
        have he2 : (1 : ℝ) / (n : ℝ) * ((n : ℝ) / a) = (1 : ℝ) / a := by
          field_simp [hn_pos.ne', ha.ne']
        have he3 : a * ((1 : ℝ) / a) = 1 := mul_one_div_cancel ha.ne'
        rw [he1, he2, he3, Real.rpow_one, div_eq_mul_inv, neg_div, Real.rpow_neg (hAsk_pos k).le]
        congr 1
      rw [hrew_lhs] at hpow_comb
      have hε_pow_id : (K_const * ε) ^ ((n : ℝ) / a) * Ask k ^ (-(1 : ℝ) / a) = ε⁻¹ := by
        have hCε_eq : Cε = K_const ^ (-b) := by
          dsimp only [Cε, K_const]; congr 1; ring
        have hε_eq : ε = K_const ^ (-b) * Ask k ^ ((1 : ℝ) / ((n : ℝ) + a)) := by
          rw [← hCε_eq]
        rw [hε_eq, ← mul_assoc, ← Real.rpow_one_add' hK_pos.le (by linarith [hb_lt1] : 1 + -b ≠ 0),
          Real.mul_rpow (Real.rpow_pos_of_pos hK_pos _).le
            (Real.rpow_pos_of_pos (hAsk_pos k) _).le,
          ← Real.rpow_mul hK_pos.le, ← Real.rpow_mul (hAsk_pos k).le,
          mul_assoc, ← Real.rpow_add (hAsk_pos k),
          mul_inv_rev, ← Real.rpow_neg hK_pos.le, ← Real.rpow_neg (hAsk_pos k).le]
        have heK : (1 + -b) * ((n : ℝ) / a) = -(-b) := by
          have h1 : 1 + -b = 1 - b := by ring
          rw [h1, h1b_eq]; dsimp only [b]; field_simp [ha.ne', hna_pos.ne']
        have heA : (1 : ℝ) / ((n : ℝ) + a) * ((n : ℝ) / a) + -(1 : ℝ) / a =
            -((1 : ℝ) / ((n : ℝ) + a)) := by
          field_simp [ha.ne', hna_pos.ne']; ring
        rw [heK, heA, mul_comm (Ask k ^ _)]
      have hfinal : ε⁻¹ * (-ψ k x₀ + Λ) ^ (-b) * (-φ x₀ - s) ≤ 1 := by
        calc ε⁻¹ * (-ψ k x₀ + Λ) ^ (-b) * (-φ x₀ - s)
            = ((K_const * ε) ^ ((n : ℝ) / a) * Ask k ^ (-(1 : ℝ) / a)) *
                (-ψ k x₀ + Λ) ^ (-b) * (-φ x₀ - s) := by rw [hε_pow_id]
          _ = (K_const * ε) ^ ((n : ℝ) / a) * (-ψ k x₀ + Λ) ^ (-b) *
                ((-φ x₀ - s) * Ask k ^ (-(1 : ℝ) / a)) := by ring
          _ ≤ 1 := hpow_comb
      rw [Real.rpow_neg hshift_x₀.le, mul_comm ε⁻¹, ← mul_inv_rev,
        inv_mul_le_iff₀ (mul_pos hε_pos (Real.rpow_pos_of_pos hshift_x₀ _)), mul_one] at hfinal
      intro y
      exact (hmax_all y).trans (by dsimp only [Φ]; linarith)

end AuxiliaryBarrier

end Papers.arxiv_2207_08983
end
