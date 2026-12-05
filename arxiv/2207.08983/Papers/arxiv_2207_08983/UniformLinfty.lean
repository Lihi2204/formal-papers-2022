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

public import Papers.arxiv_2207_08983.EntropyEnergy

/-!
# Uniform $L^\infty$ Estimates for Fully Nonlinear Equations (Theorem 2)

Formalization of **Theorem 2** in Bin Guo and Duong H. Phong,
*Uniform entropy and energy bounds for fully non-linear equations* (`arXiv:2207.08983v1`,
Section 2):

For any compact $n$-dimensional Kähler manifold $(X, \omega_X)$, any Kähler form
$\omega \le \kappa \omega_X$ ($\kappa > 0$), any admissible symmetric cone operator $(f, \Gamma)$
with determinant lower bound $\gamma > 0$, and any $p > n$, every $C^2$ solution $\varphi$ of
$$f(\lambda[h_\varphi]) = c_\omega e^{F_\omega}, \quad \sup_X \varphi = 0, \quad
\lambda[h_\varphi] \in \Gamma$$
satisfies the uniform $L^\infty$ estimate
$$\sup_X |\varphi| \le C$$
where $C > 0$ depends only on $(n, p, \omega_X, \kappa, \gamma)$ and upper bounds for
$c_\omega^n / V_\omega$ and $\mathrm{Ent}_p(e^{n F_\omega})$.

## Main declarations

* `Papers.arxiv_2207_08983.theorem2_linfty_estimate`: **Theorem 2**
  giving uniform $L^\infty$ bounds on $C^2$ solutions $\varphi$ whenever $p > n$.

## Source correspondence

* `main.tex`: Section 2, combining
  Theorem 1, the auxiliary sublevel Monge–Ampère barrier with $a = 1$,
  uniform Tian $\alpha$-invariant, Hölder–Young inequality, and De Giorgi superlevel iteration.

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

section Theorem2Main

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [MeasurableSpace X] [BorelSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X] [Nonempty X]

/-- **Theorem 2** (`\label{thm:main2}` in `main.tex` Section 2):
Let $(X, \omega_X)$ be a compact $n$-dimensional Kähler manifold, and let $\omega$ be a Kähler
form satisfying $\omega \le \kappa \omega_X$ for some $\kappa > 0$. Consider the fully nonlinear
equation
$$f(\lambda[h_\varphi]) = c_\omega e^{F_\omega}, \quad \sup_X \varphi = 0, \quad
\lambda[h_\varphi] \in \Gamma$$
with $(f, \Gamma)$ satisfying structural conditions (1)–(4) and constant $\gamma > 0$. Then for
any $p > n$, any $C^2$ solution $\varphi$ satisfies
$$|\varphi(x)| \le C \quad \text{for all } x \in X,$$
where $C > 0$ depends only on $(n, p, \omega_X, \kappa, \gamma)$ and upper bounds for
$c_\omega^n / V_\omega$ and $\mathrm{Ent}_p(e^{n F_\omega})$. -/
theorem theorem2_linfty_estimate
    {ωX : SmoothTwoForm 𝓘(ℝ, E) X} (hωX : ωX.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (hn0 : 0 < n) {γ : ℝ} (hγ : 0 < γ) {κ : ℝ} (hκ : 0 < κ)
    {p Mvol K : ℝ} (hp : (n : ℝ) < p) (hMvol : 0 < Mvol) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ},
        IsAdmissibleConeOperator n Γ f γ →
        ∀ {ω₀ : SmoothTwoForm 𝓘(ℝ, E) X} (hω : ω₀.IsKahler E),
          (∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
            ω₀.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x v] ≤
              κ * ωX.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x v]) →
          ∀ {cω : ℝ} {F : X → ℝ} {φ : X → ℝ},
            Continuous F →
            cω ^ n / (hω.kahlerVolMeasure Set.univ).toReal ≤ Mvol →
            ∫ x : X, Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure =
              (hωX.kahlerVolMeasure Set.univ).toReal →
            ∫ x : X, Real.exp ((n : ℝ) * F x) * |F x| ^ p ∂hωX.kahlerVolMeasure ≤ K →
            ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 φ →
            sSup (Set.range φ) = 0 →
            (∀ x : X, relEigenvalues hωX hn x (c2PerturbedFormAt E ω₀ φ x)
              (fun u w ↦ c2PerturbedFormAt_invariant hω.invariant φ x u w) ∈ Γ) →
            (∀ x : X, f (relEigenvalues hωX hn x (c2PerturbedFormAt E ω₀ φ x)
              (fun u w ↦ c2PerturbedFormAt_invariant hω.invariant φ x u w)) =
                cω * Real.exp (F x)) →
            ∀ x : X, |φ x| ≤ C := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hp_pos : 0 < p := lt_trans hn_pos hp
  have hp_gt1 : 1 < p := lt_of_le_of_lt hn_ge1 hp
  let VX : ℝ := (hωX.kahlerVolMeasure Set.univ).toReal
  have hVX_pos : 0 < VX :=
    ENNReal.toReal_pos (hωX.kahlerVolMeasure_univ_pos).ne' (measure_ne_top _ _)
  obtain ⟨_, _, Ce, _, _, hCe, hT1⟩ :=
    theorem1_trudinger_and_energy hωX hn hn0 hγ hκ hp_pos zero_lt_one
      (fun hlt ↦ (not_lt_of_gt hp hlt).elim) hMvol hK
  obtain ⟨β, CX, hβ, hCX, hTian⟩ := exists_uniform_tian_alpha_of_le_smul hωX hn hκ
  obtain ⟨Cp, hCp, hHY⟩ := holderYoung_rpow_exp_scaled hp_pos
  -- Uniform constants for the `a = 1` auxiliary Monge–Ampère barrier and De Giorgi step.
  let b : ℝ := (n : ℝ) / ((n : ℝ) + 1)
  have hb_pos : 0 < b := by positivity
  have hb_lt1 : b < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  let Cε : ℝ := (γ ^ ((1 : ℝ) / (n : ℝ)) * ((n : ℝ) * b)) ^ (-b)
  let CΛ : ℝ := (Cε * b) ^ ((1 : ℝ) / (1 - b))
  have hCε_pos : 0 < Cε := Real.rpow_pos_of_pos (by positivity) (-b)
  have hCΛ_pos : 0 < CΛ := Real.rpow_pos_of_pos (by positivity) _
  let inv_b : ℝ := ((n : ℝ) + 1) / (n : ℝ)
  have hinv_b_pos : 0 < inv_b := div_pos (by linarith) hn_pos
  let C9 : ℝ := Cε ^ inv_b * (2 * max 1 CΛ)
  have hC9_pos : 0 < C9 := mul_pos (Real.rpow_pos_of_pos hCε_pos _)
    (mul_pos zero_lt_two (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
  let α₀ : ℝ := β / (2 * C9)
  have hα₀_pos : 0 < α₀ := div_pos hβ (mul_pos zero_lt_two hC9_pos)
  let M1 : ℝ := VX + Ce
  have hM1_pos : 0 < M1 := add_pos hVX_pos hCe
  let Cexp : ℝ := Real.exp (α₀ * C9 * Mvol * M1) * CX
  have hCexp_pos : 0 < Cexp := mul_pos (Real.exp_pos _) hCX
  let Chy : ℝ := (α₀ / 2) ^ (-p) * ((2 : ℝ) ^ p * (VX + (n : ℝ) ^ p * K) + Cp * Cexp)
  have hChy_pos : 0 < Chy :=
    mul_pos (Real.rpow_pos_of_pos (div_pos hα₀_pos zero_lt_two) _)
      (add_pos (mul_pos (Real.rpow_pos_of_pos zero_lt_two _)
        (add_pos hVX_pos (mul_pos (Real.rpow_pos_of_pos hn_pos _) hK)))
        (mul_pos hCp hCexp_pos))
  let B : ℝ := Chy ^ ((1 : ℝ) / p) * Mvol ^ ((1 : ℝ) / (n : ℝ))
  have hB_pos : 0 < B := mul_pos (Real.rpow_pos_of_pos hChy_pos _) (Real.rpow_pos_of_pos hMvol _)
  let β₀ : ℝ := (p - (n : ℝ)) / (p * (n : ℝ))
  have hβ₀_pos : 0 < β₀ := div_pos (sub_pos.mpr hp) (mul_pos hp_pos hn_pos)
  let s0 : ℝ := max 1 (M1 * (2 * B) ^ ((1 : ℝ) / β₀))
  have hs0_pos : 0 < s0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hr_lt1 : (2 : ℝ) ^ (-β₀) < 1 := by
    have h1 : (2 : ℝ) ^ (-β₀) < (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
    simpa using h1
  let Sinf : ℝ := s0 + (1 - (2 : ℝ) ^ (-β₀))⁻¹
  have hSinf_pos : 0 < Sinf := add_pos hs0_pos (inv_pos.mpr (sub_pos.mpr hr_lt1))
  refine ⟨Sinf, hSinf_pos, ?_⟩
  intro Γ f hOp ω₀ hω hω_le cω F φ hF hMvol_le hF_norm hF_ent hφ_c2 hφ_sup hlam heqn
  have hcω : 0 < cω := by
    let x₀ : X := Classical.arbitrary X
    have hpos : 0 < cω * Real.exp (F x₀) := heqn x₀ ▸ hOp.pos_on (hlam x₀)
    exact pos_of_mul_pos_left hpos (Real.exp_pos (F x₀)).le
  have := hωX.isOpenPosMeasure_kahlerVolMeasure
  have hφ_np : ∀ x : X, φ x ≤ 0 := by
    intro x
    have hbdd : BddAbove (Set.range φ) := by
      rw [← Set.image_univ]; exact (isCompact_univ.image hφ_c2.continuous).bddAbove
    rw [← hφ_sup]
    exact le_csSup hbdd ⟨x, rfl⟩
  have hEn1 := (hT1 hOp hω hω_le hF hMvol_le hF_norm hF_ent hφ_c2 hφ_sup hlam heqn).2
  rw [mul_one] at hEn1
  -- Weighted `L¹(e^{nF} ω_X^n)` bound `∫ (-φ) e^{nF} ω_X^n ≤ M1`.
  have hL1_F : ∫ x : X, (-φ x) * Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure ≤ M1 := by
    have h1_cont : Continuous (fun x : X ↦ (-φ x) * Real.exp ((n : ℝ) * F x)) :=
      hφ_c2.continuous.neg.mul
        (Real.continuous_exp.comp (continuous_const.mul hF))
    have h2_cont : Continuous (fun x : X ↦ Real.exp ((n : ℝ) * F x)) :=
      Real.continuous_exp.comp (continuous_const.mul hF)
    have h3_cont : Continuous (fun x : X ↦ (-φ x) ^ p * Real.exp ((n : ℝ) * F x)) :=
      ((hφ_c2.continuous.neg).rpow_const fun _ ↦ Or.inr hp_pos.le).mul h2_cont
    calc ∫ x : X, (-φ x) * Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure
        ≤ ∫ x : X, (Real.exp ((n : ℝ) * F x) + (-φ x) ^ p * Real.exp ((n : ℝ) * F x))
            ∂hωX.kahlerVolMeasure := by
          refine integral_mono (continuous_integrable h1_cont)
            (continuous_integrable (h2_cont.add h3_cont)) fun x ↦ ?_
          have hx_nn : 0 ≤ -φ x := by linarith [hφ_np x]
          have hpow : -φ x ≤ 1 + (-φ x) ^ p := by
            rcases le_total (-φ x) 1 with hle1 | hgt1
            · linarith [Real.rpow_nonneg hx_nn p]
            · calc -φ x = (-φ x) ^ (1 : ℝ) := (Real.rpow_one _).symm
                _ ≤ 1 + (-φ x) ^ p := by
                    linarith [Real.rpow_le_rpow_of_exponent_le hgt1 hp_gt1.le]
          nlinarith [Real.exp_pos ((n : ℝ) * F x),
            mul_le_mul_of_nonneg_right hpow (Real.exp_pos ((n : ℝ) * F x)).le]
      _ = VX + ∫ x : X, (-φ x) ^ p * Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure := by
          rw [integral_add (continuous_integrable h2_cont) (continuous_integrable h3_cont), hF_norm]
      _ ≤ M1 := add_le_add_right hEn1 VX
  -- Sublevel measure `φ_sub s = ∫_{-φ - s > 0} e^{nF} ω_X^n`.
  let φ_sub : ℝ → ℝ := fun s ↦
    ∫ x in {z : X | 0 < -φ z - s}, Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure
  have hφ_sub_nn : ∀ s : ℝ, 0 ≤ φ_sub s := fun _ ↦
    setIntegral_nonneg_of_ae (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  have hφ_sub_anti : ∀ {s₁ s₂ : ℝ}, s₁ ≤ s₂ → φ_sub s₂ ≤ φ_sub s₁ := by
    intro s₁ s₂ hs12
    have h2_cont : Continuous (fun x : X ↦ Real.exp ((n : ℝ) * F x)) :=
      Real.continuous_exp.comp (continuous_const.mul hF)
    exact setIntegral_mono_set (continuous_integrable h2_cont).integrableOn
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      (Eventually.of_forall fun x (hx : 0 < -φ x - s₂) ↦ show 0 < -φ x - s₁ by linarith)
  have hφ_sub_le : ∀ {s : ℝ}, 0 < s → φ_sub s ≤ M1 / s := by
    intro s hs
    let Ωs : Set X := {z : X | 0 < -φ z - s}
    have hΩs_open : IsOpen Ωs :=
      isOpen_lt continuous_const (hφ_c2.continuous.neg.sub continuous_const)
    have h1_cont : Continuous (fun x : X ↦ (-φ x) * Real.exp ((n : ℝ) * F x)) :=
      hφ_c2.continuous.neg.mul
        (Real.continuous_exp.comp (continuous_const.mul hF))
    have h2_cont : Continuous (fun x : X ↦ Real.exp ((n : ℝ) * F x)) :=
      Real.continuous_exp.comp (continuous_const.mul hF)
    have hs_mul : s * φ_sub s ≤ M1 := by
      calc s * φ_sub s = ∫ x in Ωs, s * Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure :=
            (MeasureTheory.integral_const_mul _ _).symm
        _ ≤ ∫ x in Ωs, (-φ x) * Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure := by
            refine setIntegral_mono_on ((continuous_integrable h2_cont).integrableOn.const_mul _)
              (continuous_integrable h1_cont).integrableOn
              hΩs_open.measurableSet fun x (hx : 0 < -φ x - s) ↦ ?_
            exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        _ ≤ ∫ x : X, (-φ x) * Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure :=
            setIntegral_le_integral (continuous_integrable h1_cont)
              (Eventually.of_forall fun x ↦ mul_nonneg (by linarith [hφ_np x]) (Real.exp_pos _).le)
        _ ≤ M1 := hL1_F
    exact (le_div_iff₀' hs).mpr hs_mul
  -- De Giorgi step: `t * φ_sub (s + t) ≤ B * φ_sub s ^ (1 + β₀)` for `s0 ≤ s`, `0 < t`.
  let Vω : ℝ := (hω.kahlerVolMeasure Set.univ).toReal
  have hVω_pos : 0 < Vω :=
    ENNReal.toReal_pos (hω.kahlerVolMeasure_univ_pos).ne' (measure_ne_top _ _)
  let volRatio : ℝ := cω ^ n / Vω
  have hvolRatio_pos : 0 < volRatio := div_pos (pow_pos hcω n) hVω_pos
  have hvolRatio_le : volRatio ≤ Mvol := hMvol_le
  have hstep : ∀ {s t : ℝ}, s0 ≤ s → 0 < t → t * φ_sub (s + t) ≤ B * φ_sub s ^ (1 + β₀) := by
    intro s t hs_ge ht
    have hs_pos : 0 < s := lt_of_lt_of_le hs0_pos hs_ge
    let Ωs : Set X := {z : X | 0 < -φ z - s}
    have hΩs_open : IsOpen Ωs :=
      isOpen_lt continuous_const (hφ_c2.continuous.neg.sub continuous_const)
    let Is : ℝ := ∫ x in Ωs, (-φ x - s) ^ (1 : ℝ) * Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure
    have hIs_nn : 0 ≤ Is := setIntegral_nonneg hΩs_open.measurableSet fun x (hx : 0 < -φ x - s) ↦
      mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_pos _).le
    have ht_le_Is : t * φ_sub (s + t) ≤ Is := by
      let Ωst : Set X := {z : X | 0 < -φ z - (s + t)}
      have hΩst_open : IsOpen Ωst :=
        isOpen_lt continuous_const (hφ_c2.continuous.neg.sub continuous_const)
      have hsub : Ωst ⊆ Ωs := fun x (hx : 0 < -φ x - (s + t)) ↦ show 0 < -φ x - s by linarith
      have h1_cont : Continuous (fun x : X ↦ Real.exp ((n : ℝ) * F x)) :=
        Real.continuous_exp.comp (continuous_const.mul hF)
      have h2_cont : Continuous (fun x : X ↦ (-φ x - s) ^ (1 : ℝ) * Real.exp ((n : ℝ) * F x)) :=
        ((hφ_c2.continuous.neg.sub continuous_const).rpow_const fun _ ↦ Or.inr zero_le_one).mul
          h1_cont
      calc t * φ_sub (s + t)
          = ∫ x in Ωst, t * Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure :=
            (MeasureTheory.integral_const_mul _ _).symm
        _ ≤ ∫ x in Ωst, (-φ x - s) ^ (1 : ℝ) * Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure := by
            refine setIntegral_mono_on ((continuous_integrable h1_cont).integrableOn.const_mul _)
              (continuous_integrable h2_cont).integrableOn
              hΩst_open.measurableSet fun x (hx : 0 < -φ x - (s + t)) ↦ ?_
            have hle : t ≤ (-φ x - s) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
            exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
        _ ≤ Is := setIntegral_mono_set (continuous_integrable h2_cont).integrableOn
            ((ae_restrict_mem hΩs_open.measurableSet).mono fun x (hx : 0 < -φ x - s) ↦
              mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_pos _).le)
            (Eventually.of_forall fun x hx ↦ hsub hx)
    rcases eq_or_lt_of_le hIs_nn with hIs0 | hIs_pos
    · rw [← hIs0] at ht_le_Is
      exact ht_le_Is.trans (mul_nonneg hB_pos.le (Real.rpow_nonneg (hφ_sub_nn s) _))
    · -- Solve auxiliary Monge–Ampère with `a = 1` on `Ωs`.
      obtain ⟨ψ, Ask, hψ_mem, hψ_sup, hAsk_pos, hAsk_lim, hbar_pt⟩ :=
        exists_aux_mongeAmpere_sublevel_bound hωX hn hn0 hOp hω hF hφ_c2 hlam heqn
          zero_lt_one (s := s)
      let As : ℝ := volRatio * Is
      have hAs_pos : 0 < As := mul_pos hvolRatio_pos hIs_pos
      have hIs_le_M1 : Is ≤ M1 := by
        have h1_cont : Continuous (fun x : X ↦ (-φ x - s) ^ (1 : ℝ) * Real.exp ((n : ℝ) * F x)) :=
          ((hφ_c2.continuous.neg.sub continuous_const).rpow_const fun _ ↦ Or.inr zero_le_one).mul
            (Real.continuous_exp.comp (continuous_const.mul hF))
        have h2_cont : Continuous (fun x : X ↦ (-φ x) * Real.exp ((n : ℝ) * F x)) :=
          hφ_c2.continuous.neg.mul
            (Real.continuous_exp.comp (continuous_const.mul hF))
        calc Is ≤ ∫ x in Ωs, (-φ x) * Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure := by
              refine setIntegral_mono_on (continuous_integrable h1_cont).integrableOn
                (continuous_integrable h2_cont).integrableOn
                hΩs_open.measurableSet fun x (hx : 0 < -φ x - s) ↦ ?_
              rw [Real.rpow_one]
              exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
          _ ≤ ∫ x : X, (-φ x) * Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure :=
              setIntegral_le_integral (continuous_integrable h2_cont)
                (Eventually.of_forall fun x ↦
                  mul_nonneg (by linarith [hφ_np x]) (Real.exp_pos _).le)
          _ ≤ M1 := hL1_F
      have hAs_le_bd : As ≤ Mvol * M1 := mul_le_mul hvolRatio_le hIs_le_M1 hIs_nn hMvol.le
      -- Exponential integrability of `(-φ - s)^((n+1)/n) / As^(1/n)` on `Ωs`.
      have hexp_int :
          ∫ x in Ωs, Real.exp (α₀ * ((-φ x - s) ^ inv_b / As ^ ((1 : ℝ) / (n : ℝ))))
            ∂hωX.kahlerVolMeasure ≤ Cexp := by
        have hpt_k : ∀ k : ℕ,
            ∫ x in Ωs, Real.exp (α₀ * ((-φ x - s) ^ inv_b / Ask k ^ ((1 : ℝ) / (n : ℝ))))
              ∂hωX.kahlerVolMeasure ≤ Real.exp (α₀ * C9 * Ask k) * CX := by
          intro k
          have hψ_np : ∀ x : X, ψ k x ≤ 0 := by
            intro x
            have hbdd : BddAbove (Set.range (ψ k)) := by
              rw [← Set.image_univ]
              exact (isCompact_univ.image (ψ k).contMDiff.continuous).bddAbove
            rw [← hψ_sup k]; exact le_csSup hbdd ⟨x, rfl⟩
          have hpt_x : ∀ x ∈ Ωs,
              Real.exp (α₀ * ((-φ x - s) ^ inv_b / Ask k ^ ((1 : ℝ) / (n : ℝ)))) ≤
                Real.exp (α₀ * C9 * Ask k) * Real.exp (-β * ψ k x) := by
            intro x hx
            have hx_pos : 0 < -φ x - s := hx
            have hpow := Real.rpow_le_rpow hx_pos.le (hbar_pt k x) hinv_b_pos.le
            have h1_exp : (1 : ℝ) / ((n : ℝ) + 1) * inv_b = (1 : ℝ) / (n : ℝ) := by
              dsimp only [inv_b]; field_simp [hn_pos.ne']
            have hb_exp : b * inv_b = 1 := by
              dsimp only [b, inv_b]; field_simp [hn_pos.ne']
            have hbase1 : 0 ≤ Cε * Ask k ^ ((1 : ℝ) / ((n : ℝ) + 1)) :=
              mul_nonneg hCε_pos.le (Real.rpow_nonneg (hAsk_pos k).le _)
            have hψ_nn' : 0 ≤ -ψ k x := by linarith [hψ_np x]
            have hbase2 : 0 ≤ -ψ k x + CΛ * Ask k ^ ((1 : ℝ) / 1) :=
              add_nonneg hψ_nn' (mul_nonneg hCΛ_pos.le (Real.rpow_nonneg (hAsk_pos k).le _))
            rw [Real.mul_rpow hbase1 (Real.rpow_nonneg hbase2 b),
              Real.mul_rpow hCε_pos.le (Real.rpow_nonneg (hAsk_pos k).le _),
              ← Real.rpow_mul (hAsk_pos k).le,
              ← Real.rpow_mul hbase2,
              div_one, h1_exp, hb_exp, Real.rpow_one, Real.rpow_one] at hpow
            have hdiv : (-φ x - s) ^ inv_b / Ask k ^ ((1 : ℝ) / (n : ℝ)) ≤
                C9 * (-ψ k x) + C9 * Ask k := by
              rw [div_le_iff₀ (Real.rpow_pos_of_pos (hAsk_pos k) _)]
              have hC9_1 : Cε ^ inv_b ≤ C9 := by
                dsimp only [C9]
                calc Cε ^ inv_b = Cε ^ inv_b * 1 := (mul_one _).symm
                  _ ≤ Cε ^ inv_b * (2 * max 1 CΛ) :=
                      mul_le_mul_of_nonneg_left
                        (by linarith [le_max_left (1 : ℝ) CΛ]) (by positivity)
              have hC9_2 : Cε ^ inv_b * CΛ ≤ C9 := by
                dsimp only [C9]
                exact mul_le_mul_of_nonneg_left
                  (by linarith [le_max_right (1 : ℝ) CΛ, le_max_left (1 : ℝ) CΛ]) (by positivity)
              have hψ_nn : 0 ≤ -ψ k x := by linarith [hψ_np x]
              calc (-φ x - s) ^ inv_b
                  ≤ Cε ^ inv_b * Ask k ^ ((1 : ℝ) / (n : ℝ)) * (-ψ k x + CΛ * Ask k) := hpow
                _ = (Cε ^ inv_b * (-ψ k x) + (Cε ^ inv_b * CΛ) * Ask k) *
                      Ask k ^ ((1 : ℝ) / (n : ℝ)) := by ring
                _ ≤ (C9 * (-ψ k x) + C9 * Ask k) * Ask k ^ ((1 : ℝ) / (n : ℝ)) :=
                    mul_le_mul_of_nonneg_right
                      (add_le_add (mul_le_mul_of_nonneg_right hC9_1 hψ_nn)
                        (mul_le_mul_of_nonneg_right hC9_2 (hAsk_pos k).le))
                      (Real.rpow_nonneg (hAsk_pos k).le _)
            have hαC9 : α₀ * C9 = β / 2 := by
              dsimp only [α₀]; field_simp [hC9_pos.ne']
            have hψ_nn : 0 ≤ -ψ k x := by linarith [hψ_np x]
            have hexp_le : α₀ * ((-φ x - s) ^ inv_b / Ask k ^ ((1 : ℝ) / (n : ℝ))) ≤
                α₀ * C9 * Ask k + (-β * ψ k x) := by
              calc α₀ * ((-φ x - s) ^ inv_b / Ask k ^ ((1 : ℝ) / (n : ℝ)))
                  ≤ α₀ * (C9 * (-ψ k x) + C9 * Ask k) :=
                    mul_le_mul_of_nonneg_left hdiv hα₀_pos.le
                _ = α₀ * C9 * Ask k + (α₀ * C9) * (-ψ k x) := by ring
                _ ≤ α₀ * C9 * Ask k + β * (-ψ k x) := by
                    rw [hαC9]; gcongr; linarith
                _ = α₀ * C9 * Ask k + (-β * ψ k x) := by ring
            calc Real.exp (α₀ * ((-φ x - s) ^ inv_b / Ask k ^ ((1 : ℝ) / (n : ℝ))))
                ≤ Real.exp (α₀ * C9 * Ask k + (-β * ψ k x)) := Real.exp_le_exp.mpr hexp_le
              _ = Real.exp (α₀ * C9 * Ask k) * Real.exp (-β * ψ k x) := Real.exp_add _ _
          have hlhs_cont : Continuous
              (fun x : X ↦ Real.exp (α₀ * ((-φ x - s) ^ inv_b / Ask k ^ ((1 : ℝ) / (n : ℝ))))) :=
            Real.continuous_exp.comp (continuous_const.mul
              (((hφ_c2.continuous.neg.sub continuous_const).rpow_const
                fun _ ↦ Or.inr hinv_b_pos.le).div_const _))
          have hrhs_cont : Continuous (fun x : X ↦ Real.exp (-β * ψ k x)) :=
            Real.continuous_exp.comp (continuous_const.mul (ψ k).contMDiff.continuous)
          calc ∫ x in Ωs, Real.exp (α₀ * ((-φ x - s) ^ inv_b / Ask k ^ ((1 : ℝ) / (n : ℝ))))
                ∂hωX.kahlerVolMeasure
              ≤ ∫ x in Ωs, Real.exp (α₀ * C9 * Ask k) * Real.exp (-β * ψ k x)
                  ∂hωX.kahlerVolMeasure :=
                setIntegral_mono_on (continuous_integrable hlhs_cont).integrableOn
                  ((continuous_integrable hrhs_cont).integrableOn.const_mul _)
                  hΩs_open.measurableSet hpt_x
            _ = Real.exp (α₀ * C9 * Ask k) *
                  ∫ x in Ωs, Real.exp (-β * ψ k x) ∂hωX.kahlerVolMeasure :=
                MeasureTheory.integral_const_mul _ _
            _ ≤ Real.exp (α₀ * C9 * Ask k) *
                  ∫ x : X, Real.exp (-β * ψ k x) ∂hωX.kahlerVolMeasure :=
                mul_le_mul_of_nonneg_left
                  (setIntegral_le_integral (continuous_integrable hrhs_cont)
                    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)) (by positivity)
            _ ≤ Real.exp (α₀ * C9 * Ask k) * CX :=
                mul_le_mul_of_nonneg_left (hTian hω hω_le (hψ_mem k) (hψ_sup k)) (by positivity)
        have hlim_l : Tendsto (fun k : ℕ ↦
            ∫ x in Ωs, Real.exp (α₀ * ((-φ x - s) ^ inv_b / Ask k ^ ((1 : ℝ) / (n : ℝ))))
              ∂hωX.kahlerVolMeasure) atTop
            (𝓝 (∫ x in Ωs, Real.exp (α₀ * ((-φ x - s) ^ inv_b / As ^ ((1 : ℝ) / (n : ℝ))))
              ∂hωX.kahlerVolMeasure)) := by
          obtain ⟨k₁, hk₁⟩ := (Metric.tendsto_atTop.mp hAsk_lim (As / 2) (by positivity))
          have hlow : ∀ k ≥ k₁, As / 2 ≤ Ask k := fun k hk ↦ by
            have hd := Real.dist_eq (Ask k) As ▸ hk₁ k hk
            linarith [(abs_lt.mp hd).1]
          let c_low : ℝ :=
            min (As / 2) ((Finset.range (k₁ + 1)).inf' Finset.nonempty_range_add_one Ask)
          have hc_low_pos : 0 < c_low :=
            lt_min (by positivity) ((Finset.lt_inf'_iff _).mpr fun k _ ↦ hAsk_pos k)
          have hc_low_le : ∀ k : ℕ, c_low ≤ Ask k := fun k ↦ by
            by_cases hk : k₁ ≤ k
            · exact (min_le_left _ _).trans (hlow k hk)
            · exact (min_le_right _ _).trans
                (Finset.inf'_le Ask (Finset.mem_range.mpr (by omega)))
          obtain ⟨Mφ, hMφ⟩ :=
            isCompact_univ.exists_bound_of_continuousOn hφ_c2.continuous.continuousOn
          have hφ_bd : ∀ x : X, -φ x - s ≤ Mφ + |s| := fun x ↦ by
            have hx := hMφ x (Set.mem_univ x)
            rw [Real.norm_eq_abs] at hx
            linarith [neg_le_abs (φ x), neg_le_abs s]
          let dom_c : ℝ :=
            Real.exp (α₀ * (max (Mφ + |s|) 0 ^ inv_b / c_low ^ ((1 : ℝ) / (n : ℝ))))
          refine tendsto_integral_of_dominated_convergence (fun _ ↦ dom_c)
            (fun k ↦ (Real.continuous_exp.comp (continuous_const.mul
              (((hφ_c2.continuous.neg.sub continuous_const).rpow_const
                fun _ ↦ Or.inr hinv_b_pos.le).div_const _))).aestronglyMeasurable)
            (integrableOn_const (hs := measure_ne_top _ _)) ?_ ?_
          · intro k
            refine (ae_restrict_mem hΩs_open.measurableSet).mono fun x (hx : 0 < -φ x - s) ↦ ?_
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hα₀_pos.le)
            have hnum : (-φ x - s) ^ inv_b ≤ max (Mφ + |s|) 0 ^ inv_b :=
              Real.rpow_le_rpow hx.le ((hφ_bd x).trans (le_max_left _ _)) hinv_b_pos.le
            have hden : c_low ^ ((1 : ℝ) / (n : ℝ)) ≤ Ask k ^ ((1 : ℝ) / (n : ℝ)) :=
              Real.rpow_le_rpow hc_low_pos.le (hc_low_le k) (by positivity)
            exact div_le_div₀ (by positivity) hnum (by positivity) hden
          · refine Eventually.of_forall fun x ↦ ?_
            exact (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul
              (tendsto_const_nhds.div (hAsk_lim.rpow_const (Or.inr (by positivity)))
                (Real.rpow_pos_of_pos hAs_pos _).ne'))
        have hlim_r : Tendsto (fun k : ℕ ↦ Real.exp (α₀ * C9 * Ask k) * CX) atTop
            (𝓝 (Real.exp (α₀ * C9 * As) * CX)) :=
          ((Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul hAsk_lim)).mul_const CX
        exact (le_of_tendsto_of_tendsto hlim_l hlim_r (Eventually.of_forall hpt_k)).trans
          (mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (by
              rw [mul_assoc (α₀ * C9)]
              exact mul_le_mul_of_nonneg_left hAs_le_bd (mul_nonneg hα₀_pos.le hC9_pos.le)))
            hCX.le)
      -- Hölder–Young bound `∫_{Ωs} (-φ - s)^((n+1)p/n) e^{nF} ω_X^n ≤ Chy * As^(p/n)`.
      have hhy_int :
          ∫ x in Ωs, (-φ x - s) ^ (inv_b * p) * Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure ≤
            Chy * As ^ (p / (n : ℝ)) := by
        have hpt_hy : ∀ x ∈ Ωs,
            (-φ x - s) ^ (inv_b * p) * Real.exp ((n : ℝ) * F x) ≤
              As ^ (p / (n : ℝ)) * (α₀ / 2) ^ (-p) *
                ((2 : ℝ) ^ p * Real.exp ((n : ℝ) * F x) * (1 + (n : ℝ) ^ p * |F x| ^ p) +
                  Cp * Real.exp (α₀ * ((-φ x - s) ^ inv_b / As ^ ((1 : ℝ) / (n : ℝ))))) := by
          intro x hx
          have hx_pos : 0 < -φ x - s := hx
          let Y : ℝ := (-φ x - s) ^ inv_b / As ^ ((1 : ℝ) / (n : ℝ))
          have hY_nn : 0 ≤ Y := by positivity
          have hhy_x := hHY (η := 2) (w := (α₀ / 2) * Y) (v := (n : ℝ) * F x) zero_lt_two
            (by positivity)
          have hrew1 : ((2 / 2) * ((α₀ / 2) * Y)) ^ p = (α₀ / 2) ^ p * Y ^ p := by
            rw [div_self two_ne_zero, one_mul, Real.mul_rpow (by positivity) hY_nn]
          have hrew2 : 2 * ((α₀ / 2) * Y) = α₀ * Y := by ring
          have habs_nF : |(n : ℝ) * F x| ^ p = (n : ℝ) ^ p * |F x| ^ p := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n),
              Real.mul_rpow (Nat.cast_nonneg n) (abs_nonneg _)]
          rw [hrew1, hrew2, habs_nF] at hhy_x
          have hYp : Y ^ p = (-φ x - s) ^ (inv_b * p) / As ^ (p / (n : ℝ)) := by
            dsimp only [Y]
            rw [Real.div_rpow (Real.rpow_nonneg hx_pos.le _) (Real.rpow_nonneg hAs_pos.le _),
              ← Real.rpow_mul hx_pos.le, ← Real.rpow_mul hAs_pos.le]
            congr 2; ring
          rw [hYp] at hhy_x
          have hα2_pos : 0 < (α₀ / 2) ^ p := Real.rpow_pos_of_pos (by positivity) p
          have hAs_p_pos : 0 < As ^ (p / (n : ℝ)) := Real.rpow_pos_of_pos hAs_pos _
          calc (-φ x - s) ^ (inv_b * p) * Real.exp ((n : ℝ) * F x)
              = As ^ (p / (n : ℝ)) * (α₀ / 2) ^ (-p) *
                  (((α₀ / 2) ^ p * ((-φ x - s) ^ (inv_b * p) / As ^ (p / (n : ℝ)))) *
                    Real.exp ((n : ℝ) * F x)) := by
                rw [Real.rpow_neg (by positivity)]
                field_simp [hα2_pos.ne', hAs_p_pos.ne']
            _ ≤ As ^ (p / (n : ℝ)) * (α₀ / 2) ^ (-p) *
                  ((2 : ℝ) ^ p * Real.exp ((n : ℝ) * F x) * (1 + (n : ℝ) ^ p * |F x| ^ p) +
                    Cp * Real.exp (α₀ * Y)) :=
                mul_le_mul_of_nonneg_left hhy_x (by positivity)
        have hlhs_cont : Continuous
            (fun x : X ↦ (-φ x - s) ^ (inv_b * p) * Real.exp ((n : ℝ) * F x)) :=
          ((hφ_c2.continuous.neg.sub continuous_const).rpow_const
            fun _ ↦ Or.inr (by positivity)).mul
            (Real.continuous_exp.comp (continuous_const.mul hF))
        have ha_cont : Continuous (fun x : X ↦ Real.exp ((n : ℝ) * F x)) :=
          Real.continuous_exp.comp (continuous_const.mul hF)
        have hb_cont : Continuous (fun x : X ↦ Real.exp ((n : ℝ) * F x) * |F x| ^ p) :=
          ha_cont.mul ((continuous_abs.comp hF).rpow_const
            fun _ ↦ Or.inr hp_pos.le)
        have hc_cont : Continuous
            (fun x : X ↦ Real.exp (α₀ * ((-φ x - s) ^ inv_b / As ^ ((1 : ℝ) / (n : ℝ))))) :=
          Real.continuous_exp.comp (continuous_const.mul
            (((hφ_c2.continuous.neg.sub continuous_const).rpow_const
              fun _ ↦ Or.inr hinv_b_pos.le).div_const _))
        let rhs_hy : X → ℝ := fun x ↦
          As ^ (p / (n : ℝ)) * (α₀ / 2) ^ (-p) *
            ((2 : ℝ) ^ p * Real.exp ((n : ℝ) * F x) * (1 + (n : ℝ) ^ p * |F x| ^ p) +
              Cp * Real.exp (α₀ * ((-φ x - s) ^ inv_b / As ^ ((1 : ℝ) / (n : ℝ)))))
        have hrhs_cont : Continuous rhs_hy :=
          continuous_const.mul ((continuous_const.mul ha_cont |>.mul
            (continuous_const.add (continuous_const.mul
              ((continuous_abs.comp hF).rpow_const
                fun _ ↦ Or.inr hp_pos.le)))).add
            (continuous_const.mul hc_cont))
        calc ∫ x in Ωs, (-φ x - s) ^ (inv_b * p) * Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure
            ≤ ∫ x in Ωs, rhs_hy x ∂hωX.kahlerVolMeasure :=
              setIntegral_mono_on (continuous_integrable hlhs_cont).integrableOn
                (continuous_integrable hrhs_cont).integrableOn
                hΩs_open.measurableSet hpt_hy
          _ = As ^ (p / (n : ℝ)) * (α₀ / 2) ^ (-p) *
                ((2 : ℝ) ^ p * (∫ x in Ωs, Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure) +
                  (2 : ℝ) ^ p * (n : ℝ) ^ p *
                    (∫ x in Ωs, Real.exp ((n : ℝ) * F x) * |F x| ^ p ∂hωX.kahlerVolMeasure) +
                  Cp * (∫ x in Ωs,
                    Real.exp (α₀ * ((-φ x - s) ^ inv_b / As ^ ((1 : ℝ) / (n : ℝ))))
                      ∂hωX.kahlerVolMeasure)) := by
              have hrhs_eq : rhs_hy = fun x ↦
                  (As ^ (p / (n : ℝ)) * (α₀ / 2) ^ (-p) * (2 : ℝ) ^ p) *
                    Real.exp ((n : ℝ) * F x) +
                  (As ^ (p / (n : ℝ)) * (α₀ / 2) ^ (-p) * (2 : ℝ) ^ p * (n : ℝ) ^ p) *
                    (Real.exp ((n : ℝ) * F x) * |F x| ^ p) +
                  (As ^ (p / (n : ℝ)) * (α₀ / 2) ^ (-p) * Cp) *
                    Real.exp (α₀ * ((-φ x - s) ^ inv_b / As ^ ((1 : ℝ) / (n : ℝ)))) := by
                funext x; dsimp only [rhs_hy]; ring
              rw [hrhs_eq]
              dsimp only
              rw [integral_add
                (f := fun x : X ↦
                  (As ^ (p / (n : ℝ)) * (α₀ / 2) ^ (-p) * (2 : ℝ) ^ p) *
                    Real.exp ((n : ℝ) * F x) +
                  (As ^ (p / (n : ℝ)) * (α₀ / 2) ^ (-p) * (2 : ℝ) ^ p * (n : ℝ) ^ p) *
                    (Real.exp ((n : ℝ) * F x) * |F x| ^ p))
                (g := fun x : X ↦
                  (As ^ (p / (n : ℝ)) * (α₀ / 2) ^ (-p) * Cp) *
                    Real.exp (α₀ * ((-φ x - s) ^ inv_b / As ^ ((1 : ℝ) / (n : ℝ)))))
                (((continuous_integrable ha_cont).integrableOn.const_mul _).add
                  ((continuous_integrable hb_cont).integrableOn.const_mul _))
                ((continuous_integrable hc_cont).integrableOn.const_mul _),
                integral_add
                  (f := fun x : X ↦
                    (As ^ (p / (n : ℝ)) * (α₀ / 2) ^ (-p) * (2 : ℝ) ^ p) *
                      Real.exp ((n : ℝ) * F x))
                  (g := fun x : X ↦
                    (As ^ (p / (n : ℝ)) * (α₀ / 2) ^ (-p) * (2 : ℝ) ^ p * (n : ℝ) ^ p) *
                      (Real.exp ((n : ℝ) * F x) * |F x| ^ p))
                  ((continuous_integrable ha_cont).integrableOn.const_mul _)
                  ((continuous_integrable hb_cont).integrableOn.const_mul _),
                MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
                MeasureTheory.integral_const_mul]
              ring
          _ ≤ Chy * As ^ (p / (n : ℝ)) := by
              have h1 : ∫ x in Ωs, Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure ≤ VX :=
                (setIntegral_le_integral (continuous_integrable ha_cont)
                  (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).trans hF_norm.le
              have h2 : ∫ x in Ωs, Real.exp ((n : ℝ) * F x) * |F x| ^ p ∂hωX.kahlerVolMeasure ≤ K :=
                (setIntegral_le_integral (continuous_integrable hb_cont)
                  (Eventually.of_forall fun _ ↦ by positivity)).trans hF_ent
              dsimp only [Chy]
              have hmul : Chy * As ^ (p / (n : ℝ)) =
                  As ^ (p / (n : ℝ)) * (α₀ / 2) ^ (-p) *
                    ((2 : ℝ) ^ p * VX + (2 : ℝ) ^ p * (n : ℝ) ^ p * K + Cp * Cexp) := by
                dsimp only [Chy]; ring
              rw [hmul]
              gcongr
      -- Hölder inequality on `Is` with exponent `r = inv_b * p > 1`.
      let r : ℝ := inv_b * p
      have hr_gt1 : 1 < r := by
        dsimp only [r, inv_b]
        have h1 : 1 < ((n : ℝ) + 1) / (n : ℝ) := (one_lt_div hn_pos).mpr (by linarith)
        linarith [mul_lt_mul_of_pos_right h1 hp_pos]
      let μF : Measure X :=
        (hωX.kahlerVolMeasure.withDensity
          (fun x ↦ ENNReal.ofReal (Real.exp ((n : ℝ) * F x)))).restrict Ωs
      have hF_meas : Measurable (fun x : X ↦ Real.exp ((n : ℝ) * F x)) :=
        (Real.continuous_exp.comp (continuous_const.mul hF)).measurable
      have hF_nn : ∀ x : X, 0 ≤ Real.exp ((n : ℝ) * F x) := fun _ ↦ (Real.exp_pos _).le
      have : IsFiniteMeasure μF := by
        refine ⟨?_⟩
        calc μF Set.univ
            ≤ (hωX.kahlerVolMeasure.withDensity
                (fun x ↦ ENNReal.ofReal (Real.exp ((n : ℝ) * F x)))) Set.univ :=
              Measure.restrict_le_self _
          _ < ⊤ := by
              rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
              have hexpF_cont : Continuous (fun x : X ↦ Real.exp ((n : ℝ) * F x)) :=
                Real.continuous_exp.comp (continuous_const.mul hF)
              have hfin := (continuous_integrable (μ := hωX.kahlerVolMeasure) hexpF_cont).2
              simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal (hF_nn _)] using hfin
      let u_fn : X → ℝ := fun x ↦ max (-φ x - s) 0
      have hu_cont : Continuous u_fn :=
        (hφ_c2.continuous.neg.sub continuous_const).max continuous_const
      have hur_cont : Continuous (fun x : X ↦ u_fn x ^ r) :=
        hu_cont.rpow_const fun _ ↦ Or.inr (zero_lt_one.trans hr_gt1).le
      have hhol := holder_rpow_one (μ := μF) (fun _ ↦ le_max_right _ _)
        (continuous_integrable (μ := μF) hu_cont) hr_gt1
        (continuous_integrable (μ := μF) hur_cont)
      have hrew_lhs : ∫ x, u_fn x ∂μF = Is := by
        simp only [μF, Is]
        rw [setIntegral_withDensity_eq_setIntegral_toReal_smul (hF_meas.ennreal_ofReal)
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) u_fn hΩs_open.measurableSet]
        refine setIntegral_congr_fun hΩs_open.measurableSet fun x hx ↦ ?_
        have hx_pos : 0 < -φ x - s := hx
        simp only [u_fn, max_eq_left hx_pos.le, ENNReal.toReal_ofReal (hF_nn x), smul_eq_mul,
          Real.rpow_one]
        ring
      have hrew_u : (∫ x, u_fn x ^ r ∂μF) ^ (1 / r) =
          (∫ x in Ωs, (-φ x - s) ^ (inv_b * p) * Real.exp ((n : ℝ) * F x)
            ∂hωX.kahlerVolMeasure) ^ (1 / r) := by
        congr 1
        dsimp only [μF]
        rw [setIntegral_withDensity_eq_setIntegral_toReal_smul (hF_meas.ennreal_ofReal)
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) (fun x ↦ u_fn x ^ r)
          hΩs_open.measurableSet]
        refine setIntegral_congr_fun hΩs_open.measurableSet fun x hx ↦ ?_
        have hx_pos : 0 < -φ x - s := hx
        simp only [u_fn, r, max_eq_left hx_pos.le, ENNReal.toReal_ofReal (hF_nn x), smul_eq_mul]
        ring
      have hrew_v : (μF Set.univ).toReal ^ (1 - 1 / r) = φ_sub s ^ (1 - 1 / r) := by
        congr 1
        simp only [μF, φ_sub, Measure.restrict_apply_univ,
          withDensity_apply _ hΩs_open.measurableSet]
        rw [← integral_eq_lintegral_of_nonneg_ae
          (Eventually.of_forall hF_nn) hF_meas.aestronglyMeasurable]
      rw [hrew_lhs, hrew_u, hrew_v] at hhol
      have hhy_nn :
          0 ≤ ∫ x in Ωs, (-φ x - s) ^ (inv_b * p) * Real.exp ((n : ℝ) * F x)
            ∂hωX.kahlerVolMeasure :=
        setIntegral_nonneg hΩs_open.measurableSet fun x (hx : 0 < -φ x - s) ↦
          mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_pos _).le
      have hIs_pow : Is ≤ (Chy * As ^ (p / (n : ℝ))) ^ (1 / r) * φ_sub s ^ (1 - 1 / r) :=
        hhol.trans (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hhy_nn hhy_int (by positivity))
          (Real.rpow_nonneg (hφ_sub_nn s) _))
      have hAs_exp : (As ^ (p / (n : ℝ))) ^ (1 / r) = As ^ ((1 : ℝ) / ((n : ℝ) + 1)) := by
        rw [← Real.rpow_mul hAs_pos.le]
        congr 1
        dsimp only [r, inv_b]
        field_simp [hn_pos.ne', hp_pos.ne']
      rw [Real.mul_rpow hChy_pos.le (by positivity), hAs_exp] at hIs_pow
      -- Divide out `As^(1/(n+1))` and raise to power `inv_b = (n+1)/n`.
      have hAs_split : As = As ^ b * As ^ ((1 : ℝ) / ((n : ℝ) + 1)) := by
        rw [← Real.rpow_add hAs_pos]
        have he : b + (1 : ℝ) / ((n : ℝ) + 1) = 1 := by dsimp only [b]; field_simp
        rw [he, Real.rpow_one]
      have hAs_b : As ^ b ≤ volRatio * Chy ^ (1 / r) * φ_sub s ^ (1 - 1 / r) := by
        have h1 : As ^ b * As ^ ((1 : ℝ) / ((n : ℝ) + 1)) ≤
            (volRatio * Chy ^ (1 / r) * φ_sub s ^ (1 - 1 / r)) *
              As ^ ((1 : ℝ) / ((n : ℝ) + 1)) := by
          calc As ^ b * As ^ ((1 : ℝ) / ((n : ℝ) + 1)) = As := hAs_split.symm
            _ = volRatio * Is := rfl
            _ ≤ volRatio * (Chy ^ (1 / r) * As ^ ((1 : ℝ) / ((n : ℝ) + 1)) *
                  φ_sub s ^ (1 - 1 / r)) := mul_le_mul_of_nonneg_left hIs_pow hvolRatio_pos.le
            _ = (volRatio * Chy ^ (1 / r) * φ_sub s ^ (1 - 1 / r)) *
                  As ^ ((1 : ℝ) / ((n : ℝ) + 1)) := by ring
        exact le_of_mul_le_mul_right h1 (Real.rpow_pos_of_pos hAs_pos _)
      have hAs_full := Real.rpow_le_rpow (Real.rpow_nonneg hAs_pos.le b) hAs_b hinv_b_pos.le
      rw [← Real.rpow_mul hAs_pos.le,
        show b * inv_b = 1 by dsimp only [b, inv_b]; field_simp [hn_pos.ne'],
        Real.rpow_one, Real.mul_rpow (by positivity) (Real.rpow_nonneg (hφ_sub_nn s) _),
        Real.mul_rpow hvolRatio_pos.le (by positivity),
        ← Real.rpow_mul hChy_pos.le, ← Real.rpow_mul (hφ_sub_nn s)] at hAs_full
      have hexp_Chy : 1 / r * inv_b = (1 : ℝ) / p := by
        dsimp only [r, inv_b]; field_simp [hn_pos.ne', hp_pos.ne']
      have hexp_φ : (1 - 1 / r) * inv_b = 1 + β₀ := by
        dsimp only [r, inv_b, β₀]; field_simp [hn_pos.ne', hp_pos.ne']; ring
      have hexp_vol : volRatio ^ inv_b = volRatio * volRatio ^ ((1 : ℝ) / (n : ℝ)) := by
        have he : inv_b = 1 + (1 : ℝ) / (n : ℝ) := by dsimp only [inv_b]; field_simp [hn_pos.ne']
        rw [he, Real.rpow_add hvolRatio_pos, Real.rpow_one]
      rw [hexp_Chy, hexp_φ, hexp_vol] at hAs_full
      have hIs_final : Is ≤ B * φ_sub s ^ (1 + β₀) := by
        have h1 : volRatio * Is ≤ volRatio * (B * φ_sub s ^ (1 + β₀)) := by
          calc volRatio * Is = As := rfl
            _ ≤ volRatio * volRatio ^ ((1 : ℝ) / (n : ℝ)) * Chy ^ ((1 : ℝ) / p) *
                  φ_sub s ^ (1 + β₀) := hAs_full
            _ ≤ volRatio * Mvol ^ ((1 : ℝ) / (n : ℝ)) * Chy ^ ((1 : ℝ) / p) *
                  φ_sub s ^ (1 + β₀) := by
                gcongr
            _ = volRatio * (B * φ_sub s ^ (1 + β₀)) := by dsimp only [B]; ring
        exact le_of_mul_le_mul_left h1 hvolRatio_pos
      exact ht_le_Is.trans hIs_final
  -- Apply De Giorgi iteration to conclude `φ_sub Sinf = 0`, hence `-φ ≤ Sinf` everywhere.
  have hsmall : B * (M1 / s0) ^ β₀ ≤ (2 : ℝ)⁻¹ := by
    have hs0_ge : M1 * (2 * B) ^ ((1 : ℝ) / β₀) ≤ s0 := le_max_right _ _
    have hdiv_le : M1 / s0 ≤ ((2 * B) ^ ((1 : ℝ) / β₀))⁻¹ := by
      let C_s : ℝ := (2 * B) ^ ((1 : ℝ) / β₀)
      have hCs_pos : 0 < C_s := Real.rpow_pos_of_pos (by positivity) _
      refine (div_le_iff₀ hs0_pos).mpr ?_
      calc M1 = C_s⁻¹ * (C_s * M1) := (inv_mul_cancel_left₀ hCs_pos.ne' M1).symm
        _ = C_s⁻¹ * (M1 * C_s) := by ring
        _ ≤ C_s⁻¹ * s0 := mul_le_mul_of_nonneg_left hs0_ge (inv_nonneg.mpr hCs_pos.le)
    have hpow := Real.rpow_le_rpow (by positivity) hdiv_le hβ₀_pos.le
    rw [Real.inv_rpow (by positivity), ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hβ₀_pos.ne', Real.rpow_one] at hpow
    calc B * (M1 / s0) ^ β₀ ≤ B * (2 * B)⁻¹ := mul_le_mul_of_nonneg_left hpow hB_pos.le
      _ = (2 : ℝ)⁻¹ := by
          rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hB_pos.ne', one_mul]
  have hvanish : φ_sub Sinf = 0 :=
    deGiorgi_superlevel_vanish hφ_sub_anti hφ_sub_nn hB_pos hβ₀_pos
      (div_nonneg hM1_pos.le hs0_pos.le) (hφ_sub_le hs0_pos) hsmall hstep le_rfl
  let Ωinf : Set X := {z : X | 0 < -φ z - Sinf}
  have hΩinf_open : IsOpen Ωinf :=
    isOpen_lt continuous_const (hφ_c2.continuous.neg.sub continuous_const)
  have hΩinf_empty : Ωinf = ∅ := by
    by_contra hne
    obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have h2_cont : Continuous (fun x : X ↦ Real.exp ((n : ℝ) * F x)) :=
      Real.continuous_exp.comp (continuous_const.mul hF)
    have hpos_int : 0 < ∫ x in Ωinf, Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
        (continuous_integrable h2_cont).integrableOn]
      have hsupp : Function.support (fun x : X ↦ Real.exp ((n : ℝ) * F x)) ∩ Ωinf = Ωinf := by
        ext x; simp [(Real.exp_pos _).ne']
      rw [hsupp]
      exact hΩinf_open.measure_pos hωX.kahlerVolMeasure ⟨x₀, hx₀⟩
    change ∫ x in Ωinf, Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure = 0 at hvanish
    linarith
  intro x
  have hnot_mem : x ∉ Ωinf := by rw [hΩinf_empty]; exact notMem_empty x
  have hle_Sinf : -φ x ≤ Sinf := by
    have : ¬ 0 < -φ x - Sinf := hnot_mem
    linarith
  rw [abs_of_nonpos (hφ_np x)]
  exact hle_Sinf

end Theorem2Main

end Papers.arxiv_2207_08983
end
