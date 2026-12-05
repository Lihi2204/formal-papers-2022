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

public import Papers.arxiv_2207_08983.SublevelBarrier

/-!
# Mean-Value Type Inequality for Linearized Cone Operators (Lemma 3)

Formalization of **Lemma 3** in Bin Guo and Duong H. Phong,
*Uniform entropy and energy bounds for fully non-linear equations* (`arXiv:2207.08983v1`,
Section 4):

Given $\gamma > 0$, there exists a uniform constant $C > 0$ depending only on $(n, r, \omega_X,
\kappa, \gamma, M_{\mathrm{vol}}, K_r, C_\varphi, a)$ such that for every admissible cone operator
$(\Gamma, f)$ with determinant lower bound $\gamma$, every Kähler metric
$\omega \le \kappa \omega_X$ with $c_\omega^n / V_\omega \le M_{\mathrm{vol}}$, every
$\varphi \in C^2(X)$ solving $f(\lambda[h_\varphi]) = c_\omega e^F$
($\lambda[h_\varphi] \in \Gamma$) with $\sup_X |\varphi| \le C_\varphi$ and
$\mathrm{Ent}_r(e^{nF}) \le K_r$ ($r > n$), and every $C^2$ function $u$ on the compact
$n$-dimensional Kähler manifold $(X, \omega_X)$ satisfying $\Box_{\omega_\varphi} u \ge -a$
($a \ge 0$),
$$\sup_X u \le C \left(1 + \frac{c_\omega^n}{V_\omega} \int_X |u| e^{nF} \omega_X^n\right).$$

## Main declarations

* `Papers.arxiv_2207_08983.exists_aux_mongeAmpere_superlevel_shifted_bound`: auxiliary
  Monge–Ampère equation and barrier estimate on superlevel
  sets $\{u > s\}$ using the shifted barrier $-\varepsilon(-\psi_{s,k} + \varphi + \Lambda_0)^b$.
* `Papers.arxiv_2207_08983.lemma3_mean_value_inequality`: **Lemma 3**.

## Source correspondence

* `main.tex`: Section 4.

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

/-! ### Part 1: Auxiliary Superlevel Monge–Ampère Equation and Shifted Barrier -/

section SuperlevelBarrier

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [MeasurableSpace X] [BorelSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X] [Nonempty X]

/-- **Auxiliary superlevel Monge–Ampère comparison (`\label{eqn:3.6}`–`\label{eqn:3.7}`)**:
given $u \in C^2(X)$ satisfying $\Box_{\omega_\varphi} u \ge -a_0$ ($a_0 \ge 0$) on $\{u > s\}$,
solving the smoothly approximated auxiliary Monge–Ampère equation
$$(\omega + i\partial\bar{\partial}\psi_{s,k})^n = \frac{\rho_k}{A_{s,k}} \omega_X^n, \quad
\sup_X \psi_{s,k} = 0$$
for $(u - s)_+$ ($q_0 = 1$) yields $\psi_{s,k} \in \omega.\mathrm{kahlerPotentials}$ and $A_{s,k}
  > 0$
converging to $A_s = \frac{c_\omega^n}{V_\omega} \int_{\{u > s\}} (u - s) e^{nF} \omega_X^n$,
together with the uniform pointwise bound
$$u(x) - s \le C_0 A_{s,k}^{\frac{1}{n+1}} \left(-\psi_{s,k}(x) + 2 C_\varphi +
  1\right)^{\frac{n}{n+1}}$$
whenever $A_{s,k} \le 2$ and $|\varphi| \le C_\varphi$. -/
theorem exists_aux_mongeAmpere_superlevel_shifted_bound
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
    {Cφ : ℝ} (hCφ : 0 ≤ Cφ) (hφ_bd : ∀ x : X, |φ x| ≤ Cφ)
    {u : X → ℝ} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 u)
    {a₀ s : ℝ} (ha₀ : 0 ≤ a₀)
    (hbox_u : ∀ x : X, 0 < u x - s →
      -a₀ ≤ boxOp hωX hn hOp x (c2PerturbedFormAt E ω₀ φ x)
        (fun v w ↦ c2PerturbedFormAt_invariant hω.invariant φ x v w) (c2IDelDelBarAt E u x)) :
    let b : ℝ := (n : ℝ) / ((n : ℝ) + 1)
    let K_den : ℝ := (n : ℝ) ^ 2 * γ ^ ((1 : ℝ) / (n : ℝ)) / ((n : ℝ) + 1)
    let C₀ : ℝ := max 1 (max ((2 * a₀ / K_den) ^ ((n : ℝ) / ((n : ℝ) + 1)))
      ((2 * (n : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / ((n : ℝ) + 1)) /
        (((n : ℝ) + 1) * K_den)) ^ (n : ℝ)))
    let Vω : ℝ := (hω.kahlerVolMeasure Set.univ).toReal
    let As : ℝ := (cω ^ n / Vω) * ∫ x in {z : X | 0 < u z - s},
      (u x - s) * Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure
    ∃ (ψ : ℕ → C^∞⟮𝓘(ℝ, E), X; 𝓘(ℝ, ℝ), ℝ⟯) (Ask : ℕ → ℝ),
      (∀ k : ℕ, ψ k ∈ ω₀.kahlerPotentials) ∧
      (∀ k : ℕ, sSup (Set.range (ψ k)) = 0) ∧
      (∀ k : ℕ, 0 < Ask k) ∧
      Tendsto Ask atTop (𝓝 As) ∧
      (∀ (k : ℕ) (x : X), Ask k ≤ 2 →
        u x - s ≤ C₀ * Ask k ^ ((1 : ℝ) / ((n : ℝ) + 1)) *
          (-ψ k x + 2 * Cφ + 1) ^ b) := by
  intro b K_den C₀ Vω As
  have hcω : 0 < cω := by
    let x₀ : X := Classical.arbitrary X
    have hpos : 0 < cω * Real.exp (F x₀) := heqn x₀ ▸ hOp.pos_on (hlam x₀)
    exact pos_of_mul_pos_left hpos (Real.exp_pos (F x₀)).le
  let hH := fun x v w ↦ c2PerturbedFormAt_invariant hω.invariant φ x v w
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hb_pos : 0 < b := div_pos hn_pos hn1_pos
  have hb_lt1 : b < 1 := (div_lt_one hn1_pos).mpr (by linarith)
  have hKden_pos : 0 < K_den := div_pos (mul_pos (sq_pos_of_pos hn_pos)
    (Real.rpow_pos_of_pos hOp.gamma_pos _)) hn1_pos
  have hC₀_ge1 : 1 ≤ C₀ := le_max_left _ _
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC₀_ge1
  have hVω_pos : 0 < Vω :=
    ENNReal.toReal_pos (hω.kahlerVolMeasure_univ_pos).ne' (measure_ne_top _ _)
  let h : X → ℝ := fun x ↦ max (u x - s) 0 * (cω ^ n * Real.exp ((n : ℝ) * F x))
  have hh_cont : Continuous h :=
    ((hu.continuous.sub continuous_const).max continuous_const).mul
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul hF)))
  have hh_nn : ∀ x : X, 0 ≤ h x := fun x ↦ mul_nonneg (le_max_right _ _) (by positivity)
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
          rw [hsupp]; exact hωX.kahlerVolMeasure_univ_pos)
    exact mul_pos (inv_pos.mpr hVω_pos) hint_pos
  have hgk_int : ∀ k : ℕ, ∫ x : X, gk k x ∂hω.kahlerVolMeasure = Vω * Ask k := fun k ↦ by
    have hdens : (fun x : X ↦ ENNReal.ofReal (hωX.maRatio ω₀ hn x)) =
        fun x : X ↦ ((hωX.maRatio ω₀ hn x).toNNReal : ℝ≥0∞) := rfl
    rw [hωX.kahlerVolMeasure_eq_withDensity_maRatio hω hn, hdens,
      integral_withDensity_eq_integral_smul hmaω_cont.measurable.real_toNNReal]
    simp only [NNReal.smul_def, smul_eq_mul]
    simp_rw [Real.coe_toNNReal _ (hmaω_pos _).le]
    change ∫ x : X, ρk k x ∂hωX.kahlerVolMeasure = _
    dsimp only [Ask]; rw [← mul_assoc, mul_inv_cancel₀ hVω_pos.ne', one_mul]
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
        (fun k ↦ (hρk_cont k).aestronglyMeasurable) hdom_int (fun k ↦ Eventually.of_forall fun x ↦
          ?_)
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
    let Us : Set X := {z : X | 0 < u z - s}
    have hUs_open : IsOpen Us := isOpen_lt continuous_const (hu.continuous.sub continuous_const)
    have hset_eq : ∫ x : X, h x ∂hωX.kahlerVolMeasure =
        ∫ x in Us, (u x - s) * (cω ^ n * Real.exp ((n : ℝ) * F x)) ∂hωX.kahlerVolMeasure := by
      rw [← setIntegral_univ, ← Set.union_compl_self Us,
        setIntegral_union disjoint_compl_right hUs_open.measurableSet.compl
          (continuous_integrable hh_cont).integrableOn
          (continuous_integrable hh_cont).integrableOn]
      have h1 : ∫ x in Us, h x ∂hωX.kahlerVolMeasure =
          ∫ x in Us, (u x - s) * (cω ^ n * Real.exp ((n : ℝ) * F x)) ∂hωX.kahlerVolMeasure := by
        refine setIntegral_congr_fun hUs_open.measurableSet fun x hx ↦ ?_
        have hpos : 0 < u x - s := hx
        simp [h, max_eq_left hpos.le]
      have h2 : ∫ x in Usᶜ, h x ∂hωX.kahlerVolMeasure = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
        have hle : u x - s ≤ 0 := not_lt.mp hx
        simp [h, max_eq_right hle]
      rw [h1, h2, add_zero]
    have hAs_eq : As = Vω⁻¹ * ∫ x : X, h x ∂hωX.kahlerVolMeasure := by
      rw [hset_eq]; dsimp only [As]
      have hmul_fn : (fun x : X ↦ (u x - s) * (cω ^ n * Real.exp ((n : ℝ) * F x))) =
          fun x : X ↦ cω ^ n * ((u x - s) * Real.exp ((n : ℝ) * F x)) := by funext x; ring
      rw [hmul_fn, MeasureTheory.integral_const_mul]; ring
    rw [hAs_eq]; exact tendsto_const_nhds.mul htend
  · intro k x hAsk_le2
    let ε : ℝ := C₀ * Ask k ^ ((1 : ℝ) / ((n : ℝ) + 1))
    let Λ₀ : ℝ := Cφ + 1
    have hε_pos : 0 < ε := mul_pos hC₀_pos (Real.rpow_pos_of_pos (hAsk_pos k) _)
    have hΛ₀_pos : 0 < Λ₀ := by linarith
    have hψ_np : ∀ y : X, ψ k y ≤ 0 := by
      intro y
      have hbdd : BddAbove (Set.range (ψ k)) := by
        rw [← Set.image_univ]; exact (isCompact_univ.image (ψ k).contMDiff.continuous).bddAbove
      rw [← hψ_sup k]; exact le_csSup hbdd ⟨y, rfl⟩
    have hφ_low : ∀ y : X, -Cφ ≤ φ y := fun y ↦ neg_le_of_abs_le (hφ_bd y)
    -- Define `w y := ψ k y - φ y`, so `-w y + Λ₀ = -ψ k y + φ y + Cφ + 1 ≥ 1 > 0`.
    let w : X → ℝ := fun y ↦ ψ k y - φ y
    have hw_c2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 w := ((ψ k).contMDiff.of_le (by simp)).sub hφ
    have hw_shift_ge1 : ∀ y : X, 1 ≤ -w y + Λ₀ := fun y ↦ by
      dsimp only [w, Λ₀]; linarith [hψ_np y, hφ_low y]
    let Φu : X → ℝ := fun y ↦ -ε * (-w y + Λ₀) ^ b + u y - s
    suffices hΦ_np : ∀ y : X, Φu y ≤ 0 by
      have hy := hΦ_np x
      dsimp only [Φu, w, Λ₀, ε] at hy
      have heq : -(ψ k x - φ x) + (Cφ + 1) ≤ -ψ k x + 2 * Cφ + 1 := by
        linarith [le_abs_self (φ x), hφ_bd x]
      have hpow_le : (-(ψ k x - φ x) + (Cφ + 1)) ^ b ≤ (-ψ k x + 2 * Cφ + 1) ^ b :=
        Real.rpow_le_rpow (by linarith [hw_shift_ge1 x]) heq hb_pos.le
      have hmul_le := mul_le_mul_of_nonneg_left hpow_le hε_pos.le
      dsimp only [ε] at hmul_le
      linarith
    have hΦ_cont : Continuous Φu :=
      (continuous_const.mul ((hw_c2.continuous.neg.add continuous_const).rpow_const
        fun y ↦ Or.inl (by
          simp only [Pi.add_apply, Pi.neg_apply]
          dsimp only [Λ₀] at hΛ₀_pos
          linarith [hw_shift_ge1 y]))).add
        hu.continuous |>.sub continuous_const
    obtain ⟨x₀, _, hx₀_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hΦ_cont.continuousOn
    have hmax_all : ∀ y : X, Φu y ≤ Φu x₀ := fun y ↦ isMaxOn_iff.1 hx₀_max y (mem_univ y)
    by_cases hx₀_s : u x₀ - s ≤ 0
    · intro y
      have hterm1 : -ε * (-w x₀ + Λ₀) ^ b ≤ 0 := by
        have : 0 ≤ ε * (-w x₀ + Λ₀) ^ b :=
          mul_nonneg hε_pos.le (Real.rpow_nonneg (by linarith [hw_shift_ge1 x₀]) b)
        linarith
      exact (hmax_all y).trans (by dsimp only [Φu]; linarith)
    · push Not at hx₀_s
      have hΦ_c2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 Φu := by
        have h1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 (fun y : X ↦ -w y + Λ₀) :=
          hw_c2.neg.add contMDiff_const
        have h2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 (fun y : X ↦ (-w y + Λ₀) ^ b) := by
          intro y
          have hy_pos : 0 < -w y + Λ₀ := by linarith [hw_shift_ge1 y]
          exact ((Real.contDiffAt_rpow_const_of_ne hy_pos.ne').contMDiffAt).comp y (h1 y)
        exact ((contMDiff_const.mul h2).add hu).sub contMDiff_const
      have hbox_Φ_nonpos :
          boxOp hωX hn hOp x₀ (c2PerturbedFormAt E ω₀ φ x₀) (hH x₀) (c2IDelDelBarAt E Φu x₀) ≤ 0
            := by
        have hzero : boxOp hωX hn hOp x₀ (c2PerturbedFormAt E ω₀ φ x₀) (hH x₀) 0 = 0 := by
          simp
        rw [← hzero]
        exact boxOp_mono hωX hn hOp x₀ _ (hH x₀) (hlam x₀) fun v ↦
          c2IDelDelBarAt_nonpos_of_isMax (E := E) hΦ_c2 hmax_all v
      let η : X → ℝ := fun y ↦ -ε * (-w y + Λ₀) ^ b
      have hη_c2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 η := by
        have h1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 (fun y : X ↦ -w y + Λ₀) :=
          hw_c2.neg.add contMDiff_const
        have h2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 (fun y : X ↦ (-w y + Λ₀) ^ b) := by
          intro y
          have hy_pos : 0 < -w y + Λ₀ := by linarith [hw_shift_ge1 y]
          exact ((Real.contDiffAt_rpow_const_of_ne hy_pos.ne').contMDiffAt).comp y (h1 y)
        exact contMDiff_const.mul h2
      have hΦ_split : c2IDelDelBarAt E Φu x₀ =
          c2IDelDelBarAt E η x₀ + c2IDelDelBarAt E u x₀ := by
        have h1 : Φu = fun y ↦ (η + u) y - s := rfl
        rw [h1, c2IDelDelBarAt_sub (hη_c2.add hu) contMDiff_const x₀,
          c2IDelDelBarAt_const s x₀, sub_zero]
        exact c2IDelDelBarAt_add hη_c2 hu x₀
      have hshift_x₀ : 0 < -w x₀ + Λ₀ := by linarith [hw_shift_ge1 x₀]
      have hbar := boxOp_neg_rpow_shift_ge hωX hn hOp x₀ (c2PerturbedFormAt E ω₀ φ x₀) (hH x₀)
        (hlam x₀) hw_c2 hε_pos hb_pos hb_lt1 hshift_x₀
      have hw_box :
          boxOp hωX hn hOp x₀ (c2PerturbedFormAt E ω₀ φ x₀) (hH x₀) (c2IDelDelBarAt E w x₀) =
          boxOp hωX hn hOp x₀ (c2PerturbedFormAt E ω₀ φ x₀) (hH x₀)
            (c2IDelDelBarAt E (ψ k) x₀) +
          boxOp hωX hn hOp x₀ (c2PerturbedFormAt E ω₀ φ x₀) (hH x₀) (ω₀.1 x₀) - 1 := by
        have h1 : c2IDelDelBarAt E w x₀ =
            c2IDelDelBarAt E (ψ k) x₀ - c2IDelDelBarAt E φ x₀ :=
          c2IDelDelBarAt_sub ((ψ k).contMDiff.of_le (by simp)) hφ x₀
        rw [h1, boxOp_sub, boxOp_perturbed_self_eq_one hωX hn hOp x₀ (hH x₀) (hlam x₀)]
        ring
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
      have hratio_ge : (u x₀ - s) / Ask k ≤
          hωX.maRatio (ω₀.perturbedForm (ψ k)) hn x₀ / (cω ^ n * Real.exp ((n : ℝ) * F x₀)) := by
        rw [hma_comp]
        have hnum : (u x₀ - s) * (cω ^ n * Real.exp ((n : ℝ) * F x₀)) ≤ ρk k x₀ := by
          have hh_x₀ : h x₀ = (u x₀ - s) * (cω ^ n * Real.exp ((n : ℝ) * F x₀)) := by
            simp [h, max_eq_left hx₀_s.le]
          rw [← hh_x₀]; exact (hρk_gt k x₀).le
        have hden_pos : 0 < cω ^ n * Real.exp ((n : ℝ) * F x₀) := by positivity
        rw [div_div, div_le_div_iff₀ (hAsk_pos k) (mul_pos (hAsk_pos k) hden_pos)]
        calc (u x₀ - s) * (Ask k * (cω ^ n * Real.exp ((n : ℝ) * F x₀)))
            = ((u x₀ - s) * (cω ^ n * Real.exp ((n : ℝ) * F x₀))) * Ask k := by ring
          _ ≤ ρk k x₀ * Ask k := mul_le_mul_of_nonneg_right hnum (hAsk_pos k).le
      have hw_ge : (n : ℝ) * γ ^ ((1 : ℝ) / (n : ℝ)) *
            ((u x₀ - s) / Ask k) ^ ((1 : ℝ) / (n : ℝ)) - 1 ≤
          boxOp hωX hn hOp x₀ (c2PerturbedFormAt E ω₀ φ x₀) (hH x₀) (c2IDelDelBarAt E w x₀) := by
        rw [hw_box]
        have hpot' : (n : ℝ) * γ ^ ((1 : ℝ) / (n : ℝ)) *
              ((u x₀ - s) / Ask k) ^ ((1 : ℝ) / (n : ℝ)) -
              boxOp hωX hn hOp x₀ (c2PerturbedFormAt E ω₀ φ x₀) (hH x₀) (ω₀.1 x₀) ≤
            boxOp hωX hn hOp x₀ (c2PerturbedFormAt E ω₀ φ x₀) (hH x₀)
              (c2IDelDelBarAt E (ψ k) x₀) := by
          refine le_trans ?_ hpot
          have hcoef_nn : 0 ≤ (n : ℝ) * γ ^ ((1 : ℝ) / (n : ℝ)) :=
            mul_nonneg hn_pos.le (Real.rpow_nonneg hOp.gamma_pos.le _)
          have hpow_le := Real.rpow_le_rpow
            (div_nonneg hx₀_s.le (hAsk_pos k).le) hratio_ge
            (div_nonneg zero_le_one hn_pos.le)
          linarith [mul_le_mul_of_nonneg_left hpow_le hcoef_nn]
        linarith
      rw [hΦ_split, boxOp_add] at hbox_Φ_nonpos
      have hu_ge := hbox_u x₀ hx₀_s
      have hcomb : ε * b * (-w x₀ + Λ₀) ^ (b - 1) *
          ((n : ℝ) * γ ^ ((1 : ℝ) / (n : ℝ)) * ((u x₀ - s) / Ask k) ^ ((1 : ℝ) / (n : ℝ))) ≤
          a₀ + ε * b := by
        have hshift_ge1 : 1 ≤ -w x₀ + Λ₀ := hw_shift_ge1 x₀
        have hpow_le1 : (-w x₀ + Λ₀) ^ (b - 1) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hshift_ge1 (by linarith)
        have hmul_w := mul_le_mul_of_nonneg_left hw_ge
          (mul_nonneg (mul_nonneg hε_pos.le hb_pos.le) (Real.rpow_nonneg hshift_x₀.le (b - 1)))
        have hcoef_le : ε * b * (-w x₀ + Λ₀) ^ (b - 1) * 1 ≤ ε * b := by
          rw [mul_one]
          calc ε * b * (-w x₀ + Λ₀) ^ (b - 1)
              ≤ (ε * b) * 1 := mul_le_mul_of_nonneg_left hpow_le1 (mul_nonneg hε_pos.le hb_pos.le)
            _ = ε * b := mul_one _
        linarith
      -- Key algebraic bound `a₀ + ε * b ≤ K_den * ε ^ ((n+1)/n) * Ask k ^ (-1/n)`.
      have hkey_rhs : a₀ + ε * b ≤
          K_den * ε ^ (((n : ℝ) + 1) / (n : ℝ)) * Ask k ^ (-(1 : ℝ) / (n : ℝ)) := by
        have hε_pow : ε ^ (((n : ℝ) + 1) / (n : ℝ)) * Ask k ^ (-(1 : ℝ) / (n : ℝ)) =
            C₀ ^ (((n : ℝ) + 1) / (n : ℝ)) := by
          dsimp only [ε]
          rw [Real.mul_rpow hC₀_pos.le (Real.rpow_nonneg (hAsk_pos k).le _),
            ← Real.rpow_mul (hAsk_pos k).le]
          have he : (1 : ℝ) / ((n : ℝ) + 1) * (((n : ℝ) + 1) / (n : ℝ)) = (1 : ℝ) / (n : ℝ) := by
            field_simp [hn_pos.ne', hn1_pos.ne']
          rw [he, mul_assoc, ← Real.rpow_add (hAsk_pos k)]
          have he0 : (1 : ℝ) / (n : ℝ) + -(1 : ℝ) / (n : ℝ) = 0 := by ring
          rw [he0, Real.rpow_zero, mul_one]
        have hrhs_eq : K_den * ε ^ (((n : ℝ) + 1) / (n : ℝ)) * Ask k ^ (-(1 : ℝ) / (n : ℝ)) =
            K_den * C₀ ^ (((n : ℝ) + 1) / (n : ℝ)) := by
          rw [mul_assoc, hε_pow]
        rw [hrhs_eq]
        have hC₀_half1 : a₀ ≤ (2 : ℝ)⁻¹ * (K_den * C₀ ^ (((n : ℝ) + 1) / (n : ℝ))) := by
          have h1 : (2 * a₀ / K_den) ^ ((n : ℝ) / ((n : ℝ) + 1)) ≤ C₀ :=
            (le_max_left _ _).trans (le_max_right _ _)
          have h2 := Real.rpow_le_rpow
            (Real.rpow_nonneg (div_nonneg (mul_nonneg zero_le_two ha₀) hKden_pos.le) _) h1
            (div_nonneg hn1_pos.le hn_pos.le)
          rw [← Real.rpow_mul (div_nonneg (mul_nonneg zero_le_two ha₀) hKden_pos.le),
            show (n : ℝ) / ((n : ℝ) + 1) * (((n : ℝ) + 1) / (n : ℝ)) = 1 by
              field_simp [hn_pos.ne', hn1_pos.ne'], Real.rpow_one] at h2
          rw [div_le_iff₀ hKden_pos] at h2
          linarith
        have hC₀_half2 : ε * b ≤ (2 : ℝ)⁻¹ * (K_den * C₀ ^ (((n : ℝ) + 1) / (n : ℝ))) := by
          have h1 : (2 * (n : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / ((n : ℝ) + 1)) /
              (((n : ℝ) + 1) * K_den)) ^ (n : ℝ) ≤ C₀ :=
            (le_max_right _ _).trans (le_max_right _ _)
          have hden_pos : 0 < ((n : ℝ) + 1) * K_den := mul_pos hn1_pos hKden_pos
          have h2 := Real.rpow_le_rpow
            (Real.rpow_nonneg (div_nonneg (by positivity) hden_pos.le) _) h1
            (div_nonneg zero_le_one hn_pos.le)
          rw [← Real.rpow_mul (div_nonneg (by positivity) hden_pos.le),
            mul_one_div_cancel hn_pos.ne', Real.rpow_one] at h2
          have hAsk_rpow : Ask k ^ ((1 : ℝ) / ((n : ℝ) + 1)) ≤
              (2 : ℝ) ^ ((1 : ℝ) / ((n : ℝ) + 1)) :=
            Real.rpow_le_rpow (hAsk_pos k).le hAsk_le2 (by positivity)
          have hsplit_C₀ : C₀ ^ (((n : ℝ) + 1) / (n : ℝ)) = C₀ * C₀ ^ ((1 : ℝ) / (n : ℝ)) := by
            have he : ((n : ℝ) + 1) / (n : ℝ) = 1 + (1 : ℝ) / (n : ℝ) := by field_simp [hn_pos.ne']
            rw [he, Real.rpow_add hC₀_pos, Real.rpow_one]
          rw [hsplit_C₀]
          dsimp only [ε, b]
          have hlin : 2 * (n : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / ((n : ℝ) + 1)) ≤
              (((n : ℝ) + 1) * K_den) * C₀ ^ ((1 : ℝ) / (n : ℝ)) :=
            ((div_le_iff₀ hden_pos).mp h2).trans_eq (mul_comm _ _)
          calc C₀ * Ask k ^ ((1 : ℝ) / ((n : ℝ) + 1)) * ((n : ℝ) / ((n : ℝ) + 1))
              ≤ C₀ * (2 : ℝ) ^ ((1 : ℝ) / ((n : ℝ) + 1)) * ((n : ℝ) / ((n : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAsk_rpow hC₀_pos.le)
                  (div_nonneg hn_pos.le hn1_pos.le)
            _ = (2 : ℝ)⁻¹ * (2 * (n : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / ((n : ℝ) + 1))) *
                  (C₀ / ((n : ℝ) + 1)) := by ring
            _ ≤ (2 : ℝ)⁻¹ * ((((n : ℝ) + 1) * K_den) * C₀ ^ ((1 : ℝ) / (n : ℝ))) *
                  (C₀ / ((n : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlin (by norm_num))
                  (div_nonneg hC₀_pos.le hn1_pos.le)
            _ = (2 : ℝ)⁻¹ * (K_den * (C₀ * C₀ ^ ((1 : ℝ) / (n : ℝ)))) := by
                  field_simp [hn1_pos.ne']
        linarith
      -- Conclude `u x₀ - s ≤ ε * (-w x₀ + Λ₀)^b`.
      have hstep_ineq : K_den * ε * (-w x₀ + Λ₀) ^ (b - 1) *
          ((u x₀ - s) / Ask k) ^ ((1 : ℝ) / (n : ℝ)) ≤
          K_den * ε ^ (((n : ℝ) + 1) / (n : ℝ)) * Ask k ^ (-(1 : ℝ) / (n : ℝ)) := by
        have hlhs_eq : K_den * ε * (-w x₀ + Λ₀) ^ (b - 1) *
            ((u x₀ - s) / Ask k) ^ ((1 : ℝ) / (n : ℝ)) =
            ε * b * (-w x₀ + Λ₀) ^ (b - 1) *
              ((n : ℝ) * γ ^ ((1 : ℝ) / (n : ℝ)) * ((u x₀ - s) / Ask k) ^ ((1 : ℝ) / (n : ℝ))) := by
          dsimp only [K_den, b]; ring
        rw [hlhs_eq]
        exact hcomb.trans hkey_rhs
      have hcancel : (-w x₀ + Λ₀) ^ (b - 1) * ((u x₀ - s) / Ask k) ^ ((1 : ℝ) / (n : ℝ)) ≤
          ε ^ ((1 : ℝ) / (n : ℝ)) * Ask k ^ (-(1 : ℝ) / (n : ℝ)) := by
        have hpos_fac : 0 < K_den * ε := mul_pos hKden_pos hε_pos
        have hε_split : ε ^ (((n : ℝ) + 1) / (n : ℝ)) = ε * ε ^ ((1 : ℝ) / (n : ℝ)) := by
          have he : ((n : ℝ) + 1) / (n : ℝ) = 1 + (1 : ℝ) / (n : ℝ) := by field_simp [hn_pos.ne']
          rw [he, Real.rpow_add hε_pos, Real.rpow_one]
        rw [hε_split] at hstep_ineq
        have h1 : (K_den * ε) * ((-w x₀ + Λ₀) ^ (b - 1) *
            ((u x₀ - s) / Ask k) ^ ((1 : ℝ) / (n : ℝ))) ≤
            (K_den * ε) * (ε ^ ((1 : ℝ) / (n : ℝ)) * Ask k ^ (-(1 : ℝ) / (n : ℝ))) := by
          linarith
        exact le_of_mul_le_mul_left h1 hpos_fac
      have hfac1_nn : 0 ≤ (-w x₀ + Λ₀) ^ (b - 1) := Real.rpow_nonneg hshift_x₀.le _
      have hfac2_nn : 0 ≤ ((u x₀ - s) / Ask k) ^ ((1 : ℝ) / (n : ℝ)) :=
        Real.rpow_nonneg (div_nonneg hx₀_s.le (hAsk_pos k).le) _
      have hfac3_nn : 0 ≤ ε ^ ((1 : ℝ) / (n : ℝ)) := Real.rpow_nonneg hε_pos.le _
      have hfac4_nn : 0 ≤ Ask k ^ (-(1 : ℝ) / (n : ℝ)) := Real.rpow_nonneg (hAsk_pos k).le _
      have hpow_n := Real.rpow_le_rpow (mul_nonneg hfac1_nn hfac2_nn) hcancel hn_pos.le
      rw [Real.mul_rpow hfac1_nn hfac2_nn,
        Real.mul_rpow hfac3_nn hfac4_nn,
        ← Real.rpow_mul hshift_x₀.le, ← Real.rpow_mul (div_nonneg hx₀_s.le (hAsk_pos k).le),
        ← Real.rpow_mul hε_pos.le, ← Real.rpow_mul (hAsk_pos k).le,
        one_div_mul_cancel hn_pos.ne', Real.rpow_one, Real.rpow_one,
        show (-(1 : ℝ) / (n : ℝ)) * (n : ℝ) = -1 by field_simp [hn_pos.ne'],
        Real.rpow_neg_one, div_eq_mul_inv, ← mul_assoc] at hpow_n
      have hpow_n' : (-w x₀ + Λ₀) ^ ((b - 1) * (n : ℝ)) * (u x₀ - s) ≤ ε :=
        le_of_mul_le_mul_right hpow_n (inv_pos.mpr (hAsk_pos k))
      have hb_exp : (b - 1) * (n : ℝ) = -b := by
        dsimp only [b]; field_simp [hn_pos.ne', hn1_pos.ne']; ring
      rw [hb_exp, Real.rpow_neg hshift_x₀.le] at hpow_n'
      have hu_le_bar : u x₀ - s ≤ ε * (-w x₀ + Λ₀) ^ b := by
        rw [inv_mul_eq_div, div_le_iff₀ (Real.rpow_pos_of_pos hshift_x₀ b)] at hpow_n'
        linarith
      intro y
      exact (hmax_all y).trans (by dsimp only [Φu]; linarith)

end SuperlevelBarrier

/-! ### Part 2: Proof of Lemma 3 -/

section Lemma3Main

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [MeasurableSpace X] [BorelSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X] [Nonempty X]

/-- **Lemma 3** (`\label{lemma:GPS}` in `main.tex` Section 4):
Given $\gamma > 0$, there exists a constant $C > 0$ depending only on $(n, r, \omega_X, \kappa,
\gamma, M_{\mathrm{vol}}, K_r, C_\varphi, a)$ such that for every admissible cone operator
$(\Gamma, f)$ with determinant lower bound $\gamma$, every Kähler metric
$\omega \le \kappa \omega_X$ with $c_\omega^n / V_\omega \le M_{\mathrm{vol}}$, every
$\varphi \in C^2(X)$ solving $f(\lambda[h_\varphi]) = c_\omega e^F$
($\lambda[h_\varphi] \in \Gamma$) with $\sup_X |\varphi| \le C_\varphi$ and
$\mathrm{Ent}_r(e^{nF}) = \int_X e^{nF} |F|^r \omega_X^n \le K_r$ ($r > n$), and every
$u \in C^2(X)$ satisfying $\Box_{\omega_\varphi} u \ge -a$ ($a \ge 0$),
$$u(x) \le C \left(1 + \frac{c_\omega^n}{V_\omega} \int_X |u| e^{nF} \omega_X^n\right)
\quad \text{for all } x \in X.$$ -/
theorem lemma3_mean_value_inequality
    {ωX : SmoothTwoForm 𝓘(ℝ, E) X} (hωX : ωX.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (hn0 : 0 < n) {γ : ℝ} (hγ : 0 < γ) {κ : ℝ} (hκ : 0 < κ)
    {r Mvol Kr Cφ a : ℝ} (hr : (n : ℝ) < r) (hMvol : 0 < Mvol) (hKr : 0 < Kr)
    (hCφ : 0 ≤ Cφ) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} (hOp : IsAdmissibleConeOperator n Γ f γ),
      ∀ {ω₀ : SmoothTwoForm 𝓘(ℝ, E) X} (hω : ω₀.IsKahler E),
        (∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
          ω₀.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x v] ≤
            κ * ωX.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x v]) →
        ∀ {cω : ℝ} {F : X → ℝ} {φ : X → ℝ},
          Continuous F →
          cω ^ n / (hω.kahlerVolMeasure Set.univ).toReal ≤ Mvol →
          ∫ x : X, Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure =
            (hωX.kahlerVolMeasure Set.univ).toReal →
          ∫ x : X, Real.exp ((n : ℝ) * F x) * |F x| ^ r ∂hωX.kahlerVolMeasure ≤ Kr →
          ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 φ →
          (∀ x : X, |φ x| ≤ Cφ) →
          (∀ x : X, relEigenvalues hωX hn x (c2PerturbedFormAt E ω₀ φ x)
            (fun u w ↦ c2PerturbedFormAt_invariant hω.invariant φ x u w) ∈ Γ) →
          (∀ x : X, f (relEigenvalues hωX hn x (c2PerturbedFormAt E ω₀ φ x)
            (fun u w ↦ c2PerturbedFormAt_invariant hω.invariant φ x u w)) =
              cω * Real.exp (F x)) →
          ∀ {u : X → ℝ}, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 u →
            (∀ x : X, -a ≤ boxOp hωX hn hOp x (c2PerturbedFormAt E ω₀ φ x)
              (fun v w ↦ c2PerturbedFormAt_invariant hω.invariant φ x v w)
              (c2IDelDelBarAt E u x)) →
            ∀ x : X, u x ≤ C * (1 + (cω ^ n / (hω.kahlerVolMeasure Set.univ).toReal) *
              ∫ y : X, |u y| * Real.exp ((n : ℝ) * F y) ∂hωX.kahlerVolMeasure) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hr_pos : 0 < r := lt_trans hn_pos hr
  let VX : ℝ := (hωX.kahlerVolMeasure Set.univ).toReal
  have hVX_pos : 0 < VX :=
    ENNReal.toReal_pos (hωX.kahlerVolMeasure_univ_pos).ne' (measure_ne_top _ _)
  obtain ⟨β, CX, hβ, hCX, hTian⟩ := exists_uniform_tian_alpha_of_le_smul hωX hn hκ
  obtain ⟨Cr, hCr, hHY⟩ := holderYoung_rpow_exp_scaled hr_pos
  -- Uniform constants independent of `Γ`, `f`, `u`, `s`, `k`, `ω`, `φ`, `F`.
  let b : ℝ := (n : ℝ) / ((n : ℝ) + 1)
  have hb_pos : 0 < b := div_pos hn_pos hn1_pos
  let K_den : ℝ := (n : ℝ) ^ 2 * γ ^ ((1 : ℝ) / (n : ℝ)) / ((n : ℝ) + 1)
  have hKden_pos : 0 < K_den :=
    div_pos (mul_pos (sq_pos_of_pos hn_pos) (Real.rpow_pos_of_pos hγ _)) hn1_pos
  let C₀ : ℝ := max 1 (max ((2 * a / K_den) ^ ((n : ℝ) / ((n : ℝ) + 1)))
    ((2 * (n : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / ((n : ℝ) + 1)) /
      (((n : ℝ) + 1) * K_den)) ^ (n : ℝ)))
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let inv_b : ℝ := ((n : ℝ) + 1) / (n : ℝ)
  have hinv_b_pos : 0 < inv_b := by positivity
  let C9 : ℝ := C₀ ^ inv_b
  have hC9_pos : 0 < C9 := by positivity
  let α₀ : ℝ := β / (2 * C9)
  have hα₀_pos : 0 < α₀ := by positivity
  let Cexp : ℝ := Real.exp (α₀ * C9 * (2 * Cφ + 1)) * CX
  have hCexp_pos : 0 < Cexp := by positivity
  let Chy : ℝ := (α₀ / 2) ^ (-r) * ((2 : ℝ) ^ r * (VX + (n : ℝ) ^ r * Kr) + Cr * Cexp)
  have hChy_pos : 0 < Chy := by positivity
  let Cbar : ℝ := Chy ^ ((1 : ℝ) / r)
  have hCbar_pos : 0 < Cbar := by positivity
  let β₀ : ℝ := (r - (n : ℝ)) / (r * (n : ℝ))
  have hβ₀_pos : 0 < β₀ := div_pos (sub_pos.mpr hr) (mul_pos hr_pos hn_pos)
  let s0 : ℝ := max 1 ((2 * Cbar) ^ ((1 : ℝ) / β₀) * Mvol ^ ((1 : ℝ) / (r * β₀)))
  have hs0_pos : 0 < s0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hr_lt1 : (2 : ℝ) ^ (-β₀) < 1 := by
    have h1 : (2 : ℝ) ^ (-β₀) < (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
    simpa using h1
  let Sinf : ℝ := s0 + (1 - (2 : ℝ) ^ (-β₀))⁻¹
  have hSinf_pos : 0 < Sinf := add_pos hs0_pos (inv_pos.mpr (sub_pos.mpr hr_lt1))
  refine ⟨Sinf, hSinf_pos, ?_⟩
  intro Γ f hOp ω₀ hω hω_le cω F φ hF hMvol_le hF_norm hF_ent hφ_c2 hφ_bd hlam heqn
  have hcω : 0 < cω := by
    let x₀ : X := Classical.arbitrary X
    have hpos : 0 < cω * Real.exp (F x₀) := heqn x₀ ▸ hOp.pos_on (hlam x₀)
    exact pos_of_mul_pos_left hpos (Real.exp_pos (F x₀)).le
  let hH := fun x v w ↦ c2PerturbedFormAt_invariant hω.invariant φ x v w
  have := hωX.isOpenPosMeasure_kahlerVolMeasure
  let Vω : ℝ := (hω.kahlerVolMeasure Set.univ).toReal
  have hVω_pos : 0 < Vω :=
    ENNReal.toReal_pos (hω.kahlerVolMeasure_univ_pos).ne' (measure_ne_top _ _)
  let volRatio : ℝ := cω ^ n / Vω
  have hvolRatio_pos : 0 < volRatio := div_pos (pow_pos hcω n) hVω_pos
  have hvolRatio_le : volRatio ≤ Mvol := hMvol_le
  -- First prove the bound `u x ≤ Sinf` whenever `volRatio * ∫ |u| e^{nF} ω_X^n ≤ 1`.
  have hunit_bound : ∀ {u : X → ℝ}, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 u →
      (∀ x : X, -a ≤ boxOp hωX hn hOp x (c2PerturbedFormAt E ω₀ φ x) (hH x)
        (c2IDelDelBarAt E u x)) →
      volRatio * ∫ y : X, |u y| * Real.exp ((n : ℝ) * F y) ∂hωX.kahlerVolMeasure ≤ 1 →
      ∀ x : X, u x ≤ Sinf := by
    intro u hu hbox_u hN_le1
    let φ_u : ℝ → ℝ := fun s ↦
      ∫ x in {z : X | 0 < u z - s}, Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure
    have hφu_nn : ∀ s : ℝ, 0 ≤ φ_u s := fun _ ↦
      setIntegral_nonneg_of_ae (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    have hφu_anti : ∀ {s₁ s₂ : ℝ}, s₁ ≤ s₂ → φ_u s₂ ≤ φ_u s₁ := by
      intro s₁ s₂ hs12
      have h2_cont : Continuous (fun x : X ↦ Real.exp ((n : ℝ) * F x)) :=
        Real.continuous_exp.comp (continuous_const.mul hF)
      exact setIntegral_mono_set (continuous_integrable h2_cont).integrableOn
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
        (Eventually.of_forall fun x (hx : 0 < u x - s₂) ↦ show 0 < u x - s₁ by linarith)
    have hφu_le : ∀ {s : ℝ}, 0 < s → φ_u s ≤ (s * volRatio)⁻¹ := by
      intro s hs
      let Us : Set X := {z : X | 0 < u z - s}
      have hUs_open : IsOpen Us := isOpen_lt continuous_const (hu.continuous.sub continuous_const)
      have h1_cont : Continuous (fun x : X ↦ |u x| * Real.exp ((n : ℝ) * F x)) :=
        (continuous_abs.comp hu.continuous).mul
          (Real.continuous_exp.comp (continuous_const.mul hF))
      have h2_cont : Continuous (fun x : X ↦ Real.exp ((n : ℝ) * F x)) :=
        Real.continuous_exp.comp (continuous_const.mul hF)
      have hmul : s * volRatio * φ_u s ≤ 1 := by
        calc s * volRatio * φ_u s
            = volRatio * (s * ∫ x in Us, Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure) := by
              dsimp only [φ_u, Us]; ring
          _ = volRatio * ∫ x in Us, s * Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure := by
              rw [MeasureTheory.integral_const_mul]
          _ ≤ volRatio * ∫ x in Us, |u x| * Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure := by
              refine mul_le_mul_of_nonneg_left (setIntegral_mono_on
                ((continuous_integrable h2_cont).integrableOn.const_mul _)
                (continuous_integrable h1_cont).integrableOn hUs_open.measurableSet
                fun x (hx : 0 < u x - s) ↦ ?_)
                hvolRatio_pos.le
              exact mul_le_mul_of_nonneg_right ((by linarith : s ≤ u x).trans (le_abs_self _))
                (Real.exp_pos _).le
          _ ≤ volRatio * ∫ x : X, |u x| * Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure :=
              mul_le_mul_of_nonneg_left (setIntegral_le_integral (continuous_integrable h1_cont)
                (Eventually.of_forall fun _ ↦ by positivity)) hvolRatio_pos.le
          _ ≤ 1 := hN_le1
      have hpos : 0 < s * volRatio := mul_pos hs hvolRatio_pos
      calc φ_u s = (s * volRatio)⁻¹ * (s * volRatio * φ_u s) := by
            rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
        _ ≤ (s * volRatio)⁻¹ * 1 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hpos.le)
        _ = (s * volRatio)⁻¹ := mul_one _
    let B : ℝ := Cbar * volRatio ^ ((1 : ℝ) / (n : ℝ))
    have hB_pos : 0 < B := by positivity
    have hstep : ∀ {s t : ℝ}, s0 ≤ s → 0 < t → t * φ_u (s + t) ≤ B * φ_u s ^ (1 + β₀) := by
      intro s t hs_ge ht
      have hs_pos : 0 < s := lt_of_lt_of_le hs0_pos hs_ge
      let Us : Set X := {z : X | 0 < u z - s}
      have hUs_open : IsOpen Us := isOpen_lt continuous_const (hu.continuous.sub continuous_const)
      let Is : ℝ := ∫ x in Us, (u x - s) * Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure
      have hIs_nn : 0 ≤ Is := setIntegral_nonneg hUs_open.measurableSet fun x (hx : 0 < u x - s) ↦
        mul_nonneg hx.le (Real.exp_pos _).le
      have ht_le_Is : t * φ_u (s + t) ≤ Is := by
        let Ust : Set X := {z : X | 0 < u z - (s + t)}
        have hUst_open : IsOpen Ust := isOpen_lt continuous_const (hu.continuous.sub
          continuous_const)
        have hsub : Ust ⊆ Us := fun x (hx : 0 < u x - (s + t)) ↦ show 0 < u x - s by linarith
        have h1_cont : Continuous (fun x : X ↦ Real.exp ((n : ℝ) * F x)) :=
          Real.continuous_exp.comp (continuous_const.mul hF)
        have h2_cont : Continuous (fun x : X ↦ (u x - s) * Real.exp ((n : ℝ) * F x)) :=
          (hu.continuous.sub continuous_const).mul h1_cont
        calc t * φ_u (s + t)
            = t * ∫ x in Ust, Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure := rfl
          _ = ∫ x in Ust, t * Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure :=
              (MeasureTheory.integral_const_mul t _).symm
          _ ≤ ∫ x in Ust, (u x - s) * Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure := by
              refine setIntegral_mono_on ((continuous_integrable h1_cont).integrableOn.const_mul _)
                (continuous_integrable h2_cont).integrableOn
                hUst_open.measurableSet fun x (hx : 0 < u x - (s + t)) ↦ ?_
              exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
          _ ≤ Is := setIntegral_mono_set (continuous_integrable h2_cont).integrableOn
              (ae_restrict_of_forall_mem hUs_open.measurableSet fun x (hx : 0 < u x - s) ↦
                mul_nonneg hx.le (Real.exp_pos _).le)
              (Eventually.of_forall fun x hx ↦ hsub hx)
      rcases eq_or_lt_of_le hIs_nn with hIs0 | hIs_pos
      · rw [← hIs0] at ht_le_Is
        exact ht_le_Is.trans (mul_nonneg hB_pos.le (Real.rpow_nonneg (hφu_nn s) _))
      · obtain ⟨ψ, Ask, hψ_mem, hψ_sup, hAsk_pos, hAsk_lim, hbar_pt⟩ :=
          exists_aux_mongeAmpere_superlevel_shifted_bound hωX hn hn0 hOp hω hF hφ_c2 hlam
            heqn hCφ hφ_bd hu ha (fun x _ ↦ hbox_u x) (s := s)
        let As : ℝ := volRatio * Is
        have hAs_pos : 0 < As := mul_pos hvolRatio_pos hIs_pos
        have hAs_le1 : As ≤ 1 := by
          have h1_cont : Continuous (fun x : X ↦ (u x - s) * Real.exp ((n : ℝ) * F x)) :=
            (hu.continuous.sub continuous_const).mul
              (Real.continuous_exp.comp (continuous_const.mul hF))
          have h2_cont : Continuous (fun x : X ↦ |u x| * Real.exp ((n : ℝ) * F x)) :=
            (continuous_abs.comp hu.continuous).mul
              (Real.continuous_exp.comp (continuous_const.mul hF))
          calc As = volRatio * Is := rfl
            _ ≤ volRatio * ∫ x in Us, |u x| * Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure := by
                refine mul_le_mul_of_nonneg_left (setIntegral_mono_on
                  (continuous_integrable h1_cont).integrableOn
                  (continuous_integrable h2_cont).integrableOn hUs_open.measurableSet
                  fun x (hx : 0 < u x - s) ↦ ?_)
                  hvolRatio_pos.le
                exact mul_le_mul_of_nonneg_right ((by linarith : u x - s ≤ u x).trans (le_abs_self
                  _))
                  (Real.exp_pos _).le
            _ ≤ volRatio * ∫ x : X, |u x| * Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure :=
                mul_le_mul_of_nonneg_left (setIntegral_le_integral (continuous_integrable h2_cont)
                  (Eventually.of_forall fun _ ↦ by positivity)) hvolRatio_pos.le
            _ ≤ 1 := hN_le1
        obtain ⟨k₀, hk₀⟩ := (Metric.tendsto_atTop.mp hAsk_lim 1 zero_lt_one)
        have hAsk_le2 : ∀ k ≥ k₀, Ask k ≤ 2 := fun k hk ↦ by
          have hd := Real.dist_eq (Ask k) As ▸ hk₀ k hk
          linarith [(abs_lt.mp hd).2]
        have hexp_int :
            ∫ x in Us, Real.exp (α₀ * ((u x - s) ^ inv_b / As ^ ((1 : ℝ) / (n : ℝ))))
              ∂hωX.kahlerVolMeasure ≤ Cexp := by
          have hpt_k : ∀ k ≥ k₀,
              ∫ x in Us, Real.exp (α₀ * ((u x - s) ^ inv_b / Ask k ^ ((1 : ℝ) / (n : ℝ))))
                ∂hωX.kahlerVolMeasure ≤ Cexp := by
            intro k hk
            have hψ_np : ∀ x : X, ψ k x ≤ 0 := by
              intro x
              have hbdd : BddAbove (Set.range (ψ k)) := by
                rw [← Set.image_univ]; exact (isCompact_univ.image (ψ
                  k).contMDiff.continuous).bddAbove
              rw [← hψ_sup k]; exact le_csSup hbdd ⟨x, rfl⟩
            have hpt_x : ∀ x ∈ Us,
                Real.exp (α₀ * ((u x - s) ^ inv_b / Ask k ^ ((1 : ℝ) / (n : ℝ)))) ≤
                  Real.exp (α₀ * C9 * (2 * Cφ + 1)) * Real.exp (-β * ψ k x) := by
              intro x hx
              have hx_pos : 0 < u x - s := hx
              have hpow := Real.rpow_le_rpow hx_pos.le (hbar_pt k x (hAsk_le2 k hk)) hinv_b_pos.le
              have h1_exp : (1 : ℝ) / ((n : ℝ) + 1) * inv_b = (1 : ℝ) / (n : ℝ) := by
                dsimp only [inv_b]; field_simp [hn_pos.ne']
              have hb_exp : b * inv_b = 1 := by
                dsimp only [b, inv_b]; field_simp [hn_pos.ne']
              have hshift_nn : 0 ≤ -ψ k x + 2 * Cφ + 1 := by linarith [hψ_np x]
              rw [Real.mul_rpow (mul_nonneg hC₀_pos.le (Real.rpow_nonneg (hAsk_pos k).le _))
                  (Real.rpow_nonneg hshift_nn b),
                Real.mul_rpow hC₀_pos.le (Real.rpow_nonneg (hAsk_pos k).le _),
                ← Real.rpow_mul (hAsk_pos k).le,
                ← Real.rpow_mul hshift_nn,
                h1_exp, hb_exp, Real.rpow_one] at hpow
              have hdiv : (u x - s) ^ inv_b / Ask k ^ ((1 : ℝ) / (n : ℝ)) ≤
                  C9 * (-ψ k x) + C9 * (2 * Cφ + 1) := by
                rw [div_le_iff₀ (Real.rpow_pos_of_pos (hAsk_pos k) _)]
                calc (u x - s) ^ inv_b
                    ≤ C9 * Ask k ^ ((1 : ℝ) / (n : ℝ)) * (-ψ k x + 2 * Cφ + 1) := hpow
                  _ = (C9 * (-ψ k x) + C9 * (2 * Cφ + 1)) * Ask k ^ ((1 : ℝ) / (n : ℝ)) := by ring
              have hαC9 : α₀ * C9 = β / 2 := by dsimp only [α₀]; field_simp [hC9_pos.ne']
              have hψ_nn : 0 ≤ -ψ k x := by linarith [hψ_np x]
              have hexp_le : α₀ * ((u x - s) ^ inv_b / Ask k ^ ((1 : ℝ) / (n : ℝ))) ≤
                  α₀ * C9 * (2 * Cφ + 1) + (-β * ψ k x) := by
                calc α₀ * ((u x - s) ^ inv_b / Ask k ^ ((1 : ℝ) / (n : ℝ)))
                    ≤ α₀ * (C9 * (-ψ k x) + C9 * (2 * Cφ + 1)) :=
                      mul_le_mul_of_nonneg_left hdiv hα₀_pos.le
                  _ = α₀ * C9 * (2 * Cφ + 1) + (α₀ * C9) * (-ψ k x) := by ring
                  _ ≤ α₀ * C9 * (2 * Cφ + 1) + β * (-ψ k x) := by rw [hαC9]; gcongr; linarith
                  _ = α₀ * C9 * (2 * Cφ + 1) + (-β * ψ k x) := by ring
              calc Real.exp (α₀ * ((u x - s) ^ inv_b / Ask k ^ ((1 : ℝ) / (n : ℝ))))
                  ≤ Real.exp (α₀ * C9 * (2 * Cφ + 1) + (-β * ψ k x)) := Real.exp_le_exp.mpr hexp_le
                _ = Real.exp (α₀ * C9 * (2 * Cφ + 1)) * Real.exp (-β * ψ k x) := Real.exp_add _ _
            have hlhs_cont : Continuous
                (fun x : X ↦ Real.exp (α₀ * ((u x - s) ^ inv_b / Ask k ^ ((1 : ℝ) / (n : ℝ))))) :=
              Real.continuous_exp.comp (continuous_const.mul
                (((hu.continuous.sub continuous_const).rpow_const
                  fun _ ↦ Or.inr hinv_b_pos.le).div_const _))
            have hrhs_cont : Continuous (fun x : X ↦ Real.exp (-β * ψ k x)) :=
              Real.continuous_exp.comp (continuous_const.mul (ψ k).contMDiff.continuous)
            calc ∫ x in Us, Real.exp (α₀ * ((u x - s) ^ inv_b / Ask k ^ ((1 : ℝ) / (n : ℝ))))
                  ∂hωX.kahlerVolMeasure
                ≤ ∫ x in Us, Real.exp (α₀ * C9 * (2 * Cφ + 1)) * Real.exp (-β * ψ k x)
                    ∂hωX.kahlerVolMeasure :=
                  setIntegral_mono_on (continuous_integrable hlhs_cont).integrableOn
                    ((continuous_integrable hrhs_cont).integrableOn.const_mul _)
                    hUs_open.measurableSet hpt_x
              _ = Real.exp (α₀ * C9 * (2 * Cφ + 1)) *
                    ∫ x in Us, Real.exp (-β * ψ k x) ∂hωX.kahlerVolMeasure :=
                  MeasureTheory.integral_const_mul _ _
              _ ≤ Real.exp (α₀ * C9 * (2 * Cφ + 1)) *
                    ∫ x : X, Real.exp (-β * ψ k x) ∂hωX.kahlerVolMeasure :=
                  mul_le_mul_of_nonneg_left
                    (setIntegral_le_integral (continuous_integrable hrhs_cont)
                      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)) (by positivity)
              _ ≤ Cexp := mul_le_mul_of_nonneg_left (hTian hω hω_le (hψ_mem k) (hψ_sup k)) (by
                positivity)
          have hlim_l : Tendsto (fun k : ℕ ↦
              ∫ x in Us, Real.exp (α₀ * ((u x - s) ^ inv_b / Ask k ^ ((1 : ℝ) / (n : ℝ))))
                ∂hωX.kahlerVolMeasure) atTop
              (𝓝 (∫ x in Us, Real.exp (α₀ * ((u x - s) ^ inv_b / As ^ ((1 : ℝ) / (n : ℝ))))
                ∂hωX.kahlerVolMeasure)) := by
            obtain ⟨k₁, hk₁⟩ := (Metric.tendsto_atTop.mp hAsk_lim (As / 2) (by positivity))
            have hlow : ∀ k ≥ k₁, As / 2 ≤ Ask k := fun k hk ↦ by
              have hd := Real.dist_eq (Ask k) As ▸ hk₁ k hk
              linarith [(abs_lt.mp hd).1]
            obtain ⟨xmax, _, hxmax⟩ :=
              isCompact_univ.exists_isMaxOn Set.univ_nonempty hu.continuous.continuousOn
            let Mu : ℝ := max (u xmax - s) 0
            have hu_bd : ∀ x : X, u x - s ≤ Mu := fun x ↦
              le_trans (sub_le_sub_right (isMaxOn_iff.1 hxmax x (mem_univ x)) s) (le_max_left _ _)
            have hMu_nn : 0 ≤ Mu := le_max_right _ _
            let dom_c : ℝ :=
              Real.exp (α₀ * (Mu ^ inv_b / (As / 2) ^ ((1 : ℝ) / (n : ℝ))))
            suffices hshift : Tendsto (fun m : ℕ ↦
                ∫ x in Us, Real.exp (α₀ * ((u x - s) ^ inv_b / Ask (m + k₁) ^ ((1 : ℝ) / (n : ℝ))))
                  ∂hωX.kahlerVolMeasure) atTop
                (𝓝 (∫ x in Us, Real.exp (α₀ * ((u x - s) ^ inv_b / As ^ ((1 : ℝ) / (n : ℝ))))
                  ∂hωX.kahlerVolMeasure)) from
              (tendsto_add_atTop_iff_nat k₁).mp hshift
            refine tendsto_integral_of_dominated_convergence (fun _ ↦ dom_c)
              (fun m ↦ (Real.continuous_exp.comp (continuous_const.mul
                (((hu.continuous.sub continuous_const).rpow_const
                  fun _ ↦ Or.inr hinv_b_pos.le).div_const _))).aestronglyMeasurable)
              (integrableOn_const (hs := measure_ne_top _ _)) ?_ ?_
            · intro m
              refine ae_restrict_of_forall_mem hUs_open.measurableSet fun x (hx : 0 < u x - s) ↦ ?_
              rw [Real.norm_of_nonneg (Real.exp_pos _).le]
              refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hα₀_pos.le)
              have hnum : (u x - s) ^ inv_b ≤ Mu ^ inv_b :=
                Real.rpow_le_rpow hx.le (hu_bd x) hinv_b_pos.le
              have hden : (As / 2) ^ ((1 : ℝ) / (n : ℝ)) ≤ Ask (m + k₁) ^ ((1 : ℝ) / (n : ℝ)) :=
                Real.rpow_le_rpow (by positivity) (hlow (m + k₁) (Nat.le_add_left k₁ m))
                  (by positivity)
              exact div_le_div₀ (Real.rpow_nonneg hMu_nn _) hnum
                (Real.rpow_pos_of_pos (by positivity) _) hden
            · refine Eventually.of_forall fun x ↦ ?_
              have hAsk_shift : Tendsto (fun m : ℕ ↦ Ask (m + k₁)) atTop (𝓝 As) :=
                hAsk_lim.comp (tendsto_add_atTop_nat k₁)
              exact (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul
                (tendsto_const_nhds.div (hAsk_shift.rpow_const (Or.inr (by positivity)))
                  (Real.rpow_pos_of_pos hAs_pos _).ne'))
          exact le_of_tendsto_of_tendsto hlim_l tendsto_const_nhds
            (eventually_atTop.mpr ⟨k₀, hpt_k⟩)
        -- Hölder–Young bound with exponent `r > n`.
        have hhy_int :
            ∫ x in Us, (u x - s) ^ (inv_b * r) * Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure ≤
              Chy * As ^ (r / (n : ℝ)) := by
          have hpt_hy : ∀ x ∈ Us,
              (u x - s) ^ (inv_b * r) * Real.exp ((n : ℝ) * F x) ≤
                As ^ (r / (n : ℝ)) * (α₀ / 2) ^ (-r) *
                  ((2 : ℝ) ^ r * Real.exp ((n : ℝ) * F x) * (1 + (n : ℝ) ^ r * |F x| ^ r) +
                    Cr * Real.exp (α₀ * ((u x - s) ^ inv_b / As ^ ((1 : ℝ) / (n : ℝ))))) := by
            intro x hx
            have hx_pos : 0 < u x - s := hx
            let Y : ℝ := (u x - s) ^ inv_b / As ^ ((1 : ℝ) / (n : ℝ))
            have hY_nn : 0 ≤ Y := by positivity
            have hhy_x := hHY (η := 2) (w := (α₀ / 2) * Y) (v := (n : ℝ) * F x) zero_lt_two
              (by positivity)
            have hrew1 : ((2 / 2) * ((α₀ / 2) * Y)) ^ r = (α₀ / 2) ^ r * Y ^ r := by
              rw [div_self two_ne_zero, one_mul, Real.mul_rpow (by positivity) hY_nn]
            have hrew2 : 2 * ((α₀ / 2) * Y) = α₀ * Y := by ring
            have habs_nF : |(n : ℝ) * F x| ^ r = (n : ℝ) ^ r * |F x| ^ r := by
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n),
                Real.mul_rpow (Nat.cast_nonneg n) (abs_nonneg _)]
            rw [hrew1, hrew2, habs_nF] at hhy_x
            have hYr : Y ^ r = (u x - s) ^ (inv_b * r) / As ^ (r / (n : ℝ)) := by
              dsimp only [Y]
              rw [Real.div_rpow (Real.rpow_nonneg hx_pos.le _) (Real.rpow_nonneg hAs_pos.le _),
                ← Real.rpow_mul hx_pos.le, ← Real.rpow_mul hAs_pos.le]
              congr 2; ring
            rw [hYr] at hhy_x
            have hα2_pos : 0 < (α₀ / 2) ^ r := Real.rpow_pos_of_pos (by positivity) r
            have hAs_r_pos : 0 < As ^ (r / (n : ℝ)) := Real.rpow_pos_of_pos hAs_pos _
            calc (u x - s) ^ (inv_b * r) * Real.exp ((n : ℝ) * F x)
                = As ^ (r / (n : ℝ)) * (α₀ / 2) ^ (-r) *
                    (((α₀ / 2) ^ r * ((u x - s) ^ (inv_b * r) / As ^ (r / (n : ℝ)))) *
                      Real.exp ((n : ℝ) * F x)) := by
                  rw [Real.rpow_neg (by positivity)]
                  field_simp [hα2_pos.ne', hAs_r_pos.ne']
              _ ≤ As ^ (r / (n : ℝ)) * (α₀ / 2) ^ (-r) *
                    ((2 : ℝ) ^ r * Real.exp ((n : ℝ) * F x) * (1 + (n : ℝ) ^ r * |F x| ^ r) +
                      Cr * Real.exp (α₀ * Y)) :=
                  mul_le_mul_of_nonneg_left hhy_x (by positivity)
          have hlhs_cont : Continuous
              (fun x : X ↦ (u x - s) ^ (inv_b * r) * Real.exp ((n : ℝ) * F x)) :=
            ((hu.continuous.sub continuous_const).rpow_const fun _ ↦ Or.inr (by positivity)).mul
              (Real.continuous_exp.comp (continuous_const.mul hF))
          have ha_cont : Continuous (fun x : X ↦ Real.exp ((n : ℝ) * F x)) :=
            Real.continuous_exp.comp (continuous_const.mul hF)
          have hb_cont : Continuous (fun x : X ↦ Real.exp ((n : ℝ) * F x) * |F x| ^ r) :=
            ha_cont.mul ((continuous_abs.comp hF).rpow_const fun _ ↦ Or.inr
              hr_pos.le)
          have hc_cont : Continuous
              (fun x : X ↦ Real.exp (α₀ * ((u x - s) ^ inv_b / As ^ ((1 : ℝ) / (n : ℝ))))) :=
            Real.continuous_exp.comp (continuous_const.mul
              (((hu.continuous.sub continuous_const).rpow_const
                fun _ ↦ Or.inr hinv_b_pos.le).div_const _))
          let rhs_hy : X → ℝ := fun x ↦
            As ^ (r / (n : ℝ)) * (α₀ / 2) ^ (-r) *
              ((2 : ℝ) ^ r * Real.exp ((n : ℝ) * F x) * (1 + (n : ℝ) ^ r * |F x| ^ r) +
                Cr * Real.exp (α₀ * ((u x - s) ^ inv_b / As ^ ((1 : ℝ) / (n : ℝ)))))
          have hrhs_cont : Continuous rhs_hy :=
            continuous_const.mul ((continuous_const.mul ha_cont |>.mul
              (continuous_const.add (continuous_const.mul
                ((continuous_abs.comp hF).rpow_const fun _ ↦ Or.inr
                  hr_pos.le)))).add
              (continuous_const.mul hc_cont))
          calc ∫ x in Us, (u x - s) ^ (inv_b * r) * Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure
              ≤ ∫ x in Us, rhs_hy x ∂hωX.kahlerVolMeasure :=
                setIntegral_mono_on (continuous_integrable hlhs_cont).integrableOn
                  (continuous_integrable hrhs_cont).integrableOn
                  hUs_open.measurableSet hpt_hy
            _ = As ^ (r / (n : ℝ)) * (α₀ / 2) ^ (-r) *
                  ((2 : ℝ) ^ r * (∫ x in Us, Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure) +
                    (2 : ℝ) ^ r * (n : ℝ) ^ r *
                      (∫ x in Us, Real.exp ((n : ℝ) * F x) * |F x| ^ r ∂hωX.kahlerVolMeasure) +
                    Cr * (∫ x in Us,
                      Real.exp (α₀ * ((u x - s) ^ inv_b / As ^ ((1 : ℝ) / (n : ℝ))))
                        ∂hωX.kahlerVolMeasure)) := by
                let c₁ : ℝ := As ^ (r / (n : ℝ)) * (α₀ / 2) ^ (-r) * (2 : ℝ) ^ r
                let c₂ : ℝ := As ^ (r / (n : ℝ)) * (α₀ / 2) ^ (-r) * (2 : ℝ) ^ r * (n : ℝ) ^ r
                let c₃ : ℝ := As ^ (r / (n : ℝ)) * (α₀ / 2) ^ (-r) * Cr
                let f₁ : X → ℝ := fun x ↦ c₁ * Real.exp ((n : ℝ) * F x)
                let f₂ : X → ℝ := fun x ↦ c₂ * (Real.exp ((n : ℝ) * F x) * |F x| ^ r)
                let f₃ : X → ℝ := fun x ↦
                  c₃ * Real.exp (α₀ * ((u x - s) ^ inv_b / As ^ ((1 : ℝ) / (n : ℝ))))
                have hrhs_eq : rhs_hy = (f₁ + f₂) + f₃ := by
                  funext x; dsimp only [rhs_hy, f₁, f₂, f₃, c₁, c₂, c₃, Pi.add_apply]; ring
                have hf₁_int : IntegrableOn f₁ Us hωX.kahlerVolMeasure :=
                  (continuous_integrable ha_cont).integrableOn.const_mul c₁
                have hf₂_int : IntegrableOn f₂ Us hωX.kahlerVolMeasure :=
                  (continuous_integrable hb_cont).integrableOn.const_mul c₂
                have hf₃_int : IntegrableOn f₃ Us hωX.kahlerVolMeasure :=
                  (continuous_integrable hc_cont).integrableOn.const_mul c₃
                rw [hrhs_eq]
                simp only [Pi.add_apply]
                rw [integral_add (f := fun x ↦ f₁ x + f₂ x) (g := f₃)
                    (hf₁_int.add hf₂_int) hf₃_int,
                  integral_add (f := f₁) (g := f₂) hf₁_int hf₂_int]
                dsimp only [f₁, f₂, f₃]
                rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
                  MeasureTheory.integral_const_mul]
                dsimp only [c₁, c₂, c₃]
                ring
            _ ≤ Chy * As ^ (r / (n : ℝ)) := by
                have h1 : ∫ x in Us, Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure ≤ VX :=
                  (setIntegral_le_integral (continuous_integrable ha_cont)
                    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).trans hF_norm.le
                have h2 : ∫ x in Us, Real.exp ((n : ℝ) * F x) * |F x| ^ r ∂hωX.kahlerVolMeasure ≤
                  Kr :=
                  (setIntegral_le_integral (continuous_integrable hb_cont)
                    (Eventually.of_forall fun _ ↦ by positivity)).trans hF_ent
                have hmul : Chy * As ^ (r / (n : ℝ)) =
                    As ^ (r / (n : ℝ)) * (α₀ / 2) ^ (-r) *
                      ((2 : ℝ) ^ r * VX + (2 : ℝ) ^ r * (n : ℝ) ^ r * Kr + Cr * Cexp) := by
                  dsimp only [Chy]; ring
                rw [hmul]
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                refine add_le_add (add_le_add
                  (mul_le_mul_of_nonneg_left h1 (by positivity))
                  (mul_le_mul_of_nonneg_left h2 (by positivity)))
                  (mul_le_mul_of_nonneg_left hexp_int hCr.le)
        -- Hölder inequality on `Is` with exponent `q = inv_b * r > 1`.
        let q : ℝ := inv_b * r
        have hq_gt1 : 1 < q := by
          dsimp only [q, inv_b]
          have h1 : 1 < ((n : ℝ) + 1) / (n : ℝ) := (one_lt_div hn_pos).mpr (by linarith)
          have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
          have hr_gt1 : 1 < r := lt_of_le_of_lt hn_ge1 hr
          calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
            _ < (((n : ℝ) + 1) / (n : ℝ)) * r := mul_lt_mul'' h1 hr_gt1 zero_le_one zero_le_one
        let μF : Measure X :=
          (hωX.kahlerVolMeasure.withDensity
            (fun x ↦ ENNReal.ofReal (Real.exp ((n : ℝ) * F x)))).restrict Us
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
        let u_fn : X → ℝ := fun x ↦ max (u x - s) 0
        have hu_cont : Continuous u_fn := (hu.continuous.sub continuous_const).max continuous_const
        have huq_cont : Continuous (fun x : X ↦ u_fn x ^ q) :=
          hu_cont.rpow_const fun _ ↦ Or.inr (zero_lt_one.trans hq_gt1).le
        have hhol := holder_rpow_one (μ := μF) (fun _ ↦ le_max_right _ _)
          (continuous_integrable (μ := μF) hu_cont) hq_gt1
          (continuous_integrable (μ := μF) huq_cont)
        have hrew_lhs : ∫ x, u_fn x ∂μF = Is := by
          simp only [μF, Is]
          rw [setIntegral_withDensity_eq_setIntegral_toReal_smul (hF_meas.ennreal_ofReal)
            (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) u_fn hUs_open.measurableSet]
          refine setIntegral_congr_fun hUs_open.measurableSet fun x hx ↦ ?_
          have hx_pos : 0 < u x - s := hx
          simp only [u_fn, max_eq_left hx_pos.le, ENNReal.toReal_ofReal (hF_nn x), smul_eq_mul]
          ring
        have hrew_u : (∫ x, u_fn x ^ q ∂μF) ^ (1 / q) =
            (∫ x in Us, (u x - s) ^ (inv_b * r) * Real.exp ((n : ℝ) * F x)
              ∂hωX.kahlerVolMeasure) ^ (1 / q) := by
          congr 1; dsimp only [μF]
          rw [setIntegral_withDensity_eq_setIntegral_toReal_smul (hF_meas.ennreal_ofReal)
            (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) (fun x ↦ u_fn x ^ q)
            hUs_open.measurableSet]
          refine setIntegral_congr_fun hUs_open.measurableSet fun x hx ↦ ?_
          have hx_pos : 0 < u x - s := hx
          simp only [u_fn, q, max_eq_left hx_pos.le, ENNReal.toReal_ofReal (hF_nn x), smul_eq_mul]
          ring
        have hrew_v : (μF Set.univ).toReal ^ (1 - 1 / q) = φ_u s ^ (1 - 1 / q) := by
          congr 1
          simp only [μF, φ_u, Measure.restrict_apply_univ,
            withDensity_apply _ hUs_open.measurableSet]
          rw [← integral_eq_lintegral_of_nonneg_ae
            (Eventually.of_forall hF_nn) hF_meas.aestronglyMeasurable]
        rw [hrew_lhs, hrew_u, hrew_v] at hhol
        have hhy_nn :
            0 ≤ ∫ x in Us, (u x - s) ^ (inv_b * r) * Real.exp ((n : ℝ) * F x)
              ∂hωX.kahlerVolMeasure :=
          setIntegral_nonneg hUs_open.measurableSet fun x (hx : 0 < u x - s) ↦
            mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_pos _).le
        have hIs_pow : Is ≤ (Chy * As ^ (r / (n : ℝ))) ^ (1 / q) * φ_u s ^ (1 - 1 / q) :=
          hhol.trans (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hhy_nn hhy_int (by positivity)) (Real.rpow_nonneg (hφu_nn s) _))
        have hAs_exp : (As ^ (r / (n : ℝ))) ^ (1 / q) = As ^ ((1 : ℝ) / ((n : ℝ) + 1)) := by
          rw [← Real.rpow_mul hAs_pos.le]; congr 1
          dsimp only [q, inv_b]; field_simp [hn_pos.ne', hr_pos.ne']
        rw [Real.mul_rpow hChy_pos.le (Real.rpow_nonneg hAs_pos.le _), hAs_exp] at hIs_pow
        have hAs_split : As = As ^ b * As ^ ((1 : ℝ) / ((n : ℝ) + 1)) := by
          rw [← Real.rpow_add hAs_pos]
          have he : b + (1 : ℝ) / ((n : ℝ) + 1) = 1 := by dsimp only [b]; field_simp
          rw [he, Real.rpow_one]
        have hAs_b : As ^ b ≤ volRatio * Chy ^ (1 / q) * φ_u s ^ (1 - 1 / q) := by
          have h1 : As ^ b * As ^ ((1 : ℝ) / ((n : ℝ) + 1)) ≤
              (volRatio * Chy ^ (1 / q) * φ_u s ^ (1 - 1 / q)) * As ^ ((1 : ℝ) / ((n : ℝ) + 1)) :=
                by
            calc As ^ b * As ^ ((1 : ℝ) / ((n : ℝ) + 1)) = As := hAs_split.symm
              _ = volRatio * Is := rfl
              _ ≤ volRatio * (Chy ^ (1 / q) * As ^ ((1 : ℝ) / ((n : ℝ) + 1)) *
                    φ_u s ^ (1 - 1 / q)) := mul_le_mul_of_nonneg_left hIs_pow hvolRatio_pos.le
              _ = (volRatio * Chy ^ (1 / q) * φ_u s ^ (1 - 1 / q)) *
                    As ^ ((1 : ℝ) / ((n : ℝ) + 1)) := by ring
          exact le_of_mul_le_mul_right h1 (Real.rpow_pos_of_pos hAs_pos _)
        have hAs_full := Real.rpow_le_rpow (Real.rpow_nonneg hAs_pos.le b) hAs_b hinv_b_pos.le
        rw [← Real.rpow_mul hAs_pos.le,
          show b * inv_b = 1 by dsimp only [b, inv_b]; field_simp [hn_pos.ne'],
          Real.rpow_one,
          Real.mul_rpow (mul_nonneg hvolRatio_pos.le (Real.rpow_nonneg hChy_pos.le _))
            (Real.rpow_nonneg (hφu_nn s) _),
          Real.mul_rpow hvolRatio_pos.le (Real.rpow_nonneg hChy_pos.le _),
          ← Real.rpow_mul hChy_pos.le, ← Real.rpow_mul (hφu_nn s)] at hAs_full
        have hexp_Chy : 1 / q * inv_b = (1 : ℝ) / r := by
          dsimp only [q, inv_b]; field_simp [hn_pos.ne', hr_pos.ne']
        have hexp_φ : (1 - 1 / q) * inv_b = 1 + β₀ := by
          dsimp only [q, inv_b, β₀]; field_simp [hn_pos.ne', hr_pos.ne']; ring
        have hexp_vol : volRatio ^ inv_b = volRatio * volRatio ^ ((1 : ℝ) / (n : ℝ)) := by
          have he : inv_b = 1 + (1 : ℝ) / (n : ℝ) := by dsimp only [inv_b]; field_simp [hn_pos.ne']
          rw [he, Real.rpow_add hvolRatio_pos, Real.rpow_one]
        rw [hexp_Chy, hexp_φ, hexp_vol] at hAs_full
        have hIs_final : Is ≤ B * φ_u s ^ (1 + β₀) := by
          have h1 : volRatio * Is ≤ volRatio * (B * φ_u s ^ (1 + β₀)) := by
            calc volRatio * Is = As := rfl
              _ ≤ volRatio * volRatio ^ ((1 : ℝ) / (n : ℝ)) * Chy ^ ((1 : ℝ) / r) *
                    φ_u s ^ (1 + β₀) := hAs_full
              _ = volRatio * (B * φ_u s ^ (1 + β₀)) := by dsimp only [B, Cbar]; ring
          exact le_of_mul_le_mul_left h1 hvolRatio_pos
        exact ht_le_Is.trans hIs_final
    have hsmall : B * ((s0 * volRatio)⁻¹) ^ β₀ ≤ (2 : ℝ)⁻¹ := by
      have hs0_ge : (2 * Cbar) ^ ((1 : ℝ) / β₀) * Mvol ^ ((1 : ℝ) / (r * β₀)) ≤ s0 := le_max_right
        _ _
      have hpow_s0 := Real.rpow_le_rpow
        (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hMvol.le _)) hs0_ge
        hβ₀_pos.le
      rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hMvol.le _),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul hMvol.le,
        one_div_mul_cancel hβ₀_pos.ne', Real.rpow_one,
        show 1 / (r * β₀) * β₀ = (1 : ℝ) / r by field_simp [hr_pos.ne', hβ₀_pos.ne']] at hpow_s0
      have hvol_exp : (1 : ℝ) / (n : ℝ) - β₀ = (1 : ℝ) / r := by
        dsimp only [β₀]; field_simp [hn_pos.ne', hr_pos.ne']; ring
      have hvol_bound : volRatio ^ ((1 : ℝ) / (n : ℝ)) * volRatio ^ (-β₀) ≤ Mvol ^ ((1 : ℝ) / r)
        := by
        rw [← Real.rpow_add hvolRatio_pos, ← sub_eq_add_neg, hvol_exp]
        exact Real.rpow_le_rpow hvolRatio_pos.le hvolRatio_le (div_nonneg zero_le_one hr_pos.le)
      calc B * ((s0 * volRatio)⁻¹) ^ β₀
          = Cbar * (volRatio ^ ((1 : ℝ) / (n : ℝ)) * volRatio ^ (-β₀)) *
              (s0 ^ β₀)⁻¹ := by
              dsimp only [B]
              rw [mul_inv, Real.mul_rpow (inv_nonneg.mpr hs0_pos.le) (inv_nonneg.mpr
                hvolRatio_pos.le),
                Real.inv_rpow hs0_pos.le, Real.inv_rpow hvolRatio_pos.le,
                ← Real.rpow_neg hvolRatio_pos.le]
              ring
        _ ≤ Cbar * Mvol ^ ((1 : ℝ) / r) *
              (2 * Cbar * Mvol ^ ((1 : ℝ) / r))⁻¹ := by
              refine mul_le_mul
                (mul_le_mul_of_nonneg_left hvol_bound hCbar_pos.le)
                (inv_anti₀ (by positivity) hpow_s0)
                (inv_nonneg.mpr (Real.rpow_nonneg hs0_pos.le _))
                (mul_nonneg hCbar_pos.le (Real.rpow_nonneg hMvol.le _))
        _ = (2 : ℝ)⁻¹ := by
              have hne : Cbar * Mvol ^ ((1 : ℝ) / r) ≠ 0 := by positivity
              have h2 : 2 * Cbar * Mvol ^ ((1 : ℝ) / r) = 2 * (Cbar * Mvol ^ ((1 : ℝ) / r)) := by
                ring
              rw [h2]
              field_simp [hne]
    have hvanish : φ_u Sinf = 0 :=
      deGiorgi_superlevel_vanish hφu_anti hφu_nn hB_pos hβ₀_pos (by positivity)
        (hφu_le hs0_pos) hsmall hstep le_rfl
    let Uinf : Set X := {z : X | 0 < u z - Sinf}
    have hUinf_open : IsOpen Uinf := isOpen_lt continuous_const (hu.continuous.sub continuous_const)
    have hUinf_empty : Uinf = ∅ := by
      by_contra hne
      obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hne
      have h2_cont : Continuous (fun x : X ↦ Real.exp ((n : ℝ) * F x)) :=
        Real.continuous_exp.comp (continuous_const.mul hF)
      have hpos_int : 0 < ∫ x in Uinf, Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure := by
        rw [setIntegral_pos_iff_support_of_nonneg_ae
          (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
          (continuous_integrable h2_cont).integrableOn]
        have hsupp : Function.support (fun x : X ↦ Real.exp ((n : ℝ) * F x)) ∩ Uinf = Uinf := by
          ext x; simp [(Real.exp_pos _).ne']
        rw [hsupp]
        exact hUinf_open.measure_pos hωX.kahlerVolMeasure ⟨x₀, hx₀⟩
      change ∫ x in Uinf, Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure = 0 at hvanish
      linarith
    intro x
    have hnot_mem : x ∉ Uinf := by rw [hUinf_empty]; exact notMem_empty x
    have : ¬ 0 < u x - Sinf := hnot_mem
    linarith
  -- General case: rescale by `N` if `N > 1`.
  intro u hu hbox_u x
  let N : ℝ := volRatio * ∫ y : X, |u y| * Real.exp ((n : ℝ) * F y) ∂hωX.kahlerVolMeasure
  have hN_nn : 0 ≤ N := mul_nonneg hvolRatio_pos.le
    (integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
  by_cases hN_le1 : N ≤ 1
  · calc u x ≤ Sinf := hunit_bound hu hbox_u hN_le1 x
      _ = Sinf * 1 := (mul_one Sinf).symm
      _ ≤ Sinf * (1 + N) := mul_le_mul_of_nonneg_left (by linarith) hSinf_pos.le
  · push Not at hN_le1
    have hN_pos : 0 < N := lt_trans zero_lt_one hN_le1
    let u_tilde : X → ℝ := fun y ↦ N⁻¹ * u y
    have hu_tilde : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 u_tilde := contMDiff_const.mul hu
    have hbox_tilde : ∀ y : X, -a ≤ boxOp hωX hn hOp y (c2PerturbedFormAt E ω₀ φ y) (hH y)
        (c2IDelDelBarAt E u_tilde y) := by
      intro y
      have h1 : c2IDelDelBarAt E u_tilde y = N⁻¹ • c2IDelDelBarAt E u y :=
        c2IDelDelBarAt_smul N⁻¹ y
      rw [h1, boxOp_smul]
      have hge : N⁻¹ * (-a) ≤ N⁻¹ * boxOp hωX hn hOp y (c2PerturbedFormAt E ω₀ φ y) (hH y)
          (c2IDelDelBarAt E u y) :=
        mul_le_mul_of_nonneg_left (hbox_u y) (inv_nonneg.mpr hN_pos.le)
      have ha_le : -a ≤ N⁻¹ * (-a) := by
        have hinv_le1 : N⁻¹ ≤ 1 := (inv_le_one₀ hN_pos).mpr hN_le1.le
        have h1 : N⁻¹ * a ≤ 1 * a := mul_le_mul_of_nonneg_right hinv_le1 ha
        linarith
      linarith
    have hN_tilde : volRatio * ∫ y : X, |u_tilde y| * Real.exp ((n : ℝ) * F y)
        ∂hωX.kahlerVolMeasure ≤ 1 := by
      have heq_fn : (fun y : X ↦ |u_tilde y| * Real.exp ((n : ℝ) * F y)) =
          fun y : X ↦ N⁻¹ * (|u y| * Real.exp ((n : ℝ) * F y)) := by
        funext y; dsimp only [u_tilde]
        rw [abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]; ring
      rw [heq_fn, integral_const_mul, ← mul_assoc, mul_comm volRatio N⁻¹, mul_assoc]
      change N⁻¹ * N ≤ 1
      rw [inv_mul_cancel₀ hN_pos.ne']
    have hbd_x := hunit_bound hu_tilde hbox_tilde hN_tilde x
    dsimp only [u_tilde] at hbd_x
    have hux : u x ≤ Sinf * N := by
      have h1 := mul_le_mul_of_nonneg_left hbd_x hN_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul, mul_comm] at h1
      exact h1
    calc u x ≤ Sinf * N := hux
      _ ≤ Sinf * (1 + N) := mul_le_mul_of_nonneg_left (by linarith) hSinf_pos.le

end Lemma3Main

end Papers.arxiv_2207_08983
end
