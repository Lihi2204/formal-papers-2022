module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Zougheib, Toufic El Arwadi, Mohammad
   El-Hindi, "Energy decay analysis for Porous elastic system with microtemperature : A second
   spectrum approach", arXiv:2205.04337, https://arxiv.org/abs/2205.04337. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_04337.ImagResolventSet

/-!
# Resolvent Kinematics, Thermal Dissipation, and Displacement Gradient Bounds

Kinematic equations, componentwise `EnergySpace` bounds, thermal dissipation bounds, `O(|ω|⁻¹)`
elastic displacement gradient estimates, and the exact `⟪u_x, z_x⟫` velocity-gradient identity on
the imaginary axis for `arXiv:2205.04337v1` (Section 3, Theorem 2) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2205.04337».energySpace_comp_bounds`, `complexEnergy_norm_parts`: componentwise
  bounds on `EnergySpace P` and its complexification.
- `Papers.«arxiv-2205.04337».resolvent_kinematics`, `resolvent_inner_u_grad_z_eq`: imaginary-axis
  kinematic identities along `(i ω - A_ℂ) Z = F`.
- `Papers.«arxiv-2205.04337».thermalEnergySum`, `resolvent_dissipation_bound`,
  `thermalEnergySum_eps_bound`, `resolvent_thermal_weighted_le`: thermal dissipation bounds.
- `Papers.«arxiv-2205.04337».resolvent_omega_mul_u_grad_le`, `resolvent_u_grad_bound`:
  `O(|ω|⁻¹)` displacement gradient estimates.

## Source correspondence

- `main.tex:366-371` (`\label{Thm1}`, Section 3 resolvent kinematics, dissipation, and `u_x`
  estimates) -> `resolvent_kinematics`, `resolvent_dissipation_bound`, `resolvent_u_grad_bound`

## Formalization notes

None for the imaginary-axis resolvent kinematics; see `Lyapunov.lean` and `README.md`.
-/

public section
noncomputable section
namespace Papers.arxiv_2205_04337

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### Componentwise energy bounds and imaginary-axis resolvent kinematics -/

/-- Componentwise upper bounds for `S : EnergySpace P` in terms of `‖S‖`. -/
theorem energySpace_comp_bounds (P : PorousCoefficients) (S : EnergySpace P) :
    ‖h10ValL P.l S.v‖ ≤ (1 / Real.sqrt P.ρ) * ‖S‖ ∧
    ‖h10GradL P.l S.v‖ ≤ (1 / Real.sqrt (P.J * P.μ / P.b)) * ‖S‖ ∧
    ‖daeAccelL P (S.u, S.w)‖ ≤ (1 / Real.sqrt (P.J * P.ρ / P.b)) * ‖S‖ ∧
    ‖h20GradL P.l S.u‖ ≤ (1 / Real.sqrt (P.μ - P.b ^ 2 / P.ξ)) * ‖S‖ ∧
    ‖h10GradL P.l (daePhiL P (S.u, S.w))‖ ≤ (1 / Real.sqrt P.δ) * ‖S‖ ∧
    ‖h10ValL P.l (daePhiL P (S.u, S.w))‖ ≤ (P.l / Real.sqrt P.δ) * ‖S‖ ∧
    ‖S.w‖ ≤ (1 / Real.sqrt P.α) * ‖S‖ := by
  have hsq := energySpace_norm_sq_eq P S
  have t1 : 0 ≤ P.ρ * ‖h10ValL P.l S.v‖ ^ 2 := by have := P.ρ_pos; positivity
  have t2 : 0 ≤ (P.J * P.ρ / P.b) * ‖daeAccelL P (S.u, S.w)‖ ^ 2 := by
    have := P.Jρ_div_b_pos; positivity
  have t3 : 0 ≤ (P.μ - P.b ^ 2 / P.ξ) * ‖h20GradL P.l S.u‖ ^ 2 := by
    have := P.μ_sub_b_sq_div_ξ_pos; positivity
  have t4 : 0 ≤ (P.J * P.μ / P.b) * ‖h10GradL P.l S.v‖ ^ 2 := by
    have := P.Jμ_div_b_pos; positivity
  have t5 : 0 ≤ P.δ * ‖h10GradL P.l (daePhiL P (S.u, S.w))‖ ^ 2 := by
    have := P.δ_pos; positivity
  have t6 : 0 ≤ ‖(P.b / Real.sqrt P.ξ) • h20GradL P.l S.u +
      Real.sqrt P.ξ • h10ValL P.l (daePhiL P (S.u, S.w))‖ ^ 2 := sq_nonneg _
  have t7 : 0 ≤ P.α * ‖S.w‖ ^ 2 := by have := P.α_pos; positivity
  have bnd : ∀ {a r : ℝ}, 0 < a → 0 ≤ r → a * r ^ 2 ≤ ‖S‖ ^ 2 → r ≤ (1 / Real.sqrt a) * ‖S‖ := by
    intro a r ha hr hle
    have h1 : r ^ 2 ≤ (1 / a) * ‖S‖ ^ 2 := by rw [one_div_mul_eq_div, le_div_iff₀ ha]; linarith
    have hrt := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq hr, Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_one,
      Real.sqrt_one, Real.sqrt_sq (norm_nonneg S)] at hrt
  have h1 : ‖h10ValL P.l S.v‖ ≤ (1 / Real.sqrt P.ρ) * ‖S‖ :=
    bnd P.ρ_pos (norm_nonneg _) (by linarith)
  have h2 : ‖h10GradL P.l S.v‖ ≤ (1 / Real.sqrt (P.J * P.μ / P.b)) * ‖S‖ :=
    bnd P.Jμ_div_b_pos (norm_nonneg _) (by linarith)
  have h3 : ‖daeAccelL P (S.u, S.w)‖ ≤ (1 / Real.sqrt (P.J * P.ρ / P.b)) * ‖S‖ :=
    bnd P.Jρ_div_b_pos (norm_nonneg _) (by linarith)
  have h4 : ‖h20GradL P.l S.u‖ ≤ (1 / Real.sqrt (P.μ - P.b ^ 2 / P.ξ)) * ‖S‖ :=
    bnd P.μ_sub_b_sq_div_ξ_pos (norm_nonneg _) (by linarith)
  have hφg : ‖h10GradL P.l (daePhiL P (S.u, S.w))‖ ≤ (1 / Real.sqrt P.δ) * ‖S‖ :=
    bnd P.δ_pos (norm_nonneg _) (by linarith)
  have h7 : ‖S.w‖ ≤ (1 / Real.sqrt P.α) * ‖S‖ :=
    bnd P.α_pos (norm_nonneg _) (by linarith)
  have hφv : ‖h10ValL P.l (daePhiL P (S.u, S.w))‖ ≤ (P.l / Real.sqrt P.δ) * ‖S‖ := by
    have hp := norm_h10Val_sq_le_poincareConst P.l_pos (daePhiL P (S.u, S.w))
    rw [poincareConst_def, ← mul_pow] at hp
    have hp' := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg P.l_pos.le (norm_nonneg _))).mp hp
    exact (hp'.trans (mul_le_mul_of_nonneg_left hφg P.l_pos.le)).trans_eq (by ring)
  exact ⟨h1, h2, h3, h4, hφg, hφv, h7⟩

/-- Norm decomposition of `Z` and `F` into their real and imaginary `EnergySpace P` parts. -/
theorem complexEnergy_norm_parts {P : PorousCoefficients}
    (Z : (porousComplexGenerator P).domain) (F : ComplexEnergySpace P) :
    let X : porousGeneratorDomain P :=
      ⟨Z.1.ofLp.re, ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).1⟩
    let Y : porousGeneratorDomain P :=
      ⟨Z.1.ofLp.im, ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).2⟩
    ‖(Z : ComplexEnergySpace P)‖ ^ 2 = ‖(X : EnergySpace P)‖ ^ 2 + ‖(Y : EnergySpace P)‖ ^ 2 ∧
    ‖F‖ ^ 2 = ‖F.ofLp.re‖ ^ 2 + ‖F.ofLp.im‖ ^ 2 ∧
    ‖(X : EnergySpace P)‖ ≤ ‖(Z : ComplexEnergySpace P)‖ ∧
    ‖(Y : EnergySpace P)‖ ≤ ‖(Z : ComplexEnergySpace P)‖ ∧
    ‖F.ofLp.re‖ ≤ ‖F‖ ∧ ‖F.ofLp.im‖ ≤ ‖F‖ := by
  have hZ := WithLp.complexification_norm_sq_eq (Z : ComplexEnergySpace P)
  have hF := WithLp.complexification_norm_sq_eq F
  have le_of_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ^ 2 ≤ b ^ 2) : a ≤ b :=
    (sq_le_sq₀ ha hb).mp hab
  refine ⟨hZ, hF,
    le_of_sq (norm_nonneg _) (norm_nonneg _) (by linarith [sq_nonneg ‖Z.1.ofLp.im‖]),
    le_of_sq (norm_nonneg _) (norm_nonneg _) (by linarith [sq_nonneg ‖Z.1.ofLp.re‖]),
    le_of_sq (norm_nonneg _) (norm_nonneg _) (by linarith [sq_nonneg ‖F.ofLp.im‖]),
    le_of_sq (norm_nonneg _) (norm_nonneg _) (by linarith [sq_nonneg ‖F.ofLp.re‖])⟩

/-- Real/imaginary component equations of `F = (i ω) Z - porousComplexGenerator P Z`. -/
theorem resolvent_kinematics (P : PorousCoefficients) (ω : ℝ)
    (Z : (porousComplexGenerator P).domain) :
    let F := ((ω : ℂ) * Complex.I) • (Z : ComplexEnergySpace P) - porousComplexGenerator P Z
    let X : porousGeneratorDomain P :=
      ⟨Z.1.ofLp.re, ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).1⟩
    let Y : porousGeneratorDomain P :=
      ⟨Z.1.ofLp.im, ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).2⟩
    (domainVelH20 P X = (-ω) • Y.1.u - F.ofLp.re.u ∧
     domainVelH20 P Y = ω • X.1.u - F.ofLp.im.u) ∧
    (domainAccelH10 P X = (-ω) • Y.1.v - F.ofLp.re.v ∧
     domainAccelH10 P Y = ω • X.1.v - F.ofLp.im.v) ∧
    (domainTempRate P X = (-ω) • Y.1.w - F.ofLp.re.w ∧
     domainTempRate P Y = ω • X.1.w - F.ofLp.im.w) := by
  intro F X Y
  have hre_c : ((ω : ℂ) * Complex.I).re = 0 := by simp
  have him_c : ((ω : ℂ) * Complex.I).im = ω := by simp
  have hAre : porousGenerator P ⟨X.1, X.2⟩ = (-ω) • (Y : EnergySpace P) - F.ofLp.re := by
    have h : F.ofLp.re =
        (((ω : ℂ) * Complex.I) • (Z : ComplexEnergySpace P)).ofLp.re -
          (porousComplexGenerator P Z).ofLp.re := by
      dsimp only [F]; rw [WithLp.ofLp_sub, TauCeti.Complexification.sub_re]
    rw [WithLp.ofLp_smul, TauCeti.Complexification.smul_re, hre_c, him_c, zero_smul, zero_sub,
      ← neg_smul, porousComplexGenerator_apply_re] at h
    have h1 : F.ofLp.re + porousGenerator P ⟨X.1, X.2⟩ = (-ω) • (Y : EnergySpace P) := by
      rw [h]; exact sub_add_cancel _ _
    exact (sub_eq_of_eq_add' h1.symm).symm
  have hAim : porousGenerator P ⟨Y.1, Y.2⟩ = ω • (X : EnergySpace P) - F.ofLp.im := by
    have h : F.ofLp.im =
        (((ω : ℂ) * Complex.I) • (Z : ComplexEnergySpace P)).ofLp.im -
          (porousComplexGenerator P Z).ofLp.im := by
      dsimp only [F]; rw [WithLp.ofLp_sub, TauCeti.Complexification.sub_im]
    rw [WithLp.ofLp_smul, TauCeti.Complexification.smul_im, hre_c, him_c, zero_smul, add_zero,
      porousComplexGenerator_apply_im] at h
    have h1 : F.ofLp.im + porousGenerator P ⟨Y.1, Y.2⟩ = ω • (X : EnergySpace P) := by
      rw [h]; exact sub_add_cancel _ _
    exact (sub_eq_of_eq_add' h1.symm).symm
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have h := congrArg EnergySpace.u hAre
    rwa [porousGenerator_apply, EnergySpace.sub_u, EnergySpace.smul_u] at h
  · have h := congrArg EnergySpace.u hAim
    rwa [porousGenerator_apply, EnergySpace.sub_u, EnergySpace.smul_u] at h
  · have h := congrArg EnergySpace.v hAre
    rwa [porousGenerator_apply, EnergySpace.sub_v, EnergySpace.smul_v] at h
  · have h := congrArg EnergySpace.v hAim
    rwa [porousGenerator_apply, EnergySpace.sub_v, EnergySpace.smul_v] at h
  · have h := congrArg EnergySpace.w hAre
    rwa [porousGenerator_apply, EnergySpace.sub_w, EnergySpace.smul_w] at h
  · have h := congrArg EnergySpace.w hAim
    rwa [porousGenerator_apply, EnergySpace.sub_w, EnergySpace.smul_w] at h

/-! ### Thermal dissipation and `O(|ω|⁻¹)` elastic-gradient estimates -/

/-- Total thermal dissipation quadratic `‖W_R,x‖² + ‖W_I,x‖² + ‖w_R‖² + ‖w_I‖²` on `Z`. -/
@[expose] def thermalEnergySum (P : PorousCoefficients)
    (Z : (porousComplexGenerator P).domain) : ℝ :=
  let X : porousGeneratorDomain P :=
    ⟨Z.1.ofLp.re, ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).1⟩
  let Y : porousGeneratorDomain P :=
    ⟨Z.1.ofLp.im, ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).2⟩
  ‖h20GradL P.l (domainTempH20 P X)‖ ^ 2 +
    ‖h20GradL P.l (domainTempH20 P Y)‖ ^ 2 + ‖X.1.w‖ ^ 2 + ‖Y.1.w‖ ^ 2

theorem thermalEnergySum_def (P : PorousCoefficients) (Z : (porousComplexGenerator P).domain) :
    thermalEnergySum P Z =
      let X : porousGeneratorDomain P :=
        ⟨Z.1.ofLp.re, ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).1⟩
      let Y : porousGeneratorDomain P :=
        ⟨Z.1.ofLp.im, ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).2⟩
      ‖h20GradL P.l (domainTempH20 P X)‖ ^ 2 +
        ‖h20GradL P.l (domainTempH20 P Y)‖ ^ 2 + ‖X.1.w‖ ^ 2 + ‖Y.1.w‖ ^ 2 := rfl

/-- Nonnegativity `0 ≤ thermalEnergySum P Z`. -/
theorem thermalEnergySum_nonneg (P : PorousCoefficients)
    (Z : (porousComplexGenerator P).domain) : 0 ≤ thermalEnergySum P Z := by
  dsimp only [thermalEnergySum]; positivity

/-- Componentwise upper bounds by `thermalEnergySum P Z`. -/
theorem thermalEnergySum_comp_bounds (P : PorousCoefficients)
    (Z : (porousComplexGenerator P).domain) :
    let X : porousGeneratorDomain P :=
      ⟨Z.1.ofLp.re, ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).1⟩
    let Y : porousGeneratorDomain P :=
      ⟨Z.1.ofLp.im, ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).2⟩
    ‖h20GradL P.l (domainTempH20 P X)‖ ^ 2 ≤ thermalEnergySum P Z ∧
      ‖h20GradL P.l (domainTempH20 P Y)‖ ^ 2 ≤ thermalEnergySum P Z ∧
      ‖X.1.w‖ ^ 2 ≤ thermalEnergySum P Z ∧
      ‖Y.1.w‖ ^ 2 ≤ thermalEnergySum P Z := by
  intro X Y; rw [thermalEnergySum_def]; dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    linarith [sq_nonneg ‖h20GradL P.l (domainTempH20 P X)‖,
      sq_nonneg ‖h20GradL P.l (domainTempH20 P Y)‖,
      sq_nonneg ‖X.1.w‖, sq_nonneg ‖Y.1.w‖]

/-- Sum of microtemperature `L²` squares bounded by `thermalEnergySum P Z`. -/
theorem w_sq_sum_le_thermalEnergySum (P : PorousCoefficients)
    (Z : (porousComplexGenerator P).domain) :
    ‖Z.1.ofLp.re.w‖ ^ 2 + ‖Z.1.ofLp.im.w‖ ^ 2 ≤ thermalEnergySum P Z := by
  rw [thermalEnergySum_def]; dsimp only
  linarith [sq_nonneg ‖h20GradL P.l (domainTempH20 P ⟨Z.1.ofLp.re,
      ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).1⟩)‖,
    sq_nonneg ‖h20GradL P.l (domainTempH20 P ⟨Z.1.ofLp.im,
      ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).2⟩)‖]

/-- Thermal dissipation inequality from `Re ⟪(i ω - A_ℂ) Z, Z⟫_ℂ`. -/
theorem resolvent_dissipation_bound (P : PorousCoefficients) (ω : ℝ)
    (Z : (porousComplexGenerator P).domain) :
    let F := ((ω : ℂ) * Complex.I) • (Z : ComplexEnergySpace P) - porousComplexGenerator P Z
    thermalEnergySum P Z ≤ (min P.κ P.k)⁻¹ * (‖F‖ * ‖(Z : ComplexEnergySpace P)‖) := by
  intro F
  have hmin : 0 < min P.κ P.k := lt_min P.κ_pos P.k_pos
  have hin : (⟪F, (Z : ComplexEnergySpace P)⟫_ℂ).re =
      -(⟪porousComplexGenerator P Z, (Z : ComplexEnergySpace P)⟫_ℂ).re := by
    dsimp only [F]; rw [inner_sub_left, Complex.sub_re, re_inner_i_mul_self_eq_zero, zero_sub]
  rw [re_inner_porousComplexGenerator_eq] at hin
  have hcs : (⟪F, (Z : ComplexEnergySpace P)⟫_ℂ).re ≤
      ‖F‖ * ‖(Z : ComplexEnergySpace P)‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  let X : porousGeneratorDomain P :=
    ⟨Z.1.ofLp.re, ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).1⟩
  let Y : porousGeneratorDomain P :=
    ⟨Z.1.ofLp.im, ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).2⟩
  have h1 := mul_le_mul_of_nonneg_right (min_le_left P.κ P.k)
    (add_nonneg (sq_nonneg ‖h20GradL P.l (domainTempH20 P X)‖)
      (sq_nonneg ‖h20GradL P.l (domainTempH20 P Y)‖))
  have h2 := mul_le_mul_of_nonneg_right (min_le_right P.κ P.k)
    (add_nonneg (sq_nonneg ‖X.1.w‖) (sq_nonneg ‖Y.1.w‖))
  have hle : min P.κ P.k * thermalEnergySum P Z ≤ ‖F‖ * ‖(Z : ComplexEnergySpace P)‖ := by
    dsimp only [thermalEnergySum]; linarith
  have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hmin.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hmin.ne', one_mul] at hmul

/-- Weighted `ε`-bound on `thermalEnergySum P Z`. -/
theorem thermalEnergySum_eps_bound (P : PorousCoefficients) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (ω : ℝ) (Z : (porousComplexGenerator P).domain),
      let F := ((ω : ℂ) * Complex.I) • (Z : ComplexEnergySpace P) - porousComplexGenerator P Z
      thermalEnergySum P Z ≤ ε * ‖(Z : ComplexEnergySpace P)‖ ^ 2 + K * ‖F‖ ^ 2 := by
  have hmin : 0 < min P.κ P.k := lt_min P.κ_pos P.k_pos
  let cW := (min P.κ P.k)⁻¹; let η := ε / cW
  have hcW : 0 < cW := inv_pos.mpr hmin
  have hη : 0 < η := div_pos hε hcW
  refine ⟨cW * (1 / (4 * η)), by positivity, fun ω Z ↦ ?_⟩
  let F := ((ω : ℂ) * Complex.I) • (Z : ComplexEnergySpace P) - porousComplexGenerator P Z
  have h1 := resolvent_dissipation_bound P ω Z
  have hy := young_mul_le (a := ‖(Z : ComplexEnergySpace P)‖) (b := ‖F‖) hη
  have h2 := mul_le_mul_of_nonneg_left hy hcW.le
  rw [mul_add, ← mul_assoc, ← mul_assoc,
    show cW * η = ε by dsimp [η]; field_simp [hcW.ne']] at h2
  have h3 : (min P.κ P.k)⁻¹ * (‖F‖ * ‖(Z : ComplexEnergySpace P)‖) =
      cW * ‖(Z : ComplexEnergySpace P)‖ * ‖F‖ := by dsimp [cW]; ring
  linarith [h1, h2, h3]

/-- Weighted Young bound for `a * √(thermalEnergySum P Z) * ‖Z‖`. -/
theorem resolvent_thermal_weighted_le (P : PorousCoefficients) {a ε : ℝ} (ha : 0 ≤ a)
    (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (ω : ℝ) (Z : (porousComplexGenerator P).domain),
      let F := ((ω : ℂ) * Complex.I) • (Z : ComplexEnergySpace P) - porousComplexGenerator P Z
      a * Real.sqrt (thermalEnergySum P Z) * ‖(Z : ComplexEnergySpace P)‖ ≤
        ε * ‖(Z : ComplexEnergySpace P)‖ ^ 2 + K * ‖F‖ ^ 2 := by
  have hth_nn (Z : (porousComplexGenerator P).domain) : 0 ≤ thermalEnergySum P Z := by
    dsimp only [thermalEnergySum]; positivity
  by_cases ha0 : a = 0
  · refine ⟨1, zero_lt_one, fun ω Z ↦ ?_⟩; subst ha0; simp only [zero_mul, one_mul]; positivity
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    let η := ε / (2 * a); have hη : 0 < η := by positivity
    let ε' := ε ^ 2 / a ^ 2
    obtain ⟨K', hK', hbd⟩ := thermalEnergySum_eps_bound P (ε := ε') (by positivity)
    refine ⟨(a / (4 * η)) * K', by positivity, fun ω Z ↦ ?_⟩
    let F := ((ω : ℂ) * Complex.I) • (Z : ComplexEnergySpace P) - porousComplexGenerator P Z
    have hy := young_mul_le (a := ‖(Z : ComplexEnergySpace P)‖)
      (b := Real.sqrt (thermalEnergySum P Z)) hη
    rw [Real.sq_sqrt (hth_nn Z)] at hy
    have hm := mul_le_mul_of_nonneg_left hy ha_pos.le
    have ha_η : a * (η * ‖(Z : ComplexEnergySpace P)‖ ^ 2) =
        (ε / 2) * ‖(Z : ComplexEnergySpace P)‖ ^ 2 := by
      dsimp [η]; field_simp [ha_pos.ne']
    have ha_inv : a * (1 / (4 * η) * thermalEnergySum P Z) =
        (a / (4 * η)) * thermalEnergySum P Z := by ring
    have h2 := mul_le_mul_of_nonneg_left (hbd ω Z) (by positivity : 0 ≤ a / (4 * η))
    have ha_eps : (a / (4 * η)) * (ε' * ‖(Z : ComplexEnergySpace P)‖ ^ 2 + K' * ‖F‖ ^ 2) =
        (ε / 2) * ‖(Z : ComplexEnergySpace P)‖ ^ 2 + (a / (4 * η)) * K' * ‖F‖ ^ 2 := by
      dsimp [η, ε']; field_simp [ha_pos.ne', hε.ne']; ring
    linarith [hm, ha_η, ha_inv, h2, ha_eps,
      show a * Real.sqrt (thermalEnergySum P Z) * ‖(Z : ComplexEnergySpace P)‖ =
        a * (‖(Z : ComplexEnergySpace P)‖ * Real.sqrt (thermalEnergySum P Z)) by ring]

/-- Frequency-weighted displacement gradient bound `|ω| ‖u_x‖ ≤ cv ‖Z‖ + cu ‖(i ω - A_ℂ) Z‖`. -/
theorem resolvent_omega_mul_u_grad_le (P : PorousCoefficients) (ω : ℝ)
    (Z : (porousComplexGenerator P).domain) :
    let F := ((ω : ℂ) * Complex.I) • (Z : ComplexEnergySpace P) - porousComplexGenerator P Z
    |ω| * ‖h20GradL P.l Z.1.ofLp.re.u‖ ≤
        (1 / Real.sqrt (P.J * P.μ / P.b)) * ‖(Z : ComplexEnergySpace P)‖ +
          (1 / Real.sqrt (P.μ - P.b ^ 2 / P.ξ)) * ‖F‖ ∧
      |ω| * ‖h20GradL P.l Z.1.ofLp.im.u‖ ≤
        (1 / Real.sqrt (P.J * P.μ / P.b)) * ‖(Z : ComplexEnergySpace P)‖ +
          (1 / Real.sqrt (P.μ - P.b ^ 2 / P.ξ)) * ‖F‖ := by
  intro F
  let cv := 1 / Real.sqrt (P.J * P.μ / P.b)
  let cu := 1 / Real.sqrt (P.μ - P.b ^ 2 / P.ξ)
  have hcv : 0 < cv := by have := P.Jμ_div_b_pos; positivity
  have hcu : 0 < cu := by have := P.μ_sub_b_sq_div_ξ_pos; positivity
  let X : porousGeneratorDomain P :=
    ⟨Z.1.ofLp.re, ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).1⟩
  let Y : porousGeneratorDomain P :=
    ⟨Z.1.ofLp.im, ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).2⟩
  obtain ⟨⟨hVX, hVY⟩, -, -⟩ := resolvent_kinematics P ω Z
  obtain ⟨-, -, hXZ, hYZ, hFre, hFim⟩ := complexEnergy_norm_parts Z F
  obtain ⟨-, hXv, -, -, -, -, -⟩ := energySpace_comp_bounds P X.1
  obtain ⟨-, hYv, -, -, -, -, -⟩ := energySpace_comp_bounds P Y.1
  obtain ⟨-, -, -, hFre_u, -, -, -⟩ := energySpace_comp_bounds P F.ofLp.re
  obtain ⟨-, -, -, hFim_u, -, -, -⟩ := energySpace_comp_bounds P F.ofLp.im
  have hUX : ω • h20GradL P.l X.1.u = h10GradL P.l Y.1.v + h20GradL P.l F.ofLp.im.u := by
    have hv := congrArg (h10GradL P.l) (h20ToH10L_domainVelH20 P Y)
    rw [hVY, map_sub, map_smul, map_sub, map_smul, ← h20GradL_apply, ← h20GradL_apply] at hv
    exact eq_add_of_sub_eq hv
  have hUY : (-ω) • h20GradL P.l Y.1.u = h10GradL P.l X.1.v + h20GradL P.l F.ofLp.re.u := by
    have hv := congrArg (h10GradL P.l) (h20ToH10L_domainVelH20 P X)
    rw [hVX, map_sub, map_smul, map_sub, map_smul, ← h20GradL_apply, ← h20GradL_apply] at hv
    exact eq_add_of_sub_eq hv
  refine ⟨?_, ?_⟩
  · have h1 := (congrArg norm hUX).le.trans (norm_add_le _ _)
    rw [norm_smul, Real.norm_eq_abs] at h1
    exact h1.trans (add_le_add (hYv.trans (mul_le_mul_of_nonneg_left hYZ hcv.le))
      (hFim_u.trans (mul_le_mul_of_nonneg_left hFim hcu.le)))
  · have h1 := (congrArg norm hUY).le.trans (norm_add_le _ _)
    rw [norm_smul, Real.norm_eq_abs, abs_neg] at h1
    exact h1.trans (add_le_add (hXv.trans (mul_le_mul_of_nonneg_left hXZ hcv.le))
      (hFre_u.trans (mul_le_mul_of_nonneg_left hFre hcu.le)))

/-- High-frequency `ε`-bound on `‖u_R,x‖² + ‖u_I,x‖²`. -/
theorem resolvent_u_grad_bound (P : PorousCoefficients) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ω₀ K : ℝ), 1 ≤ ω₀ ∧ 0 < K ∧ ∀ ω : ℝ, ω₀ ≤ |ω| →
      ∀ Z : (porousComplexGenerator P).domain,
      let F := ((ω : ℂ) * Complex.I) • (Z : ComplexEnergySpace P) - porousComplexGenerator P Z
      ‖h20GradL P.l Z.1.ofLp.re.u‖ ^ 2 + ‖h20GradL P.l Z.1.ofLp.im.u‖ ^ 2 ≤
        ε * ‖(Z : ComplexEnergySpace P)‖ ^ 2 + K * ‖F‖ ^ 2 := by
  let cv := 1 / Real.sqrt (P.J * P.μ / P.b)
  let cu := 1 / Real.sqrt (P.μ - P.b ^ 2 / P.ξ)
  let M : ℝ := 4 * cv ^ 2
  have hM : 0 < M := by have := P.Jμ_div_b_pos; positivity
  let ω₀ := max 1 (Real.sqrt (M / ε))
  have hω₀ : 1 ≤ ω₀ := le_max_left _ _
  refine ⟨ω₀, 4 * cu ^ 2 + 1, hω₀, by positivity, fun ω hω Z ↦ ?_⟩
  let F := ((ω : ℂ) * Complex.I) • (Z : ComplexEnergySpace P) - porousComplexGenerator P Z
  have hω_pos : 0 < |ω| := lt_of_lt_of_le zero_lt_one (hω₀.trans hω)
  obtain ⟨hnX, hnY⟩ := resolvent_omega_mul_u_grad_le P ω Z
  have hsq_step {u : BeamL2 P.l}
      (hu : |ω| * ‖u‖ ≤ cv * ‖(Z : ComplexEnergySpace P)‖ + cu * ‖F‖) :
      |ω| ^ 2 * ‖u‖ ^ 2 ≤ 2 * cv ^ 2 * ‖(Z : ComplexEnergySpace P)‖ ^ 2 +
        2 * cu ^ 2 * ‖F‖ ^ 2 := by
    have hs := pow_le_pow_left₀ (by positivity) hu 2
    rw [mul_pow] at hs
    have h2ab : (cv * ‖(Z : ComplexEnergySpace P)‖ + cu * ‖F‖) ^ 2 ≤
        2 * cv ^ 2 * ‖(Z : ComplexEnergySpace P)‖ ^ 2 + 2 * cu ^ 2 * ‖F‖ ^ 2 := by
      nlinarith [sq_nonneg (cv * ‖(Z : ComplexEnergySpace P)‖ - cu * ‖F‖)]
    exact hs.trans h2ab
  have hω_sq_ge1 : 1 ≤ |ω| ^ 2 := one_le_pow₀ (hω₀.trans hω)
  have hω_sq_ge : M / ε ≤ |ω| ^ 2 := by
    have hle : Real.sqrt (M / ε) ≤ |ω| := (le_max_right 1 _).trans hω
    have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rwa [Real.sq_sqrt (by positivity)] at hs
  have hinv_le : 1 / |ω| ^ 2 ≤ ε / M := by
    rw [one_div]; exact inv_le_of_inv_le₀ (by positivity) (by rwa [inv_div])
  have hsum : ‖h20GradL P.l Z.1.ofLp.re.u‖ ^ 2 + ‖h20GradL P.l Z.1.ofLp.im.u‖ ^ 2 ≤
      (M / |ω| ^ 2) * ‖(Z : ComplexEnergySpace P)‖ ^ 2 + (4 * cu ^ 2 / |ω| ^ 2) * ‖F‖ ^ 2 := by
    have hs := add_le_add (hsq_step hnX) (hsq_step hnY)
    rw [← mul_add] at hs
    have hm := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (sq_nonneg |ω|))
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hω_pos.ne'), one_mul] at hm
    refine hm.trans_eq ?_; dsimp [M]; ring
  have hcZ : M / |ω| ^ 2 ≤ ε := by
    have := mul_le_mul_of_nonneg_left hinv_le hM.le
    rwa [mul_one_div, mul_div_cancel₀ _ hM.ne'] at this
  have hcF : 4 * cu ^ 2 / |ω| ^ 2 ≤ 4 * cu ^ 2 + 1 :=
    (div_le_self (by positivity) hω_sq_ge1).trans (le_add_of_nonneg_right zero_le_one)
  exact hsum.trans (add_le_add (mul_le_mul_of_nonneg_right hcZ (sq_nonneg _))
    (mul_le_mul_of_nonneg_right hcF (sq_nonneg _)))

private lemma inner_u_grad_z_step1 {a ωc b e d : ℝ} (h1 : a = -(ωc) - d) (h2 : ωc = b + e) :
    a = -b - e - d := by linarith only [h1, h2]

private lemma inner_u_grad_z_step2 {a ω x b e d : ℝ} (h1 : a = ω * x - d) (h2 : (-ω) * x = b + e) :
    a = -b - e - d := by linarith only [h1, h2]

private lemma inner_u_grad_z_combine {a b c d e f g h : ℝ}
    (h1 : a = -b - c - d) (h2 : e = -f - g - h) :
    a + e = -(f + b) - c - d - g - h := by linarith only [h1, h2]

private lemma resolvent_inner_u_grad_z_core (P : PorousCoefficients) (ω : ℝ)
    (X Y : porousGeneratorDomain P) (FR FI : EnergySpace P)
    (hVX : domainVelH20 P X = (-ω) • Y.1.u - FR.u)
    (hVY : domainVelH20 P Y = ω • X.1.u - FI.u)
    (hzX : domainAccelH10 P X = (-ω) • Y.1.v - FR.v)
    (hzY : domainAccelH10 P Y = ω • X.1.v - FI.v) :
    ⟪h20GradL P.l X.1.u, h10GradL P.l (domainAccelH10 P X)⟫_ℝ +
      ⟪h20GradL P.l Y.1.u, h10GradL P.l (domainAccelH10 P Y)⟫_ℝ =
      -(‖h10GradL P.l X.1.v‖ ^ 2 + ‖h10GradL P.l Y.1.v‖ ^ 2) -
        ⟪h10GradL P.l Y.1.v, h20GradL P.l FI.u⟫_ℝ -
        ⟪h20GradL P.l X.1.u, h10GradL P.l FR.v⟫_ℝ -
        ⟪h10GradL P.l X.1.v, h20GradL P.l FR.u⟫_ℝ -
        ⟪h20GradL P.l Y.1.u, h10GradL P.l FI.v⟫_ℝ := by
  have hUX : ω • h20GradL P.l X.1.u = h10GradL P.l Y.1.v + h20GradL P.l FI.u := by
    have hv := congrArg (h10GradL P.l) (h20ToH10L_domainVelH20 P Y)
    rw [hVY, map_sub, map_smul, map_sub, map_smul, ← h20GradL_apply, ← h20GradL_apply] at hv
    exact eq_add_of_sub_eq hv
  have hUY : (-ω) • h20GradL P.l Y.1.u = h10GradL P.l X.1.v + h20GradL P.l FR.u := by
    have hv := congrArg (h10GradL P.l) (h20ToH10L_domainVelH20 P X)
    rw [hVX, map_sub, map_smul, map_sub, map_smul, ← h20GradL_apply, ← h20GradL_apply] at hv
    exact eq_add_of_sub_eq hv
  have hUX_in : ω * ⟪h20GradL P.l X.1.u, h10GradL P.l Y.1.v⟫_ℝ =
      ‖h10GradL P.l Y.1.v‖ ^ 2 + ⟪h10GradL P.l Y.1.v, h20GradL P.l FI.u⟫_ℝ := by
    have h := congrArg (⟪·, h10GradL P.l Y.1.v⟫_ℝ) hUX
    rwa [inner_smul_left, conj_trivial, inner_add_left, real_inner_self_eq_norm_sq,
      real_inner_comm (h10GradL P.l Y.1.v) (h20GradL P.l FI.u)] at h
  have hUY_in : (-ω) * ⟪h20GradL P.l Y.1.u, h10GradL P.l X.1.v⟫_ℝ =
      ‖h10GradL P.l X.1.v‖ ^ 2 + ⟪h10GradL P.l X.1.v, h20GradL P.l FR.u⟫_ℝ := by
    have h := congrArg (⟪·, h10GradL P.l X.1.v⟫_ℝ) hUY
    rwa [inner_smul_left, conj_trivial, inner_add_left, real_inner_self_eq_norm_sq,
      real_inner_comm (h10GradL P.l X.1.v) (h20GradL P.l FR.u)] at h
  have hzX_raw : ⟪h20GradL P.l X.1.u, h10GradL P.l (domainAccelH10 P X)⟫_ℝ =
      -(ω * ⟪h20GradL P.l X.1.u, h10GradL P.l Y.1.v⟫_ℝ) -
        ⟪h20GradL P.l X.1.u, h10GradL P.l FR.v⟫_ℝ := by
    rw [hzX, map_sub, map_smul, inner_sub_right, inner_smul_right, neg_mul]
  have hzY_raw : ⟪h20GradL P.l Y.1.u, h10GradL P.l (domainAccelH10 P Y)⟫_ℝ =
      ω * ⟪h20GradL P.l Y.1.u, h10GradL P.l X.1.v⟫_ℝ -
        ⟪h20GradL P.l Y.1.u, h10GradL P.l FI.v⟫_ℝ := by
    rw [hzY, map_sub, map_smul, inner_sub_right, inner_smul_right]
  exact inner_u_grad_z_combine (inner_u_grad_z_step1 hzX_raw hUX_in)
    (inner_u_grad_z_step2 hzY_raw hUY_in)

/-- Exact kinematic pairing `⟪u_R,x, z_R,x⟫ + ⟪u_I,x, z_I,x⟫ = -(‖v_R,x‖² + ‖v_I,x‖²) + F_terms`. -/
theorem resolvent_inner_u_grad_z_eq (P : PorousCoefficients) (ω : ℝ)
    (Z : (porousComplexGenerator P).domain) :
    let F := ((ω : ℂ) * Complex.I) • (Z : ComplexEnergySpace P) - porousComplexGenerator P Z
    let X : porousGeneratorDomain P :=
      ⟨Z.1.ofLp.re, ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).1⟩
    let Y : porousGeneratorDomain P :=
      ⟨Z.1.ofLp.im, ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).2⟩
    ⟪h20GradL P.l X.1.u, h10GradL P.l (domainAccelH10 P X)⟫_ℝ +
      ⟪h20GradL P.l Y.1.u, h10GradL P.l (domainAccelH10 P Y)⟫_ℝ =
      -(‖h10GradL P.l X.1.v‖ ^ 2 + ‖h10GradL P.l Y.1.v‖ ^ 2) -
        ⟪h10GradL P.l Y.1.v, h20GradL P.l F.ofLp.im.u⟫_ℝ -
        ⟪h20GradL P.l X.1.u, h10GradL P.l F.ofLp.re.v⟫_ℝ -
        ⟪h10GradL P.l X.1.v, h20GradL P.l F.ofLp.re.u⟫_ℝ -
        ⟪h20GradL P.l Y.1.u, h10GradL P.l F.ofLp.im.v⟫_ℝ := by
  intro F X Y
  obtain ⟨⟨hVX, hVY⟩, ⟨hzX, hzY⟩, -⟩ := resolvent_kinematics P ω Z
  exact resolvent_inner_u_grad_z_core P ω X Y F.ofLp.re F.ofLp.im hVX hVY hzX hzY

end Papers.arxiv_2205_04337
