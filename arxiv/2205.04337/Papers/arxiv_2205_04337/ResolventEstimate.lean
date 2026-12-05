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

public import Papers.arxiv_2205_04337.ResolventBoundary

/-!
# High-Frequency Imaginary-Axis Resolvent Estimate

Completes the uniform high-frequency resolvent bound `exists_norm_resolvent_imag_le` on `i ℝ` for
`porousComplexGenerator P` (`arXiv:2205.04337v1`, Section 3, Theorem 2) under standard Lean axioms:
- `resolvent_v_grad_bound`, `resolvent_v_val_bound`: high-frequency `ε`-bounds on `‖v_x‖²` and
  `‖v‖²` via `lyapunovG_strong_eq2_inner_of_h20`, `resolvent_inner_u_grad_z_eq`,
  `resolvent_boundary_eps_bound`, and Poincaré.
- `resolvent_z_bound`, `resolvent_psi_bound`: high-frequency `ε`-bounds on `‖z‖²` via `WeakEq1`
  and on `‖(b / √ξ) u_x + √ξ φ‖²` via `resolvent_u_grad_bound` and `resolvent_phi_bound`.
- `exists_norm_resolvent_imag_le`: uniform bound `‖R(i ω, A_ℂ)‖ ≤ K₀` for `ω₀ ≤ |ω|`.

## Main declarations

- `Papers.«arxiv-2205.04337».resolvent_v_grad_bound`, `resolvent_v_val_bound`: velocity bounds.
- `Papers.«arxiv-2205.04337».resolvent_z_bound`, `resolvent_psi_bound`: acceleration and mixed
  porosity bounds.
- `Papers.«arxiv-2205.04337».exists_norm_resolvent_imag_le`: uniform high-frequency resolvent
  norm bound.

## Source correspondence

- `main.tex:366-371` (`\label{Thm1}`, uniform imaginary-axis resolvent estimate) ->
  `exists_norm_resolvent_imag_le`

## Formalization notes

None in the imaginary-axis resolvent estimate; see `ExponentialStability.lean` and `README.md`.
-/

public section
noncomputable section
namespace Papers.arxiv_2205_04337

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### Shared cross-term bounds and `‖v_x‖²`, `‖v‖²`, `‖z‖²`, `‖ψ‖²` estimates -/

private lemma abs_inner_le {l a b : ℝ} (x y : BeamL2 l) (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
    |⟪x, y⟫_ℝ| ≤ a * b :=
  (abs_real_inner_le_norm x y).trans
    (mul_le_mul hx hy (norm_nonneg _) (le_trans (norm_nonneg _) hx))

private lemma resolvent_uv_cross_eps_le (P : PorousCoefficients) {c ε : ℝ} (hc : 0 < c)
    (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (ω : ℝ) (Z : (porousComplexGenerator P).domain),
      let F := ((ω : ℂ) * Complex.I) • (Z : ComplexEnergySpace P) - porousComplexGenerator P Z
      c * |⟪h10GradL P.l Z.1.ofLp.im.v, h20GradL P.l F.ofLp.im.u⟫_ℝ +
          ⟪h20GradL P.l Z.1.ofLp.re.u, h10GradL P.l F.ofLp.re.v⟫_ℝ +
          ⟪h10GradL P.l Z.1.ofLp.re.v, h20GradL P.l F.ofLp.re.u⟫_ℝ +
          ⟪h20GradL P.l Z.1.ofLp.im.u, h10GradL P.l F.ofLp.im.v⟫_ℝ| ≤
        ε * ‖(Z : ComplexEnergySpace P)‖ ^ 2 + K * ‖F‖ ^ 2 := by
  have := P.Jμ_div_b_pos; have := P.μ_sub_b_sq_div_ξ_pos
  let cvg := 1 / Real.sqrt (P.J * P.μ / P.b); let cu := 1 / Real.sqrt (P.μ - P.b ^ 2 / P.ξ)
  let M := 4 * c * cvg * cu
  refine ⟨M ^ 2 / (4 * ε), by positivity, fun ω Z ↦ ?_⟩
  intro F
  let X : porousGeneratorDomain P :=
    ⟨Z.1.ofLp.re, ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).1⟩
  let Y : porousGeneratorDomain P :=
    ⟨Z.1.ofLp.im, ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).2⟩
  obtain ⟨-, -, hXZ, hYZ, hFre, hFim⟩ := complexEnergy_norm_parts Z F
  obtain ⟨-, hXvg, -, hXu, -, -, -⟩ := energySpace_comp_bounds P X.1
  obtain ⟨-, hYvg, -, hYu, -, -, -⟩ := energySpace_comp_bounds P Y.1
  obtain ⟨-, hFre_vg, -, hFre_u, -, -, -⟩ := energySpace_comp_bounds P F.ofLp.re
  obtain ⟨-, hFim_vg, -, hFim_u, -, -, -⟩ := energySpace_comp_bounds P F.ofLp.im
  have a1 := abs_inner_le (h10GradL P.l Y.1.v) (h20GradL P.l F.ofLp.im.u)
    (hYvg.trans (mul_le_mul_of_nonneg_left hYZ (by positivity)))
    (hFim_u.trans (mul_le_mul_of_nonneg_left hFim (by positivity)))
  have a2 := abs_inner_le (h20GradL P.l X.1.u) (h10GradL P.l F.ofLp.re.v)
    (hXu.trans (mul_le_mul_of_nonneg_left hXZ (by positivity)))
    (hFre_vg.trans (mul_le_mul_of_nonneg_left hFre (by positivity)))
  have a3 := abs_inner_le (h10GradL P.l X.1.v) (h20GradL P.l F.ofLp.re.u)
    (hXvg.trans (mul_le_mul_of_nonneg_left hXZ (by positivity)))
    (hFre_u.trans (mul_le_mul_of_nonneg_left hFre (by positivity)))
  have a4 := abs_inner_le (h20GradL P.l Y.1.u) (h10GradL P.l F.ofLp.im.v)
    (hYu.trans (mul_le_mul_of_nonneg_left hYZ (by positivity)))
    (hFim_vg.trans (mul_le_mul_of_nonneg_left hFim (by positivity)))
  have htri : |⟪h10GradL P.l Y.1.v, h20GradL P.l F.ofLp.im.u⟫_ℝ +
      ⟪h20GradL P.l X.1.u, h10GradL P.l F.ofLp.re.v⟫_ℝ +
      ⟪h10GradL P.l X.1.v, h20GradL P.l F.ofLp.re.u⟫_ℝ +
      ⟪h20GradL P.l Y.1.u, h10GradL P.l F.ofLp.im.v⟫_ℝ| ≤
      (4 * cvg * cu) * ‖(Z : ComplexEnergySpace P)‖ * ‖F‖ := by
    have hsum := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add a1 a2)) a3)) a4)
    linarith only [hsum]
  have hm := mul_le_mul_of_nonneg_left htri hc.le
  have hy := young_mul_le (a := ‖(Z : ComplexEnergySpace P)‖) (b := M * ‖F‖) hε
  linarith only [hm, hy, show c * ((4 * cvg * cu) * ‖(Z : ComplexEnergySpace P)‖ * ‖F‖) =
    ‖(Z : ComplexEnergySpace P)‖ * (M * ‖F‖) by dsimp only [M]; ring,
    show 1 / (4 * ε) * (M * ‖F‖) ^ 2 = (M ^ 2 / (4 * ε)) * ‖F‖ ^ 2 by ring]

private lemma resolvent_z_phi_grad_eps_le (P : PorousCoefficients) {c ε : ℝ} (hc : 0 < c)
    (hε : 0 < ε) :
    ∃ (ω₀ K : ℝ), 1 ≤ ω₀ ∧ 0 < K ∧ ∀ ω : ℝ, ω₀ ≤ |ω| →
      ∀ Z : (porousComplexGenerator P).domain,
      let F := ((ω : ℂ) * Complex.I) • (Z : ComplexEnergySpace P) - porousComplexGenerator P Z
      let X : porousGeneratorDomain P :=
        ⟨Z.1.ofLp.re, ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).1⟩
      let Y : porousGeneratorDomain P :=
        ⟨Z.1.ofLp.im, ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).2⟩
      c * |⟪h10ValL P.l (domainAccelH10 P X), h10GradL P.l (daePhiL P (X.1.u, X.1.w))⟫_ℝ +
          ⟪h10ValL P.l (domainAccelH10 P Y), h10GradL P.l (daePhiL P (Y.1.u, Y.1.w))⟫_ℝ| ≤
        ε * ‖(Z : ComplexEnergySpace P)‖ ^ 2 + K * ‖F‖ ^ 2 := by
  have := P.Jρ_div_b_pos
  let cz := 1 / Real.sqrt (P.J * P.ρ / P.b); let η := ε / 2
  let Cφ := 2 * (1 / (4 * η)) * (c * cz) ^ 2 + 1
  have hCφ : 0 < Cφ := by positivity
  obtain ⟨ω₀, Kφ, hω₀, hKφ, hbdφ⟩ := resolvent_phi_bound P (ε := (ε / 2) / Cφ) (by positivity)
  refine ⟨ω₀, Cφ * Kφ, hω₀, by positivity, fun ω hω Z ↦ ?_⟩
  intro F X Y
  obtain ⟨-, -, hXZ, hYZ, -, -⟩ := complexEnergy_norm_parts Z F
  obtain ⟨-, -, hXz, -, -, -, -⟩ := energySpace_comp_bounds P X.1
  obtain ⟨-, -, hYz, -, -, -, -⟩ := energySpace_comp_bounds P Y.1
  have hXz' : ‖h10ValL P.l (domainAccelH10 P X)‖ ≤ cz * ‖(Z : ComplexEnergySpace P)‖ := by
    rw [h10ValL_domainAccelH10]
    exact hXz.trans (mul_le_mul_of_nonneg_left hXZ (by positivity))
  have hYz' : ‖h10ValL P.l (domainAccelH10 P Y)‖ ≤ cz * ‖(Z : ComplexEnergySpace P)‖ := by
    rw [h10ValL_domainAccelH10]
    exact hYz.trans (mul_le_mul_of_nonneg_left hYZ (by positivity))
  have a1 := abs_inner_le (h10ValL P.l (domainAccelH10 P X))
    (h10GradL P.l (daePhiL P (X.1.u, X.1.w))) hXz' le_rfl
  have a2 := abs_inner_le (h10ValL P.l (domainAccelH10 P Y))
    (h10GradL P.l (daePhiL P (Y.1.u, Y.1.w))) hYz' le_rfl
  have hm := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add a1 a2)) hc.le
  have hy := young_mul_le (a := ‖(Z : ComplexEnergySpace P)‖)
    (b := (c * cz) * (‖h10GradL P.l (daePhiL P (X.1.u, X.1.w))‖ +
      ‖h10GradL P.l (daePhiL P (Y.1.u, Y.1.w))‖)) (by positivity : 0 < η)
  have hha2 : (‖h10GradL P.l (daePhiL P (X.1.u, X.1.w))‖ +
      ‖h10GradL P.l (daePhiL P (Y.1.u, Y.1.w))‖) ^ 2 ≤
      2 * (‖h10GradL P.l (daePhiL P (X.1.u, X.1.w))‖ ^ 2 +
        ‖h10GradL P.l (daePhiL P (Y.1.u, Y.1.w))‖ ^ 2) := by
    nlinarith only [sq_nonneg (‖h10GradL P.l (daePhiL P (X.1.u, X.1.w))‖ -
      ‖h10GradL P.l (daePhiL P (Y.1.u, Y.1.w))‖)]
  have hφs : ‖h10GradL P.l (daePhiL P (X.1.u, X.1.w))‖ ^ 2 +
      ‖h10GradL P.l (daePhiL P (Y.1.u, Y.1.w))‖ ^ 2 ≤
      ((ε / 2) / Cφ) * ‖(Z : ComplexEnergySpace P)‖ ^ 2 + Kφ * ‖F‖ ^ 2 := by
    linarith only [hbdφ ω hω Z, sq_nonneg ‖h10ValL P.l (daePhiL P (X.1.u, X.1.w))‖,
      sq_nonneg ‖h10ValL P.l (daePhiL P (Y.1.u, Y.1.w))‖]
  have h1 := mul_le_mul_of_nonneg_left hha2 (by positivity : 0 ≤ (1 / (4 * η)) * (c * cz) ^ 2)
  have h2 := mul_le_mul_of_nonneg_right (show 2 * (1 / (4 * η)) * (c * cz) ^ 2 ≤ Cφ by
    dsimp only [Cφ]; linarith only) (by positivity :
    0 ≤ ‖h10GradL P.l (daePhiL P (X.1.u, X.1.w))‖ ^ 2 +
      ‖h10GradL P.l (daePhiL P (Y.1.u, Y.1.w))‖ ^ 2)
  have h3 : Cφ * (‖h10GradL P.l (daePhiL P (X.1.u, X.1.w))‖ ^ 2 +
      ‖h10GradL P.l (daePhiL P (Y.1.u, Y.1.w))‖ ^ 2) ≤
      (ε / 2) * ‖(Z : ComplexEnergySpace P)‖ ^ 2 + (Cφ * Kφ) * ‖F‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hφs hCφ.le
    refine hm.trans_eq ?_; field_simp [hCφ.ne']
  dsimp only [η] at hy h1 h2
  linarith only [hm, hy, h1, h2, h3,
    show c * (cz * ‖(Z : ComplexEnergySpace P)‖ *
      ‖h10GradL P.l (daePhiL P (X.1.u, X.1.w))‖ +
      cz * ‖(Z : ComplexEnergySpace P)‖ * ‖h10GradL P.l (daePhiL P (Y.1.u, Y.1.w))‖) =
      ‖(Z : ComplexEnergySpace P)‖ * ((c * cz) *
        (‖h10GradL P.l (daePhiL P (X.1.u, X.1.w))‖ +
          ‖h10GradL P.l (daePhiL P (Y.1.u, Y.1.w))‖)) by ring,
    show 1 / (4 * (ε / 2)) * ((c * cz) * (‖h10GradL P.l (daePhiL P (X.1.u, X.1.w))‖ +
      ‖h10GradL P.l (daePhiL P (Y.1.u, Y.1.w))‖)) ^ 2 =
      (1 / (4 * (ε / 2))) * (c * cz) ^ 2 * (‖h10GradL P.l (daePhiL P (X.1.u, X.1.w))‖ +
        ‖h10GradL P.l (daePhiL P (Y.1.u, Y.1.w))‖) ^ 2 by ring,
    show (1 / (4 * (ε / 2))) * (c * cz) ^ 2 *
      (2 * (‖h10GradL P.l (daePhiL P (X.1.u, X.1.w))‖ ^ 2 +
        ‖h10GradL P.l (daePhiL P (Y.1.u, Y.1.w))‖ ^ 2)) =
      2 * (1 / (4 * (ε / 2))) * (c * cz) ^ 2 *
        (‖h10GradL P.l (daePhiL P (X.1.u, X.1.w))‖ ^ 2 +
          ‖h10GradL P.l (daePhiL P (Y.1.u, Y.1.w))‖ ^ 2) by ring]

private lemma v_grad_comp_alg {J b sξ δ ρ μ μ_sub d uz zφ φg2 ψ2 wψ bdr ag : ℝ}
    (hdrop : 0 ≤ δ * μ_sub * (sξ / μ) * φg2 + sξ * ψ2)
    (hg : -J * (b / sξ * uz - sξ * zφ) - δ * (ρ * b / (μ * sξ)) * -zφ =
      -δ * μ_sub * (sξ / μ) * φg2 - sξ * ψ2 - d * wψ + bdr)
    (hb : bdr ≤ ag) :
    -(J * b / sξ) * uz + (J * sξ + δ * (ρ * b / (μ * sξ))) * zφ ≤ -d * wψ + ag := by
  have heq : -(J * b / sξ) * uz + (J * sξ + δ * (ρ * b / (μ * sξ))) * zφ =
      -(δ * μ_sub * (sξ / μ) * φg2 + sξ * ψ2) - d * wψ + bdr := by
    linear_combination hg
  linarith only [heq, hb, hdrop]

private lemma v_grad_id_alg {c_vg c_zφ d cbdr uzR uzI zφR zφI wψR wψI tR tI v2 c1 c2 c3 c4 : ℝ}
    (hcX : -c_vg * uzR + c_zφ * zφR ≤ -d * wψR + cbdr * tR)
    (hcY : -c_vg * uzI + c_zφ * zφI ≤ -d * wψI + cbdr * tI)
    (hkin : uzR + uzI = -v2 - c1 - c2 - c3 - c4) :
    c_vg * v2 ≤ -c_vg * (c1 + c2 + c3 + c4) - c_zφ * (zφR + zφI) - d * (wψR + wψI) +
      cbdr * (tR + tI) := by
  have h1 := add_le_add hcX hcY
  have h2 : (-c_vg * uzR + c_zφ * zφR) + (-c_vg * uzI + c_zφ * zφI) =
      c_vg * v2 + c_vg * (c1 + c2 + c3 + c4) + c_zφ * (zφR + zφI) := by
    linear_combination -c_vg * hkin
  have h3 : (-d * wψR + cbdr * tR) + (-d * wψI + cbdr * tI) =
      -d * (wψR + wψI) + cbdr * (tR + tI) := by ring
  linarith only [h1, h2, h3]

private lemma v_grad_comp (P : PorousCoefficients) (S : porousGeneratorDomain P)
    (Φ : BeamH20 P.l) (hΦ : h20ToH10L P.l Φ = daePhiL P (S.1.u, S.1.w)) :
    let ψ := (P.b / Real.sqrt P.ξ) • h20GradL P.l S.1.u +
      Real.sqrt P.ξ • h10ValL P.l (daePhiL P (S.1.u, S.1.w));
    -(P.J * P.b / Real.sqrt P.ξ) *
        ⟪h20GradL P.l S.1.u, h10GradL P.l (domainAccelH10 P S)⟫_ℝ +
      (P.J * Real.sqrt P.ξ + P.δ * (P.ρ * P.b / (P.μ * Real.sqrt P.ξ))) *
        ⟪h10ValL P.l (domainAccelH10 P S), h10GradL P.l (daePhiL P (S.1.u, S.1.w))⟫_ℝ ≤
      -P.d * ⟪h20GradL P.l (domainTempH20 P S), ψ⟫_ℝ +
      (P.δ * P.b / Real.sqrt P.ξ) *
        (Real.sqrt (agmonTraceSq P.l Φ) * Real.sqrt (agmonTraceSq P.l S.1.u)) := by
  intro ψ
  have := P.δ_pos; have := P.μ_pos; have := P.sqrt_ξ_pos; have := P.μ_sub_b_sq_div_ξ_pos
  have h1 := hΦ.symm ▸ weakEq1_of_domain P S
  have h2 := hΦ.symm ▸ weakEq2_of_domain P S
  have g := lyapunovG_strong_eq2_inner_of_h20 P S.1.u Φ (domainAccelH10 P S)
    (h20ToH10L P.l (domainTempH20 P S)) h1 h2
  rw [hΦ, ← h20GradL_apply (domainTempH20 P S)] at g
  have hsplit : ⟪h10GradL P.l (domainAccelH10 P S), ψ⟫_ℝ =
      (P.b / Real.sqrt P.ξ) * ⟪h20GradL P.l S.1.u, h10GradL P.l (domainAccelH10 P S)⟫_ℝ -
        Real.sqrt P.ξ * ⟪h10ValL P.l (domainAccelH10 P S),
          h10GradL P.l (daePhiL P (S.1.u, S.1.w))⟫_ℝ := by
    dsimp only [ψ]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm (h20GradL P.l S.1.u) (h10GradL P.l (domainAccelH10 P S)),
      inner_h10Val_h10Grad_eq_neg P.l_pos (domainAccelH10 P S)]; ring
  have hzxφ : ⟪h10GradL P.l (domainAccelH10 P S),
        h10ValL P.l (daePhiL P (S.1.u, S.1.w))⟫_ℝ =
      -⟪h10ValL P.l (domainAccelH10 P S), h10GradL P.l (daePhiL P (S.1.u, S.1.w))⟫_ℝ := by
    rw [inner_h10Val_h10Grad_eq_neg P.l_pos, neg_neg]
  rw [hsplit, hzxφ] at g
  have hb := (le_abs_self _).trans (lyapunovG_boundary_term_abs_le P S.1.u Φ)
  have hdrop : 0 ≤ P.δ * (P.μ - P.b ^ 2 / P.ξ) * (Real.sqrt P.ξ / P.μ) *
      ‖h10GradL P.l (daePhiL P (S.1.u, S.1.w))‖ ^ 2 + Real.sqrt P.ξ * ‖ψ‖ ^ 2 :=
    add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
  exact v_grad_comp_alg hdrop g hb

private lemma v_grad_id (P : PorousCoefficients) (ω : ℝ) (Z : (porousComplexGenerator P).domain)
    (ΦR ΦI : BeamH20 P.l) (hΦR : h20ToH10L P.l ΦR = daePhiL P (Z.1.ofLp.re.u, Z.1.ofLp.re.w))
    (hΦI : h20ToH10L P.l ΦI = daePhiL P (Z.1.ofLp.im.u, Z.1.ofLp.im.w)) :
    let F := ((ω : ℂ) * Complex.I) • (Z : ComplexEnergySpace P) - porousComplexGenerator P Z
    let X : porousGeneratorDomain P :=
      ⟨Z.1.ofLp.re, ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).1⟩
    let Y : porousGeneratorDomain P :=
      ⟨Z.1.ofLp.im, ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).2⟩
    let ψR := (P.b / Real.sqrt P.ξ) • h20GradL P.l X.1.u +
      Real.sqrt P.ξ • h10ValL P.l (daePhiL P (X.1.u, X.1.w))
    let ψI := (P.b / Real.sqrt P.ξ) • h20GradL P.l Y.1.u +
      Real.sqrt P.ξ • h10ValL P.l (daePhiL P (Y.1.u, Y.1.w))
    (P.J * P.b / Real.sqrt P.ξ) * (‖h10GradL P.l X.1.v‖ ^ 2 + ‖h10GradL P.l Y.1.v‖ ^ 2) ≤
      -(P.J * P.b / Real.sqrt P.ξ) *
        (⟪h10GradL P.l Y.1.v, h20GradL P.l F.ofLp.im.u⟫_ℝ +
          ⟪h20GradL P.l X.1.u, h10GradL P.l F.ofLp.re.v⟫_ℝ +
          ⟪h10GradL P.l X.1.v, h20GradL P.l F.ofLp.re.u⟫_ℝ +
          ⟪h20GradL P.l Y.1.u, h10GradL P.l F.ofLp.im.v⟫_ℝ) -
      (P.J * Real.sqrt P.ξ + P.δ * (P.ρ * P.b / (P.μ * Real.sqrt P.ξ))) *
        (⟪h10ValL P.l (domainAccelH10 P X), h10GradL P.l (daePhiL P (X.1.u, X.1.w))⟫_ℝ +
          ⟪h10ValL P.l (domainAccelH10 P Y), h10GradL P.l (daePhiL P (Y.1.u, Y.1.w))⟫_ℝ) -
      P.d * (⟪h20GradL P.l (domainTempH20 P X), ψR⟫_ℝ +
        ⟪h20GradL P.l (domainTempH20 P Y), ψI⟫_ℝ) +
      (P.δ * P.b / Real.sqrt P.ξ) *
        (Real.sqrt (agmonTraceSq P.l ΦR) * Real.sqrt (agmonTraceSq P.l X.1.u) +
          Real.sqrt (agmonTraceSq P.l ΦI) * Real.sqrt (agmonTraceSq P.l Y.1.u)) := by
  intro F X Y ψR ψI
  have hkin : ⟪h20GradL P.l X.1.u, h10GradL P.l (domainAccelH10 P X)⟫_ℝ +
      ⟪h20GradL P.l Y.1.u, h10GradL P.l (domainAccelH10 P Y)⟫_ℝ =
      -(‖h10GradL P.l X.1.v‖ ^ 2 + ‖h10GradL P.l Y.1.v‖ ^ 2) -
        ⟪h10GradL P.l Y.1.v, h20GradL P.l F.ofLp.im.u⟫_ℝ -
        ⟪h20GradL P.l X.1.u, h10GradL P.l F.ofLp.re.v⟫_ℝ -
        ⟪h10GradL P.l X.1.v, h20GradL P.l F.ofLp.re.u⟫_ℝ -
        ⟪h20GradL P.l Y.1.u, h10GradL P.l F.ofLp.im.v⟫_ℝ :=
    resolvent_inner_u_grad_z_eq P ω Z
  exact v_grad_id_alg (v_grad_comp P X ΦR hΦR) (v_grad_comp P Y ΦI hΦI) hkin

/-- High-frequency `ε`-bound on `‖v_R,x‖² + ‖v_I,x‖²`. -/
theorem resolvent_v_grad_bound (P : PorousCoefficients) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ω₀ K : ℝ), 1 ≤ ω₀ ∧ 0 < K ∧ ∀ ω : ℝ, ω₀ ≤ |ω| →
      ∀ Z : (porousComplexGenerator P).domain,
      let F := ((ω : ℂ) * Complex.I) • (Z : ComplexEnergySpace P) - porousComplexGenerator P Z
      ‖h10GradL P.l Z.1.ofLp.re.v‖ ^ 2 + ‖h10GradL P.l Z.1.ofLp.im.v‖ ^ 2 ≤
        ε * ‖(Z : ComplexEnergySpace P)‖ ^ 2 + K * ‖F‖ ^ 2 := by
  have := P.J_pos; have := P.b_pos; have := P.d_pos; have := P.δ_pos; have := P.ρ_pos
  have := P.μ_pos; have := P.sqrt_ξ_pos
  let c_vg := P.J * P.b / Real.sqrt P.ξ
  let c_zφ := P.J * Real.sqrt P.ξ + P.δ * (P.ρ * P.b / (P.μ * Real.sqrt P.ξ))
  have hcvg_pos : 0 < c_vg := by positivity
  obtain ⟨KF, hKF, hbdF⟩ := resolvent_uv_cross_eps_le P (c := c_vg) hcvg_pos (ε := c_vg * ε / 4)
    (by positivity)
  obtain ⟨ω₁, Kzφ, hω₁, hKzφ, hbdzφ⟩ := resolvent_z_phi_grad_eps_le P (c := c_zφ) (by positivity)
    (ε := c_vg * ε / 4) (by positivity)
  obtain ⟨KW, hKW, hbdW⟩ := resolvent_thermal_weighted_le P (a := 2 * P.d) (by positivity)
    (ε := c_vg * ε / 4) (by positivity)
  obtain ⟨ω₂, Kb, hω₂, hKb, hbdB⟩ := resolvent_boundary_eps_bound P (ε := c_vg * ε / 4)
    (by positivity)
  let K_num := KF + Kzφ + KW + Kb
  refine ⟨max ω₁ ω₂, K_num / c_vg + 1, le_trans hω₁ (le_max_left _ _), by positivity,
    fun ω hω Z ↦ ?_⟩
  let F := ((ω : ℂ) * Complex.I) • (Z : ComplexEnergySpace P) - porousComplexGenerator P Z
  let X : porousGeneratorDomain P :=
    ⟨Z.1.ofLp.re, ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).1⟩
  let Y : porousGeneratorDomain P :=
    ⟨Z.1.ofLp.im, ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).2⟩
  obtain ⟨ΦR, hΦR, hΦRl⟩ := exists_phi_h20_of_domain P X
  obtain ⟨ΦI, hΦI, hΦIl⟩ := exists_phi_h20_of_domain P Y
  have hid := v_grad_id P ω Z ΦR ΦI hΦR hΦI
  obtain ⟨-, -, hXZ, hYZ, -, -⟩ := complexEnergy_norm_parts Z F
  have hψ_le (S : EnergySpace P) (hS : ‖S‖ ≤ ‖(Z : ComplexEnergySpace P)‖) :
      ‖(P.b / Real.sqrt P.ξ) • h20GradL P.l S.u +
          Real.sqrt P.ξ • h10ValL P.l (daePhiL P (S.u, S.w))‖ ≤ ‖(Z : ComplexEnergySpace P)‖ := by
    have hsq := energySpace_norm_sq_eq P S
    have h1 : ‖(P.b / Real.sqrt P.ξ) • h20GradL P.l S.u +
        Real.sqrt P.ξ • h10ValL P.l (daePhiL P (S.u, S.w))‖ ^ 2 ≤ ‖S‖ ^ 2 := by
      have := P.Jρ_div_b_pos; have := P.μ_sub_b_sq_div_ξ_pos; have := P.Jμ_div_b_pos
      have := P.α_pos
      linarith only [hsq, show 0 ≤ P.ρ * ‖h10ValL P.l S.v‖ ^ 2 by positivity,
        show 0 ≤ (P.J * P.ρ / P.b) * ‖daeAccelL P (S.u, S.w)‖ ^ 2 by positivity,
        show 0 ≤ (P.μ - P.b ^ 2 / P.ξ) * ‖h20GradL P.l S.u‖ ^ 2 by positivity,
        show 0 ≤ (P.J * P.μ / P.b) * ‖h10GradL P.l S.v‖ ^ 2 by positivity,
        show 0 ≤ P.δ * ‖h10GradL P.l (daePhiL P (S.u, S.w))‖ ^ 2 by positivity,
        show 0 ≤ P.α * ‖S.w‖ ^ 2 by positivity]
    exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1).trans hS
  have hF : -c_vg *
      (⟪h10GradL P.l Y.1.v, h20GradL P.l F.ofLp.im.u⟫_ℝ +
        ⟪h20GradL P.l X.1.u, h10GradL P.l F.ofLp.re.v⟫_ℝ +
        ⟪h10GradL P.l X.1.v, h20GradL P.l F.ofLp.re.u⟫_ℝ +
        ⟪h20GradL P.l Y.1.u, h10GradL P.l F.ofLp.im.v⟫_ℝ) ≤
      (c_vg * ε / 4) * ‖(Z : ComplexEnergySpace P)‖ ^ 2 + KF * ‖F‖ ^ 2 := by
    calc -c_vg *
        (⟪h10GradL P.l Y.1.v, h20GradL P.l F.ofLp.im.u⟫_ℝ +
          ⟪h20GradL P.l X.1.u, h10GradL P.l F.ofLp.re.v⟫_ℝ +
          ⟪h10GradL P.l X.1.v, h20GradL P.l F.ofLp.re.u⟫_ℝ +
          ⟪h20GradL P.l Y.1.u, h10GradL P.l F.ofLp.im.v⟫_ℝ)
      _ = c_vg *
        -(⟪h10GradL P.l Y.1.v, h20GradL P.l F.ofLp.im.u⟫_ℝ +
          ⟪h20GradL P.l X.1.u, h10GradL P.l F.ofLp.re.v⟫_ℝ +
          ⟪h10GradL P.l X.1.v, h20GradL P.l F.ofLp.re.u⟫_ℝ +
          ⟪h20GradL P.l Y.1.u, h10GradL P.l F.ofLp.im.v⟫_ℝ) := by ring
      _ ≤ c_vg *
        |⟪h10GradL P.l Y.1.v, h20GradL P.l F.ofLp.im.u⟫_ℝ +
          ⟪h20GradL P.l X.1.u, h10GradL P.l F.ofLp.re.v⟫_ℝ +
          ⟪h10GradL P.l X.1.v, h20GradL P.l F.ofLp.re.u⟫_ℝ +
          ⟪h20GradL P.l Y.1.u, h10GradL P.l F.ofLp.im.v⟫_ℝ| :=
          mul_le_mul_of_nonneg_left (neg_le_abs _) hcvg_pos.le
      _ ≤ (c_vg * ε / 4) * ‖(Z : ComplexEnergySpace P)‖ ^ 2 + KF * ‖F‖ ^ 2 := hbdF ω Z
  have hzφ : -c_zφ *
      (⟪h10ValL P.l (domainAccelH10 P X), h10GradL P.l (daePhiL P (X.1.u, X.1.w))⟫_ℝ +
        ⟪h10ValL P.l (domainAccelH10 P Y), h10GradL P.l (daePhiL P (Y.1.u, Y.1.w))⟫_ℝ) ≤
      (c_vg * ε / 4) * ‖(Z : ComplexEnergySpace P)‖ ^ 2 + Kzφ * ‖F‖ ^ 2 := by
    calc -c_zφ *
        (⟪h10ValL P.l (domainAccelH10 P X), h10GradL P.l (daePhiL P (X.1.u, X.1.w))⟫_ℝ +
          ⟪h10ValL P.l (domainAccelH10 P Y), h10GradL P.l (daePhiL P (Y.1.u, Y.1.w))⟫_ℝ)
      _ = c_zφ *
        -(⟪h10ValL P.l (domainAccelH10 P X), h10GradL P.l (daePhiL P (X.1.u, X.1.w))⟫_ℝ +
          ⟪h10ValL P.l (domainAccelH10 P Y), h10GradL P.l (daePhiL P (Y.1.u, Y.1.w))⟫_ℝ) := by ring
      _ ≤ c_zφ *
        |⟪h10ValL P.l (domainAccelH10 P X), h10GradL P.l (daePhiL P (X.1.u, X.1.w))⟫_ℝ +
          ⟪h10ValL P.l (domainAccelH10 P Y), h10GradL P.l (daePhiL P (Y.1.u, Y.1.w))⟫_ℝ| :=
          mul_le_mul_of_nonneg_left (neg_le_abs _) (by positivity : 0 ≤ c_zφ)
      _ ≤ (c_vg * ε / 4) * ‖(Z : ComplexEnergySpace P)‖ ^ 2 + Kzφ * ‖F‖ ^ 2 :=
          hbdzφ ω ((le_max_left ω₁ ω₂).trans hω) Z
  have hW : -P.d * (⟪h20GradL P.l (domainTempH20 P X),
      (P.b / Real.sqrt P.ξ) • h20GradL P.l X.1.u +
        Real.sqrt P.ξ • h10ValL P.l (daePhiL P (X.1.u, X.1.w))⟫_ℝ +
      ⟪h20GradL P.l (domainTempH20 P Y), (P.b / Real.sqrt P.ξ) • h20GradL P.l Y.1.u +
        Real.sqrt P.ξ • h10ValL P.l (daePhiL P (Y.1.u, Y.1.w))⟫_ℝ) ≤
      (c_vg * ε / 4) * ‖(Z : ComplexEnergySpace P)‖ ^ 2 + KW * ‖F‖ ^ 2 := by
    obtain ⟨hWX_sq, hWY_sq, -, -⟩ := thermalEnergySum_comp_bounds P Z
    have hW1 : ‖h20GradL P.l (domainTempH20 P X)‖ ≤ Real.sqrt (thermalEnergySum P Z) :=
      Real.le_sqrt_of_sq_le hWX_sq
    have hW2 : ‖h20GradL P.l (domainTempH20 P Y)‖ ≤ Real.sqrt (thermalEnergySum P Z) :=
      Real.le_sqrt_of_sq_le hWY_sq
    have a1 := abs_inner_le (h20GradL P.l (domainTempH20 P X)) _ hW1 (hψ_le X.1 hXZ)
    have a2 := abs_inner_le (h20GradL P.l (domainTempH20 P Y)) _ hW2 (hψ_le Y.1 hYZ)
    have hm := mul_le_mul_of_nonneg_left (add_le_add ((neg_le_abs _).trans a1)
      ((neg_le_abs _).trans a2)) P.d_pos.le
    have hm' : -P.d * (⟪h20GradL P.l (domainTempH20 P X),
        (P.b / Real.sqrt P.ξ) • h20GradL P.l X.1.u +
          Real.sqrt P.ξ • h10ValL P.l (daePhiL P (X.1.u, X.1.w))⟫_ℝ +
        ⟪h20GradL P.l (domainTempH20 P Y), (P.b / Real.sqrt P.ξ) • h20GradL P.l Y.1.u +
          Real.sqrt P.ξ • h10ValL P.l (daePhiL P (Y.1.u, Y.1.w))⟫_ℝ) ≤
        2 * P.d * Real.sqrt (thermalEnergySum P Z) * ‖(Z : ComplexEnergySpace P)‖ := by
      linarith only [hm]
    exact hm'.trans (hbdW ω Z)
  have hB := hbdB ω ((le_max_right ω₁ ω₂).trans hω) Z ΦR ΦI hΦR hΦI hΦRl hΦIl
  have hcomb : c_vg * (‖h10GradL P.l X.1.v‖ ^ 2 + ‖h10GradL P.l Y.1.v‖ ^ 2) ≤
      (c_vg * ε) * ‖(Z : ComplexEnergySpace P)‖ ^ 2 + K_num * ‖F‖ ^ 2 := by
    dsimp only [c_vg, c_zφ, K_num, F, X, Y] at hid hF hzφ hW hB ⊢
    linarith only [hid, hF, hzφ, hW, hB]
  have hmul : ‖h10GradL P.l X.1.v‖ ^ 2 + ‖h10GradL P.l Y.1.v‖ ^ 2 ≤
      ε * ‖(Z : ComplexEnergySpace P)‖ ^ 2 + (K_num / c_vg) * ‖F‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hcvg_pos.le)
    have hlhs : c_vg⁻¹ * (c_vg * (‖h10GradL P.l X.1.v‖ ^ 2 + ‖h10GradL P.l Y.1.v‖ ^ 2)) =
        ‖h10GradL P.l X.1.v‖ ^ 2 + ‖h10GradL P.l Y.1.v‖ ^ 2 := by
      field_simp [hcvg_pos.ne']
    have hrhs : c_vg⁻¹ * ((c_vg * ε) * ‖(Z : ComplexEnergySpace P)‖ ^ 2 + K_num * ‖F‖ ^ 2) =
        ε * ‖(Z : ComplexEnergySpace P)‖ ^ 2 + (K_num / c_vg) * ‖F‖ ^ 2 := by
      field_simp [hcvg_pos.ne']
    exact hlhs ▸ hrhs ▸ hm
  exact hmul.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)))

/-- High-frequency `ε`-bound on `‖v_R‖² + ‖v_I‖²` via Poincaré. -/
theorem resolvent_v_val_bound (P : PorousCoefficients) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ω₀ K : ℝ), 1 ≤ ω₀ ∧ 0 < K ∧ ∀ ω : ℝ, ω₀ ≤ |ω| →
      ∀ Z : (porousComplexGenerator P).domain,
      let F := ((ω : ℂ) * Complex.I) • (Z : ComplexEnergySpace P) - porousComplexGenerator P Z
      ‖h10ValL P.l Z.1.ofLp.re.v‖ ^ 2 + ‖h10ValL P.l Z.1.ofLp.im.v‖ ^ 2 ≤
        ε * ‖(Z : ComplexEnergySpace P)‖ ^ 2 + K * ‖F‖ ^ 2 := by
  have hcp := poincareConst_pos P.l_pos
  obtain ⟨ω₀, Kv, hω₀, hKv, hbd⟩ :=
    resolvent_v_grad_bound P (ε := ε / poincareConst P.l) (by positivity)
  refine ⟨ω₀, poincareConst P.l * Kv, hω₀, by positivity, fun ω hω Z ↦ ?_⟩
  have h1 := norm_h10Val_sq_le_poincareConst P.l_pos Z.1.ofLp.re.v
  have h2 := norm_h10Val_sq_le_poincareConst P.l_pos Z.1.ofLp.im.v
  have h3 : poincareConst P.l *
      (‖h10GradL P.l Z.1.ofLp.re.v‖ ^ 2 + ‖h10GradL P.l Z.1.ofLp.im.v‖ ^ 2) ≤
      ε * ‖(Z : ComplexEnergySpace P)‖ ^ 2 + (poincareConst P.l * Kv) *
        ‖((ω : ℂ) * Complex.I) • (Z : ComplexEnergySpace P) -
          porousComplexGenerator P Z‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left (hbd ω hω Z) hcp.le
    refine hm.trans_eq ?_; field_simp [hcp.ne']
  rw [mul_add] at h3
  linarith only [h1, h2, h3]

/-- High-frequency `ε`-bound on `‖z_R‖² + ‖z_I‖²` via `WeakEq1` tested at `z`. -/
theorem resolvent_z_bound (P : PorousCoefficients) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ω₀ K : ℝ), 1 ≤ ω₀ ∧ 0 < K ∧ ∀ ω : ℝ, ω₀ ≤ |ω| →
      ∀ Z : (porousComplexGenerator P).domain,
      let F := ((ω : ℂ) * Complex.I) • (Z : ComplexEnergySpace P) - porousComplexGenerator P Z
      ‖daeAccelL P (Z.1.ofLp.re.u, Z.1.ofLp.re.w)‖ ^ 2 +
        ‖daeAccelL P (Z.1.ofLp.im.u, Z.1.ofLp.im.w)‖ ^ 2 ≤
        ε * ‖(Z : ComplexEnergySpace P)‖ ^ 2 + K * ‖F‖ ^ 2 := by
  have := P.ρ_pos; have := P.μ_pos; have := P.b_pos
  obtain ⟨ω₁, Kv, hω₁, hKv, hbdV⟩ := resolvent_v_grad_bound P (ε := P.ρ * ε / (4 * P.μ))
    (by positivity)
  obtain ⟨KF, hKF, hbdF⟩ := resolvent_uv_cross_eps_le P (c := P.μ) P.μ_pos (ε := P.ρ * ε / 4)
    (by positivity)
  obtain ⟨ω₂, Kbz, hω₂, hKbz, hbdB⟩ := resolvent_z_phi_grad_eps_le P (c := P.b) P.b_pos
    (ε := P.ρ * ε / 2) (by positivity)
  let K_num := P.μ * Kv + KF + Kbz
  refine ⟨max ω₁ ω₂, K_num / P.ρ + 1, le_trans hω₁ (le_max_left _ _), by positivity,
    fun ω hω Z ↦ ?_⟩
  let F := ((ω : ℂ) * Complex.I) • (Z : ComplexEnergySpace P) - porousComplexGenerator P Z
  let X : porousGeneratorDomain P :=
    ⟨Z.1.ofLp.re, ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).1⟩
  let Y : porousGeneratorDomain P :=
    ⟨Z.1.ofLp.im, ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).2⟩
  have e1R := weakEq1_of_domain P X (domainAccelH10 P X)
  have e1I := weakEq1_of_domain P Y (domainAccelH10 P Y)
  rw [← h20GradL_apply, real_inner_self_eq_norm_sq,
    inner_h10Val_h10Grad_eq_neg P.l_pos _ (domainAccelH10 P X),
    real_inner_comm (h10ValL P.l (domainAccelH10 P X))
      (h10GradL P.l (daePhiL P (X.1.u, X.1.w)))] at e1R
  rw [← h20GradL_apply, real_inner_self_eq_norm_sq,
    inner_h10Val_h10Grad_eq_neg P.l_pos _ (domainAccelH10 P Y),
    real_inner_comm (h10ValL P.l (domainAccelH10 P Y))
      (h10GradL P.l (daePhiL P (Y.1.u, Y.1.w)))] at e1I
  have hkin := resolvent_inner_u_grad_z_eq P ω Z
  dsimp only [F, X, Y] at e1R e1I hkin ⊢
  have hid : P.ρ * (‖h10ValL P.l (domainAccelH10 P X)‖ ^ 2 +
      ‖h10ValL P.l (domainAccelH10 P Y)‖ ^ 2) =
      P.μ * (‖h10GradL P.l X.1.v‖ ^ 2 + ‖h10GradL P.l Y.1.v‖ ^ 2) +
      P.μ * (⟪h10GradL P.l Y.1.v, h20GradL P.l F.ofLp.im.u⟫_ℝ +
        ⟪h20GradL P.l X.1.u, h10GradL P.l F.ofLp.re.v⟫_ℝ +
        ⟪h10GradL P.l X.1.v, h20GradL P.l F.ofLp.re.u⟫_ℝ +
        ⟪h20GradL P.l Y.1.u, h10GradL P.l F.ofLp.im.v⟫_ℝ) +
      P.b * (⟪h10ValL P.l (domainAccelH10 P X), h10GradL P.l (daePhiL P (X.1.u, X.1.w))⟫_ℝ +
        ⟪h10ValL P.l (domainAccelH10 P Y), h10GradL P.l (daePhiL P (Y.1.u, Y.1.w))⟫_ℝ) := by
    linear_combination e1R + e1I - P.μ * hkin
  have hv_bd : P.μ * (‖h10GradL P.l X.1.v‖ ^ 2 + ‖h10GradL P.l Y.1.v‖ ^ 2) ≤
      (P.ρ * ε / 4) * ‖(Z : ComplexEnergySpace P)‖ ^ 2 + (P.μ * Kv) * ‖F‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left (hbdV ω ((le_max_left ω₁ ω₂).trans hω) Z) P.μ_pos.le
    dsimp only [F, X, Y] at hm ⊢
    refine hm.trans_eq ?_; field_simp [P.μ_pos.ne']
  have hF := (mul_le_mul_of_nonneg_left (le_abs_self _) P.μ_pos.le).trans (hbdF ω Z)
  have hb := (mul_le_mul_of_nonneg_left (le_abs_self _) P.b_pos.le).trans
    (hbdB ω ((le_max_right ω₁ ω₂).trans hω) Z)
  have hcomb : P.ρ * (‖daeAccelL P (X.1.u, X.1.w)‖ ^ 2 + ‖daeAccelL P (Y.1.u, Y.1.w)‖ ^ 2) ≤
      (P.ρ * ε) * ‖(Z : ComplexEnergySpace P)‖ ^ 2 + K_num * ‖F‖ ^ 2 := by
    rw [← h10ValL_domainAccelH10 P X, ← h10ValL_domainAccelH10 P Y]
    dsimp only [K_num, F, X, Y] at hid hv_bd hF hb ⊢
    linarith only [hid, hv_bd, hF, hb]
  have hmul : ‖daeAccelL P (X.1.u, X.1.w)‖ ^ 2 + ‖daeAccelL P (Y.1.u, Y.1.w)‖ ^ 2 ≤
      ε * ‖(Z : ComplexEnergySpace P)‖ ^ 2 + (K_num / P.ρ) * ‖F‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr P.ρ_pos.le)
    refine (hm.trans_eq' ?_).trans_eq ?_ <;> field_simp [P.ρ_pos.ne']
  exact hmul.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)))

/-- High-frequency `ε`-bound on the mixed elastic–porosity coupling terms `‖ψ_R‖² + ‖ψ_I‖²`. -/
theorem resolvent_psi_bound (P : PorousCoefficients) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ω₀ K : ℝ), 1 ≤ ω₀ ∧ 0 < K ∧ ∀ ω : ℝ, ω₀ ≤ |ω| →
      ∀ Z : (porousComplexGenerator P).domain,
      let F := ((ω : ℂ) * Complex.I) • (Z : ComplexEnergySpace P) - porousComplexGenerator P Z
      let φR := daePhiL P (Z.1.ofLp.re.u, Z.1.ofLp.re.w)
      let φI := daePhiL P (Z.1.ofLp.im.u, Z.1.ofLp.im.w)
      ‖(P.b / Real.sqrt P.ξ) • h20GradL P.l Z.1.ofLp.re.u + Real.sqrt P.ξ • h10ValL P.l φR‖ ^ 2 +
        ‖(P.b / Real.sqrt P.ξ) • h20GradL P.l Z.1.ofLp.im.u + Real.sqrt P.ξ • h10ValL P.l φI‖ ^ 2 ≤
        ε * ‖(Z : ComplexEnergySpace P)‖ ^ 2 + K * ‖F‖ ^ 2 := by
  have := P.b_pos; have := P.ξ_pos; have := P.sqrt_ξ_pos
  let c₁ := 2 * (P.b ^ 2 / P.ξ); let c₂ := 2 * P.ξ
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  obtain ⟨ω₁, Ku, hω₁, hKu, hbdU⟩ := resolvent_u_grad_bound P (ε := (ε / 2) / c₁) (by positivity)
  obtain ⟨ω₂, Kφ, hω₂, hKφ, hbdφ⟩ := resolvent_phi_bound P (ε := (ε / 2) / c₂) (by positivity)
  refine ⟨max ω₁ ω₂, c₁ * Ku + c₂ * Kφ, le_trans hω₁ (le_max_left _ _), by positivity,
    fun ω hω Z ↦ ?_⟩
  have hsq_add {a b : BeamL2 P.l} : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    linarith only [norm_add_sq_real a b, norm_sub_sq_real a b, sq_nonneg ‖a - b‖]
  have hψ (S : EnergySpace P) :
      ‖(P.b / Real.sqrt P.ξ) • h20GradL P.l S.u +
          Real.sqrt P.ξ • h10ValL P.l (daePhiL P (S.u, S.w))‖ ^ 2 ≤
        c₁ * ‖h20GradL P.l S.u‖ ^ 2 + c₂ * ‖h10ValL P.l (daePhiL P (S.u, S.w))‖ ^ 2 := by
    refine hsq_add.trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg P.sqrt_ξ_pos.le, mul_pow, mul_pow, div_pow, Real.sq_sqrt P.ξ_pos.le]
    dsimp only [c₁, c₂]; ring
  have hU : c₁ * (‖h20GradL P.l Z.1.ofLp.re.u‖ ^ 2 + ‖h20GradL P.l Z.1.ofLp.im.u‖ ^ 2) ≤
      (ε / 2) * ‖(Z : ComplexEnergySpace P)‖ ^ 2 + (c₁ * Ku) *
        ‖((ω : ℂ) * Complex.I) • (Z : ComplexEnergySpace P) -
          porousComplexGenerator P Z‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left (hbdU ω ((le_max_left ω₁ ω₂).trans hω) Z) hc₁.le
    refine hm.trans_eq ?_; field_simp [hc₁.ne']
  have hφ_sub : ‖h10ValL P.l (daePhiL P (Z.1.ofLp.re.u, Z.1.ofLp.re.w))‖ ^ 2 +
      ‖h10ValL P.l (daePhiL P (Z.1.ofLp.im.u, Z.1.ofLp.im.w))‖ ^ 2 ≤
      ((ε / 2) / c₂) * ‖(Z : ComplexEnergySpace P)‖ ^ 2 +
        Kφ * ‖((ω : ℂ) * Complex.I) • (Z : ComplexEnergySpace P) -
          porousComplexGenerator P Z‖ ^ 2 := by
    linarith only [hbdφ ω ((le_max_right ω₁ ω₂).trans hω) Z,
      sq_nonneg ‖h10GradL P.l (daePhiL P (Z.1.ofLp.re.u, Z.1.ofLp.re.w))‖,
      sq_nonneg ‖h10GradL P.l (daePhiL P (Z.1.ofLp.im.u, Z.1.ofLp.im.w))‖]
  have hΦ : c₂ * (‖h10ValL P.l (daePhiL P (Z.1.ofLp.re.u, Z.1.ofLp.re.w))‖ ^ 2 +
      ‖h10ValL P.l (daePhiL P (Z.1.ofLp.im.u, Z.1.ofLp.im.w))‖ ^ 2) ≤
      (ε / 2) * ‖(Z : ComplexEnergySpace P)‖ ^ 2 + (c₂ * Kφ) *
        ‖((ω : ℂ) * Complex.I) • (Z : ComplexEnergySpace P) -
          porousComplexGenerator P Z‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hφ_sub hc₂.le
    refine hm.trans_eq ?_; field_simp [hc₂.ne']
  rw [mul_add] at hU hΦ
  linarith only [hψ Z.1.ofLp.re, hψ Z.1.ofLp.im, hU, hΦ]

/-! ### Uniform high-frequency resolvent bound on `i ℝ` -/

private lemma scale_eps_bound {c a K N F2 : ℝ} (hc : 0 < c) (h : a ≤ (1 / 14 / c) * N + K * F2) :
    c * a ≤ (1 / 14) * N + (c * K) * F2 := by
  have hm := mul_le_mul_of_nonneg_left h hc.le
  refine hm.trans_eq ?_
  field_simp [hc.ne']

/-- Uniform high-frequency bound on the imaginary-axis resolvent norm `‖R(i ω, A_ℂ)‖` for
`ω₀ ≤ |ω|`. -/
theorem exists_norm_resolvent_imag_le (P : PorousCoefficients) :
    ∃ (ω₀ K₀ : ℝ), 1 ≤ ω₀ ∧ 0 < K₀ ∧ ∀ ω : ℝ, ω₀ ≤ |ω| →
      ‖(porousComplexGenerator P).resolvent ((ω : ℂ) * Complex.I)‖ ≤ K₀ := by
  have := P.ρ_pos; have := P.Jρ_div_b_pos; have := P.μ_sub_b_sq_div_ξ_pos
  have := P.Jμ_div_b_pos; have := P.δ_pos; have := P.α_pos
  obtain ⟨ω₁, K₁, hω₁, hK₁, hbd₁⟩ := resolvent_v_val_bound P (ε := (1 / 14) / P.ρ) (by positivity)
  obtain ⟨ω₂, K₂, hω₂, hK₂, hbd₂⟩ :=
    resolvent_z_bound P (ε := (1 / 14) / (P.J * P.ρ / P.b)) (by positivity)
  obtain ⟨ω₃, K₃, hω₃, hK₃, hbd₃⟩ :=
    resolvent_u_grad_bound P (ε := (1 / 14) / (P.μ - P.b ^ 2 / P.ξ)) (by positivity)
  obtain ⟨ω₄, K₄, hω₄, hK₄, hbd₄⟩ :=
    resolvent_v_grad_bound P (ε := (1 / 14) / (P.J * P.μ / P.b)) (by positivity)
  obtain ⟨ω₅, K₅, hω₅, hK₅, hbd₅⟩ := resolvent_phi_bound P (ε := (1 / 14) / P.δ) (by positivity)
  obtain ⟨ω₆, K₆, hω₆, hK₆, hbd₆⟩ := resolvent_psi_bound P (ε := 1 / 14) (by norm_num)
  obtain ⟨K₇, hK₇, hbd₇⟩ := thermalEnergySum_eps_bound P (ε := (1 / 14) / P.α) (by positivity)
  let ω₀ := max (max (max ω₁ ω₂) (max ω₃ ω₄)) (max ω₅ ω₆)
  have hω₀ : 1 ≤ ω₀ :=
    le_trans hω₁ ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  let K_sq := 2 * (P.ρ * K₁ + (P.J * P.ρ / P.b) * K₂ + (P.μ - P.b ^ 2 / P.ξ) * K₃ +
    (P.J * P.μ / P.b) * K₄ + P.δ * K₅ + K₆ + P.α * K₇)
  have hK_sq : 0 < K_sq := by positivity
  refine ⟨ω₀, Real.sqrt K_sq, hω₀, Real.sqrt_pos.mpr hK_sq, fun ω hω ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun F ↦ ?_
  have hmem := imag_mem_resolventSet_porousComplexGenerator P ω
  let Z : (porousComplexGenerator P).domain :=
    ⟨(porousComplexGenerator P).resolvent ((ω : ℂ) * Complex.I) F,
      LinearPMap.resolvent_mem_domain hmem F⟩
  have hFEq : ((ω : ℂ) * Complex.I) • (Z : ComplexEnergySpace P) -
      porousComplexGenerator P Z = F := LinearPMap.smul_sub_apply_resolvent hmem F
  have hZ_norm : ‖(Z : ComplexEnergySpace P)‖ ^ 2 =
      ‖Z.1.ofLp.re‖ ^ 2 + ‖Z.1.ofLp.im‖ ^ 2 :=
    WithLp.complexification_norm_sq_eq (Z : ComplexEnergySpace P)
  rw [energySpace_norm_sq_eq, energySpace_norm_sq_eq] at hZ_norm
  have h1 := scale_eps_bound P.ρ_pos
    (hbd₁ ω (((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hω) Z)
  have h2 := scale_eps_bound P.Jρ_div_b_pos
    (hbd₂ ω (((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hω) Z)
  have h3 := scale_eps_bound P.μ_sub_b_sq_div_ξ_pos
    (hbd₃ ω (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hω) Z)
  have h4 := scale_eps_bound P.Jμ_div_b_pos
    (hbd₄ ω (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hω) Z)
  have h5s : ‖h10GradL P.l (daePhiL P (Z.1.ofLp.re.u, Z.1.ofLp.re.w))‖ ^ 2 +
      ‖h10GradL P.l (daePhiL P (Z.1.ofLp.im.u, Z.1.ofLp.im.w))‖ ^ 2 ≤
      ((1 / 14) / P.δ) * ‖(Z : ComplexEnergySpace P)‖ ^ 2 + K₅ *
        ‖((ω : ℂ) * Complex.I) • (Z : ComplexEnergySpace P) - porousComplexGenerator P Z‖ ^ 2 := by
    linarith only [hbd₅ ω (((le_max_left _ _).trans (le_max_right _ _)).trans hω) Z,
      sq_nonneg ‖h10ValL P.l (daePhiL P (Z.1.ofLp.re.u, Z.1.ofLp.re.w))‖,
      sq_nonneg ‖h10ValL P.l (daePhiL P (Z.1.ofLp.im.u, Z.1.ofLp.im.w))‖]
  have h5 := scale_eps_bound P.δ_pos h5s
  have h6 := hbd₆ ω (((le_max_right _ _).trans (le_max_right _ _)).trans hω) Z
  have h7s : ‖Z.1.ofLp.re.w‖ ^ 2 + ‖Z.1.ofLp.im.w‖ ^ 2 ≤
      ((1 / 14) / P.α) * ‖(Z : ComplexEnergySpace P)‖ ^ 2 + K₇ *
        ‖((ω : ℂ) * Complex.I) • (Z : ComplexEnergySpace P) - porousComplexGenerator P Z‖ ^ 2 :=
    (w_sq_sum_le_thermalEnergySum P Z).trans (hbd₇ ω Z)
  have h7 := scale_eps_bound P.α_pos h7s
  rw [mul_add] at h1 h4
  dsimp only at h6
  rw [hFEq] at h1 h2 h3 h4 h5 h6 h7
  have hhalf : (1 / 2 : ℝ) * ‖(Z : ComplexEnergySpace P)‖ ^ 2 ≤ (K_sq / 2) * ‖F‖ ^ 2 := by
    dsimp only [K_sq]; linarith only [hZ_norm, h1, h2, h3, h4, h5, h6, h7]
  have hsq_le : ‖(Z : ComplexEnergySpace P)‖ ^ 2 ≤ (Real.sqrt K_sq * ‖F‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hK_sq.le]; linarith only [hhalf]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_le

end Papers.arxiv_2205_04337
