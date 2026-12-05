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

public import Papers.arxiv_2205_04337.ResolventPhiBound

/-!
# Agmon Boundary-Trace Resolvent Bound on the Imaginary Axis

Establishes `resolvent_boundary_eps_bound` for `arXiv:2205.04337v1` (Section 3, Theorem 2) under
standard Lean axioms: controls the Agmon boundary-trace product
`√(agmonTraceSq Φ) * √(agmonTraceSq U)` by balancing `|ω|` against `(|ω| * η)⁻¹` using
`h20Laplacian_eq_of_weakEq1_h20`, `resolvent_omega_mul_u_grad_le`, `resolvent_dissipation_bound`,
and `resolvent_phi_bound`.

## Main declarations

- `Papers.«arxiv-2205.04337».agmonTraceSq`, `agmonTraceSq_nonneg`: 1D Agmon boundary-trace bound.
- `Papers.«arxiv-2205.04337».resolvent_boundary_eps_bound`: high-frequency `ε`-bound on the boundary
  pairing between `U` and `Φ`.

## Source correspondence

- `main.tex:366-371` (`\label{Thm1}`, Agmon trace estimate replacing Lemma 2's boundary step) ->
  `agmonTraceSq`, `resolvent_boundary_eps_bound`

## Formalization notes

See `Lyapunov.lean` and `README.md` regarding the boundary-trace gap in Lemma 2
(`main.tex:415-422`); here the Gearhart–Prüss resolvent bound bypasses the global boundary sign
via Agmon's inequality.
-/

public section
noncomputable section
namespace Papers.arxiv_2205_04337

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-- 1D Agmon boundary-trace quadratic `(2 / l) ‖G_x‖² + 4 ‖G_x‖ ‖G_{xx}‖` on `BeamH20 l`. -/
@[expose] def agmonTraceSq (l : ℝ) (G : BeamH20 l) : ℝ :=
  (2 / l) * ‖h20GradL l G‖ ^ 2 + 4 * ‖h20GradL l G‖ * ‖h20LaplacianL l G‖

/-- Nonnegativity `0 ≤ agmonTraceSq l G` for `0 < l`. -/
theorem agmonTraceSq_nonneg {l : ℝ} (hl : 0 < l) (G : BeamH20 l) :
    0 ≤ agmonTraceSq l G := by
  dsimp only [agmonTraceSq]; positivity

private lemma agmon_u_alg {l om ag ug ulap cv cu cu0 cL nz nf : ℝ}
    (hl : 0 < l) (hom : 0 ≤ om) (hnn_ug : 0 ≤ ug) (hnn_ulap : 0 ≤ ulap)
    (hcv : 0 ≤ cv) (hcu : 0 ≤ cu) (hcu0 : 0 ≤ cu0) (hcL : 0 ≤ cL)
    (hag : ag = (2 / l) * ug ^ 2 + 4 * ug * ulap)
    (hom_ug : om * ug ≤ cv * nz + cu * nf) (hug : ug ≤ cu0 * nz) (hulap : ulap ≤ cL * nz)
    (hnznf : nz * nf ≤ (1 / 2) * (nz ^ 2 + nf ^ 2)) :
    om * ag ≤ ((2 / l) * cu0 + 4 * cL) * (cv + cu / 2) * (nz ^ 2 + nf ^ 2) := by
  have ht1 : (2 / l) * (om * ug) * ug ≤ (2 / l) * cu0 * (cv * nz + cu * nf) * nz := by
    have h1 := mul_le_mul_of_nonneg_left hom_ug (by positivity : 0 ≤ 2 / l)
    have h2 := mul_le_mul h1 hug hnn_ug ((by positivity : 0 ≤ (2 / l) * (om * ug)).trans h1)
    linarith only [h2, show (2 / l) * (cv * nz + cu * nf) * (cu0 * nz) =
      (2 / l) * cu0 * (cv * nz + cu * nf) * nz by ring]
  have ht2 : 4 * (om * ug) * ulap ≤ 4 * cL * (cv * nz + cu * nf) * nz := by
    have h1 := mul_le_mul_of_nonneg_left hom_ug (by norm_num : (0 : ℝ) ≤ 4)
    have h2 := mul_le_mul h1 hulap hnn_ulap ((by positivity : 0 ≤ 4 * (om * ug)).trans h1)
    linarith only [h2, show 4 * (cv * nz + cu * nf) * (cL * nz) =
      4 * cL * (cv * nz + cu * nf) * nz by ring]
  have hcomb : om * ag ≤ ((2 / l) * cu0 + 4 * cL) * (cv * nz ^ 2 + cu * (nz * nf)) := by
    have heq : om * ag = (2 / l) * (om * ug) * ug + 4 * (om * ug) * ulap := by rw [hag]; ring
    linarith only [heq, ht1, ht2, show ((2 / l) * cu0 * (cv * nz + cu * nf) * nz +
        4 * cL * (cv * nz + cu * nf) * nz) =
      ((2 / l) * cu0 + 4 * cL) * (cv * nz ^ 2 + cu * (nz * nf)) by ring]
  have hquad : cv * nz ^ 2 + cu * (nz * nf) ≤ (cv + cu / 2) * (nz ^ 2 + nf ^ 2) := by
    nlinarith only [hnznf, mul_le_mul_of_nonneg_left hnznf hcu, sq_nonneg nf, hcv]
  exact hcomb.trans
    ((mul_le_mul_of_nonneg_left hquad (by positivity : 0 ≤ (2 / l) * cu0 + 4 * cL)).trans_eq
      (by ring))

private lemma agmon_u_single_bound (P : PorousCoefficients) (S : porousGeneratorDomain P)
    {ω nz nf : ℝ} (hS_le : ‖(S : EnergySpace P)‖ ≤ nz)
    (hω_ug : |ω| * ‖h20GradL P.l S.1.u‖ ≤
      (1 / Real.sqrt (P.J * P.μ / P.b)) * nz +
        (1 / Real.sqrt (P.μ - P.b ^ 2 / P.ξ)) * nf)
    (hnznf : nz * nf ≤ (1 / 2) * (nz ^ 2 + nf ^ 2)) :
    let cu0 := 1 / Real.sqrt (P.μ - P.b ^ 2 / P.ξ)
    let cL := (P.ρ / P.μ) * (1 / Real.sqrt (P.J * P.ρ / P.b)) + (P.b / P.μ) * (1 / Real.sqrt P.δ)
    let cv := 1 / Real.sqrt (P.J * P.μ / P.b)
    |ω| * agmonTraceSq P.l S.1.u ≤
      ((2 / P.l) * cu0 + 4 * cL) * (cv + cu0 / 2) * (nz ^ 2 + nf ^ 2) := by
  intro cu0 cL cv
  have := P.l_pos; have := P.ρ_pos; have := P.μ_pos; have := P.b_pos; have := P.δ_pos
  have := P.Jρ_div_b_pos; have := P.Jμ_div_b_pos; have := P.μ_sub_b_sq_div_ξ_pos
  obtain ⟨-, -, hSz, hSu, hSφg, -, -⟩ := energySpace_comp_bounds P S.1
  have hlap_eq := h20Laplacian_eq_of_weakEq1_h20 P S.1.u _ _ (weakEq1_of_domain P S)
  have hlap_le : ‖h20LaplacianL P.l S.1.u‖ ≤ cL * nz := by
    have h1 := (congrArg norm hlap_eq).le.trans (norm_sub_le _ _)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (div_pos P.ρ_pos P.μ_pos).le,
      Real.norm_of_nonneg (div_pos P.b_pos P.μ_pos).le, h10ValL_domainAccelH10] at h1
    have h2 := mul_le_mul_of_nonneg_left
      (hSz.trans (mul_le_mul_of_nonneg_left hS_le (by positivity))) (div_pos P.ρ_pos P.μ_pos).le
    have h3 := mul_le_mul_of_nonneg_left
      (hSφg.trans (mul_le_mul_of_nonneg_left hS_le (by positivity))) (div_pos P.b_pos P.μ_pos).le
    linarith only [h1, h2, h3, show cL * nz =
      (P.ρ / P.μ) * ((1 / Real.sqrt (P.J * P.ρ / P.b)) * nz) +
        (P.b / P.μ) * ((1 / Real.sqrt P.δ) * nz) by dsimp only [cL]; ring]
  exact agmon_u_alg P.l_pos (abs_nonneg ω) (norm_nonneg _) (norm_nonneg _) (by positivity)
    (by positivity) (by positivity) (by positivity) rfl hω_ug
    (hSu.trans (mul_le_mul_of_nonneg_left hS_le (by positivity))) hlap_le hnznf

private lemma agmon_u_bound (P : PorousCoefficients) :
    ∃ C_U : ℝ, 0 < C_U ∧ ∀ (ω : ℝ) (Z : (porousComplexGenerator P).domain),
      let F := ((ω : ℂ) * Complex.I) • (Z : ComplexEnergySpace P) - porousComplexGenerator P Z
      let X : porousGeneratorDomain P :=
        ⟨Z.1.ofLp.re, ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).1⟩
      let Y : porousGeneratorDomain P :=
        ⟨Z.1.ofLp.im, ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).2⟩
      |ω| * (agmonTraceSq P.l X.1.u + agmonTraceSq P.l Y.1.u) ≤
        C_U * (‖(Z : ComplexEnergySpace P)‖ ^ 2 + ‖F‖ ^ 2) := by
  have := P.l_pos; have := P.ρ_pos; have := P.μ_pos; have := P.b_pos; have := P.δ_pos
  have := P.Jρ_div_b_pos; have := P.Jμ_div_b_pos; have := P.μ_sub_b_sq_div_ξ_pos
  let cu0 := 1 / Real.sqrt (P.μ - P.b ^ 2 / P.ξ)
  let cL := (P.ρ / P.μ) * (1 / Real.sqrt (P.J * P.ρ / P.b)) + (P.b / P.μ) * (1 / Real.sqrt P.δ)
  let cv := 1 / Real.sqrt (P.J * P.μ / P.b)
  let C1 := ((2 / P.l) * cu0 + 4 * cL) * (cv + cu0 / 2)
  refine ⟨2 * C1 + 1, by positivity, fun ω Z ↦ ?_⟩
  intro F X Y
  obtain ⟨-, -, hXZ, hYZ, -, -⟩ := complexEnergy_norm_parts Z F
  obtain ⟨hωX, hωY⟩ := resolvent_omega_mul_u_grad_le P ω Z
  have hnznf : ‖(Z : ComplexEnergySpace P)‖ * ‖F‖ ≤
      (1 / 2) * (‖(Z : ComplexEnergySpace P)‖ ^ 2 + ‖F‖ ^ 2) := by
    nlinarith only [sq_nonneg (‖(Z : ComplexEnergySpace P)‖ - ‖F‖)]
  have bX := agmon_u_single_bound P X hXZ hωX hnznf
  have bY := agmon_u_single_bound P Y hYZ hωY hnznf
  have hle : |ω| * (agmonTraceSq P.l X.1.u + agmonTraceSq P.l Y.1.u) ≤
      2 * C1 * (‖(Z : ComplexEnergySpace P)‖ ^ 2 + ‖F‖ ^ 2) := by
    dsimp only [C1, cu0, cL, cv] at bX bY ⊢; linarith only [bX, bY, show |ω| *
      (agmonTraceSq P.l X.1.u + agmonTraceSq P.l Y.1.u) =
      |ω| * agmonTraceSq P.l X.1.u + |ω| * agmonTraceSq P.l Y.1.u by ring]
  exact hle.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (by positivity))

private lemma agmon_phi_single_bound (P : PorousCoefficients) {ω : ℝ} (hω : 1 ≤ |ω|)
    (Z : (porousComplexGenerator P).domain) (S : porousGeneratorDomain P) (Φ : BeamH20 P.l)
    (hΦ_to : h20ToH10L P.l Φ = daePhiL P (S.1.u, S.1.w))
    (hΦ_lap : h20LaplacianL P.l Φ = P.δ⁻¹ • (-P.J • h10GradL P.l (domainAccelH10 P S) +
      P.b • h20GradL P.l S.1.u + P.ξ • h10ValL P.l (daePhiL P (S.1.u, S.1.w)) +
      P.d • h20GradL P.l (domainTempH20 P S)))
    (hS_le : ‖(S : EnergySpace P)‖ ≤ ‖(Z : ComplexEnergySpace P)‖)
    (hW_sq : ‖h20GradL P.l (domainTempH20 P S)‖ ^ 2 ≤ thermalEnergySum P Z)
    (hz_bd : ‖h10GradL P.l (domainAccelH10 P S)‖ ≤
      (1 / Real.sqrt (P.J * P.μ / P.b)) * |ω| *
        (‖(Z : ComplexEnergySpace P)‖ +
          ‖((ω : ℂ) * Complex.I) • (Z : ComplexEnergySpace P) - porousComplexGenerator P Z‖)) :
    let F := ((ω : ℂ) * Complex.I) • (Z : ComplexEnergySpace P) - porousComplexGenerator P Z
    let cvg := 1 / Real.sqrt (P.J * P.μ / P.b); let cu := 1 / Real.sqrt (P.μ - P.b ^ 2 / P.ξ)
    let cφv := P.l / Real.sqrt P.δ; let cw := Real.sqrt ((1 / 2) * (min P.κ P.k)⁻¹)
    let C_Φ := P.δ⁻¹ * (P.J * cvg + P.b * cu + P.ξ * cφv + P.d * cw)
    ∀ η > 0, (|ω| * η)⁻¹ * agmonTraceSq P.l Φ ≤
      (2 / (P.l * η)) * ‖h10GradL P.l (daePhiL P (S.1.u, S.1.w))‖ ^ 2 +
        (4 * C_Φ / η) * ‖h10GradL P.l (daePhiL P (S.1.u, S.1.w))‖ *
          (‖(Z : ComplexEnergySpace P)‖ + ‖F‖) := by
  intro F cvg cu cφv cw C_Φ η hη
  have := P.l_pos; have := P.δ_pos; have := P.J_pos; have := P.b_pos; have := P.ξ_pos
  have := P.d_pos; have := P.Jμ_div_b_pos; have := P.μ_sub_b_sq_div_ξ_pos
  have hmin : 0 < min P.κ P.k := lt_min P.κ_pos P.k_pos
  have hω_pos : 0 < |ω| := lt_of_lt_of_le zero_lt_one hω
  set nz := ‖(Z : ComplexEnergySpace P)‖; set nf := ‖F‖
  obtain ⟨-, -, -, hSu, -, hSφv, -⟩ := energySpace_comp_bounds P S.1
  have hW_bd : ‖h20GradL P.l (domainTempH20 P S)‖ ≤ cw * (nz + nf) := by
    have hdis := resolvent_dissipation_bound P ω Z
    have hnfz : nf * nz ≤ (1 / 2) * (nz + nf) ^ 2 := by
      nlinarith only [sq_nonneg nz, sq_nonneg nf, sq_nonneg (nz - nf)]
    have hsq : ‖h20GradL P.l (domainTempH20 P S)‖ ^ 2 ≤ (cw * (nz + nf)) ^ 2 := by
      have h1 := (hW_sq.trans hdis).trans
        (mul_le_mul_of_nonneg_left hnfz (inv_nonneg.mpr hmin.le))
      refine h1.trans_eq ?_; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hU_bd : ‖h20GradL P.l S.1.u‖ ≤ cu * |ω| * (nz + nf) :=
    (hSu.trans (mul_le_mul_of_nonneg_left (hS_le.trans (le_add_of_nonneg_right (norm_nonneg F)))
      (by positivity))).trans ((le_mul_of_one_le_right (by positivity) hω).trans_eq (by ring))
  have hφ_bd : ‖h10ValL P.l (daePhiL P (S.1.u, S.1.w))‖ ≤ cφv * |ω| * (nz + nf) :=
    (hSφv.trans (mul_le_mul_of_nonneg_left (hS_le.trans (le_add_of_nonneg_right (norm_nonneg F)))
      (by positivity))).trans ((le_mul_of_one_le_right (by positivity) hω).trans_eq (by ring))
  have hW_bd' : ‖h20GradL P.l (domainTempH20 P S)‖ ≤ cw * |ω| * (nz + nf) :=
    hW_bd.trans ((le_mul_of_one_le_right (by positivity) hω).trans_eq (by ring))
  have hlap_bd : ‖h20LaplacianL P.l Φ‖ ≤ C_Φ * |ω| * (nz + nf) := by
    have h1 := (congrArg norm hΦ_lap).le
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr P.δ_pos.le)] at h1
    have hA : ‖-P.J • h10GradL P.l (domainAccelH10 P S)‖ ≤ P.J * (cvg * |ω| * (nz + nf)) := by
      rw [neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg P.J_pos.le]
      exact mul_le_mul_of_nonneg_left hz_bd P.J_pos.le
    have hB : ‖P.b • h20GradL P.l S.1.u‖ ≤ P.b * (cu * |ω| * (nz + nf)) := by
      rw [norm_smul, Real.norm_of_nonneg P.b_pos.le]
      exact mul_le_mul_of_nonneg_left hU_bd P.b_pos.le
    have hC : ‖P.ξ • h10ValL P.l (daePhiL P (S.1.u, S.1.w))‖ ≤ P.ξ * (cφv * |ω| * (nz + nf)) := by
      rw [norm_smul, Real.norm_of_nonneg P.ξ_pos.le]
      exact mul_le_mul_of_nonneg_left hφ_bd P.ξ_pos.le
    have hD : ‖P.d • h20GradL P.l (domainTempH20 P S)‖ ≤ P.d * (cw * |ω| * (nz + nf)) := by
      rw [norm_smul, Real.norm_of_nonneg P.d_pos.le]
      exact mul_le_mul_of_nonneg_left hW_bd' P.d_pos.le
    have htri : ‖-P.J • h10GradL P.l (domainAccelH10 P S) + P.b • h20GradL P.l S.1.u +
        P.ξ • h10ValL P.l (daePhiL P (S.1.u, S.1.w)) + P.d • h20GradL P.l (domainTempH20 P S)‖ ≤
        (P.J * cvg + P.b * cu + P.ξ * cφv + P.d * cw) * |ω| * (nz + nf) := by
      have h12 := (norm_add_le _ _).trans (add_le_add hA hB)
      have h123 := (norm_add_le _ _).trans (add_le_add h12 hC)
      have h1234 := (norm_add_le _ _).trans (add_le_add h123 hD)
      linarith only [h1234]
    exact h1.trans ((mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr P.δ_pos.le)).trans_eq
      (by dsimp only [C_Φ]; ring))
  have hgrad_eq : ‖h20GradL P.l Φ‖ = ‖h10GradL P.l (daePhiL P (S.1.u, S.1.w))‖ := by
    rw [h20GradL_apply, hΦ_to]
  set φg := ‖h10GradL P.l (daePhiL P (S.1.u, S.1.w))‖
  have hag_le : agmonTraceSq P.l Φ ≤ (2 / P.l) * φg ^ 2 + (4 * C_Φ * |ω|) * φg * (nz + nf) := by
    dsimp only [agmonTraceSq]; rw [hgrad_eq]
    have hm := mul_le_mul_of_nonneg_left hlap_bd (by positivity : 0 ≤ 4 * φg)
    linarith only [hm, show 4 * φg * (C_Φ * |ω| * (nz + nf)) =
      (4 * C_Φ * |ω|) * φg * (nz + nf) by ring]
  have hmul := mul_le_mul_of_nonneg_left hag_le (inv_nonneg.mpr (by positivity : 0 ≤ |ω| * η))
  have hc1 : (|ω| * η)⁻¹ * ((2 / P.l) * φg ^ 2) ≤ (2 / (P.l * η)) * φg ^ 2 := by
    have hi : (|ω| * η)⁻¹ ≤ η⁻¹ := inv_anti₀ hη (le_mul_of_one_le_left hη.le hω)
    have hm := mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ (2 / P.l) * φg ^ 2)
    refine hm.trans_eq' (by ring) |>.trans_eq (by ring)
  have hc2 : (|ω| * η)⁻¹ * ((4 * C_Φ * |ω|) * φg * (nz + nf)) = (4 * C_Φ / η) * φg * (nz + nf) := by
    field_simp [hω_pos.ne', hη.ne']
  linarith only [hmul, hc1, hc2, show (|ω| * η)⁻¹ * ((2 / P.l) * φg ^ 2 +
    (4 * C_Φ * |ω|) * φg * (nz + nf)) = (|ω| * η)⁻¹ * ((2 / P.l) * φg ^ 2) +
    (|ω| * η)⁻¹ * ((4 * C_Φ * |ω|) * φg * (nz + nf)) by ring]

private lemma bdr_young_alg {cbdr om η A1 A2 B1 B2 a1 a2 p1 p2 CU nz nf ε : ℝ}
    (hcbdr : 0 < cbdr) (hom : 0 < om) (hη : 0 < η) (hε : 0 < ε)
    (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2)
    (hAg1 : (om * η)⁻¹ * A1 ≤ a1 * p1 ^ 2 + a2 * p1 * (nz + nf))
    (hAg2 : (om * η)⁻¹ * A2 ≤ a1 * p2 ^ 2 + a2 * p2 * (nz + nf))
    (hBU : om * (B1 + B2) ≤ CU * (nz ^ 2 + nf ^ 2))
    (hη_eq : (cbdr / 2) * η * CU = ε / 4)
    (hy_prod : (nz + nf) * ((cbdr / 2) * a2 * (p1 + p2)) ≤
      (ε / 8) * (nz + nf) ^ 2 + (1 / (4 * (ε / 8))) * ((cbdr / 2) * a2 * (p1 + p2)) ^ 2) :
    let K_phi := (cbdr / 2) * a1 + 2 * (1 / (4 * (ε / 8))) * ((cbdr / 2) * a2) ^ 2
    cbdr * (Real.sqrt A1 * Real.sqrt B1 + Real.sqrt A2 * Real.sqrt B2) ≤
      (ε / 2) * nz ^ 2 + (ε / 2) * nf ^ 2 + K_phi * (p1 ^ 2 + p2 ^ 2) := by
  intro K_phi
  have homη : 0 < om * η := mul_pos hom hη
  have hsplit (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
      Real.sqrt A * Real.sqrt B ≤ (1 / 2) * ((om * η)⁻¹ * A) + (1 / 2) * ((om * η) * B) := by
    have heq : Real.sqrt A * Real.sqrt B =
        Real.sqrt ((om * η)⁻¹ * A) * Real.sqrt ((om * η) * B) := by
      rw [Real.sqrt_mul (inv_nonneg.mpr homη.le), Real.sqrt_mul homη.le]
      have hcan : Real.sqrt (om * η)⁻¹ * Real.sqrt (om * η) = 1 := by
        rw [← Real.sqrt_mul (inv_nonneg.mpr homη.le), inv_mul_cancel₀ homη.ne', Real.sqrt_one]
      calc Real.sqrt A * Real.sqrt B = 1 * (Real.sqrt A * Real.sqrt B) := (one_mul _).symm
        _ = (Real.sqrt (om * η)⁻¹ * Real.sqrt (om * η)) * (Real.sqrt A * Real.sqrt B) := by
            rw [hcan]
        _ = (Real.sqrt (om * η)⁻¹ * Real.sqrt A) * (Real.sqrt (om * η) * Real.sqrt B) := by ring
    rw [heq]
    have hy := young_mul_le (a := Real.sqrt ((om * η)⁻¹ * A))
      (b := Real.sqrt ((om * η) * B)) (by norm_num : (0 : ℝ) < 1 / 2)
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hy
    linarith only [hy]
  have hs1 := hsplit A1 B1 hA1 hB1
  have hs2 := hsplit A2 B2 hA2 hB2
  have hsq_nzf : (ε / 8) * (nz + nf) ^ 2 ≤ (ε / 4) * (nz ^ 2 + nf ^ 2) := by
    have h2 : (nz + nf) ^ 2 ≤ 2 * (nz ^ 2 + nf ^ 2) := by nlinarith only [sq_nonneg (nz - nf)]
    linarith only [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ ε / 8)]
  have hsq_p : (1 / (4 * (ε / 8))) * ((cbdr / 2) * a2 * (p1 + p2)) ^ 2 ≤
      2 * (1 / (4 * (ε / 8))) * ((cbdr / 2) * a2) ^ 2 * (p1 ^ 2 + p2 ^ 2) := by
    have h2 : (p1 + p2) ^ 2 ≤ 2 * (p1 ^ 2 + p2 ^ 2) := by nlinarith only [sq_nonneg (p1 - p2)]
    have hm := mul_le_mul_of_nonneg_left h2
      (by positivity : 0 ≤ 1 / (4 * (ε / 8)) * ((cbdr / 2) * a2) ^ 2)
    linarith only [hm,
      show (1 / (4 * (ε / 8))) * ((cbdr / 2) * a2 * (p1 + p2)) ^ 2 =
        1 / (4 * (ε / 8)) * ((cbdr / 2) * a2) ^ 2 * (p1 + p2) ^ 2 by ring,
      show 2 * (1 / (4 * (ε / 8))) * ((cbdr / 2) * a2) ^ 2 * (p1 ^ 2 + p2 ^ 2) =
        1 / (4 * (ε / 8)) * ((cbdr / 2) * a2) ^ 2 * (2 * (p1 ^ 2 + p2 ^ 2)) by ring]
  have hU_bd : (cbdr / 2) * ((om * η) * (B1 + B2)) ≤ (ε / 4) * (nz ^ 2 + nf ^ 2) := by
    have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBU hη.le)
      (by positivity : 0 ≤ cbdr / 2)
    have h1 : (cbdr / 2) * (η * (om * (B1 + B2))) = (cbdr / 2) * (om * η * (B1 + B2)) := by ring
    have h2 : (cbdr / 2) * (η * (CU * (nz ^ 2 + nf ^ 2))) = (ε / 4) * (nz ^ 2 + nf ^ 2) := by
      rw [← hη_eq]; ring
    linarith only [hm, h1, h2]
  have hA_bd : (cbdr / 2) * ((om * η)⁻¹ * A1 + (om * η)⁻¹ * A2) ≤
      (cbdr / 2) * a1 * (p1 ^ 2 + p2 ^ 2) + (nz + nf) * ((cbdr / 2) * a2 * (p1 + p2)) := by
    have hm := mul_le_mul_of_nonneg_left (add_le_add hAg1 hAg2) (by positivity : 0 ≤ cbdr / 2)
    linarith only [hm, show (cbdr / 2) * ((a1 * p1 ^ 2 + a2 * p1 * (nz + nf)) +
        (a1 * p2 ^ 2 + a2 * p2 * (nz + nf))) =
      (cbdr / 2) * a1 * (p1 ^ 2 + p2 ^ 2) + (nz + nf) * ((cbdr / 2) * a2 * (p1 + p2)) by ring]
  have htop := mul_le_mul_of_nonneg_left (add_le_add hs1 hs2) hcbdr.le
  dsimp only [K_phi]
  calc cbdr * (Real.sqrt A1 * Real.sqrt B1 + Real.sqrt A2 * Real.sqrt B2)
      ≤ cbdr * ((1 / 2) * ((om * η)⁻¹ * A1) + (1 / 2) * ((om * η) * B1) +
          ((1 / 2) * ((om * η)⁻¹ * A2) + (1 / 2) * ((om * η) * B2))) := htop
    _ = (cbdr / 2) * ((om * η)⁻¹ * A1 + (om * η)⁻¹ * A2) +
          (cbdr / 2) * ((om * η) * (B1 + B2)) := by ring
    _ ≤ ((cbdr / 2) * a1 * (p1 ^ 2 + p2 ^ 2) + (nz + nf) * ((cbdr / 2) * a2 * (p1 + p2))) +
          (ε / 4) * (nz ^ 2 + nf ^ 2) := add_le_add hA_bd hU_bd
    _ ≤ ((cbdr / 2) * a1 * (p1 ^ 2 + p2 ^ 2) +
          ((ε / 8) * (nz + nf) ^ 2 + (1 / (4 * (ε / 8))) * ((cbdr / 2) * a2 * (p1 + p2)) ^ 2)) +
          (ε / 4) * (nz ^ 2 + nf ^ 2) :=
        add_le_add (add_le_add le_rfl hy_prod) le_rfl
    _ ≤ ((cbdr / 2) * a1 * (p1 ^ 2 + p2 ^ 2) +
          ((ε / 4) * (nz ^ 2 + nf ^ 2) +
            2 * (1 / (4 * (ε / 8))) * ((cbdr / 2) * a2) ^ 2 * (p1 ^ 2 + p2 ^ 2))) +
          (ε / 4) * (nz ^ 2 + nf ^ 2) :=
        add_le_add (add_le_add le_rfl (add_le_add hsq_nzf hsq_p)) le_rfl
    _ = (ε / 2) * nz ^ 2 + (ε / 2) * nf ^ 2 +
          ((cbdr / 2) * a1 + 2 * (1 / (4 * (ε / 8))) * ((cbdr / 2) * a2) ^ 2) *
            (p1 ^ 2 + p2 ^ 2) := by ring

/-- High-frequency `ε`-bound on the Agmon boundary trace product for `U` and `Φ`. -/
theorem resolvent_boundary_eps_bound (P : PorousCoefficients) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ω₀ K : ℝ), 1 ≤ ω₀ ∧ 0 < K ∧ ∀ ω : ℝ, ω₀ ≤ |ω| →
      ∀ (Z : (porousComplexGenerator P).domain) (ΦR ΦI : BeamH20 P.l),
      let F := ((ω : ℂ) * Complex.I) • (Z : ComplexEnergySpace P) - porousComplexGenerator P Z
      let X : porousGeneratorDomain P :=
        ⟨Z.1.ofLp.re, ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).1⟩
      let Y : porousGeneratorDomain P :=
        ⟨Z.1.ofLp.im, ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).2⟩
      h20ToH10L P.l ΦR = daePhiL P (X.1.u, X.1.w) →
      h20ToH10L P.l ΦI = daePhiL P (Y.1.u, Y.1.w) →
      h20LaplacianL P.l ΦR = P.δ⁻¹ • (-P.J • h10GradL P.l (domainAccelH10 P X) +
        P.b • h20GradL P.l X.1.u + P.ξ • h10ValL P.l (daePhiL P (X.1.u, X.1.w)) +
        P.d • h20GradL P.l (domainTempH20 P X)) →
      h20LaplacianL P.l ΦI = P.δ⁻¹ • (-P.J • h10GradL P.l (domainAccelH10 P Y) +
        P.b • h20GradL P.l Y.1.u + P.ξ • h10ValL P.l (daePhiL P (Y.1.u, Y.1.w)) +
        P.d • h20GradL P.l (domainTempH20 P Y)) →
      (P.δ * P.b / Real.sqrt P.ξ) *
        (Real.sqrt (agmonTraceSq P.l ΦR) * Real.sqrt (agmonTraceSq P.l X.1.u) +
          Real.sqrt (agmonTraceSq P.l ΦI) * Real.sqrt (agmonTraceSq P.l Y.1.u)) ≤
        ε * ‖(Z : ComplexEnergySpace P)‖ ^ 2 + K * ‖F‖ ^ 2 := by
  have := P.l_pos; have := P.δ_pos; have := P.b_pos; have := P.sqrt_ξ_pos; have := P.J_pos
  have := P.ξ_pos; have := P.d_pos; have := P.Jμ_div_b_pos; have := P.μ_sub_b_sq_div_ξ_pos
  have hmin : 0 < min P.κ P.k := lt_min P.κ_pos P.k_pos
  let cbdr := P.δ * P.b / Real.sqrt P.ξ
  have hcbdr : 0 < cbdr := by positivity
  obtain ⟨CU, hCU, hbdU_ag⟩ := agmon_u_bound P
  let η := (ε / 4) / ((cbdr / 2) * CU)
  have hη : 0 < η := by positivity
  let cvg := 1 / Real.sqrt (P.J * P.μ / P.b); let cu := 1 / Real.sqrt (P.μ - P.b ^ 2 / P.ξ)
  let cφv := P.l / Real.sqrt P.δ; let cw := Real.sqrt ((1 / 2) * (min P.κ P.k)⁻¹)
  let C_Φ := P.δ⁻¹ * (P.J * cvg + P.b * cu + P.ξ * cφv + P.d * cw)
  let a1 := 2 / (P.l * η); let a2 := 4 * C_Φ / η
  let K_phi := (cbdr / 2) * a1 + 2 * (1 / (4 * (ε / 8))) * ((cbdr / 2) * a2) ^ 2 + 1
  have hKphi : 0 < K_phi := by positivity
  obtain ⟨ω₀, Kφ, hω₀, hKφ, hbdφ⟩ := resolvent_phi_bound P (ε := (ε / 2) / K_phi) (by positivity)
  refine ⟨ω₀, ε / 2 + K_phi * Kφ, hω₀, by positivity, fun ω hω Z ΦR ΦI ↦ ?_⟩
  intro F X Y hΦR hΦI hΦRl hΦIl
  have hω1 : 1 ≤ |ω| := hω₀.trans hω
  obtain ⟨-, -, hXZ, hYZ, hFre, hFim⟩ := complexEnergy_norm_parts Z F
  obtain ⟨-, hXvg, -, -, -, -, -⟩ := energySpace_comp_bounds P X.1
  obtain ⟨-, hYvg, -, -, -, -, -⟩ := energySpace_comp_bounds P Y.1
  obtain ⟨-, hFre_vg, -, -, -, -, -⟩ := energySpace_comp_bounds P F.ofLp.re
  obtain ⟨-, hFim_vg, -, -, -, -, -⟩ := energySpace_comp_bounds P F.ofLp.im
  obtain ⟨-, ⟨hzX, hzY⟩, -⟩ := resolvent_kinematics P ω Z
  have hzX_bd : ‖h10GradL P.l (domainAccelH10 P X)‖ ≤
      cvg * |ω| * (‖(Z : ComplexEnergySpace P)‖ + ‖F‖) := by
    have h1 : ‖h10GradL P.l (domainAccelH10 P X)‖ ≤
        |ω| * ‖h10GradL P.l Y.1.v‖ + ‖h10GradL P.l F.ofLp.re.v‖ := by
      rw [hzX, map_sub, map_smul]
      exact (norm_sub_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs, abs_neg])
    have h2 := hYvg.trans (mul_le_mul_of_nonneg_left hYZ (by positivity))
    have h3 := (hFre_vg.trans (mul_le_mul_of_nonneg_left hFre (by positivity))).trans
      (le_mul_of_one_le_left (by positivity) hω1)
    linarith only [h1, mul_le_mul_of_nonneg_left h2 (abs_nonneg ω), h3,
      show |ω| * (cvg * ‖(Z : ComplexEnergySpace P)‖) + |ω| * (cvg * ‖F‖) =
        cvg * |ω| * (‖(Z : ComplexEnergySpace P)‖ + ‖F‖) by ring]
  have hzY_bd : ‖h10GradL P.l (domainAccelH10 P Y)‖ ≤
      cvg * |ω| * (‖(Z : ComplexEnergySpace P)‖ + ‖F‖) := by
    have h1 : ‖h10GradL P.l (domainAccelH10 P Y)‖ ≤
        |ω| * ‖h10GradL P.l X.1.v‖ + ‖h10GradL P.l F.ofLp.im.v‖ := by
      rw [hzY, map_sub, map_smul]
      exact (norm_sub_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
    have h2 := hXvg.trans (mul_le_mul_of_nonneg_left hXZ (by positivity))
    have h3 := (hFim_vg.trans (mul_le_mul_of_nonneg_left hFim (by positivity))).trans
      (le_mul_of_one_le_left (by positivity) hω1)
    linarith only [h1, mul_le_mul_of_nonneg_left h2 (abs_nonneg ω), h3,
      show |ω| * (cvg * ‖(Z : ComplexEnergySpace P)‖) + |ω| * (cvg * ‖F‖) =
        cvg * |ω| * (‖(Z : ComplexEnergySpace P)‖ + ‖F‖) by ring]
  obtain ⟨hWX_sq, hWY_sq, -, -⟩ := thermalEnergySum_comp_bounds P Z
  have bΦR := agmon_phi_single_bound P hω1 Z X ΦR hΦR hΦRl hXZ hWX_sq hzX_bd η hη
  have bΦI := agmon_phi_single_bound P hω1 Z Y ΦI hΦI hΦIl hYZ hWY_sq hzY_bd η hη
  have hy := young_mul_le (a := ‖(Z : ComplexEnergySpace P)‖ + ‖F‖)
    (b := (cbdr / 2) * a2 * (‖h10GradL P.l (daePhiL P (X.1.u, X.1.w))‖ +
      ‖h10GradL P.l (daePhiL P (Y.1.u, Y.1.w))‖)) (by positivity : 0 < ε / 8)
  have hmain := bdr_young_alg hcbdr (lt_of_lt_of_le zero_lt_one hω1) hη hε
    (agmonTraceSq_nonneg P.l_pos ΦR) (agmonTraceSq_nonneg P.l_pos ΦI)
    (agmonTraceSq_nonneg P.l_pos X.1.u) (agmonTraceSq_nonneg P.l_pos Y.1.u)
    bΦR bΦI (hbdU_ag ω Z) (by dsimp only [η]; field_simp [hcbdr.ne', hCU.ne']) hy
  have hφ_sub : ‖h10GradL P.l (daePhiL P (X.1.u, X.1.w))‖ ^ 2 +
      ‖h10GradL P.l (daePhiL P (Y.1.u, Y.1.w))‖ ^ 2 ≤
      ((ε / 2) / K_phi) * ‖(Z : ComplexEnergySpace P)‖ ^ 2 + Kφ * ‖F‖ ^ 2 := by
    linarith only [hbdφ ω hω Z, sq_nonneg ‖h10ValL P.l (daePhiL P (X.1.u, X.1.w))‖,
      sq_nonneg ‖h10ValL P.l (daePhiL P (Y.1.u, Y.1.w))‖]
  have hφ_mul : K_phi * (‖h10GradL P.l (daePhiL P (X.1.u, X.1.w))‖ ^ 2 +
      ‖h10GradL P.l (daePhiL P (Y.1.u, Y.1.w))‖ ^ 2) ≤
      (ε / 2) * ‖(Z : ComplexEnergySpace P)‖ ^ 2 + (K_phi * Kφ) * ‖F‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hφ_sub hKphi.le
    have heq : K_phi * (((ε / 2) / K_phi) * ‖(Z : ComplexEnergySpace P)‖ ^ 2 + Kφ * ‖F‖ ^ 2) =
        (ε / 2) * ‖(Z : ComplexEnergySpace P)‖ ^ 2 + (K_phi * Kφ) * ‖F‖ ^ 2 := by
      field_simp [hKphi.ne']
    exact hm.trans_eq heq
  have hK_le : (cbdr / 2) * a1 + 2 * (1 / (4 * (ε / 8))) * ((cbdr / 2) * a2) ^ 2 ≤ K_phi := by
    dsimp only [K_phi]; linarith only
  have hφ_mono := mul_le_mul_of_nonneg_right hK_le (by positivity :
    0 ≤ ‖h10GradL P.l (daePhiL P (X.1.u, X.1.w))‖ ^ 2 +
      ‖h10GradL P.l (daePhiL P (Y.1.u, Y.1.w))‖ ^ 2)
  linarith only [hmain, hφ_mono, hφ_mul]

end Papers.arxiv_2205_04337
