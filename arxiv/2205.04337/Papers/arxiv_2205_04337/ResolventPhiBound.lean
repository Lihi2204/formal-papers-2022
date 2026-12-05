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

public import Papers.arxiv_2205_04337.ResolventKinematics

/-!
# High-Frequency Porosity Resolvent Bound on the Imaginary Axis

Establishes `resolvent_phi_bound` for `arXiv:2205.04337v1` (Section 3, Theorem 2) under standard
Lean axioms by combining `(E2, φ)` and `(J / d) (E3, v)` to cancel the frequency-amplified
`O(|ω|)` cross-terms and obtain `ε ‖Z‖² + K ‖(i ω - A_ℂ) Z‖²` control of `‖φ_x‖² + ‖φ‖²`.

## Main declarations

- `Papers.«arxiv-2205.04337».resolvent_phi_bound`: uniform high-frequency `ε`-bound on the
  porosity component along `(i ω - A_ℂ) Z = F`.

## Source correspondence

- `main.tex:366-371` (`\label{Thm1}`, Section 3 resolvent estimate step for `φ`) ->
  `resolvent_phi_bound`

## Formalization notes

None for the imaginary-axis resolvent estimate; see `Lyapunov.lean` and `README.md` for the
boundary-trace term in Lemma 2.
-/

public section
noncomputable section
namespace Papers.arxiv_2205_04337

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private lemma beamL2_inner_smul_sub_left {l : ℝ} (c : ℝ) (x y z : BeamL2 l) :
    ⟪c • x - y, z⟫_ℝ = c * ⟪x, z⟫_ℝ - ⟪y, z⟫_ℝ := by
  rw [inner_sub_left, real_inner_smul_left]

private lemma hz_eq_alg {ω a b c d : ℝ} :
    (-ω) * a - b + (ω * c - d) = -ω * a + ω * c - (b + d) := by ring

private lemma wt_combine_alg {a b ω x y c d e f : ℝ}
    (ha : a = (-ω) * x - b) (hox : ω * x = c)
    (he : e = ω * y - d) (hoy : (-ω) * y = f) :
    a + e = -c - f - b - d := by linarith only [ha, hox, he, hoy]

private lemma phi_id_algebra {J δ b ξ d α κ k ω zφR zφI gφR2 gφI2 uφR uφI vφR2 vφI2
    WφR WφI zFR zFI φFRv φFIv wtX wtY WvR WvI XvφI YvφR wvR wvI YzI XzR FRw FIw : ℝ}
    (hd : d ≠ 0)
    (he2R : J * zφR + δ * gφR2 + b * uφR + ξ * vφR2 + d * WφR = 0)
    (he2I : J * zφI + δ * gφI2 + b * uφI + ξ * vφI2 + d * WφI = 0)
    (he3X : α * wtX + κ * WvR + d * ((-ω) * XvφI - φFRv) + k * wvR = 0)
    (he3Y : α * wtY + κ * WvI + d * (ω * YvφR - φFIv) + k * wvI = 0)
    (hhz : zφR + zφI = -ω * YvφR + ω * XvφI - (zFR + zFI))
    (hhwt : wtX + wtY = -YzI - XzR - FRw - FIw) :
    δ * (gφR2 + gφI2) + ξ * (vφR2 + vφI2) =
      -b * (uφR + uφI) - d * (WφR + WφI) + J * (zFR + zFI) + J * (φFRv + φFIv) +
        (J * α / d) * (YzI + XzR + FRw + FIw) - (J * κ / d) * (WvR + WvI) -
        (J * k / d) * (wvR + wvI) := by
  have hs := congrArg ((J / d) * ·) (congrArg₂ (· + ·) he3X he3Y)
  rw [add_zero, mul_zero] at hs
  have hc1 : (J / d) * ((α * wtX + κ * WvR + d * ((-ω) * XvφI - φFRv) + k * wvR) +
      (α * wtY + κ * WvI + d * (ω * YvφR - φFIv) + k * wvI)) =
      (J * α / d) * (wtX + wtY) + (J * κ / d) * (WvR + WvI) +
      J * (-ω * XvφI + ω * YvφR - (φFRv + φFIv)) + (J * k / d) * (wvR + wvI) := by
    field_simp [hd]; ring
  rw [hc1, hhwt] at hs
  linear_combination he2R + he2I + hs - J * hhz

private lemma e3_elim_alg {α wt κ Wv1 Wv2 d orig targ k wv1 wv2 : ℝ}
    (h : α * wt + κ * Wv1 + d * orig + k * wv1 = 0)
    (h1 : Wv1 = Wv2) (h2 : orig = targ) (h3 : wv1 = wv2) :
    α * wt + κ * Wv2 + d * targ + k * wv2 = 0 := h1 ▸ h2 ▸ h3 ▸ h

private lemma e2_elim_alg {J zφ δ g1 g2 b u1 u2 ξ v1 v2 d w1 w2 : ℝ}
    (h : J * zφ + δ * g1 + b * u1 + ξ * v1 + d * w1 = 0)
    (hg : g1 = g2) (hu : u1 = u2) (hv : v1 = v2) (hw : w1 = w2) :
    J * zφ + δ * g2 + b * u2 + ξ * v2 + d * w2 = 0 := hg ▸ hu ▸ hv ▸ hw ▸ h

private lemma resolvent_phi_id_aux (P : PorousCoefficients) (ω : ℝ)
    (X Y : porousGeneratorDomain P) (FR FI : EnergySpace P)
    (hVX : domainVelH20 P X = (-ω) • Y.1.u - FR.u)
    (hVY : domainVelH20 P Y = ω • X.1.u - FI.u)
    (hzX : domainAccelH10 P X = (-ω) • Y.1.v - FR.v)
    (hzY : domainAccelH10 P Y = ω • X.1.v - FI.v)
    (hwtX : domainTempRate P X = (-ω) • Y.1.w - FR.w)
    (hwtY : domainTempRate P Y = ω • X.1.w - FI.w) :
    let φR := daePhiL P (X.1.u, X.1.w); let φI := daePhiL P (Y.1.u, Y.1.w)
    let φFR := daePhiL P (FR.u, FR.w); let φFI := daePhiL P (FI.u, FI.w)
    let zR := domainAccelH10 P X; let zI := domainAccelH10 P Y
    let WR := domainTempH20 P X; let WI := domainTempH20 P Y
    P.δ * (‖h10GradL P.l φR‖ ^ 2 + ‖h10GradL P.l φI‖ ^ 2) +
      P.ξ * (‖h10ValL P.l φR‖ ^ 2 + ‖h10ValL P.l φI‖ ^ 2) =
      -P.b * (⟪h20GradL P.l X.1.u, h10ValL P.l φR⟫_ℝ +
          ⟪h20GradL P.l Y.1.u, h10ValL P.l φI⟫_ℝ) -
        P.d * (⟪h20GradL P.l WR, h10ValL P.l φR⟫_ℝ +
          ⟪h20GradL P.l WI, h10ValL P.l φI⟫_ℝ) +
        P.J * (⟪h10ValL P.l FR.v, h10GradL P.l φR⟫_ℝ +
          ⟪h10ValL P.l FI.v, h10GradL P.l φI⟫_ℝ) +
        P.J * (⟪h10GradL P.l φFR, h10ValL P.l X.1.v⟫_ℝ +
          ⟪h10GradL P.l φFI, h10ValL P.l Y.1.v⟫_ℝ) +
        (P.J * P.α / P.d) * (⟪Y.1.w, h10ValL P.l zI + h10ValL P.l FI.v⟫_ℝ +
          ⟪X.1.w, h10ValL P.l zR + h10ValL P.l FR.v⟫_ℝ +
          ⟪FR.w, h10ValL P.l X.1.v⟫_ℝ + ⟪FI.w, h10ValL P.l Y.1.v⟫_ℝ) -
        (P.J * P.κ / P.d) * (⟪h20GradL P.l WR, h10GradL P.l X.1.v⟫_ℝ +
          ⟪h20GradL P.l WI, h10GradL P.l Y.1.v⟫_ℝ) -
        (P.J * P.k / P.d) * (⟪X.1.w, h10ValL P.l X.1.v⟫_ℝ +
          ⟪Y.1.w, h10ValL P.l Y.1.v⟫_ℝ) := by
  intro φR φI φFR φFI zR zI WR WI
  have hφtR : daePhiL P (domainVelH20 P X, domainTempRate P X) = (-ω) • φI - φFR := by
    have hp : (domainVelH20 P X, domainTempRate P X) = (-ω) • (Y.1.u, Y.1.w) - (FR.u, FR.w) :=
      Prod.ext hVX hwtX
    rw [hp, map_sub, map_smul]
  have hφtI : daePhiL P (domainVelH20 P Y, domainTempRate P Y) = ω • φR - φFI := by
    have hp : (domainVelH20 P Y, domainTempRate P Y) = ω • (X.1.u, X.1.w) - (FI.u, FI.w) :=
      Prod.ext hVY hwtY
    rw [hp, map_sub, map_smul]
  have hz_eq : ⟪h10ValL P.l zR, h10GradL P.l φR⟫_ℝ + ⟪h10ValL P.l zI, h10GradL P.l φI⟫_ℝ =
      -ω * ⟪h10ValL P.l Y.1.v, h10GradL P.l φR⟫_ℝ +
        ω * ⟪h10ValL P.l X.1.v, h10GradL P.l φI⟫_ℝ -
        (⟪h10ValL P.l FR.v, h10GradL P.l φR⟫_ℝ + ⟪h10ValL P.l FI.v, h10GradL P.l φI⟫_ℝ) := by
    have h1 : h10ValL P.l zR = (-ω) • h10ValL P.l Y.1.v - h10ValL P.l FR.v := by
      dsimp only [zR]; rw [hzX, map_sub, map_smul]
    have h2 : h10ValL P.l zI = ω • h10ValL P.l X.1.v - h10ValL P.l FI.v := by
      dsimp only [zI]; rw [hzY, map_sub, map_smul]
    rw [h1, h2, beamL2_inner_smul_sub_left, beamL2_inner_smul_sub_left]
    exact hz_eq_alg
  have hvX : ω • h10ValL P.l X.1.v = h10ValL P.l zI + h10ValL P.l FI.v := by
    have h := congrArg (h10ValL P.l) hzY; rw [map_sub, map_smul] at h
    exact eq_add_of_sub_eq h.symm
  have hvY : (-ω) • h10ValL P.l Y.1.v = h10ValL P.l zR + h10ValL P.l FR.v := by
    have h := congrArg (h10ValL P.l) hzX; rw [map_sub, map_smul] at h
    exact eq_add_of_sub_eq h.symm
  have hvX_in : ω * ⟪Y.1.w, h10ValL P.l X.1.v⟫_ℝ =
      ⟪Y.1.w, h10ValL P.l zI + h10ValL P.l FI.v⟫_ℝ := by
    have h := congrArg (⟪Y.1.w, ·⟫_ℝ) hvX; rwa [inner_smul_right] at h
  have hvY_in : (-ω) * ⟪X.1.w, h10ValL P.l Y.1.v⟫_ℝ =
      ⟪X.1.w, h10ValL P.l zR + h10ValL P.l FR.v⟫_ℝ := by
    have h := congrArg (⟪X.1.w, ·⟫_ℝ) hvY; rwa [inner_smul_right] at h
  have hx1_raw : ⟪domainTempRate P X, h10ValL P.l X.1.v⟫_ℝ =
      (-ω) * ⟪Y.1.w, h10ValL P.l X.1.v⟫_ℝ - ⟪FR.w, h10ValL P.l X.1.v⟫_ℝ := by
    rw [hwtX]; exact beamL2_inner_smul_sub_left (-ω) Y.1.w FR.w (h10ValL P.l X.1.v)
  have hy1_raw : ⟪domainTempRate P Y, h10ValL P.l Y.1.v⟫_ℝ =
      ω * ⟪X.1.w, h10ValL P.l Y.1.v⟫_ℝ - ⟪FI.w, h10ValL P.l Y.1.v⟫_ℝ := by
    rw [hwtY]; exact beamL2_inner_smul_sub_left ω X.1.w FI.w (h10ValL P.l Y.1.v)
  have hwt_eq : ⟪domainTempRate P X, h10ValL P.l X.1.v⟫_ℝ +
      ⟪domainTempRate P Y, h10ValL P.l Y.1.v⟫_ℝ =
      -⟪Y.1.w, h10ValL P.l zI + h10ValL P.l FI.v⟫_ℝ -
        ⟪X.1.w, h10ValL P.l zR + h10ValL P.l FR.v⟫_ℝ -
        ⟪FR.w, h10ValL P.l X.1.v⟫_ℝ - ⟪FI.w, h10ValL P.l Y.1.v⟫_ℝ :=
    wt_combine_alg hx1_raw hvX_in hy1_raw hvY_in
  have e3X := e3_elim_alg (weakEq3_of_domain P X X.1.v)
    (by rw [← h20GradL_apply (domainTempH20 P X)])
    (by rw [hφtR, map_sub, map_smul, beamL2_inner_smul_sub_left,
      real_inner_comm (h10ValL P.l X.1.v) (h10GradL P.l φI)])
    (by rw [← h20ValL_apply (domainTempH20 P X), h20ValL_domainTempH20 P X])
  have e3Y := e3_elim_alg (weakEq3_of_domain P Y Y.1.v)
    (by rw [← h20GradL_apply (domainTempH20 P Y)])
    (by rw [hφtI, map_sub, map_smul, beamL2_inner_smul_sub_left,
      real_inner_comm (h10ValL P.l Y.1.v) (h10GradL P.l φR)])
    (by rw [← h20ValL_apply (domainTempH20 P Y), h20ValL_domainTempH20 P Y])
  have e2R := e2_elim_alg (weakEq2_of_domain P X φR)
    (real_inner_self_eq_norm_sq _) (by rw [← h20GradL_apply X.1.u])
    (real_inner_self_eq_norm_sq _) (by rw [← h20GradL_apply (domainTempH20 P X)])
  have e2I := e2_elim_alg (weakEq2_of_domain P Y φI)
    (real_inner_self_eq_norm_sq _) (by rw [← h20GradL_apply Y.1.u])
    (real_inner_self_eq_norm_sq _) (by rw [← h20GradL_apply (domainTempH20 P Y)])
  exact phi_id_algebra P.d_pos.ne' e2R e2I e3X e3Y hz_eq hwt_eq

private lemma abs_inner_le_mul {l a b : ℝ} (x y : BeamL2 l)
    (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) : |⟪x, y⟫_ℝ| ≤ a * b :=
  (abs_real_inner_le_norm x y).trans
    (mul_le_mul hx hy (norm_nonneg _) (le_trans (norm_nonneg _) hx))

private lemma mul_add_le_of_abs {c x y a b : ℝ} (hc : 0 ≤ c) (hx : |x| ≤ a) (hy : |y| ≤ b) :
    c * (x + y) ≤ c * a + c * b := by
  have h := add_le_add ((le_abs_self x).trans hx) ((le_abs_self y).trans hy)
  exact (mul_le_mul_of_nonneg_left h hc).trans_eq (mul_add c a b)

private lemma neg_mul_add_le_of_abs {c x y a b : ℝ} (hc : 0 ≤ c) (hx : |x| ≤ a) (hy : |y| ≤ b) :
    -c * (x + y) ≤ c * a + c * b := by
  have h := add_le_add ((neg_le_abs x).trans hx) ((neg_le_abs y).trans hy)
  linarith only [mul_le_mul_of_nonneg_left h hc]

private lemma phi_id_split_alg {b u d w J z f Ja yz xz fr fi Jk v Jkk ww : ℝ} :
    -b * u - d * w + J * z + J * f + Ja * (yz + xz + fr + fi) - Jk * v - Jkk * ww =
      (-b * u) + (-d * w + Ja * (yz + xz) - Jk * v - Jkk * ww) +
        (J * z + J * f + Ja * (fr + fi)) := by
  ring

private lemma b_term_young_alg {b_term M_b nz x y ηb εu Ku nf : ℝ}
    (hηb : 0 < ηb)
    (hb : b_term ≤ (M_b / 2) * (x + y) * nz)
    (hy : nz * ((M_b / 2) * (x + y)) ≤ ηb * nz ^ 2 + (1 / (4 * ηb)) * ((M_b / 2) * (x + y)) ^ 2)
    (hxy : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2))
    (hu : x ^ 2 + y ^ 2 ≤ εu * nz ^ 2 + Ku * nf ^ 2)
    (hS_nn : 0 ≤ εu * nz ^ 2 + Ku * nf ^ 2) :
    b_term ≤ ηb * nz ^ 2 + (M_b ^ 2 / (4 * ηb)) * (εu * nz ^ 2 + Ku * nf ^ 2) := by
  have hsq2 : ((M_b / 2) * (x + y)) ^ 2 ≤ (M_b ^ 2 / 2) * (εu * nz ^ 2 + Ku * nf ^ 2) := by
    have hm := mul_le_mul_of_nonneg_left (hxy.trans (mul_le_mul_of_nonneg_left hu zero_le_two))
      (by positivity : 0 ≤ M_b ^ 2 / 4)
    linarith only [hm, show ((M_b / 2) * (x + y)) ^ 2 = (M_b ^ 2 / 4) * (x + y) ^ 2 by ring,
      show (M_b ^ 2 / 4) * (2 * (εu * nz ^ 2 + Ku * nf ^ 2)) =
        (M_b ^ 2 / 2) * (εu * nz ^ 2 + Ku * nf ^ 2) by ring]
  have h4η := mul_le_mul_of_nonneg_left hsq2 (by positivity : 0 ≤ 1 / (4 * ηb))
  have hm2 : M_b ^ 2 / (8 * ηb) ≤ M_b ^ 2 / (4 * ηb) := by gcongr; norm_num
  have hmul2 := mul_le_mul_of_nonneg_right hm2 hS_nn
  linarith only [hb, hy, h4η, hmul2,
    show (M_b / 2) * (x + y) * nz = nz * ((M_b / 2) * (x + y)) by ring,
    show (1 / (4 * ηb)) * ((M_b ^ 2 / 2) * (εu * nz ^ 2 + Ku * nf ^ 2)) =
      (M_b ^ 2 / (8 * ηb)) * (εu * nz ^ 2 + Ku * nf ^ 2) by ring]

private lemma resolvent_phi_b_term_le (P : PorousCoefficients) {ω : ℝ}
    (Z : (porousComplexGenerator P).domain) (X Y : porousGeneratorDomain P)
    (F : ComplexEnergySpace P)
    (hX : X = ⟨Z.1.ofLp.re, ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).1⟩)
    (hY : Y = ⟨Z.1.ofLp.im, ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).2⟩)
    (hF : F = ((ω : ℂ) * Complex.I) • (Z : ComplexEnergySpace P) - porousComplexGenerator P Z)
    {ηb εu Ku M_b : ℝ} (hηb : 0 < ηb) (hεu : 0 ≤ εu) (hKu : 0 ≤ Ku)
    (hMb : M_b = 2 * P.b * (P.l / Real.sqrt P.δ))
    (hu_bd : ‖h20GradL P.l Z.1.ofLp.re.u‖ ^ 2 + ‖h20GradL P.l Z.1.ofLp.im.u‖ ^ 2 ≤
      εu * ‖(Z : ComplexEnergySpace P)‖ ^ 2 + Ku * ‖F‖ ^ 2) :
    (-P.b) * (⟪h20GradL P.l X.1.u, h10ValL P.l (daePhiL P (X.1.u, X.1.w))⟫_ℝ +
        ⟪h20GradL P.l Y.1.u, h10ValL P.l (daePhiL P (Y.1.u, Y.1.w))⟫_ℝ) ≤
      ηb * ‖(Z : ComplexEnergySpace P)‖ ^ 2 +
        (M_b ^ 2 / (4 * ηb)) * (εu * ‖(Z : ComplexEnergySpace P)‖ ^ 2 + Ku * ‖F‖ ^ 2) := by
  subst hX hY hF
  have hcφv : 0 < P.l / Real.sqrt P.δ := by have := P.l_pos; have := P.δ_pos; positivity
  obtain ⟨-, -, hXZ, hYZ, -, -⟩ :=
    complexEnergy_norm_parts Z
      (((ω : ℂ) * Complex.I) • (Z : ComplexEnergySpace P) - porousComplexGenerator P Z)
  obtain ⟨-, -, -, -, -, hXφv, -⟩ := energySpace_comp_bounds P Z.1.ofLp.re
  obtain ⟨-, -, -, -, -, hYφv, -⟩ := energySpace_comp_bounds P Z.1.ofLp.im
  have h1 := abs_inner_le_mul (h20GradL P.l Z.1.ofLp.re.u)
    (h10ValL P.l (daePhiL P (Z.1.ofLp.re.u, Z.1.ofLp.re.w)))
    le_rfl (hXφv.trans (mul_le_mul_of_nonneg_left hXZ hcφv.le))
  have h2 := abs_inner_le_mul (h20GradL P.l Z.1.ofLp.im.u)
    (h10ValL P.l (daePhiL P (Z.1.ofLp.im.u, Z.1.ofLp.im.w)))
    le_rfl (hYφv.trans (mul_le_mul_of_nonneg_left hYZ hcφv.le))
  have hb_step : (-P.b) * (⟪h20GradL P.l Z.1.ofLp.re.u,
        h10ValL P.l (daePhiL P (Z.1.ofLp.re.u, Z.1.ofLp.re.w))⟫_ℝ +
      ⟪h20GradL P.l Z.1.ofLp.im.u,
        h10ValL P.l (daePhiL P (Z.1.ofLp.im.u, Z.1.ofLp.im.w))⟫_ℝ) ≤
      (M_b / 2) * (‖h20GradL P.l Z.1.ofLp.re.u‖ + ‖h20GradL P.l Z.1.ofLp.im.u‖) *
        ‖(Z : ComplexEnergySpace P)‖ := by
    have hneg := neg_mul_add_le_of_abs P.b_pos.le h1 h2
    have heq : (M_b / 2) * (‖h20GradL P.l Z.1.ofLp.re.u‖ + ‖h20GradL P.l Z.1.ofLp.im.u‖) *
        ‖(Z : ComplexEnergySpace P)‖ =
        P.b * (‖h20GradL P.l Z.1.ofLp.re.u‖ *
          ((P.l / Real.sqrt P.δ) * ‖(Z : ComplexEnergySpace P)‖)) +
        P.b * (‖h20GradL P.l Z.1.ofLp.im.u‖ *
          ((P.l / Real.sqrt P.δ) * ‖(Z : ComplexEnergySpace P)‖)) := by
      rw [hMb]; ring
    linarith only [hneg, heq]
  exact b_term_young_alg hηb hb_step
    (young_mul_le (a := ‖(Z : ComplexEnergySpace P)‖)
      (b := (M_b / 2) * (‖h20GradL P.l Z.1.ofLp.re.u‖ + ‖h20GradL P.l Z.1.ofLp.im.u‖)) hηb)
    (by nlinarith only [sq_nonneg (‖h20GradL P.l Z.1.ofLp.re.u‖ - ‖h20GradL P.l Z.1.ofLp.im.u‖)])
    hu_bd (by positivity)

private lemma w_terms_combine_alg {d cφv Ja cz Jk cvg Jkk cvv nW nz nf M_W M_WF
    t1 t2z t2f t3 t4 : ℝ}
    (hMW : M_W = 2 * d * cφv + 2 * Jk * cvg + 2 * Jkk * cvv + 2 * Ja * cz)
    (hMWF : M_WF = 2 * Ja * cvv)
    (h1 : t1 ≤ d * (nW * (cφv * nz)) + d * (nW * (cφv * nz)))
    (h2z : t2z ≤ Ja * (nW * (cz * nz)) + Ja * (nW * (cz * nz)))
    (h2f : t2f ≤ Ja * (nW * (cvv * nf)) + Ja * (nW * (cvv * nf)))
    (h3 : t3 ≤ Jk * (nW * (cvg * nz)) + Jk * (nW * (cvg * nz)))
    (h4 : t4 ≤ Jkk * (nW * (cvv * nz)) + Jkk * (nW * (cvv * nz))) :
    t1 + (t2z + t2f) + t3 + t4 ≤ M_W * nW * nz + M_WF * nW * nf := by
  rw [hMW, hMWF]; linarith only [h1, h2z, h2f, h3, h4]

private lemma resolvent_phi_W_terms_le (P : PorousCoefficients) (ω : ℝ)
    (Z : (porousComplexGenerator P).domain)
    {M_W M_WF : ℝ}
    (hMW : M_W = 2 * P.d * (P.l / Real.sqrt P.δ) +
      2 * (P.J * P.κ / P.d) * (1 / Real.sqrt (P.J * P.μ / P.b)) +
      2 * (P.J * P.k / P.d) * (1 / Real.sqrt P.ρ) +
      2 * (P.J * P.α / P.d) * (1 / Real.sqrt (P.J * P.ρ / P.b)))
    (hMWF : M_WF = 2 * (P.J * P.α / P.d) * (1 / Real.sqrt P.ρ)) :
    let X : porousGeneratorDomain P :=
      ⟨Z.1.ofLp.re, ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).1⟩
    let Y : porousGeneratorDomain P :=
      ⟨Z.1.ofLp.im, ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).2⟩
    let F := ((ω : ℂ) * Complex.I) • (Z : ComplexEnergySpace P) - porousComplexGenerator P Z
    (-P.d) * (⟪h20GradL P.l (domainTempH20 P X), h10ValL P.l (daePhiL P (X.1.u, X.1.w))⟫_ℝ +
        ⟪h20GradL P.l (domainTempH20 P Y), h10ValL P.l (daePhiL P (Y.1.u, Y.1.w))⟫_ℝ) +
      (P.J * P.α / P.d) * (⟪Y.1.w, h10ValL P.l (domainAccelH10 P Y) + h10ValL P.l F.ofLp.im.v⟫_ℝ +
        ⟪X.1.w, h10ValL P.l (domainAccelH10 P X) + h10ValL P.l F.ofLp.re.v⟫_ℝ) -
      (P.J * P.κ / P.d) * (⟪h20GradL P.l (domainTempH20 P X), h10GradL P.l X.1.v⟫_ℝ +
        ⟪h20GradL P.l (domainTempH20 P Y), h10GradL P.l Y.1.v⟫_ℝ) -
      (P.J * P.k / P.d) * (⟪X.1.w, h10ValL P.l X.1.v⟫_ℝ + ⟪Y.1.w, h10ValL P.l Y.1.v⟫_ℝ) ≤
      M_W * Real.sqrt (thermalEnergySum P Z) * ‖(Z : ComplexEnergySpace P)‖ +
        M_WF * Real.sqrt (thermalEnergySum P Z) * ‖F‖ := by
  intro X Y F
  set cφv := P.l / Real.sqrt P.δ; set cvg := 1 / Real.sqrt (P.J * P.μ / P.b)
  set cvv := 1 / Real.sqrt P.ρ; set cz := 1 / Real.sqrt (P.J * P.ρ / P.b)
  have hcφv : 0 < cφv := by have := P.l_pos; have := P.δ_pos; positivity
  have hcvg : 0 < cvg := by have := P.Jμ_div_b_pos; positivity
  have hcvv : 0 < cvv := by have := P.ρ_pos; positivity
  have hcz : 0 < cz := by have := P.Jρ_div_b_pos; positivity
  obtain ⟨-, -, hXZ, hYZ, hFre, hFim⟩ := complexEnergy_norm_parts Z F
  obtain ⟨hXv, hXvg, hXz, -, -, hXφv, -⟩ := energySpace_comp_bounds P X.1
  obtain ⟨hYv, hYvg, hYz, -, -, hYφv, -⟩ := energySpace_comp_bounds P Y.1
  obtain ⟨hFre_v, -, -, -, -, -, -⟩ := energySpace_comp_bounds P F.ofLp.re
  obtain ⟨hFim_v, -, -, -, -, -, -⟩ := energySpace_comp_bounds P F.ofLp.im
  set nW := Real.sqrt (thermalEnergySum P Z)
  have hznX : ‖h10ValL P.l (domainAccelH10 P X)‖ ≤ cz * ‖(Z : ComplexEnergySpace P)‖ := by
    rw [h10ValL_domainAccelH10 P X]; exact hXz.trans (mul_le_mul_of_nonneg_left hXZ hcz.le)
  have hznY : ‖h10ValL P.l (domainAccelH10 P Y)‖ ≤ cz * ‖(Z : ComplexEnergySpace P)‖ := by
    rw [h10ValL_domainAccelH10 P Y]; exact hYz.trans (mul_le_mul_of_nonneg_left hYZ hcz.le)
  obtain ⟨hW_R_sq, hW_I_sq, hw_R_sq, hw_I_sq⟩ := thermalEnergySum_comp_bounds P Z
  have hW_R : ‖h20GradL P.l (domainTempH20 P X)‖ ≤ nW := Real.le_sqrt_of_sq_le hW_R_sq
  have hW_I : ‖h20GradL P.l (domainTempH20 P Y)‖ ≤ nW := Real.le_sqrt_of_sq_le hW_I_sq
  have hw_R : ‖X.1.w‖ ≤ nW := Real.le_sqrt_of_sq_le hw_R_sq
  have hw_I : ‖Y.1.w‖ ≤ nW := Real.le_sqrt_of_sq_le hw_I_sq
  have p1 := abs_inner_le_mul (h20GradL P.l (domainTempH20 P X))
    (h10ValL P.l (daePhiL P (X.1.u, X.1.w))) hW_R
    (hXφv.trans (mul_le_mul_of_nonneg_left hXZ hcφv.le))
  have p2 := abs_inner_le_mul (h20GradL P.l (domainTempH20 P Y))
    (h10ValL P.l (daePhiL P (Y.1.u, Y.1.w))) hW_I
    (hYφv.trans (mul_le_mul_of_nonneg_left hYZ hcφv.le))
  have p3 := abs_inner_le_mul Y.1.w (h10ValL P.l (domainAccelH10 P Y)) hw_I hznY
  have p4 := abs_inner_le_mul X.1.w (h10ValL P.l (domainAccelH10 P X)) hw_R hznX
  have p5 := abs_inner_le_mul Y.1.w (h10ValL P.l F.ofLp.im.v) hw_I
    (hFim_v.trans (mul_le_mul_of_nonneg_left hFim hcvv.le))
  have p6 := abs_inner_le_mul X.1.w (h10ValL P.l F.ofLp.re.v) hw_R
    (hFre_v.trans (mul_le_mul_of_nonneg_left hFre hcvv.le))
  have p7 := abs_inner_le_mul (h20GradL P.l (domainTempH20 P X)) (h10GradL P.l X.1.v) hW_R
    (hXvg.trans (mul_le_mul_of_nonneg_left hXZ hcvg.le))
  have p8 := abs_inner_le_mul (h20GradL P.l (domainTempH20 P Y)) (h10GradL P.l Y.1.v) hW_I
    (hYvg.trans (mul_le_mul_of_nonneg_left hYZ hcvg.le))
  have p9 := abs_inner_le_mul X.1.w (h10ValL P.l X.1.v) hw_R
    (hXv.trans (mul_le_mul_of_nonneg_left hXZ hcvv.le))
  have p10 := abs_inner_le_mul Y.1.w (h10ValL P.l Y.1.v) hw_I
    (hYv.trans (mul_le_mul_of_nonneg_left hYZ hcvv.le))
  have c2 : 0 ≤ P.J * P.α / P.d := by
    have := P.J_pos; have := P.α_pos; have := P.d_pos; positivity
  have c3 : 0 ≤ P.J * P.κ / P.d := by
    have := P.J_pos; have := P.κ_pos; have := P.d_pos; positivity
  have c4 : 0 ≤ P.J * P.k / P.d := by
    have := P.J_pos; have := P.k_pos; have := P.d_pos; positivity
  have t1 := neg_mul_add_le_of_abs P.d_pos.le p1 p2
  have t2z := mul_add_le_of_abs c2 p3 p4
  have t2f := mul_add_le_of_abs c2 p5 p6
  have t3 := neg_mul_add_le_of_abs c3 p7 p8
  have t4 := neg_mul_add_le_of_abs c4 p9 p10
  rw [inner_add_right Y.1.w, inner_add_right X.1.w]
  have ht2 : (P.J * P.α / P.d) *
      ((⟪Y.1.w, h10ValL P.l (domainAccelH10 P Y)⟫_ℝ + ⟪Y.1.w, h10ValL P.l F.ofLp.im.v⟫_ℝ) +
       (⟪X.1.w, h10ValL P.l (domainAccelH10 P X)⟫_ℝ + ⟪X.1.w, h10ValL P.l F.ofLp.re.v⟫_ℝ)) ≤
      (P.J * P.α / P.d * (nW * (cz * ‖(Z : ComplexEnergySpace P)‖)) +
       P.J * P.α / P.d * (nW * (cz * ‖(Z : ComplexEnergySpace P)‖))) +
      (P.J * P.α / P.d * (nW * (cvv * ‖F‖)) +
       P.J * P.α / P.d * (nW * (cvv * ‖F‖))) := by
    have hsplit : (⟪Y.1.w, h10ValL P.l (domainAccelH10 P Y)⟫_ℝ +
        ⟪Y.1.w, h10ValL P.l F.ofLp.im.v⟫_ℝ) +
        (⟪X.1.w, h10ValL P.l (domainAccelH10 P X)⟫_ℝ +
        ⟪X.1.w, h10ValL P.l F.ofLp.re.v⟫_ℝ) =
        (⟪Y.1.w, h10ValL P.l (domainAccelH10 P Y)⟫_ℝ +
        ⟪X.1.w, h10ValL P.l (domainAccelH10 P X)⟫_ℝ) +
        (⟪Y.1.w, h10ValL P.l F.ofLp.im.v⟫_ℝ + ⟪X.1.w, h10ValL P.l F.ofLp.re.v⟫_ℝ) := by ring
    rw [hsplit, mul_add (P.J * P.α / P.d)]
    exact add_le_add t2z t2f
  have hneg3 : -((P.J * P.κ / P.d) *
        (⟪h20GradL P.l (domainTempH20 P X), h10GradL P.l X.1.v⟫_ℝ +
          ⟪h20GradL P.l (domainTempH20 P Y), h10GradL P.l Y.1.v⟫_ℝ)) ≤
      P.J * P.κ / P.d * (nW * (cvg * ‖(Z : ComplexEnergySpace P)‖)) +
        P.J * P.κ / P.d * (nW * (cvg * ‖(Z : ComplexEnergySpace P)‖)) := by
    simpa only [neg_mul] using t3
  have hneg4 : -((P.J * P.k / P.d) * (⟪X.1.w, h10ValL P.l X.1.v⟫_ℝ +
        ⟪Y.1.w, h10ValL P.l Y.1.v⟫_ℝ)) ≤
      P.J * P.k / P.d * (nW * (cvv * ‖(Z : ComplexEnergySpace P)‖)) +
        P.J * P.k / P.d * (nW * (cvv * ‖(Z : ComplexEnergySpace P)‖)) := by
    simpa only [neg_mul] using t4
  have hle := add_le_add (add_le_add (add_le_add t1 ht2) hneg3) hneg4
  simp only [← sub_eq_add_neg] at hle
  refine hle.trans_eq ?_
  rw [hMW, hMWF]; ring

private lemma f_terms_combine_alg {J cvv cφg Ja cw nz nf M_F t12 t34 t56 : ℝ}
    (hMF : M_F = 2 * J * cvv * cφg + 2 * J * cφg * cvv + 2 * Ja * cw * cvv)
    (h12 : t12 ≤ J * (cvv * nf * (cφg * nz)) + J * (cvv * nf * (cφg * nz)))
    (h34 : t34 ≤ J * (cφg * nf * (cvv * nz)) + J * (cφg * nf * (cvv * nz)))
    (h56 : t56 ≤ Ja * (cw * nf * (cvv * nz)) + Ja * (cw * nf * (cvv * nz))) :
    t12 + t34 + t56 ≤ M_F * nz * nf := by
  have h_eq : J * (cvv * nf * (cφg * nz)) + J * (cvv * nf * (cφg * nz)) +
      (J * (cφg * nf * (cvv * nz)) + J * (cφg * nf * (cvv * nz))) +
      (Ja * (cw * nf * (cvv * nz)) + Ja * (cw * nf * (cvv * nz))) = M_F * nz * nf := by
    rw [hMF]; ring
  linarith only [h12, h34, h56, h_eq]

private lemma resolvent_phi_F_terms_le (P : PorousCoefficients) (ω : ℝ)
    (Z : (porousComplexGenerator P).domain) (X Y : porousGeneratorDomain P)
    (F : ComplexEnergySpace P)
    (hX : X = ⟨Z.1.ofLp.re, ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).1⟩)
    (hY : Y = ⟨Z.1.ofLp.im, ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).2⟩)
    (hF : F = ((ω : ℂ) * Complex.I) • (Z : ComplexEnergySpace P) - porousComplexGenerator P Z)
    {M_F : ℝ}
    (hMF : M_F = 2 * P.J * (1 / Real.sqrt P.ρ) * (1 / Real.sqrt P.δ) +
      2 * P.J * (1 / Real.sqrt P.δ) * (1 / Real.sqrt P.ρ) +
      2 * (P.J * P.α / P.d) * (1 / Real.sqrt P.α) * (1 / Real.sqrt P.ρ)) :
    P.J * (⟪h10ValL P.l F.ofLp.re.v, h10GradL P.l (daePhiL P (X.1.u, X.1.w))⟫_ℝ +
        ⟪h10ValL P.l F.ofLp.im.v, h10GradL P.l (daePhiL P (Y.1.u, Y.1.w))⟫_ℝ) +
      P.J * (⟪h10GradL P.l (daePhiL P (F.ofLp.re.u, F.ofLp.re.w)), h10ValL P.l X.1.v⟫_ℝ +
        ⟪h10GradL P.l (daePhiL P (F.ofLp.im.u, F.ofLp.im.w)), h10ValL P.l Y.1.v⟫_ℝ) +
      (P.J * P.α / P.d) * (⟪F.ofLp.re.w, h10ValL P.l X.1.v⟫_ℝ +
        ⟪F.ofLp.im.w, h10ValL P.l Y.1.v⟫_ℝ) ≤
      M_F * ‖(Z : ComplexEnergySpace P)‖ * ‖F‖ := by
  subst hX hY hF
  set F := ((ω : ℂ) * Complex.I) • (Z : ComplexEnergySpace P) - porousComplexGenerator P Z
  set X : porousGeneratorDomain P :=
    ⟨Z.1.ofLp.re, ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).1⟩
  set Y : porousGeneratorDomain P :=
    ⟨Z.1.ofLp.im, ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).2⟩
  set cφg := 1 / Real.sqrt P.δ; set cvv := 1 / Real.sqrt P.ρ; set cw := 1 / Real.sqrt P.α
  have hcφg : 0 < cφg := by have := P.δ_pos; positivity
  have hcvv : 0 < cvv := by have := P.ρ_pos; positivity
  have hcw : 0 < cw := by have := P.α_pos; positivity
  obtain ⟨-, -, hXZ, hYZ, hFre, hFim⟩ := complexEnergy_norm_parts Z F
  obtain ⟨hXv, -, -, -, hXφg, -, -⟩ := energySpace_comp_bounds P X.1
  obtain ⟨hYv, -, -, -, hYφg, -, -⟩ := energySpace_comp_bounds P Y.1
  obtain ⟨hFre_v, -, -, -, hFre_φg, -, hFre_w⟩ := energySpace_comp_bounds P F.ofLp.re
  obtain ⟨hFim_v, -, -, -, hFim_φg, -, hFim_w⟩ := energySpace_comp_bounds P F.ofLp.im
  have f1 := abs_inner_le_mul (h10ValL P.l F.ofLp.re.v)
    (h10GradL P.l (daePhiL P (X.1.u, X.1.w)))
    (hFre_v.trans (mul_le_mul_of_nonneg_left hFre hcvv.le))
    (hXφg.trans (mul_le_mul_of_nonneg_left hXZ hcφg.le))
  have f2 := abs_inner_le_mul (h10ValL P.l F.ofLp.im.v)
    (h10GradL P.l (daePhiL P (Y.1.u, Y.1.w)))
    (hFim_v.trans (mul_le_mul_of_nonneg_left hFim hcvv.le))
    (hYφg.trans (mul_le_mul_of_nonneg_left hYZ hcφg.le))
  have f3 := abs_inner_le_mul (h10GradL P.l (daePhiL P (F.ofLp.re.u, F.ofLp.re.w)))
    (h10ValL P.l X.1.v)
    (hFre_φg.trans (mul_le_mul_of_nonneg_left hFre hcφg.le))
    (hXv.trans (mul_le_mul_of_nonneg_left hXZ hcvv.le))
  have f4 := abs_inner_le_mul (h10GradL P.l (daePhiL P (F.ofLp.im.u, F.ofLp.im.w)))
    (h10ValL P.l Y.1.v)
    (hFim_φg.trans (mul_le_mul_of_nonneg_left hFim hcφg.le))
    (hYv.trans (mul_le_mul_of_nonneg_left hYZ hcvv.le))
  have f5 := abs_inner_le_mul F.ofLp.re.w (h10ValL P.l X.1.v)
    (hFre_w.trans (mul_le_mul_of_nonneg_left hFre hcw.le))
    (hXv.trans (mul_le_mul_of_nonneg_left hXZ hcvv.le))
  have f6 := abs_inner_le_mul F.ofLp.im.w (h10ValL P.l Y.1.v)
    (hFim_w.trans (mul_le_mul_of_nonneg_left hFim hcw.le))
    (hYv.trans (mul_le_mul_of_nonneg_left hYZ hcvv.le))
  have cJa : 0 ≤ P.J * P.α / P.d := by
    have := P.J_pos; have := P.α_pos; have := P.d_pos; positivity
  exact f_terms_combine_alg hMF (mul_add_le_of_abs P.J_pos.le f1 f2)
    (mul_add_le_of_abs P.J_pos.le f3 f4) (mul_add_le_of_abs cJa f5 f6)

private lemma phi_bound_combine_alg
    {δ ξ mδξ ε nz nf nW phiG phiV bTerm wTerm fTerm
     ηb M_b εu Ku KW KWF M_W M_WF M_F ηF C_F K_tot : ℝ}
    (hmδξ : 0 < mδξ) (hmδ : mδξ ≤ δ) (hmξ : mδξ ≤ ξ) (hKtot : K_tot = mδξ⁻¹ * C_F + 1)
    (hphiG_nn : 0 ≤ phiG) (hphiV_nn : 0 ≤ phiV)
    (hid : δ * phiG + ξ * phiV = bTerm + wTerm + fTerm)
    (hb : bTerm ≤ ηb * nz ^ 2 + (M_b ^ 2 / (4 * ηb)) * (εu * nz ^ 2 + Ku * nf ^ 2))
    (hw : wTerm ≤ M_W * nW * nz + M_WF * nW * nf) (hf : fTerm ≤ M_F * nz * nf)
    (hmw : M_W * nW * nz ≤ (mδξ * ε / 6) * nz ^ 2 + KW * nf ^ 2)
    (hmwf : M_WF * nW * nf ≤ (mδξ * ε / 6) * nz ^ 2 + (KWF + M_WF ^ 2 / 4) * nf ^ 2)
    (hmf : M_F * nz * nf ≤ ηF * nz ^ 2 + (M_F ^ 2 / (4 * ηF)) * nf ^ 2)
    (hMb_εu : (M_b ^ 2 / (4 * ηb)) * εu = mδξ * ε / 4)
    (hηb : ηb = mδξ * ε / 4) (hηF : ηF = mδξ * ε / 6)
    (hCF : C_F = (M_b ^ 2 / (4 * ηb)) * Ku + KW + KWF + M_WF ^ 2 / 4 + M_F ^ 2 / (4 * ηF)) :
    phiG + phiV ≤ ε * nz ^ 2 + K_tot * nf ^ 2 := by
  have hε_sum : ηb * nz ^ 2 + (M_b ^ 2 / (4 * ηb)) * (εu * nz ^ 2 + Ku * nf ^ 2) +
      ((mδξ * ε / 6) * nz ^ 2 + KW * nf ^ 2) +
      ((mδξ * ε / 6) * nz ^ 2 + (KWF + M_WF ^ 2 / 4) * nf ^ 2) +
      (ηF * nz ^ 2 + (M_F ^ 2 / (4 * ηF)) * nf ^ 2) =
      (mδξ * ε) * nz ^ 2 + C_F * nf ^ 2 := by
    have hsplit : (M_b ^ 2 / (4 * ηb)) * (εu * nz ^ 2 + Ku * nf ^ 2) =
        ((M_b ^ 2 / (4 * ηb)) * εu) * nz ^ 2 + (M_b ^ 2 / (4 * ηb)) * Ku * nf ^ 2 := by ring
    rw [hsplit, hMb_εu, hCF, hηb, hηF]; ring
  have hhid : δ * phiG + ξ * phiV ≤ (mδξ * ε) * nz ^ 2 + C_F * nf ^ 2 := by
    linarith only [hid, hb, hw, hf, hmw, hmwf, hmf, hε_sum]
  have hm_le : mδξ * (phiG + phiV) ≤ (mδξ * ε) * nz ^ 2 + C_F * nf ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_right hmδ hphiG_nn,
      mul_le_mul_of_nonneg_right hmξ hphiV_nn, hhid]
  have hmul := mul_le_mul_of_nonneg_left hm_le (inv_nonneg.mpr hmδξ.le)
  rw [← mul_assoc, inv_mul_cancel₀ hmδξ.ne', one_mul, mul_add, ← mul_assoc,
    show mδξ⁻¹ * (mδξ * ε) = ε by field_simp [hmδξ.ne'], ← mul_assoc] at hmul
  have hK_ge : mδξ⁻¹ * C_F ≤ K_tot := by rw [hKtot]; linarith only
  exact hmul.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hK_ge (sq_nonneg nf)))

/-- High-frequency `ε`-bound on `‖φR_x‖² + ‖φI_x‖² + ‖φR‖² + ‖φI‖²`. -/
theorem resolvent_phi_bound (P : PorousCoefficients) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ω₀ K : ℝ), 1 ≤ ω₀ ∧ 0 < K ∧ ∀ ω : ℝ, ω₀ ≤ |ω| →
      ∀ Z : (porousComplexGenerator P).domain,
      let F := ((ω : ℂ) * Complex.I) • (Z : ComplexEnergySpace P) - porousComplexGenerator P Z
      let φR := daePhiL P (Z.1.ofLp.re.u, Z.1.ofLp.re.w)
      let φI := daePhiL P (Z.1.ofLp.im.u, Z.1.ofLp.im.w)
      ‖h10GradL P.l φR‖ ^ 2 + ‖h10GradL P.l φI‖ ^ 2 +
        ‖h10ValL P.l φR‖ ^ 2 + ‖h10ValL P.l φI‖ ^ 2 ≤
        ε * ‖(Z : ComplexEnergySpace P)‖ ^ 2 + K * ‖F‖ ^ 2 := by
  set mδξ := min P.δ P.ξ; have hmδξ : 0 < mδξ := lt_min P.δ_pos P.ξ_pos
  set cφg := 1 / Real.sqrt P.δ; set cφv := P.l / Real.sqrt P.δ
  set cvg := 1 / Real.sqrt (P.J * P.μ / P.b); set cvv := 1 / Real.sqrt P.ρ
  set cz := 1 / Real.sqrt (P.J * P.ρ / P.b); set cw := 1 / Real.sqrt P.α
  have := P.l_pos; have := P.δ_pos; have := P.Jμ_div_b_pos; have := P.ρ_pos
  have := P.Jρ_div_b_pos; have := P.α_pos; have := P.d_pos; have := P.J_pos
  have := P.κ_pos; have := P.k_pos; have := P.b_pos
  set M_b : ℝ := 2 * P.b * cφv
  set M_W : ℝ := 2 * P.d * cφv + 2 * (P.J * P.κ / P.d) * cvg + 2 * (P.J * P.k / P.d) * cvv +
    2 * (P.J * P.α / P.d) * cz
  set M_F : ℝ := 2 * P.J * cvv * cφg + 2 * P.J * cφg * cvv + 2 * (P.J * P.α / P.d) * cw * cvv
  set M_WF : ℝ := 2 * (P.J * P.α / P.d) * cvv
  have hηb : 0 < (mδξ * ε) / 4 := by positivity
  have hηF : 0 < (mδξ * ε) / 6 := by positivity
  have hMb : 0 < M_b := by positivity
  set ηb := (mδξ * ε) / 4; set ηF := (mδξ * ε) / 6
  set εu := (mδξ * ε / 4) / (M_b ^ 2 / (4 * ηb))
  obtain ⟨ω₀, Ku, hω₀, hKu, hbdU⟩ := resolvent_u_grad_bound P (ε := εu) (by positivity)
  obtain ⟨KW, hKW, hbdW⟩ := resolvent_thermal_weighted_le P (a := M_W) (by positivity)
    (ε := mδξ * ε / 6) (by positivity)
  obtain ⟨KWF, hKWF, hbdWF⟩ := thermalEnergySum_eps_bound P (ε := mδξ * ε / 6) (by positivity)
  set C_F : ℝ := (M_b ^ 2 / (4 * ηb)) * Ku + KW + KWF + M_WF ^ 2 / 4 + M_F ^ 2 / (4 * ηF)
  set K_tot : ℝ := mδξ⁻¹ * C_F + 1
  refine ⟨ω₀, K_tot, hω₀, by positivity, fun ω hω Z ↦ ?_⟩
  let F := ((ω : ℂ) * Complex.I) • (Z : ComplexEnergySpace P) - porousComplexGenerator P Z
  let X : porousGeneratorDomain P :=
    ⟨Z.1.ofLp.re, ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).1⟩
  let Y : porousGeneratorDomain P :=
    ⟨Z.1.ofLp.im, ((mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2).2⟩
  obtain ⟨⟨hVX, hVY⟩, ⟨hzX, hzY⟩, ⟨hwtX, hwtY⟩⟩ := resolvent_kinematics P ω Z
  have hMWF_bd : M_WF * Real.sqrt (thermalEnergySum P Z) * ‖F‖ ≤
      (mδξ * ε / 6) * ‖(Z : ComplexEnergySpace P)‖ ^ 2 + (KWF + M_WF ^ 2 / 4) * ‖F‖ ^ 2 := by
    have hy := young_mul_le (a := Real.sqrt (thermalEnergySum P Z)) (b := M_WF * ‖F‖) one_pos
    rw [Real.sq_sqrt (thermalEnergySum_nonneg P Z)] at hy
    have hbd_th := hbdWF ω Z
    linarith only [hy, hbd_th,
      show Real.sqrt (thermalEnergySum P Z) * (M_WF * ‖F‖) =
        M_WF * Real.sqrt (thermalEnergySum P Z) * ‖F‖ by ring,
      show 1 / (4 * (1 : ℝ)) * (M_WF * ‖F‖) ^ 2 = (M_WF ^ 2 / 4) * ‖F‖ ^ 2 by ring]
  have hMF_bd : M_F * ‖(Z : ComplexEnergySpace P)‖ * ‖F‖ ≤
      ηF * ‖(Z : ComplexEnergySpace P)‖ ^ 2 + (M_F ^ 2 / (4 * ηF)) * ‖F‖ ^ 2 := by
    have hy := young_mul_le (a := ‖(Z : ComplexEnergySpace P)‖) (b := M_F * ‖F‖) hηF
    linarith only [hy, show ‖(Z : ComplexEnergySpace P)‖ * (M_F * ‖F‖) =
        M_F * ‖(Z : ComplexEnergySpace P)‖ * ‖F‖ by ring,
      show 1 / (4 * ηF) * (M_F * ‖F‖) ^ 2 = (M_F ^ 2 / (4 * ηF)) * ‖F‖ ^ 2 by ring]
  have hid := resolvent_phi_id_aux P ω X Y F.ofLp.re F.ofLp.im hVX hVY hzX hzY hwtX hwtY
  dsimp only at hid ⊢
  rw [add_assoc (‖h10GradL P.l _‖ ^ 2 + ‖h10GradL P.l _‖ ^ 2)]
  exact phi_bound_combine_alg hmδξ (min_le_left P.δ P.ξ) (min_le_right P.δ P.ξ) rfl
    (by positivity) (by positivity) (hid.trans phi_id_split_alg)
    (resolvent_phi_b_term_le P Z X Y F rfl rfl rfl hηb (by positivity) hKu.le rfl (hbdU ω hω Z))
    (resolvent_phi_W_terms_le P ω Z rfl rfl)
    (resolvent_phi_F_terms_le P ω Z X Y F rfl rfl rfl rfl)
    (hbdW ω Z) hMWF_bd hMF_bd
    (mul_div_cancel₀ _ (by positivity)) rfl rfl rfl

end Papers.arxiv_2205_04337
