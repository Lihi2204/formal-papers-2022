module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weishi Liu, Hamid Mofidi, "Local
   Hard-Sphere Poisson-Nernst-Planck Models for Ionic Channels with Permanent Charges",
   arXiv:2203.09113 (v1), https://arxiv.org/abs/2203.09113. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2203_09113.BoundaryLayerExpansion
public import Papers.arxiv_2203_09113.Defs
public import Papers.arxiv_2203_09113.MiddleSlowFirst
public import Papers.arxiv_2203_09113.MiddleSlowZeroth
public import Papers.arxiv_2203_09113.OuterSlowLayers

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Singular-Orbit Matching on $[0, 1]$ and Zero-Current First-Order Expansions

Matching reductions on $[0, 1]$, specialization to symmetric valences ($z_2 = -z_1$) under zero
electric current ($I_0 = I_1 = 0$), zero-permanent-charge ($Q = 0$) flux-current identities, and
the exact affine decomposition of the first-order zero-current flux coefficient $M_{01}(V)$ in
the transmembrane potential $V$, following Weishi Liu and Hamid Mofidi (`arXiv:2203.09113v1`,
Section 3.4 and Section 4). All proofs use only standard Lean axioms.

## Main declarations

* `matching_u1_a`, `matching_u1_b`: energy matching equations at $x = a$ and $x = b$ from
  equating `fastU1` across the interface jumps.
* `zeroCurrent_relations`, `matching_zeroI_outer_fluxes`, `matching_zeroI_outer_fluxes_zero_a`,
  `matching_zeroI_outer_fluxes_b_one`, `matching_zeroI_midC11`, `matching_zeroI_midPhi1`:
  specialization of the outer and middle first-order matching equations to $z_2 = -z_1$ and
  $I_0 = I_1 = 0$.
* `M00`, `M20`, `Q0_totalFlux_identities`, `Q0_current_identity`, `M00_symm`, `M20_symm`,
  `M00_neg_of_lt`, `M00_pos_of_gt`: $Q = 0$ flux-current identities and sign characterization
  of $M_{00}$.
* `zeroPhiV`, `zeroC10_0a`, `zeroC10_0b`, `zeroC10_1a`, `zeroC10_1b`, `zeroPhi10_a`,
  `zeroPhi10_b`, `zeroC11_1a`, `zeroC21_1a`, `M01`, `zeroCurrentJ11`, `M01Slope`, `M01Intercept`,
  `M01_eq_affine`, `hasDerivAt_zeroCurrentJ11_V`, `hasDerivAt_zeroCurrentJ11_Q`,
  `M01Intercept_eq_one_sub_lam_mul`, `M01Intercept_lam_one`, `M01Slope_eq_simplified`:
  explicit first-order zero-current formulas, exact derivatives in $V$ and $Q$, and closed-form
  slope and intercept factorizations.

## Source correspondence

* `arXiv:2203.09113v1`, `main.tex`:
  * Section 3.4 (lines 1303–1325): `matching_u1_a`, `matching_u1_b`
  * Section 4 (lines 1370–1373): `zeroCurrent_relations`
  * `\eqref{Matching-zeroI}` (lines 1389–1391): `matching_zeroI_outer_fluxes`,
    `matching_zeroI_outer_fluxes_zero_a`, `matching_zeroI_outer_fluxes_b_one`,
    `matching_zeroI_midC11`, `matching_zeroI_midPhi1`
  * `\eqref{zeroJ}`, `\eqref{c111}` (lines 1404–1430): `zeroPhiV`, `zeroC10_0a`, `zeroC10_0b`,
    `zeroC10_1a`, `zeroC10_1b`, `zeroPhi10_a`, `zeroPhi10_b`, `zeroC11_1a`, `zeroC21_1a`,
    `M01`, `zeroCurrentJ11`, `M01_eq_affine`, `hasDerivAt_zeroCurrentJ11_V`,
    `hasDerivAt_zeroCurrentJ11_Q`
  * `\eqref{MM}` (lines 1446–1462): `M00`, `M20`, `Q0_totalFlux_identities`,
    `Q0_current_identity`, `M00_symm`, `M20_symm`, `M00_neg_of_lt`, `M00_pos_of_gt`.

## Formalization Notes

None in this module (discrepancies in Theorem 4.1 are formalized with counterexamples and sharp
repairs in `Papers.arxiv-2203.09113.ZeroCurrentEffects`).
-/

public section

namespace Papers.arxiv_2203_09113

/-! ### Section 3.4: Matching reductions at $x = a$ and $x = b$ -/

/-- First-order electric-field matching at $x = a$: when $u_0^{a,l} = u_0^{a,m} \neq 0$, equating
`fastU1` at $Q = 0$ (left of $a$) and general $Q$ (right of $a$) is equivalent to the first-order
energy matching identity at $x = a$. -/
theorem matching_u1_a
    {lam Q φ₁a c₁₀a c₁₁a c₂₀a c₂₁a φ₁al c₁₀al c₁₁al c₂₀al c₂₁al u₀al
      φ₁am c₁₀am c₁₁am c₂₀am c₂₁am u₀am : ℝ}
    (hu0 : u₀al = u₀am) (hne : u₀al ≠ 0) :
    fastU1 lam 0 φ₁a c₁₀a c₁₁a c₂₀a c₂₁a φ₁al c₁₀al c₁₁al c₂₀al c₂₁al u₀al =
        fastU1 lam Q φ₁a c₁₀a c₁₁a c₂₀a c₂₁a φ₁am c₁₀am c₁₁am c₂₀am c₂₁am u₀am ↔
      (c₁₀al + c₂₀al) * (c₁₀al + lam * c₂₀al) + (c₁₁al + c₂₁al) =
        (c₁₀am + c₂₀am) * (c₁₀am + lam * c₂₀am) + (c₁₁am + c₂₁am) + (φ₁a - φ₁am) * Q := by
  subst hu0
  rw [fastU1_def, fastU1_def, div_left_inj₀ hne]
  constructor <;> intro h <;> linarith

/-- First-order electric-field matching at $x = b$: when $u_0^{b,m} = u_0^{b,r} \neq 0$, equating
`fastU1` at general $Q$ (left of $b$) and $Q = 0$ (right of $b$) is equivalent to the first-order
energy matching identity at $x = b$. -/
theorem matching_u1_b
    {lam Q φ₁b c₁₀b c₁₁b c₂₀b c₂₁b φ₁bm c₁₀bm c₁₁bm c₂₀bm c₂₁bm u₀bm
      φ₁br c₁₀br c₁₁br c₂₀br c₂₁br u₀br : ℝ}
    (hu0 : u₀bm = u₀br) (hne : u₀bm ≠ 0) :
    fastU1 lam Q φ₁b c₁₀b c₁₁b c₂₀b c₂₁b φ₁bm c₁₀bm c₁₁bm c₂₀bm c₂₁bm u₀bm =
        fastU1 lam 0 φ₁b c₁₀b c₁₁b c₂₀b c₂₁b φ₁br c₁₀br c₁₁br c₂₀br c₂₁br u₀br ↔
      (c₁₀bm + c₂₀bm) * (c₁₀bm + lam * c₂₀bm) + (c₁₁bm + c₂₁bm) =
        (c₁₀br + c₂₀br) * (c₁₀br + lam * c₂₀br) + (c₁₁br + c₂₁br) - (φ₁b - φ₁bm) * Q := by
  subst hu0
  rw [fastU1_def, fastU1_def, div_left_inj₀ hne]
  constructor <;> intro h <;> linarith

/-! ### Section 4: Zero-current specialization ($z_2 = -z_1$, $I_0 = I_1 = 0$) -/

/-- Under symmetric valences $z_2 = -z_1$ ($z_1 \neq 0$) and zero zeroth- and first-order currents
$I_0 = I_1 = 0$, the species fluxes agree ($J_{10} = J_{20}$, $J_{11} = J_{21}$) and
$T_0 = 2 J_{10}$, $T_1 = 2 J_{11}$, $\Lambda_0 = (1 + \lambda) J_{10}$. -/
theorem zeroCurrent_relations {z₁ z₂ lam J₁₀ J₂₀ J₁₁ J₂₁ : ℝ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ = -z₁)
    (hI₀ : currentI z₁ z₂ J₁₀ J₂₀ = 0) (hI₁ : currentI z₁ z₂ J₁₁ J₂₁ = 0) :
    J₁₀ = J₂₀ ∧ J₁₁ = J₂₁ ∧
      totalFluxT J₁₀ J₂₀ = 2 * J₁₀ ∧ totalFluxT J₁₁ J₂₁ = 2 * J₁₁ ∧
      weightedFlux lam J₁₀ J₂₀ = (1 + lam) * J₁₀ := by
  subst hz₂
  simp only [currentI_apply, totalFluxT_apply, weightedFlux_apply] at hI₀ hI₁ ⊢
  have h0 : J₁₀ = J₂₀ := by
    have : z₁ * (J₁₀ - J₂₀) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hz₁)
  have h1 : J₁₁ = J₂₁ := by
    have : z₁ * (J₁₁ - J₂₁) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hz₁)
  refine ⟨h0, h1, ?_, ?_, ?_⟩ <;> subst h0 <;> subst h1 <;> ring

/-- Specialization of outer first-order fluxes `outerJ11` and `outerJ21` on $[x_L, x_R]$ to
symmetric valences $z_2 = -z_1$: $J_{11} = (M + z_1 N) / \Delta H$ and
$J_{21} = (M - z_1 N) / \Delta H$; hence $J_{11} = J_{21} \iff N = 0$, in which case
$J_{11} = J_{21} = M / \Delta H$. -/
theorem matching_zeroI_outer_fluxes {z₁ lam : ℝ} {h : ℝ → ℝ}
    {xL xR φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R : ℝ}
    (hz₁ : z₁ ≠ 0) (hΔ : channelH h xR - channelH h xL ≠ 0) :
    let M := outerM z₁ (-z₁) lam cL cR c₁₁L c₁₁R
    let N := outerN z₁ (-z₁) lam φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R
    let J₁₁ := outerJ11 z₁ (-z₁) lam h xL xR φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R
    let J₂₁ := outerJ21 z₁ (-z₁) lam h xL xR φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R
    J₁₁ = (M + z₁ * N) / (channelH h xR - channelH h xL) ∧
    J₂₁ = (M - z₁ * N) / (channelH h xR - channelH h xL) ∧
    (J₁₁ = J₂₁ ↔ N = 0) ∧
    (N = 0 → J₁₁ = M / (channelH h xR - channelH h xL) ∧
      J₂₁ = M / (channelH h xR - channelH h xL)) := by
  dsimp only
  have h1 : outerJ11 z₁ (-z₁) lam h xL xR φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R =
      (outerM z₁ (-z₁) lam cL cR c₁₁L c₁₁R +
        z₁ * outerN z₁ (-z₁) lam φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R) /
        (channelH h xR - channelH h xL) := outerJ11_def ..
  have h2 : outerJ21 z₁ (-z₁) lam h xL xR φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R =
      (outerM z₁ (-z₁) lam cL cR c₁₁L c₁₁R -
        z₁ * outerN z₁ (-z₁) lam φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R) /
        (channelH h xR - channelH h xL) := by
    rw [outerJ21_def]; field_simp [hz₁, hΔ]; ring
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [h1, h2, div_left_inj₀ hΔ]
    constructor
    · intro heq
      have : 2 * z₁ * outerN z₁ (-z₁) lam φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero hz₁)
    · intro hN; rw [hN]; ring
  · intro hN
    rw [h1, h2, hN]
    exact ⟨by ring, by ring⟩

/-- Specialization of `matching_zeroI_outer_fluxes` to the left charge-free interval $[0, a]$
with geometric resistance denominator $H(a)$. -/
theorem matching_zeroI_outer_fluxes_zero_a {z₁ lam a : ℝ} {h : ℝ → ℝ}
    {φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R : ℝ}
    (hz₁ : z₁ ≠ 0) (hHa : channelH h a ≠ 0) :
    let M := outerM z₁ (-z₁) lam cL cR c₁₁L c₁₁R
    let N := outerN z₁ (-z₁) lam φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R
    let J₁₁ := outerJ11 z₁ (-z₁) lam h 0 a φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R
    let J₂₁ := outerJ21 z₁ (-z₁) lam h 0 a φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R
    J₁₁ = (M + z₁ * N) / channelH h a ∧
    J₂₁ = (M - z₁ * N) / channelH h a ∧
    (J₁₁ = J₂₁ ↔ N = 0) ∧
    (N = 0 → J₁₁ = M / channelH h a ∧ J₂₁ = M / channelH h a) := by
  have hΔ : channelH h a - channelH h 0 ≠ 0 := by simpa using hHa
  simpa using matching_zeroI_outer_fluxes (lam := lam) (φL := φL) (φR := φR)
    (cL := cL) (cR := cR) (φ₁L := φ₁L) (φ₁R := φ₁R) (c₁₁L := c₁₁L) (c₁₁R := c₁₁R) hz₁ hΔ

/-- Specialization of `matching_zeroI_outer_fluxes` to the right charge-free interval $[b, 1]$
with geometric resistance denominator $H(1) - H(b)$. -/
theorem matching_zeroI_outer_fluxes_b_one {z₁ lam b : ℝ} {h : ℝ → ℝ}
    {φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R : ℝ}
    (hz₁ : z₁ ≠ 0) (hHb : channelH h 1 - channelH h b ≠ 0) :
    let M := outerM z₁ (-z₁) lam cL cR c₁₁L c₁₁R
    let N := outerN z₁ (-z₁) lam φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R
    let J₁₁ := outerJ11 z₁ (-z₁) lam h b 1 φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R
    let J₂₁ := outerJ21 z₁ (-z₁) lam h b 1 φL φR cL cR φ₁L φ₁R c₁₁L c₁₁R
    J₁₁ = (M + z₁ * N) / (channelH h 1 - channelH h b) ∧
    J₂₁ = (M - z₁ * N) / (channelH h 1 - channelH h b) ∧
    (J₁₁ = J₂₁ ↔ N = 0) ∧
    (N = 0 → J₁₁ = M / (channelH h 1 - channelH h b) ∧
      J₂₁ = M / (channelH h 1 - channelH h b)) :=
  matching_zeroI_outer_fluxes hz₁ hHb

/-- Reduction of the first-order middle-layer concentration `midC11` under symmetric valences
$z_2 = -z_1$ and zero currents $J_{20} = J_{10}$, $J_{21} = J_{11}$. -/
theorem matching_zeroI_midC11 (z₁ lam Q c₁₀am c₁₁am J₁₀ J₁₁ y : ℝ) :
    midC11 z₁ (-z₁) lam Q c₁₀am c₁₁am J₁₀ J₁₀ J₁₁ J₁₁ y =
      c₁₁am - 2 * z₁ ^ 2 * J₁₁ * midS1 z₁ (-z₁) Q c₁₀am J₁₀ J₁₀ y +
        4 * (lam + 1) * z₁ ^ 2 * J₁₀ * midS2 z₁ (-z₁) Q c₁₀am J₁₀ J₁₀ y -
        z₁ * J₁₁ * y * Q +
        4 * z₁ * (lam + 1) * J₁₀ * midS1 z₁ (-z₁) Q c₁₀am J₁₀ J₁₀ y * Q := by
  rw [midC11_def]
  simp only [currentI_apply, totalFluxT_apply]
  ring

/-- Reduction of the first-order middle-layer potential `midPhi1` under symmetric valences
$z_2 = -z_1$ ($z_1 \neq 0$) and zero currents $J_{20} = J_{10} \neq 0$, $J_{21} = J_{11}$. -/
theorem matching_zeroI_midPhi1 {z₁ lam Q c₁₀am c₁₁am φ₁am J₁₀ J₁₁ y : ℝ}
    (hz₁ : z₁ ≠ 0) (hJ₁₀ : J₁₀ ≠ 0) :
    midPhi1 z₁ (-z₁) lam Q c₁₀am c₁₁am φ₁am J₁₀ J₁₀ J₁₁ J₁₁ y =
      φ₁am + (lam - 1) / z₁ *
          (midC10 z₁ (-z₁) Q c₁₀am J₁₀ (totalFluxT J₁₀ J₁₀) y - c₁₀am) -
        2 * (1 + lam) * J₁₀ * y * Q := by
  rw [midPhi1_def]
  simp only [currentI_apply, totalFluxT_apply, weightedFlux_apply]
  have hI0 : z₁ * J₁₀ + -z₁ * J₁₀ = 0 := by ring
  have hI1 : z₁ * J₁₁ + -z₁ * J₁₁ = 0 := by ring
  have hT0 : J₁₀ + J₁₀ ≠ 0 := by
    have : J₁₀ + J₁₀ = 2 * J₁₀ := by ring
    rw [this]; exact mul_ne_zero two_ne_zero hJ₁₀
  rw [hI0, hI1]
  field_simp [hz₁, hT0]
  ring

/-! ### Zero permanent charge ($Q = 0$) flux-current identities -/

/-- Zero-permanent-charge flux parameter
$M_{00} = \frac{\lambda z_1 - z_2}{z_1^2 z_2} \alpha (r^2 - l^2)$. -/
noncomputable def M00 (z₁ z₂ lam α l r : ℝ) : ℝ :=
  (lam * z₁ - z₂) / (z₁ ^ 2 * z₂) * α * (r ^ 2 - l ^ 2)

/-- Zero-permanent-charge flux parameter
$M_{20} = \frac{\lambda z_1 - z_2}{z_1^2 z_2} (1 - \beta) (r^2 - l^2)$. -/
noncomputable def M20 (z₁ z₂ lam β l r : ℝ) : ℝ :=
  (lam * z₁ - z₂) / (z₁ ^ 2 * z₂) * (1 - β) * (r ^ 2 - l ^ 2)

/-- Definitional equation for `M00`. -/
lemma M00_def (z₁ z₂ lam α l r : ℝ) :
    M00 z₁ z₂ lam α l r = (lam * z₁ - z₂) / (z₁ ^ 2 * z₂) * α * (r ^ 2 - l ^ 2) := by rfl

/-- Definitional equation for `M20`. -/
lemma M20_def (z₁ z₂ lam β l r : ℝ) :
    M20 z₁ z₂ lam β l r = (lam * z₁ - z₂) / (z₁ ^ 2 * z₂) * (1 - β) * (r ^ 2 - l ^ 2) := by rfl

/-- Exact $Q = 0$ total-flux identity connecting $J_{11,0} + J_{21,0}$ on $[0, 1]$ with $M_{00}$
and $M_{20}$. -/
theorem Q0_totalFlux_identities {z₁ z₂ lam α β l r V : ℝ} {h : ℝ → ℝ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hα : α ≠ 0) (hβ : 1 - β ≠ 0) (hH1 : channelH h 1 ≠ 0) :
    let J₁₁₀ := outerJ11 z₁ z₂ lam h 0 1 V 0 (l / z₁) (r / z₁) 0 0 0 0
    let J₂₁₀ := outerJ21 z₁ z₂ lam h 0 1 V 0 (l / z₁) (r / z₁) 0 0 0 0
    J₁₁₀ + J₂₁₀ =
      (lam * z₁ - z₂) * (z₂ - z₁) * (r ^ 2 - l ^ 2) / (z₁ ^ 2 * z₂ ^ 2 * channelH h 1) ∧
    (lam * z₁ - z₂) * (z₂ - z₁) * (r ^ 2 - l ^ 2) / (z₁ ^ 2 * z₂ ^ 2 * channelH h 1) =
      (z₂ - z₁) / (α * z₂ * channelH h 1) * M00 z₁ z₂ lam α l r ∧
    (lam * z₁ - z₂) * (z₂ - z₁) * (r ^ 2 - l ^ 2) / (z₁ ^ 2 * z₂ ^ 2 * channelH h 1) =
      (z₂ - z₁) / (z₂ * (1 - β) * channelH h 1) * M20 z₁ z₂ lam β l r := by
  dsimp only
  have hΔ : channelH h 1 - channelH h 0 ≠ 0 := by simpa using hH1
  have hT := totalFluxT_outerJ11_outerJ21 (z₁ := z₁) (z₂ := z₂) (lam := lam) (h := h)
    (xL := 0) (xR := 1) (φL := V) (φR := 0) (cL := l / z₁) (cR := r / z₁)
    (φ₁L := 0) (φ₁R := 0) (c₁₁L := 0) (c₁₁R := 0) hz₂ hΔ
  simp only [totalFluxT_apply, channelH_zero, sub_zero, outerM_def] at hT
  refine ⟨?_, ?_, ?_⟩
  · rw [hT]; field_simp [hz₁, hz₂, hH1]; ring
  · rw [M00_def]; field_simp [hz₁, hz₂, hα, hH1]
  · rw [M20_def]; field_simp [hz₁, hz₂, hβ, hH1]

/-- Exact $Q = 0$ first-order electric current $z_1 J_{11,0} + z_2 J_{21,0}$ on $[0, 1]$. -/
theorem Q0_current_identity {z₁ z₂ lam l r V : ℝ} {h : ℝ → ℝ}
    (hz₁ : 0 < z₁) (hz₂ : z₂ ≠ 0) (hl : 0 < l) (hr : 0 < r) (hlr : l ≠ r)
    (hH1 : channelH h 1 ≠ 0) :
    let J₁₁₀ := outerJ11 z₁ z₂ lam h 0 1 V 0 (l / z₁) (r / z₁) 0 0 0 0
    let J₂₁₀ := outerJ21 z₁ z₂ lam h 0 1 V 0 (l / z₁) (r / z₁) 0 0 0 0
    z₁ * J₁₁₀ + z₂ * J₂₁₀ =
      (lam * z₁ - z₂) * (r - l) * (z₁ - z₂) /
          (z₁ * z₂ * channelH h 1 * (Real.log r - Real.log l)) *
          (2 * (r - l) / (Real.log r - Real.log l) - (r + l)) * V +
        (1 - lam) * (r - l) ^ 2 * (z₁ - z₂) /
          (z₁ * z₂ * channelH h 1 * (Real.log r - Real.log l)) := by
  dsimp only
  have hΔ : channelH h 1 - channelH h 0 ≠ 0 := by simpa using hH1
  have hI := currentI_outerJ11_outerJ21 (z₁ := z₁) (z₂ := z₂) (lam := lam) (h := h)
    (xL := 0) (xR := 1) (φL := V) (φR := 0) (cL := l / z₁) (cR := r / z₁)
    (φ₁L := 0) (φ₁R := 0) (c₁₁L := 0) (c₁₁R := 0) hz₂ hΔ
  simp only [currentI_apply, channelH_zero, sub_zero, outerN_def, outerM_def] at hI
  have hlog : Real.log (l / z₁) - Real.log (r / z₁) = -(Real.log r - Real.log l) := by
    rw [Real.log_div hl.ne' hz₁.ne', Real.log_div hr.ne' hz₁.ne']; ring
  have hlog_ne : Real.log r - Real.log l ≠ 0 := by
    intro heq
    exact hlr ((Real.log_injOn_pos hr hl (sub_eq_zero.mp heq)).symm)
  have hcr : l / z₁ - r / z₁ ≠ 0 := by
    intro heq
    have hlr' : (l - r) / z₁ = 0 := by linarith [sub_div l r z₁]
    exact hlr (sub_eq_zero.mp ((div_eq_zero_iff.mp hlr').resolve_right hz₁.ne'))
  rw [hI, hlog]
  field_simp [hz₁.ne', hz₂, hH1, hlog_ne, hcr]
  ring

/-- Symmetric-valence simplification of $M_{00}$ for $z_2 = -z_1$. -/
theorem M00_symm {z₁ lam α l r : ℝ} (hz₁ : z₁ ≠ 0) :
    M00 z₁ (-z₁) lam α l r = (lam + 1) * α / z₁ ^ 2 * (l ^ 2 - r ^ 2) := by
  rw [M00_def]; field_simp [hz₁]; ring

/-- Symmetric-valence simplification of $M_{20}$ for $z_2 = -z_1$. -/
theorem M20_symm {z₁ lam β l r : ℝ} (hz₁ : z₁ ≠ 0) :
    M20 z₁ (-z₁) lam β l r = (lam + 1) * (1 - β) / z₁ ^ 2 * (l ^ 2 - r ^ 2) := by
  rw [M20_def]; field_simp [hz₁]; ring

/-- When $z_1 > 0$, $z_2 = -z_1$, $\lambda > 0$, $\alpha > 0$, $0 < l < r$, one has
$M_{00} < 0$. -/
theorem M00_neg_of_lt {z₁ lam α l r : ℝ}
    (hz₁ : 0 < z₁) (hlam : 0 < lam) (hα : 0 < α) (hl : 0 < l) (hr : 0 < r) (hlt : l < r) :
    M00 z₁ (-z₁) lam α l r < 0 := by
  rw [M00_symm hz₁.ne']
  have hc : 0 < (lam + 1) * α / z₁ ^ 2 := by positivity
  have hd : l ^ 2 - r ^ 2 < 0 := by nlinarith
  exact mul_neg_of_pos_of_neg hc hd

/-- When $z_1 > 0$, $z_2 = -z_1$, $\lambda > 0$, $\alpha > 0$, $0 < r < l$, one has
$M_{00} > 0$. -/
theorem M00_pos_of_gt {z₁ lam α l r : ℝ}
    (hz₁ : 0 < z₁) (hlam : 0 < lam) (hα : 0 < α) (hl : 0 < l) (hr : 0 < r) (hgt : r < l) :
    0 < M00 z₁ (-z₁) lam α l r := by
  rw [M00_symm hz₁.ne']
  have hc : 0 < (lam + 1) * α / z₁ ^ 2 := by positivity
  have hd : 0 < l ^ 2 - r ^ 2 := by nlinarith
  exact mul_pos hc hd

/-! ### Section 4: First-order zero-current coefficients (`c111`, `M01`) and affine decomposition -/

/-- Zeroth-order transmembrane potential drop across $[a, b]$:
$\Phi(V) = \frac{V}{\ln l - \ln r} \ln\frac{(1 - \alpha) l + \alpha r}{(1 - \beta) l + \beta r}$. -/
noncomputable def zeroPhiV (l r α β V : ℝ) : ℝ :=
  V / (Real.log l - Real.log r) * Real.log (((1 - α) * l + α * r) / ((1 - β) * l + β * r))

/-- Zeroth-order concentration $c_{10,0}^a = \frac{1}{z_1} ((1 - \alpha) l + \alpha r)$. -/
noncomputable def zeroC10_0a (z₁ l r α : ℝ) : ℝ :=
  ((1 - α) * l + α * r) / z₁

/-- Zeroth-order concentration $c_{10,0}^b = \frac{1}{z_1} ((1 - \beta) l + \beta r)$. -/
noncomputable def zeroC10_0b (z₁ l r β : ℝ) : ℝ :=
  ((1 - β) * l + β * r) / z₁

/-- First-order (in $Q$) concentration coefficient
$c_{10,1}^a = \frac{-z_2 \alpha \Phi(V)}{z_1 - z_2} - \frac{1}{2(z_1 - z_2)}$. -/
noncomputable def zeroC10_1a (z₁ z₂ l r α β V : ℝ) : ℝ :=
  -z₂ * α * zeroPhiV l r α β V / (z₁ - z₂) - 1 / (2 * (z₁ - z₂))

/-- First-order (in $Q$) concentration coefficient
$c_{10,1}^b = \frac{z_2 (1 - \beta) \Phi(V)}{z_1 - z_2} - \frac{1}{2(z_1 - z_2)}$. -/
noncomputable def zeroC10_1b (z₁ z₂ l r α β V : ℝ) : ℝ :=
  z₂ * (1 - β) * zeroPhiV l r α β V / (z₁ - z₂) - 1 / (2 * (z₁ - z₂))

/-- Zeroth-order (in $Q$), first-order (in $d$) interface potential $\phi_{1,0}^a$ at $x = a$. -/
noncomputable def zeroPhi10_a (z₁ z₂ lam l r α V : ℝ) : ℝ :=
  (lam * z₁ - z₂) * (l - r) * V / (z₁ * z₂ * Real.log (l / r)) *
      (α * ((l + r) - α * (l - r)) / ((1 - α) * l + α * r) -
        2 / Real.log (l / r) * Real.log (l / ((1 - α) * l + α * r))) +
    (1 - lam) * (l - r) / (z₁ * z₂ * Real.log (l / r)) *
      Real.log (l / ((1 - α) * l + α * r)) -
    (1 - lam) * α * (l - r) / (z₁ * z₂)

/-- Zeroth-order (in $Q$), first-order (in $d$) interface potential $\phi_{1,0}^b$ at $x = b$. -/
noncomputable def zeroPhi10_b (z₁ z₂ lam l r β V : ℝ) : ℝ :=
  (lam * z₁ - z₂) * (l - r) * V / (z₁ * z₂ * Real.log (l / r)) *
      ((β - 1) * ((l + r) + (1 - β) * (l - r)) / ((1 - β) * l + β * r) -
        2 / Real.log (l / r) * Real.log (r / ((1 - β) * l + β * r))) +
    (1 - lam) * (l - r) / (z₁ * z₂ * Real.log (l / r)) *
      Real.log (r / ((1 - β) * l + β * r)) +
    (1 - lam) * (1 - β) * (l - r) / (z₁ * z₂)

/-- First-order (in both $d$ and $Q$) cation concentration $c_{11,1}^a$ at $x = a$. -/
noncomputable def zeroC11_1a (z₁ z₂ lam l r α β V : ℝ) : ℝ :=
  2 * (lam * z₁ - z₂) * α / (z₂ * (z₁ - z₂)) * zeroPhiV l r α β V *
      ((2 * β - α - 1) * l + (α ^ 2 - β ^ 2) * (l - r) - β * r) -
    z₂ * α / (z₁ - z₂) * (zeroPhi10_a z₁ z₂ lam l r α V - zeroPhi10_b z₁ z₂ lam l r β V) -
    (1 - lam) * (l - r) * α * (α - β) / (2 * z₁ * (z₁ - z₂)) +
    2 * (lam * z₁ - z₂) / z₂ *
      ((1 - α) * zeroC10_1a z₁ z₂ l r α β V * zeroC10_0a z₁ l r α +
        α * zeroC10_1b z₁ z₂ l r α β V * zeroC10_0b z₁ l r β) +
    (lam * (z₁ - z₂) + lam * z₁ - z₂) / (2 * z₂ * (z₁ - z₂)) *
      ((1 - α) * zeroC10_0a z₁ l r α + α * zeroC10_0b z₁ l r β)

/-- First-order (in both $d$ and $Q$) anion concentration $c_{21,1}^a = -(z_1 / z_2) c_{11,1}^a$
from the electroneutrality relation $z_1 c_{11,1}^a + z_2 c_{21,1}^a = 0$. -/
noncomputable def zeroC21_1a (z₁ z₂ lam l r α β V : ℝ) : ℝ :=
  -(z₁ / z₂) * zeroC11_1a z₁ z₂ lam l r α β V

/-- First-order (in $Q$) zero-current flux coefficient $M_{01}(V)$. -/
noncomputable def M01 (z₁ z₂ lam l r α β V : ℝ) : ℝ :=
  2 * (lam * z₁ - z₂) / z₂ * zeroC10_1a z₁ z₂ l r α β V * zeroC10_0a z₁ l r α +
    lam / (2 * z₂) * zeroC10_0a z₁ l r α +
    (lam * z₁ - z₂) / (2 * z₂ * (z₁ - z₂)) * zeroC10_0a z₁ l r α +
    z₂ / (z₁ - z₂) * (zeroC11_1a z₁ z₂ lam l r α β V + zeroC21_1a z₁ z₂ lam l r α β V)

/-- First-order zero-current flux $J_{11} = (M_{00} + M_{01}(V) Q) / H(a)$. -/
noncomputable def zeroCurrentJ11 (z₁ z₂ lam H_a α l r β V Q : ℝ) : ℝ :=
  (M00 z₁ z₂ lam α l r + M01 z₁ z₂ lam l r α β V * Q) / H_a

/-- Slope $\partial M_{01} / \partial V$ of $M_{01}(V)$ for symmetric valences $z_2 = -z_1$. -/
noncomputable def M01Slope (z₁ lam l r α β : ℝ) : ℝ :=
  M01 z₁ (-z₁) lam l r α β 1 - M01 z₁ (-z₁) lam l r α β 0

/-- Intercept $M_{01}(0)$ of $M_{01}(V)$ for symmetric valences $z_2 = -z_1$. -/
noncomputable def M01Intercept (z₁ lam l r α β : ℝ) : ℝ :=
  M01 z₁ (-z₁) lam l r α β 0

/-- Definitional equation for `zeroPhiV`. -/
lemma zeroPhiV_def (l r α β V : ℝ) :
    zeroPhiV l r α β V =
      V / (Real.log l - Real.log r) *
        Real.log (((1 - α) * l + α * r) / ((1 - β) * l + β * r)) := by rfl

/-- Definitional equation for `zeroC10_0a`. -/
lemma zeroC10_0a_def (z₁ l r α : ℝ) :
    zeroC10_0a z₁ l r α = ((1 - α) * l + α * r) / z₁ := by rfl

/-- Definitional equation for `zeroC10_0b`. -/
lemma zeroC10_0b_def (z₁ l r β : ℝ) :
    zeroC10_0b z₁ l r β = ((1 - β) * l + β * r) / z₁ := by rfl

/-- Definitional equation for `zeroC10_1a`. -/
lemma zeroC10_1a_def (z₁ z₂ l r α β V : ℝ) :
    zeroC10_1a z₁ z₂ l r α β V =
      -z₂ * α * zeroPhiV l r α β V / (z₁ - z₂) - 1 / (2 * (z₁ - z₂)) := by rfl

/-- Definitional equation for `zeroC10_1b`. -/
lemma zeroC10_1b_def (z₁ z₂ l r α β V : ℝ) :
    zeroC10_1b z₁ z₂ l r α β V =
      z₂ * (1 - β) * zeroPhiV l r α β V / (z₁ - z₂) - 1 / (2 * (z₁ - z₂)) := by rfl

/-- Definitional equation for `zeroPhi10_a`. -/
lemma zeroPhi10_a_def (z₁ z₂ lam l r α V : ℝ) :
    zeroPhi10_a z₁ z₂ lam l r α V =
      (lam * z₁ - z₂) * (l - r) * V / (z₁ * z₂ * Real.log (l / r)) *
          (α * ((l + r) - α * (l - r)) / ((1 - α) * l + α * r) -
            2 / Real.log (l / r) * Real.log (l / ((1 - α) * l + α * r))) +
        (1 - lam) * (l - r) / (z₁ * z₂ * Real.log (l / r)) *
          Real.log (l / ((1 - α) * l + α * r)) -
        (1 - lam) * α * (l - r) / (z₁ * z₂) := by rfl

/-- Definitional equation for `zeroPhi10_b`. -/
lemma zeroPhi10_b_def (z₁ z₂ lam l r β V : ℝ) :
    zeroPhi10_b z₁ z₂ lam l r β V =
      (lam * z₁ - z₂) * (l - r) * V / (z₁ * z₂ * Real.log (l / r)) *
          ((β - 1) * ((l + r) + (1 - β) * (l - r)) / ((1 - β) * l + β * r) -
            2 / Real.log (l / r) * Real.log (r / ((1 - β) * l + β * r))) +
        (1 - lam) * (l - r) / (z₁ * z₂ * Real.log (l / r)) *
          Real.log (r / ((1 - β) * l + β * r)) +
        (1 - lam) * (1 - β) * (l - r) / (z₁ * z₂) := by rfl

/-- Definitional equation for `zeroC11_1a`. -/
lemma zeroC11_1a_def (z₁ z₂ lam l r α β V : ℝ) :
    zeroC11_1a z₁ z₂ lam l r α β V =
      2 * (lam * z₁ - z₂) * α / (z₂ * (z₁ - z₂)) * zeroPhiV l r α β V *
          ((2 * β - α - 1) * l + (α ^ 2 - β ^ 2) * (l - r) - β * r) -
        z₂ * α / (z₁ - z₂) *
          (zeroPhi10_a z₁ z₂ lam l r α V - zeroPhi10_b z₁ z₂ lam l r β V) -
        (1 - lam) * (l - r) * α * (α - β) / (2 * z₁ * (z₁ - z₂)) +
        2 * (lam * z₁ - z₂) / z₂ *
          ((1 - α) * zeroC10_1a z₁ z₂ l r α β V * zeroC10_0a z₁ l r α +
            α * zeroC10_1b z₁ z₂ l r α β V * zeroC10_0b z₁ l r β) +
        (lam * (z₁ - z₂) + lam * z₁ - z₂) / (2 * z₂ * (z₁ - z₂)) *
          ((1 - α) * zeroC10_0a z₁ l r α + α * zeroC10_0b z₁ l r β) := by rfl

/-- Definitional equation for `zeroC21_1a`. -/
lemma zeroC21_1a_def (z₁ z₂ lam l r α β V : ℝ) :
    zeroC21_1a z₁ z₂ lam l r α β V = -(z₁ / z₂) * zeroC11_1a z₁ z₂ lam l r α β V := by rfl

/-- Definitional equation for `M01`. -/
lemma M01_def (z₁ z₂ lam l r α β V : ℝ) :
    M01 z₁ z₂ lam l r α β V =
      2 * (lam * z₁ - z₂) / z₂ * zeroC10_1a z₁ z₂ l r α β V * zeroC10_0a z₁ l r α +
        lam / (2 * z₂) * zeroC10_0a z₁ l r α +
        (lam * z₁ - z₂) / (2 * z₂ * (z₁ - z₂)) * zeroC10_0a z₁ l r α +
        z₂ / (z₁ - z₂) * (zeroC11_1a z₁ z₂ lam l r α β V + zeroC21_1a z₁ z₂ lam l r α β V) := by
  rfl

/-- Definitional equation for `zeroCurrentJ11`. -/
lemma zeroCurrentJ11_def (z₁ z₂ lam H_a α l r β V Q : ℝ) :
    zeroCurrentJ11 z₁ z₂ lam H_a α l r β V Q =
      (M00 z₁ z₂ lam α l r + M01 z₁ z₂ lam l r α β V * Q) / H_a := by rfl

/-- Definitional equation for `M01Slope`. -/
lemma M01Slope_def (z₁ lam l r α β : ℝ) :
    M01Slope z₁ lam l r α β =
      M01 z₁ (-z₁) lam l r α β 1 - M01 z₁ (-z₁) lam l r α β 0 := by rfl

/-- Definitional equation for `M01Intercept`. -/
lemma M01Intercept_def (z₁ lam l r α β : ℝ) :
    M01Intercept z₁ lam l r α β = M01 z₁ (-z₁) lam l r α β 0 := by rfl

/-- Electroneutrality relation $z_1 c_{11,1}^a + z_2 c_{21,1}^a = 0$ for `zeroC11_1a` and
`zeroC21_1a`. -/
theorem zeroC11_1a_electroneutral {z₁ z₂ lam l r α β V : ℝ} (hz₂ : z₂ ≠ 0) :
    z₁ * zeroC11_1a z₁ z₂ lam l r α β V + z₂ * zeroC21_1a z₁ z₂ lam l r α β V = 0 := by
  rw [zeroC21_1a_def]; field_simp [hz₂]; ring

/-- Exact affine decomposition $M_{01}(V) = \mathrm{M01Slope} \cdot V + \mathrm{M01Intercept}$
for symmetric valences $z_2 = -z_1$. -/
theorem M01_eq_affine (z₁ lam l r α β V : ℝ) :
    M01 z₁ (-z₁) lam l r α β V =
      M01Slope z₁ lam l r α β * V + M01Intercept z₁ lam l r α β := by
  simp only [M01Slope_def, M01Intercept_def, M01_def, zeroC21_1a_def, zeroC11_1a_def,
    zeroPhi10_a_def, zeroPhi10_b_def, zeroC10_1a_def, zeroC10_1b_def, zeroC10_0a_def,
    zeroC10_0b_def, zeroPhiV_def]
  ring

/-- Partial derivative of `zeroCurrentJ11` with respect to the transmembrane potential $V$. -/
theorem hasDerivAt_zeroCurrentJ11_V (z₁ lam H_a α l r β V Q : ℝ) :
    HasDerivAt (fun v ↦ zeroCurrentJ11 z₁ (-z₁) lam H_a α l r β v Q)
      (Q / H_a * M01Slope z₁ lam l r α β) V := by
  have heq : (fun v ↦ zeroCurrentJ11 z₁ (-z₁) lam H_a α l r β v Q) =
      fun v ↦ (M00 z₁ (-z₁) lam α l r + M01Intercept z₁ lam l r α β * Q) / H_a +
        (Q / H_a * M01Slope z₁ lam l r α β) * v := by
    ext v
    rw [zeroCurrentJ11_def, M01_eq_affine]
    ring
  rw [heq]
  simpa using (hasDerivAt_const V
    ((M00 z₁ (-z₁) lam α l r + M01Intercept z₁ lam l r α β * Q) / H_a)).fun_add
      ((hasDerivAt_id V).const_mul (Q / H_a * M01Slope z₁ lam l r α β))

/-- Partial derivative of `zeroCurrentJ11` with respect to the permanent charge $Q$. -/
theorem hasDerivAt_zeroCurrentJ11_Q (z₁ lam H_a α l r β V Q : ℝ) :
    HasDerivAt (fun q ↦ zeroCurrentJ11 z₁ (-z₁) lam H_a α l r β V q)
      (M01 z₁ (-z₁) lam l r α β V / H_a) Q := by
  have heq : (fun q ↦ zeroCurrentJ11 z₁ (-z₁) lam H_a α l r β V q) =
      fun q ↦ M00 z₁ (-z₁) lam α l r / H_a + (M01 z₁ (-z₁) lam l r α β V / H_a) * q := by
    ext q
    rw [zeroCurrentJ11_def]
    ring
  rw [heq]
  simpa using (hasDerivAt_const Q (M00 z₁ (-z₁) lam α l r / H_a)).fun_add
    ((hasDerivAt_id Q).const_mul (M01 z₁ (-z₁) lam l r α β V / H_a))

private lemma log_diff_identity {l r la lb : ℝ}
    (hl : 0 < l) (hr : 0 < r) (hla : 0 < la) (hlb : 0 < lb) :
    Real.log (l / la) - Real.log (r / lb) = Real.log (l / r) - Real.log (la / lb) := by
  rw [Real.log_div hl.ne' hla.ne', Real.log_div hr.ne' hlb.ne',
    Real.log_div hl.ne' hr.ne', Real.log_div hla.ne' hlb.ne']
  ring

/-- Explicit $(1 - \lambda)$ factorization of `M01Intercept` for positive concentrations and
$l \neq r$. -/
theorem M01Intercept_eq_one_sub_lam_mul {z₁ lam l r α β : ℝ}
    (hz₁ : z₁ ≠ 0) (hl : 0 < l) (hr : 0 < r) (hlr : l ≠ r)
    (hla : 0 < (1 - α) * l + α * r) (hlb : 0 < (1 - β) * l + β * r) :
    M01Intercept z₁ lam l r α β =
      -(1 - lam) * α * (l - r) / (2 * z₁ ^ 2) *
        (Real.log (((1 - α) * l + α * r) / ((1 - β) * l + β * r)) / Real.log (l / r) + α - β) := by
  have hL : Real.log (l / r) ≠ 0 := by
    rw [Real.log_div hl.ne' hr.ne']
    exact sub_ne_zero.mpr fun h ↦ hlr (Real.log_injOn_pos hl hr h)
  have hlog : Real.log (l / ((1 - α) * l + α * r)) =
      Real.log (r / ((1 - β) * l + β * r)) + Real.log (l / r) -
        Real.log (((1 - α) * l + α * r) / ((1 - β) * l + β * r)) := by
    linarith [log_diff_identity hl hr hla hlb]
  simp only [M01Intercept_def, M01_def, zeroC21_1a_def, zeroC11_1a_def, zeroPhi10_a_def,
    zeroPhi10_b_def, zeroC10_1a_def, zeroC10_1b_def, zeroC10_0a_def, zeroC10_0b_def, zeroPhiV_def]
  rw [hlog]
  field_simp [hz₁, hL]
  ring

/-- When $\lambda = 1$ (equal ion diameters), `M01Intercept` vanishes identically. -/
theorem M01Intercept_lam_one {z₁ l r α β : ℝ} (hz₁ : z₁ ≠ 0) :
    M01Intercept z₁ 1 l r α β = 0 := by
  simp only [M01Intercept_def, M01_def, zeroC21_1a_def, zeroC11_1a_def, zeroPhi10_a_def,
    zeroPhi10_b_def, zeroC10_1a_def, zeroC10_1b_def, zeroC10_0a_def, zeroC10_0b_def, zeroPhiV_def]
  have h2z : z₁ - -z₁ ≠ 0 := by
    have : z₁ - -z₁ = 2 * z₁ := by ring
    rw [this]; exact mul_ne_zero two_ne_zero hz₁
  field_simp [hz₁, h2z]
  ring

/-- Simplified closed-form representation of `M01Slope` in terms of $L = \ln(l/r)$ and
$A = \ln(((1-\alpha)l + \alpha r) / ((1-\beta)l + \beta r))$. -/
theorem M01Slope_eq_simplified {z₁ lam l r α β : ℝ}
    (hz₁ : z₁ ≠ 0) (hl : 0 < l) (hr : 0 < r) (hlr : l ≠ r)
    (hla : 0 < (1 - α) * l + α * r) (hlb : 0 < (1 - β) * l + β * r) :
    let la := (1 - α) * l + α * r
    let lb := (1 - β) * l + β * r
    let L := Real.log (l / r)
    let A := Real.log (la / lb)
    M01Slope z₁ lam l r α β =
      α * (lam + 1) / z₁ *
        (2 * ((α ^ 2 - β ^ 2) * (l - r) - (α - 2 * β + 1) * l - β * r) * (A / L) +
          ((l - r) / L) *
            (A / L +
              (α - β) * (α * β * (l - r) ^ 2 - (α + β) * l * (l - r) + l * (l + r)) /
                (2 * la * lb))) := by
  dsimp only
  set la := (1 - α) * l + α * r with hla_def
  set lb := (1 - β) * l + β * r with hlb_def
  have hL : Real.log (l / r) ≠ 0 := by
    rw [Real.log_div hl.ne' hr.ne']
    exact sub_ne_zero.mpr fun h ↦ hlr (Real.log_injOn_pos hl hr h)
  have hLsub : Real.log l - Real.log r = Real.log (l / r) := (Real.log_div hl.ne' hr.ne').symm
  have hlog : Real.log (l / la) =
      Real.log (r / lb) + Real.log (l / r) - Real.log (la / lb) := by
    linarith [log_diff_identity hl hr hla hlb]
  simp only [M01Slope_def, M01_def, zeroC21_1a_def, zeroC11_1a_def, zeroPhi10_a_def,
    zeroPhi10_b_def, zeroC10_1a_def, zeroC10_1b_def, zeroC10_0a_def, zeroC10_0b_def, zeroPhiV_def]
  rw [← hla_def, ← hlb_def, hLsub, hlog]
  field_simp [hz₁, hL, hla.ne', hlb.ne']
  rw [hla_def, hlb_def]
  ring

end Papers.arxiv_2203_09113
