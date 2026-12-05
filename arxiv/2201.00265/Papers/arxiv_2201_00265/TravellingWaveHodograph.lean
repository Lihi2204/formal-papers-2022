module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lucy E. Barnes and Andrew N. W. Hone,
"Similarity reductions of peakon equations: the $b$-family", arXiv:2201.00265 (v1),
https://arxiv.org/abs/2201.00265 (DOI: 10.1134/S0040577922080104). Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2201_00265.TravellingWaves

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2201_00265.Variational

/-!
# Section 2 (Part II): Hodograph Transformation, Reciprocal Reduction, and Theorem 2.1

This module formalizes Sections 2.5–2.6 (lines 509–570) of Lucy E. Barnes and Andrew N. W. Hone,
*"Similarity reductions of peakon equations: the $b$-family"* (`arXiv:2201.00265v1`), covering
the reciprocal travelling-wave reduction, the hodograph transformation
$\mathrm{d}Z = P(z)\,\mathrm{d}z$, the hodograph action $L^*$ and Hamiltonian $h^*$, the
Ermakov–Pinney potential $V(Z)$, the forward and constructive parametric Theorem 2.1, and the
sign repair in eq. (2.12).

## Main declarations

* `Papers.arxiv_2201_00265.reciprocalTravellingField`,
  `Papers.arxiv_2201_00265.reciprocalTravelling_inv_deriv_sub`,
  `Papers.arxiv_2201_00265.ermakovPotential_reciprocalTravellingField`: travelling-wave reduction
  $p(X, T) = P(X - d T)$, $u(X, T) = U(X - d T)$ of the reciprocal PDE and
  Ermakov potential.
* `Papers.arxiv_2201_00265.hodographPolyFStar`,
  `Papers.arxiv_2201_00265.travellingWavePolyF_eq_sq_mul_hodographPolyFStar`,
  `Papers.arxiv_2201_00265.hodograph_deriv_relation`,
  `Papers.arxiv_2201_00265.hodograph_first_order_iff`: hodograph transformation
  $\mathrm{d}Z = P(z)\,\mathrm{d}z$ and first-order ODE $P_Z^2 = F^*(P)$.
* `Papers.arxiv_2201_00265.hodographProfileJetLagrangian`,
  `Papers.arxiv_2201_00265.hodographProfileJetLagrangian_eq`,
  `Papers.arxiv_2201_00265.eulerLagrange1D_hodographProfileJetLagrangian`,
  `Papers.arxiv_2201_00265.hodographProfileHamiltonian`,
  `Papers.arxiv_2201_00265.hodographProfileHamiltonian_eq`,
  `Papers.arxiv_2201_00265.hodographProfileHamiltonian_eq_zero_iff`,
  `Papers.arxiv_2201_00265.hasDerivAt_hodographProfileHamiltonian_of_eulerLagrange`: hodograph
  action Lagrangian $L^*$, its `TauCeti.eulerLagrange1D` equation, and its Legendre Hamiltonian
  $h^*$ whose zero level set recovers $P_Z^2 = F^*(P)$.
* `Papers.arxiv_2201_00265.hodographTravellingPotential`,
  `Papers.arxiv_2201_00265.ermakovPotential_eq_hodographTravellingPotential`,
  `Papers.arxiv_2201_00265.reciprocalPDEResidual_reciprocalTravellingField_eq_zero`,
  `Papers.arxiv_2201_00265.isReciprocalBFamilySolOn_of_hodographPolyFStar`: Ermakov potential
  $V = \frac{b}{2 d (b - 1)} P^{b - 1} - \frac{e}{4}$ and lift to
  `IsReciprocalBFamilySolOn`.
* `Papers.arxiv_2201_00265.travellingWave_hodograph_forward`,
  `Papers.arxiv_2201_00265.travellingWave_hodograph_parametric_repaired`,
  `Papers.arxiv_2201_00265.travellingWave_hodograph_repaired_constructive`,
  `travellingWave_hodograph_printed_sign_counterexample`: Theorem 2.1, constructive
  `exists_schrodinger_product_of_pos` + `ContDiffAt.localInverse`
  inversion, and disproof of the printed sign $U(Z) = c + d / P(Z)$.

## Source correspondence

* `main.tex` (`arXiv:2201.00265v1`, Section 2, lines 509–570):
  - Lines 509–516: `reciprocalTravellingField`, `reciprocalTravelling_inv_deriv_sub`.
  -  (eq. 2.8) and  (eq. 2.9): `hodographPolyFStar`,
    `travellingWavePolyF_eq_sq_mul_hodographPolyFStar`, `hodograph_deriv_relation`,
    `hodograph_first_order_iff`.
  - Lines 527–529: `hodographProfileJetLagrangian`, `hodographProfileJetLagrangian_eq`,
    `eulerLagrange1D_hodographProfileJetLagrangian`, `hodographProfileHamiltonian`,
    `hodographProfileHamiltonian_eq`, `hodographProfileHamiltonian_eq_zero_iff`,
    `hasDerivAt_hodographProfileHamiltonian_of_eulerLagrange`.
  -  (eq. 2.10) and  (eq. 2.11):
    `ermakovPotential_reciprocalTravellingField`, `hodographTravellingPotential`,
    `ermakovPotential_eq_hodographTravellingPotential`,
    `reciprocalPDEResidual_reciprocalTravellingField_eq_zero`,
    `isReciprocalBFamilySolOn_of_hodographPolyFStar`.
  - Theorem 2.1 ,  (eq. 2.12), and  (eq. 2.13):
    `travellingWave_hodograph_forward`, `travellingWave_hodograph_parametric_repaired`,
    `travellingWave_hodograph_repaired_constructive`,
    `travellingWave_hodograph_printed_sign_counterexample`.

## Formalization Notes

* `main.tex:543` (`arXiv:2201.00265v1`, Theorem 2.1,
  ): prints $U(Z) = c + d / P(Z)$, whereas the conservation integral
  $(U - c) P + d = 0$ gives $U(Z) = c - d / P(Z)$. Disproved under all hypotheses
  of Theorem 2.1 in `travellingWave_hodograph_printed_sign_counterexample` and repaired in
  `travellingWave_hodograph_parametric_repaired` and
  `travellingWave_hodograph_repaired_constructive`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2201_00265

private lemma hasDerivAt_deriv_comp {f g : ℝ → ℝ} {x : ℝ}
    (hf : ∀ᶠ y in 𝓝 (g x), DifferentiableAt ℝ f y)
    (hdf : DifferentiableAt ℝ (deriv f) (g x))
    (hg : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y)
    (hdg : DifferentiableAt ℝ (deriv g) x) :
    HasDerivAt (deriv (fun y ↦ f (g y)))
      (deriv (deriv f) (g x) * (deriv g x) ^ 2 + deriv f (g x) * deriv (deriv g) x) x := by
  have h1 : deriv (fun y ↦ f (g y)) =ᶠ[𝓝 x] fun y ↦ deriv f (g y) * deriv g y := by
    have hmem : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f (g y) :=
      hg.self_of_nhds.continuousAt.eventually hf
    filter_upwards [hmem, hg] with y hfy hgy
    exact (hfy.hasDerivAt.comp y hgy.hasDerivAt).deriv
  have h2 : HasDerivAt (fun y ↦ deriv f (g y) * deriv g y)
      ((deriv (deriv f) (g x) * deriv g x) * deriv g x +
        deriv f (g x) * deriv (deriv g) x) x :=
    (hdf.hasDerivAt.comp x hg.self_of_nhds.hasDerivAt).fun_mul hdg.hasDerivAt
  refine (h2.congr_of_eventuallyEq h1).congr_deriv ?_
  ring

/-! ### 2.5 Hodograph transformation, reciprocal reduction, and action $L^*$ -/

/-- The hodograph-transformed polynomial/power function
$F^*(P) = 1 - 2 c d^{-1} P + e P^2 - \frac{2 P^{b+1}}{d(b - 1)}$
in $\bigl(\frac{\mathrm{d}P}{\mathrm{d}Z}\bigr)^2 = F^*(P)$ (, eq. 2.9). -/
def hodographPolyFStar (b c d e P : ℝ) : ℝ :=
  1 - 2 * c * d⁻¹ * P + e * P ^ 2 - 2 * P ^ (b + 1) / (d * (b - 1))

/-- Definitional formula for `hodographPolyFStar`. -/
theorem hodographPolyFStar_def (b c d e P : ℝ) :
    hodographPolyFStar b c d e P =
      1 - 2 * c * d⁻¹ * P + e * P ^ 2 - 2 * P ^ (b + 1) / (d * (b - 1)) := by rfl

@[simp, grind =]
theorem hodographPolyFStar_apply (b c d e P : ℝ) :
    hodographPolyFStar b c d e P =
      1 - 2 * c * d⁻¹ * P + e * P ^ 2 - 2 * P ^ (b + 1) / (d * (b - 1)) := by rfl

/-- For $P > 0$, $F(P) = P^2 F^*(P)$ relates (\ref{trav1st}) and (\ref{hod1st}). -/
theorem travellingWavePolyF_eq_sq_mul_hodographPolyFStar (b c d e : ℝ) {P : ℝ} (hP : 0 < P) :
    travellingWavePolyF b c d e P = P ^ 2 * hodographPolyFStar b c d e P := by
  rw [travellingWavePolyF_def, hodographPolyFStar_def]
  have hrpow : P ^ (b + 3) = P ^ 2 * P ^ (b + 1) := by
    have h1 : P ^ (b + 3) = P ^ ((b + 1) + 2) := by congr 1; ring
    rw [h1, Real.rpow_add hP, Real.rpow_two]
    ring
  rw [hrpow]
  ring

/-- **Hodograph derivative transformation (, eq. 2.8)**: along an inverse hodograph
coordinate $z = z(Z)$ satisfying $\frac{\mathrm{d}z}{\mathrm{d}Z} = \frac{1}{P(z(Z))}$,
$\frac{\mathrm{d}}{\mathrm{d}Z}\big(P(z(Z))\big) = \frac{P_z(z(Z))}{P(z(Z))}$. -/
theorem hodograph_deriv_relation (P z_of_Z : ℝ → ℝ) (Z : ℝ)
    (hz : HasDerivAt z_of_Z (1 / P (z_of_Z Z)) Z)
    (hP : DifferentiableAt ℝ P (z_of_Z Z)) :
    deriv (fun Y ↦ P (z_of_Z Y)) Z = deriv P (z_of_Z Z) / P (z_of_Z Z) :=
  (hP.hasDerivAt.comp Z hz).deriv.trans (by ring)

/-- **Equivalence of (\ref{trav1st}) and (\ref{hod1st})**: for $P(z(Z)) > 0$ with
$P_z(z(Z)) = P(z(Z)) \frac{\mathrm{d}}{\mathrm{d}Z} P(z(Z))$, $P_z^2 = F(P)$ holds if and only if
$P_Z^2 = F^*(P)$. -/
theorem hodograph_first_order_iff (b c d e : ℝ) (P z_of_Z : ℝ → ℝ) (Z : ℝ)
    (hP_pos : 0 < P (z_of_Z Z))
    (hchain : deriv P (z_of_Z Z) = P (z_of_Z Z) * deriv (fun Y ↦ P (z_of_Z Y)) Z) :
    (deriv P (z_of_Z Z)) ^ 2 = travellingWavePolyF b c d e (P (z_of_Z Z)) ↔
      (deriv (fun Y ↦ P (z_of_Z Y)) Z) ^ 2 = hodographPolyFStar b c d e (P (z_of_Z Z)) := by
  have hP2_ne : (P (z_of_Z Z)) ^ 2 ≠ 0 := pow_ne_zero 2 hP_pos.ne'
  rw [hchain, mul_pow, travellingWavePolyF_eq_sq_mul_hodographPolyFStar b c d e hP_pos]
  exact mul_right_inj' hP2_ne

/-- The travelling-wave ansatz $p(X, T) = P(X - d T)$ in reciprocal coordinates $(X, T)$ moving at
velocity $d$ (`main.tex`, line 514). -/
def reciprocalTravellingField (d : ℝ) (P : ℝ → ℝ) (X T : ℝ) : ℝ :=
  P (X - d * T)

/-- Definitional formula for `reciprocalTravellingField`. -/
theorem reciprocalTravellingField_def (d : ℝ) (P : ℝ → ℝ) (X T : ℝ) :
    reciprocalTravellingField d P X T = P (X - d * T) := by rfl

@[simp, grind =]
theorem reciprocalTravellingField_apply (d : ℝ) (P : ℝ → ℝ) (X T : ℝ) :
    reciprocalTravellingField d P X T = P (X - d * T) := by rfl

/-- **Reciprocal conservation law reduction (`main.tex`, lines 513–515)**: under the travelling-wave
ansatz $p(X, T) = P(X - d T)$ and $u(X, T) = U(X - d T)$ in reciprocal coordinates,
$(p^{-1})_T - u_X = -\frac{\mathrm{d}}{\mathrm{d}Z}(U + d P^{-1})\big|_{Z = X - d T}$. -/
theorem reciprocalTravelling_inv_deriv_sub (d : ℝ) (U P : ℝ → ℝ) (X T : ℝ)
    (hU : DifferentiableAt ℝ U (X - d * T))
    (hP : DifferentiableAt ℝ P (X - d * T))
    (hP_ne : P (X - d * T) ≠ 0) :
    deriv (fun s ↦ 1 / reciprocalTravellingField d P X s) T -
        deriv (fun Y ↦ U (Y - d * T)) X =
      deriv (fun Z ↦ -(U Z + d / P Z)) (X - d * T) := by
  have hargT : HasDerivAt (fun s : ℝ ↦ X - d * s) (-d) T :=
    ((hasDerivAt_const T X).sub ((hasDerivAt_id' T).const_mul d)).congr_deriv (by ring)
  have hPs : HasDerivAt (fun s ↦ reciprocalTravellingField d P X s)
      (deriv P (X - d * T) * (-d)) T := by
    rw [show (fun s ↦ reciprocalTravellingField d P X s) = fun s ↦ P (X - d * s) from
      funext (reciprocalTravellingField_apply d P X)]
    exact hP.hasDerivAt.comp T hargT
  have hinv : HasDerivAt (fun s ↦ 1 / reciprocalTravellingField d P X s)
      (d * deriv P (X - d * T) / (P (X - d * T)) ^ 2) T := by
    refine ((hasDerivAt_const T (1 : ℝ)).fun_div hPs
      (by rw [reciprocalTravellingField_apply]; exact hP_ne)).congr_deriv ?_
    rw [reciprocalTravellingField_apply]
    ring
  have hUX : HasDerivAt (fun Y ↦ U (Y - d * T)) (deriv U (X - d * T)) X := by
    have hargX : HasDerivAt (fun Y : ℝ ↦ Y - d * T) 1 X := (hasDerivAt_id' X).sub_const (d * T)
    exact (hU.hasDerivAt.comp X hargX).congr_deriv (mul_one _)
  have hZ : HasDerivAt (fun Z ↦ -(U Z + d / P Z))
      (-(deriv U (X - d * T) + (-d * deriv P (X - d * T)) / (P (X - d * T)) ^ 2))
      (X - d * T) := by
    have hd_div : HasDerivAt (fun Z ↦ d / P Z)
        (-d * deriv P (X - d * T) / (P (X - d * T)) ^ 2) (X - d * T) := by
      refine ((hasDerivAt_const (X - d * T) d).fun_div hP.hasDerivAt hP_ne).congr_deriv ?_
      ring
    exact (hU.hasDerivAt.add hd_div).fun_neg
  rw [hinv.deriv, hUX.deriv, hZ.deriv]
  ring

/-- **Ermakov potential under reciprocal travelling-wave reduction (`main.tex`, line 529)**:
for $p(X, T) = P(X - d T)$, the spatial Ermakov potential of $p(\cdot, T)$ at $X$ coincides with
`ermakovPotential P (X - d * T)`. -/
theorem ermakovPotential_reciprocalTravellingField (d : ℝ) (P : ℝ → ℝ) (X T : ℝ) :
    ermakovPotential (fun Y ↦ reciprocalTravellingField d P Y T) X =
      ermakovPotential P (X - d * T) := by
  have hfn : (fun Y ↦ reciprocalTravellingField d P Y T) = fun Y ↦ P (Y - d * T) :=
    funext fun Y ↦ reciprocalTravellingField_apply d P Y T
  have h1 : deriv (fun Y ↦ P (Y - d * T)) = fun Y ↦ deriv P (Y - d * T) :=
    funext fun Y ↦ deriv_comp_sub_const P (d * T) Y
  have h1_at : deriv (fun Y ↦ P (Y - d * T)) X = deriv P (X - d * T) :=
    deriv_comp_sub_const P (d * T) X
  have h2 : deriv (deriv (fun Y ↦ P (Y - d * T))) X = deriv (deriv P) (X - d * T) := by
    rw [h1]
    exact deriv_comp_sub_const (deriv P) (d * T) X
  rw [hfn, ermakovPotential_apply, ermakovPotential_apply, h2, h1_at]

/-- The travelling wave Ermakov–Pinney potential
$V(P) = \frac{b}{2 d (b - 1)} P^{b - 1} - \frac{e}{4}$ (, eq. 2.11). -/
def hodographTravellingPotential (b d e P : ℝ) : ℝ :=
  b / (2 * d * (b - 1)) * P ^ (b - 1) - e / 4

/-- Definitional formula for `hodographTravellingPotential`. -/
theorem hodographTravellingPotential_def (b d e P : ℝ) :
    hodographTravellingPotential b d e P =
      b / (2 * d * (b - 1)) * P ^ (b - 1) - e / 4 := by rfl

@[simp, grind =]
theorem hodographTravellingPotential_apply (b d e P : ℝ) :
    hodographTravellingPotential b d e P =
      b / (2 * d * (b - 1)) * P ^ (b - 1) - e / 4 := by rfl

/-- **Ermakov potential identity (, , eqs. 2.10–2.11)**: if $P(Z) > 0$
satisfies $P_Z^2 = F^*(P)$ near $Z$ with $P_Z(Z) \ne 0$, $b \ne 1$, and $d \ne 0$, then
`ermakovPotential P Z = hodographTravellingPotential b d e (P Z)`. -/
theorem ermakovPotential_eq_hodographTravellingPotential {b c d e : ℝ} (hb : b ≠ 1) (hd : d ≠ 0)
    (P : ℝ → ℝ) (Z : ℝ)
    (hP_pos : 0 < P Z)
    (hdP_ne : deriv P Z ≠ 0)
    (hP_diff : DifferentiableAt ℝ P Z)
    (hdP_diff : DifferentiableAt ℝ (deriv P) Z)
    (hfirst : ∀ᶠ Y in 𝓝 Z, (deriv P Y) ^ 2 = hodographPolyFStar b c d e (P Y)) :
    ermakovPotential P Z = hodographTravellingPotential b d e (P Z) := by
  have hb1 : b - 1 ≠ 0 := sub_ne_zero.mpr hb
  have hPZ : P Z ≠ 0 := hP_pos.ne'
  have hF_deriv : HasDerivAt (fun Y ↦ hodographPolyFStar b c d e (P Y))
      ((-2 * c * d⁻¹ + 2 * e * P Z - 2 * (b + 1) * (P Z) ^ b / (d * (b - 1))) * deriv P Z) Z := by
    rw [show (fun Y ↦ hodographPolyFStar b c d e (P Y)) =
        fun Y ↦ 1 - 2 * c * d⁻¹ * P Y + e * (P Y) ^ 2 -
          2 * (P Y) ^ (b + 1) / (d * (b - 1)) from
      funext fun Y ↦ hodographPolyFStar_def b c d e (P Y)]
    have hp1 : HasDerivAt (fun Y ↦ 1 - 2 * c * d⁻¹ * P Y) (-2 * c * d⁻¹ * deriv P Z) Z := by
      refine ((hasDerivAt_const Z (1 : ℝ)).sub
        (hP_diff.hasDerivAt.const_mul (2 * c * d⁻¹))).congr_deriv ?_
      ring
    have hp2 : HasDerivAt (fun Y ↦ e * (P Y) ^ 2) (2 * e * P Z * deriv P Z) Z := by
      have hm : HasDerivAt (fun Y ↦ (P Y) ^ 2) (2 * P Z * deriv P Z) Z :=
        ((hP_diff.hasDerivAt.fun_mul hP_diff.hasDerivAt).congr_deriv
          (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ sq (P y))
      refine (hm.const_mul e).congr_deriv ?_
      ring
    have hp3 : HasDerivAt (fun Y ↦ 2 * (P Y) ^ (b + 1) / (d * (b - 1)))
        (2 * (b + 1) * (P Z) ^ b / (d * (b - 1)) * deriv P Z) Z := by
      have hr : HasDerivAt (fun Y ↦ (P Y) ^ (b + 1))
          ((b + 1) * (P Z) ^ (b + 1 - 1) * deriv P Z) Z :=
        (hP_diff.hasDerivAt.rpow_const (p := b + 1) (Or.inl hPZ)).congr_deriv (by ring)
      rw [add_sub_cancel_right] at hr
      refine ((hr.const_mul 2).div_const (d * (b - 1))).congr_deriv ?_
      ring
    exact ((hp1.add hp2).sub hp3).congr_deriv (by ring)
  have hd_lhs : HasDerivAt (fun Y ↦ (deriv P Y) ^ 2) (2 * deriv P Z * deriv (deriv P) Z) Z :=
    ((hdP_diff.hasDerivAt.fun_mul hdP_diff.hasDerivAt).congr_deriv
      (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun Y ↦ sq (deriv P Y))
  have hd_eq : 2 * deriv P Z * deriv (deriv P) Z =
      (-2 * c * d⁻¹ + 2 * e * P Z - 2 * (b + 1) * (P Z) ^ b / (d * (b - 1))) * deriv P Z := by
    rw [← hd_lhs.deriv, EventuallyEq.deriv_eq hfirst, hF_deriv.deriv]
  have hPZZ : deriv (deriv P) Z =
      -c * d⁻¹ + e * P Z - (b + 1) * (P Z) ^ b / (d * (b - 1)) := by
    have hcancel : 2 * deriv (deriv P) Z =
        -2 * c * d⁻¹ + 2 * e * P Z - 2 * (b + 1) * (P Z) ^ b / (d * (b - 1)) :=
      mul_right_cancel₀ hdP_ne (by linarith)
    calc
      deriv (deriv P) Z = (2 * deriv (deriv P) Z) / 2 := by ring
      _ = (-2 * c * d⁻¹ + 2 * e * P Z - 2 * (b + 1) * (P Z) ^ b / (d * (b - 1))) / 2 := by
        rw [hcancel]
      _ = -c * d⁻¹ + e * P Z - (b + 1) * (P Z) ^ b / (d * (b - 1)) := by ring
  have hPZ_sq : (deriv P Z) ^ 2 = hodographPolyFStar b c d e (P Z) := hfirst.self_of_nhds
  have hrpow_b : (P Z) ^ b = (P Z) ^ (b - 1) * P Z := by
    rw [← Real.rpow_add_one hPZ, sub_add_cancel]
  have hrpow_b1 : (P Z) ^ (b + 1) = (P Z) ^ (b - 1) * (P Z) ^ 2 := by
    have h1 : b + 1 = (b - 1) + 2 := by ring
    rw [h1, Real.rpow_add hP_pos, Real.rpow_two]
  rw [ermakovPotential_def, hodographTravellingPotential_def, hPZZ, hPZ_sq,
    hodographPolyFStar_def, hrpow_b, hrpow_b1]
  field_simp [hb1, hd, hPZ]
  ring

/-- **Reciprocal PDE residual from the Ermakov travelling potential (,
, lines 529–538)**: for $b \ne 1$, $d \ne 0$, and $C^3$ positive $P$ near
$X - d T$, if `ermakovPotential P W = hodographTravellingPotential b d e (P W)` near $X - d T$,
then $p(X, T) = P(X - d T)$ satisfies `reciprocalPDEResidual b p X T = 0`. -/
theorem reciprocalPDEResidual_reciprocalTravellingField_eq_zero {b d e : ℝ}
    (hb : b ≠ 1) (hd : d ≠ 0) (P : ℝ → ℝ) (X T : ℝ)
    (hP_c3 : ContDiffAt ℝ 3 P (X - d * T))
    (hP_pos : 0 < P (X - d * T))
    (hV : ∀ᶠ W in 𝓝 (X - d * T),
      ermakovPotential P W = hodographTravellingPotential b d e (P W)) :
    reciprocalPDEResidual b (reciprocalTravellingField d P) X T = 0 := by
  let p : ℝ → ℝ → ℝ := reciprocalTravellingField d P
  have hp_c3 : ContDiffAt ℝ 3 (Function.uncurry p) (X, T) := by
    have hfun : Function.uncurry p = fun q : ℝ × ℝ ↦ P (q.1 - d * q.2) := by
      ext ⟨Y, s⟩
      exact reciprocalTravellingField_apply d P Y s
    rw [hfun]
    exact hP_c3.comp (X, T) (contDiffAt_fst.sub (contDiffAt_const.mul contDiffAt_snd))
  have hp_pos : 0 < p X T := by
    simpa [p, reciprocalTravellingField_apply] using hP_pos
  rw [← secondConservationLaw_eq_zero_iff hb p X T hp_c3 hp_pos]
  have hP_diff : DifferentiableAt ℝ P (X - d * T) := hP_c3.differentiableAt (by norm_num)
  have hP_ne : P (X - d * T) ≠ 0 := hP_pos.ne'
  have hb1 : b - 1 ≠ 0 := sub_ne_zero.mpr hb
  have hargT : HasDerivAt (fun s : ℝ ↦ X - d * s) (-d) T :=
    ((hasDerivAt_const T X).sub ((hasDerivAt_id' T).const_mul d)).congr_deriv (by ring)
  have hPT : HasDerivAt (fun s : ℝ ↦ P (X - d * s)) (deriv P (X - d * T) * (-d)) T :=
    hP_diff.hasDerivAt.comp T hargT
  have hV_ev : (fun s ↦ ermakovPotential (fun Y ↦ p Y s) X) =ᶠ[𝓝 T]
      fun s ↦ b / (2 * d * (b - 1)) * (P (X - d * s)) ^ (b - 1) - e / 4 := by
    have htend : Tendsto (fun s : ℝ ↦ X - d * s) (𝓝 T) (𝓝 (X - d * T)) :=
      continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
    filter_upwards [htend.eventually hV] with s hs
    rw [show ermakovPotential (fun Y ↦ p Y s) X = ermakovPotential P (X - d * s) from
        ermakovPotential_reciprocalTravellingField d P X s,
      hs, hodographTravellingPotential_def]
  have hVT : HasDerivAt (fun s ↦ b / (2 * d * (b - 1)) * (P (X - d * s)) ^ (b - 1) - e / 4)
      (b / (2 * d * (b - 1)) * ((b - 1) * (P (X - d * T)) ^ (b - 2) *
        (deriv P (X - d * T) * (-d)))) T := by
    have hr : HasDerivAt (fun s ↦ (P (X - d * s)) ^ (b - 1))
        ((b - 1) * (P (X - d * T)) ^ (b - 2) * (deriv P (X - d * T) * (-d))) T := by
      refine (hPT.rpow_const (p := b - 1) (Or.inl hP_ne)).congr_deriv ?_
      rw [show b - 1 - 1 = b - 2 by ring]
      ring
    exact ((hr.const_mul (b / (2 * d * (b - 1)))).sub_const (e / 4)).congr_deriv (by ring)
  have hPX : HasDerivAt (fun Y : ℝ ↦ p Y T) (deriv P (X - d * T)) X := by
    have hargX : HasDerivAt (fun Y : ℝ ↦ Y - d * T) 1 X := (hasDerivAt_id' X).sub_const (d * T)
    rw [show (fun Y ↦ p Y T) = fun Y ↦ P (Y - d * T) from
      funext fun Y ↦ reciprocalTravellingField_apply d P Y T]
    exact (hP_diff.hasDerivAt.comp X hargX).congr_deriv (mul_one _)
  have hPX_rpow : HasDerivAt (fun Y : ℝ ↦ (p Y T) ^ (b - 1))
      ((b - 1) * (P (X - d * T)) ^ (b - 2) * deriv P (X - d * T)) X := by
    refine (hPX.rpow_const (p := b - 1) (Or.inl hp_pos.ne')).congr_deriv ?_
    rw [show p X T = P (X - d * T) from reciprocalTravellingField_apply d P X T,
      show b - 1 - 1 = b - 2 by ring]
    ring
  rw [hV_ev.deriv_eq, hVT.deriv, hPX_rpow.deriv]
  field_simp [hb1, hd]
  ring

/-- **Global/domain lift to the reciprocal $b$-family PDE (, lines 529–538)**:
if $b \ne 1$, $d \ne 0$, and on $S \subseteq \mathbb{R} \times \mathbb{R}$ the travelling profile
$P$ at $Z = X - d T$ is $C^3$, positive, has $P_Z \ne 0$, and satisfies $P_Z^2 = F^*(P)$ locally,
then $p(X, T) = P(X - d T)$ solves the third-order reciprocal PDE on $S$. -/
theorem isReciprocalBFamilySolOn_of_hodographPolyFStar {b c d e : ℝ} (hb : b ≠ 1) (hd : d ≠ 0)
    (P : ℝ → ℝ) (S : Set (ℝ × ℝ))
    (hP_pos : ∀ X T : ℝ, (X, T) ∈ S → 0 < P (X - d * T))
    (hP_c3 : ∀ X T : ℝ, (X, T) ∈ S → ContDiffAt ℝ 3 P (X - d * T))
    (hdP_ne : ∀ X T : ℝ, (X, T) ∈ S → deriv P (X - d * T) ≠ 0)
    (hfirst : ∀ X T : ℝ, (X, T) ∈ S →
      ∀ᶠ W in 𝓝 (X - d * T), (deriv P W) ^ 2 = hodographPolyFStar b c d e (P W)) :
    IsReciprocalBFamilySolOn b (reciprocalTravellingField d P) S := by
  rw [isReciprocalBFamilySolOn_iff]
  intro X T hXT
  set Z₀ : ℝ := X - d * T
  have hpos := hP_pos X T hXT
  have hc3 := hP_c3 X T hXT
  have hdne := hdP_ne X T hXT
  have hf := hfirst X T hXT
  have hP_diff : DifferentiableAt ℝ P Z₀ := hc3.differentiableAt (by norm_num)
  let g : ℝ → ℝ := fun W ↦ Real.log (P W)
  have hg_c3 : ContDiffAt ℝ 3 g Z₀ := hc3.log hpos.ne'
  have hdg_c2 : ContDiffAt ℝ 2 (deriv g) Z₀ := hg_c3.derivWithin (m := 2) (by norm_num)
  have hddg_c1 : ContDiffAt ℝ 1 (deriv (deriv g)) Z₀ := hdg_c2.derivWithin (m := 1) (by norm_num)
  have hdP_c2 : ContDiffAt ℝ 2 (deriv P) Z₀ := hc3.derivWithin (m := 2) (by norm_num)
  have hV_ev : ∀ᶠ W in 𝓝 Z₀, ermakovPotential P W = hodographTravellingPotential b d e (P W) := by
    have hc2_ev : ∀ᶠ W in 𝓝 Z₀, ContDiffAt ℝ 2 P W :=
      (hc3.of_le (by norm_num)).eventually (by decide : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞))
    have hpos_ev : ∀ᶠ W in 𝓝 Z₀, 0 < P W := hc3.continuousAt.tendsto.eventually (lt_mem_nhds hpos)
    have hdne_ev : ∀ᶠ W in 𝓝 Z₀, deriv P W ≠ 0 :=
      hdP_c2.continuousAt.tendsto.eventually (isOpen_ne.mem_nhds hdne)
    filter_upwards [hc2_ev, hpos_ev, hdne_ev, hf.eventually_nhds] with
      W hW_c2 hW_pos hW_ne hW_first
    exact ermakovPotential_eq_hodographTravellingPotential hb hd P W hW_pos hW_ne
      (hW_c2.differentiableAt two_ne_zero)
      ((hW_c2.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero) hW_first
  have hres := reciprocalPDEResidual_reciprocalTravellingField_eq_zero hb hd P X T hc3 hpos hV_ev
  have hp_pos : 0 < reciprocalTravellingField d P X T := by
    rw [reciprocalTravellingField_apply]
    exact hpos
  have hp_T : DifferentiableAt ℝ (reciprocalTravellingField d P X) T := by
    rw [show reciprocalTravellingField d P X = fun s ↦ P (X - d * s) from
      funext (reciprocalTravellingField_apply d P X)]
    exact hP_diff.comp T ((differentiableAt_const X).sub (differentiableAt_id.const_mul d))
  have hp_X : DifferentiableAt ℝ (fun Y ↦ reciprocalTravellingField d P Y T) X := by
    rw [show (fun Y ↦ reciprocalTravellingField d P Y T) = fun Y ↦ P (Y - d * T) from
      funext fun Y ↦ reciprocalTravellingField_apply d P Y T]
    exact hP_diff.comp X (differentiableAt_id.sub_const (d * T))
  have hlog_eq : ∀ Y s : ℝ,
      deriv (fun Z ↦ Real.log (reciprocalTravellingField d P Z s)) Y = deriv g (Y - d * s) := by
    intro Y s
    rw [show (fun Z ↦ Real.log (reciprocalTravellingField d P Z s)) = fun Z ↦ g (Z - d * s) from
      funext fun Z ↦ by simp only [g, reciprocalTravellingField_apply]]
    exact deriv_comp_sub_const g (d * s) Y
  have hlog_T : DifferentiableAt ℝ
      (fun s ↦ deriv (fun Z ↦ Real.log (reciprocalTravellingField d P Z s)) X) T := by
    simp_rw [hlog_eq]
    exact (hdg_c2.differentiableAt two_ne_zero).comp T
      ((differentiableAt_const X).sub (differentiableAt_id.const_mul d))
  have hflux_X : DifferentiableAt ℝ
      (fun Y ↦ reciprocalTravellingField d P Y T *
        deriv (fun s ↦ deriv (fun Z ↦ Real.log (reciprocalTravellingField d P Z s)) Y) T -
        (reciprocalTravellingField d P Y T) ^ b) X := by
    have hdg_diff_ev : ∀ᶠ W in 𝓝 Z₀, DifferentiableAt ℝ (deriv g) W :=
      (hdg_c2.eventually (by decide : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞))).mono fun W hW ↦
        hW.differentiableAt two_ne_zero
    have hflux_ev :
        (fun Y ↦ reciprocalTravellingField d P Y T *
          deriv (fun s ↦ deriv (fun Z ↦ Real.log (reciprocalTravellingField d P Z s)) Y) T -
          (reciprocalTravellingField d P Y T) ^ b) =ᶠ[𝓝 X]
        fun Y ↦ P (Y - d * T) * (-d * deriv (deriv g) (Y - d * T)) - (P (Y - d * T)) ^ b := by
      have htend : Tendsto (fun Y : ℝ ↦ Y - d * T) (𝓝 X) (𝓝 Z₀) :=
        continuousAt_id.sub continuousAt_const
      filter_upwards [htend.eventually hdg_diff_ev] with Y hY
      rw [reciprocalTravellingField_apply]
      simp_rw [hlog_eq]
      have harg : HasDerivAt (fun s : ℝ ↦ Y - d * s) (-d) T :=
        ((hasDerivAt_const T Y).sub ((hasDerivAt_id' T).const_mul d)).congr_deriv (by ring)
      have hcomp : deriv (fun s ↦ deriv g (Y - d * s)) T = deriv (deriv g) (Y - d * T) * (-d) := by
        rw [← Function.comp_def (deriv g)]
        exact (hY.hasDerivAt.comp T harg).deriv
      rw [hcomp]
      ring
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hflux_ev
    have hPX_d : DifferentiableAt ℝ (fun Y ↦ P (Y - d * T)) X := by
      simpa [reciprocalTravellingField_apply] using hp_X
    have hddg_d : DifferentiableAt ℝ (fun Y ↦ -d * deriv (deriv g) (Y - d * T)) X :=
      ((hddg_c1.differentiableAt one_ne_zero).comp X
        (differentiableAt_id.sub_const (d * T))).const_mul (-d)
    exact (hPX_d.mul hddg_d).sub (hPX_d.rpow_const (Or.inl hpos.ne'))
  exact ⟨hp_pos, hp_T, hp_X, hlog_T, hflux_X, hres⟩

/-- The hodograph action Lagrangian
$L^*(P_Z, P) = \frac{d}{2}\frac{P_Z^2 + 1}{P^2} - \frac{P^{b - 1}}{b - 1} - \frac{c}{P} +
\frac{d e}{2}$ (`main.tex`, lines 527–529), taking `(PZ, P, Z)` in `ℝ × ℝ × ℝ` for use with
`TauCeti.eulerLagrange1D`. -/
def hodographProfileJetLagrangian (b c d e : ℝ) : ℝ × ℝ × ℝ → ℝ :=
  fun (PZ, P, _) ↦ (d / 2) * ((PZ ^ 2 + 1) / P ^ 2) - P ^ (b - 1) / (b - 1) - c / P + d * e / 2

/-- Definitional formula for `hodographProfileJetLagrangian`. -/
theorem hodographProfileJetLagrangian_def (b c d e PZ P Z : ℝ) :
    hodographProfileJetLagrangian b c d e (PZ, P, Z) =
      (d / 2) * ((PZ ^ 2 + 1) / P ^ 2) - P ^ (b - 1) / (b - 1) - c / P + d * e / 2 := by rfl

@[simp, grind =]
theorem hodographProfileJetLagrangian_apply (b c d e PZ P Z : ℝ) :
    hodographProfileJetLagrangian b c d e (PZ, P, Z) =
      (d / 2) * ((PZ ^ 2 + 1) / P ^ 2) - P ^ (b - 1) / (b - 1) - c / P + d * e / 2 := by rfl

/-- **Change-of-variables equivalence between $\hat{L}$ and $L^*$
(`main.tex`, lines 527–529)**: for $P \ne 0$, replacing $\hat{L} \to \hat{L} - c$ and changing
$\mathrm{d}z \to P^{-1}\,\mathrm{d}Z$ with $P_z = P P_Z$ and $C = d e / 2$ yields
$L^*(P_Z, P) = \frac{\hat{L}(P P_Z, P) - c}{P}$. -/
theorem hodographProfileJetLagrangian_eq (b c d e PZ P Z z : ℝ) (hP : P ≠ 0) :
    hodographProfileJetLagrangian b c d e (PZ, P, Z) =
      (reducedProfileJetLagrangian b d (d * e / 2) (P * PZ, P, z) - c) / P := by
  have hrpow : P ^ b = P ^ (b - 1) * P := by
    rw [← Real.rpow_add_one hP, sub_add_cancel]
  rw [hodographProfileJetLagrangian_def, reducedProfileJetLagrangian_apply, hrpow]
  field_simp [hP]
  ring

/-- **Euler–Lagrange expression of $L^*$ (`main.tex`, lines 527–529)**: for $b \ne 1$, $P(Z) > 0$,
and $P$ twice differentiable at $Z$,
`TauCeti.eulerLagrange1D (hodographProfileJetLagrangian b c d e) P Z` equals
$\frac{d P_{ZZ}}{P^2} - \frac{d P_Z^2}{P^3} + \frac{d}{P^3} + P^{b - 2} - \frac{c}{P^2}$. -/
theorem eulerLagrange1D_hodographProfileJetLagrangian (b c d e : ℝ) (hb : b ≠ 1)
    (P : ℝ → ℝ) (Z : ℝ)
    (hP_pos : 0 < P Z)
    (hP_diff : DifferentiableAt ℝ P Z)
    (hdP_diff : DifferentiableAt ℝ (deriv P) Z) :
    TauCeti.eulerLagrange1D (hodographProfileJetLagrangian b c d e) P Z =
      d * deriv (deriv P) Z / (P Z) ^ 2 - d * (deriv P Z) ^ 2 / (P Z) ^ 3 +
        d / (P Z) ^ 3 + (P Z) ^ (b - 2) - c / (P Z) ^ 2 := by
  have hb1 : b - 1 ≠ 0 := sub_ne_zero.mpr hb
  have hPZ : P Z ≠ 0 := hP_pos.ne'
  have hmom_fun :
      TauCeti.lagrangianMomentum (hodographProfileJetLagrangian b c d e) P =
        fun Y ↦ d * deriv P Y / (P Y) ^ 2 := by
    ext Y
    rw [TauCeti.lagrangianMomentum_def, TauCeti.lagrangianVelDeriv_def]
    simp only [hodographProfileJetLagrangian_apply]
    have hsq : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * deriv P Y) (deriv P Y) :=
      (hasDerivAt_pow 2 (deriv P Y)).congr_deriv (by ring)
    exact (((((hsq.add_const 1).div_const ((P Y) ^ 2)).const_mul (d / 2)).sub_const
      ((P Y) ^ (b - 1) / (b - 1))).sub_const (c / P Y)).add_const (d * e / 2) |>.congr_deriv
      (by ring) |>.deriv
  have hd_mom : HasDerivAt
      (TauCeti.lagrangianMomentum (hodographProfileJetLagrangian b c d e) P)
      ((d * deriv (deriv P) Z * (P Z) ^ 2 -
        d * deriv P Z * (2 * P Z * deriv P Z)) / ((P Z) ^ 2) ^ 2) Z := by
    rw [hmom_fun]
    have hpow2 : HasDerivAt (fun Y ↦ (P Y) ^ 2) (2 * P Z * deriv P Z) Z :=
      (hP_diff.hasDerivAt.pow 2).congr_deriv (by ring)
    exact (hdP_diff.hasDerivAt.const_mul d).fun_div hpow2 (pow_ne_zero 2 hPZ)
  have hd_pos : HasDerivAt
      (fun q ↦ hodographProfileJetLagrangian b c d e (deriv P Z, q, Z))
      ((d / 2) * (-((deriv P Z ^ 2 + 1) * (2 * P Z)) / ((P Z) ^ 2) ^ 2) -
        (b - 1) * (P Z) ^ (b - 2) / (b - 1) - (-c) / (P Z) ^ 2) (P Z) := by
    simp only [hodographProfileJetLagrangian_apply]
    have hq2 : HasDerivAt (fun q : ℝ ↦ (deriv P Z ^ 2 + 1) / q ^ 2)
        (-((deriv P Z ^ 2 + 1) * (2 * P Z)) / ((P Z) ^ 2) ^ 2) (P Z) := by
      have h2 : HasDerivAt (fun q : ℝ ↦ q ^ 2) (2 * P Z) (P Z) :=
        (hasDerivAt_pow 2 (P Z)).congr_deriv (by ring)
      simpa using (hasDerivAt_const (P Z) (deriv P Z ^ 2 + 1)).fun_div h2 (pow_ne_zero 2 hPZ)
    have hqb : HasDerivAt (fun q : ℝ ↦ q ^ (b - 1) / (b - 1))
        ((b - 1) * (P Z) ^ (b - 2) / (b - 1)) (P Z) := by
      refine ((Real.hasDerivAt_rpow_const (p := b - 1) (Or.inl hPZ)).div_const (b - 1)).congr_deriv
        ?_
      rw [show b - 1 - 1 = b - 2 by ring]
    have hqc : HasDerivAt (fun q : ℝ ↦ c / q) ((-c) / (P Z) ^ 2) (P Z) := by
      simpa using (hasDerivAt_const (P Z) c).fun_div (hasDerivAt_id' (P Z)) hPZ
    exact ((((hq2.const_mul (d / 2)).sub hqb).sub hqc).add_const (d * e / 2)).congr_deriv (by ring)
  rw [TauCeti.eulerLagrange1D_def, TauCeti.lagrangianPosDeriv_def, hd_mom.deriv, hd_pos.deriv]
  field_simp [hb1, hPZ]
  ring

/-- The Legendre Hamiltonian
$h^* = \frac{\partial L^*}{\partial P_Z} P_Z - L^* =
\frac{d P_Z^2}{P^2} - L^*(P_Z, P)$ associated with $L^*$ (`main.tex`, lines 527–529). -/
def hodographProfileHamiltonian (b c d e P PZ : ℝ) : ℝ :=
  (d * PZ / P ^ 2) * PZ - hodographProfileJetLagrangian b c d e (PZ, P, 0)

/-- Definitional formula for `hodographProfileHamiltonian`. -/
theorem hodographProfileHamiltonian_def (b c d e P PZ : ℝ) :
    hodographProfileHamiltonian b c d e P PZ =
      (d * PZ / P ^ 2) * PZ - hodographProfileJetLagrangian b c d e (PZ, P, 0) := by rfl

@[simp, grind =]
theorem hodographProfileHamiltonian_apply (b c d e P PZ : ℝ) :
    hodographProfileHamiltonian b c d e P PZ =
      (d * PZ / P ^ 2) * PZ - hodographProfileJetLagrangian b c d e (PZ, P, 0) := by rfl

/-- Explicit expansion
$h^* = \frac{d}{2}\frac{P_Z^2 - 1}{P^2} + \frac{P^{b - 1}}{b - 1} + \frac{c}{P} - \frac{d e}{2}$
of `hodographProfileHamiltonian`. -/
theorem hodographProfileHamiltonian_eq (b c d e P PZ : ℝ) :
    hodographProfileHamiltonian b c d e P PZ =
      (d / 2) * ((PZ ^ 2 - 1) / P ^ 2) + P ^ (b - 1) / (b - 1) + c / P - d * e / 2 := by
  rw [hodographProfileHamiltonian_def, hodographProfileJetLagrangian_def]
  ring

/-- **Zero-energy Hamiltonian level set equivalence (`main.tex`, lines 527–529)**: for $b \ne 1$,
$d \ne 0$, and $P \ne 0$, the level set $h^*(P, P_Z) = 0$ is equivalent to $P_Z^2 = F^*(P)$. -/
theorem hodographProfileHamiltonian_eq_zero_iff {b c d e P PZ : ℝ}
    (hb : b ≠ 1) (hd : d ≠ 0) (hP : P ≠ 0) :
    hodographProfileHamiltonian b c d e P PZ = 0 ↔
      PZ ^ 2 = hodographPolyFStar b c d e P := by
  have hb1 : b - 1 ≠ 0 := sub_ne_zero.mpr hb
  have hrpow : P ^ (b + 1) = P ^ (b - 1) * P ^ 2 := by
    rw [show b + 1 = (b - 1) + ((2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_add_natCast hP (b - 1) 2]
  rw [hodographProfileHamiltonian_eq, hodographPolyFStar_def, hrpow]
  constructor
  · intro hh
    have hmul : (2 * P ^ 2 / d) *
        ((d / 2) * ((PZ ^ 2 - 1) / P ^ 2) + P ^ (b - 1) / (b - 1) + c / P - d * e / 2) = 0 := by
      rw [hh, mul_zero]
    have halg : PZ ^ 2 - (1 - 2 * c * d⁻¹ * P + e * P ^ 2 -
        2 * (P ^ (b - 1) * P ^ 2) / (d * (b - 1))) =
        (2 * P ^ 2 / d) *
          ((d / 2) * ((PZ ^ 2 - 1) / P ^ 2) + P ^ (b - 1) / (b - 1) + c / P - d * e / 2) := by
      field_simp [hb1, hd, hP]
      ring
    linarith [halg.trans hmul]
  · intro hPZ
    rw [hPZ]
    field_simp [hb1, hd, hP]
    ring

/-- **Legendre Hamiltonian conservation along solutions of the $L^*$ Euler–Lagrange equation
(`main.tex`, lines 527–529)**: if $b \ne 1$, $P(Z) > 0$, $P$ is twice differentiable at $Z$, and
`TauCeti.eulerLagrange1D (hodographProfileJetLagrangian b c d e) P Z = 0`, then
$h^*(P(Z), P_Z(Z))$ has zero derivative at $Z$. -/
theorem hasDerivAt_hodographProfileHamiltonian_of_eulerLagrange {b c d e : ℝ} (hb : b ≠ 1)
    (P : ℝ → ℝ) (Z : ℝ)
    (hP_pos : 0 < P Z)
    (hP_diff : DifferentiableAt ℝ P Z)
    (hdP_diff : DifferentiableAt ℝ (deriv P) Z)
    (hEL : TauCeti.eulerLagrange1D (hodographProfileJetLagrangian b c d e) P Z = 0) :
    HasDerivAt (fun Y ↦ hodographProfileHamiltonian b c d e (P Y) (deriv P Y)) 0 Z := by
  have hb1 : b - 1 ≠ 0 := sub_ne_zero.mpr hb
  have hPZ : P Z ≠ 0 := hP_pos.ne'
  have hfn : (fun Y ↦ hodographProfileHamiltonian b c d e (P Y) (deriv P Y)) =
      fun Y ↦ (d / 2) * (((deriv P Y) ^ 2 - 1) / (P Y) ^ 2) +
        (P Y) ^ (b - 1) / (b - 1) + c / P Y - d * e / 2 :=
    funext fun Y ↦ hodographProfileHamiltonian_eq b c d e (P Y) (deriv P Y)
  have hd_num : HasDerivAt (fun Y ↦ (deriv P Y) ^ 2 - 1) (2 * deriv P Z * deriv (deriv P) Z) Z :=
    ((hdP_diff.hasDerivAt.pow 2).sub_const 1).congr_deriv (by ring)
  have hd_den : HasDerivAt (fun Y ↦ (P Y) ^ 2) (2 * P Z * deriv P Z) Z :=
    (hP_diff.hasDerivAt.pow 2).congr_deriv (by ring)
  have hd_term1 : HasDerivAt (fun Y ↦ ((deriv P Y) ^ 2 - 1) / (P Y) ^ 2)
      ((2 * deriv P Z * deriv (deriv P) Z * (P Z) ^ 2 -
        ((deriv P Z) ^ 2 - 1) * (2 * P Z * deriv P Z)) / ((P Z) ^ 2) ^ 2) Z :=
    hd_num.fun_div hd_den (pow_ne_zero 2 hPZ)
  have hd_term2 : HasDerivAt (fun Y ↦ (P Y) ^ (b - 1) / (b - 1))
      ((b - 1) * (P Z) ^ (b - 2) * deriv P Z / (b - 1)) Z := by
    refine ((hP_diff.hasDerivAt.rpow_const (p := b - 1) (Or.inl hPZ)).div_const
      (b - 1)).congr_deriv ?_
    rw [show b - 1 - 1 = b - 2 by ring]
    ring
  have hd_term3 : HasDerivAt (fun Y ↦ c / P Y) (-(c * deriv P Z) / (P Z) ^ 2) Z := by
    refine ((hasDerivAt_const Z c).fun_div hP_diff.hasDerivAt hPZ).congr_deriv ?_
    ring
  have hd_all := (((hd_term1.const_mul (d / 2)).add hd_term2).add hd_term3).sub_const (d * e / 2)
  rw [hfn]
  refine hd_all.congr_deriv ?_
  have hel := eulerLagrange1D_hodographProfileJetLagrangian b c d e hb P Z hP_pos hP_diff hdP_diff
  rw [hEL] at hel
  have hel_mul : deriv P Z * (d * deriv (deriv P) Z / (P Z) ^ 2 - d * (deriv P Z) ^ 2 / (P Z) ^ 3 +
      d / (P Z) ^ 3 + (P Z) ^ (b - 2) - c / (P Z) ^ 2) = 0 := by
    rw [← hel, mul_zero]
  rw [← hel_mul]
  field_simp [hb1, hPZ]
  ring

/-! ### 2.6 Theorem 2.1: Hodograph parametric solution and sign repair -/

/-- **Forward hodograph reduction (Theorem 2.1, )**: along an inverse
hodograph coordinate $z = z(Z)$ with $\frac{\mathrm{d}z}{\mathrm{d}Z} = \frac{1}{P(z(Z))}$, a
travelling wave profile $(U(z), P(z))$ satisfying $(U - c) P + d = 0$ and $P_z^2 = F(P)$
transforms into $P_{\mathrm{hod}}(Z) = P(z(Z))$ and $U_{\mathrm{hod}}(Z) = U(z(Z))$ satisfying
$U_{\mathrm{hod}}(Z) = c - d / P_{\mathrm{hod}}(Z)$,
$(P_{\mathrm{hod}, Z})^2 = F^*(P_{\mathrm{hod}})$, and
$V_{\mathrm{erm}}(P_{\mathrm{hod}}) =
\frac{b}{2 d (b - 1)} P_{\mathrm{hod}}^{b - 1} - \frac{e}{4}$. -/
theorem travellingWave_hodograph_forward {b c d e : ℝ} (hb : b ≠ 1) (hd : d ≠ 0)
    (U P z_of_Z : ℝ → ℝ) (Z : ℝ)
    (hP_pos : ∀ᶠ y in 𝓝 (z_of_Z Z), 0 < P y)
    (hP_diff : ∀ᶠ y in 𝓝 (z_of_Z Z), DifferentiableAt ℝ P y)
    (hdP_diff : DifferentiableAt ℝ (deriv P) (z_of_Z Z))
    (hcons : (U (z_of_Z Z) - c) * P (z_of_Z Z) + d = 0)
    (hfirst : ∀ᶠ y in 𝓝 (z_of_Z Z), (deriv P y) ^ 2 = travellingWavePolyF b c d e (P y))
    (hz_diff : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ z_of_Z Y)
    (hdz_diff : DifferentiableAt ℝ (deriv z_of_Z) Z)
    (hz_deriv : ∀ᶠ Y in 𝓝 Z, deriv z_of_Z Y = 1 / P (z_of_Z Y))
    (hdP_hod_ne : deriv (fun Y ↦ P (z_of_Z Y)) Z ≠ 0) :
    let P_hod := fun Y ↦ P (z_of_Z Y)
    let U_hod := fun Y ↦ U (z_of_Z Y)
    U_hod Z = c - d / P_hod Z ∧
      (deriv P_hod Z) ^ 2 = hodographPolyFStar b c d e (P_hod Z) ∧
      ermakovPotential P_hod Z = hodographTravellingPotential b d e (P_hod Z) := by
  intro P_hod U_hod
  have hPz_pos : 0 < P (z_of_Z Z) := hP_pos.self_of_nhds
  have hPz_ne : P (z_of_Z Z) ≠ 0 := hPz_pos.ne'
  have hz_cont : ContinuousAt z_of_Z Z := hz_diff.self_of_nhds.continuousAt
  have hU_eq : U_hod Z = c - d / P_hod Z :=
    travellingWave_U_eq_sub_div hcons hPz_ne
  have hP_hod_ev : ∀ᶠ Y in 𝓝 Z,
      (deriv P_hod Y) ^ 2 = hodographPolyFStar b c d e (P_hod Y) := by
    filter_upwards [hz_cont.eventually hP_pos, hz_cont.eventually hP_diff,
      hz_cont.eventually hfirst, hz_diff, hz_deriv] with Y hPY_pos hPY_diff hY_first
      hzY_diff hzY_deriv
    have hchainY : deriv P (z_of_Z Y) = P (z_of_Z Y) * deriv P_hod Y := by
      have hzY : HasDerivAt z_of_Z (1 / P (z_of_Z Y)) Y := by
        rw [← hzY_deriv]
        exact hzY_diff.hasDerivAt
      rw [hodograph_deriv_relation P z_of_Z Y hzY hPY_diff]
      exact (mul_div_cancel₀ _ hPY_pos.ne').symm
    exact (hodograph_first_order_iff b c d e P z_of_Z Y hPY_pos hchainY).mp hY_first
  have hP_hod_diff : DifferentiableAt ℝ P_hod Z :=
    hP_diff.self_of_nhds.comp Z hz_diff.self_of_nhds
  have hdP_hod_diff : DifferentiableAt ℝ (deriv P_hod) Z :=
    (hasDerivAt_deriv_comp hP_diff hdP_diff hz_diff hdz_diff).differentiableAt
  exact ⟨hU_eq, hP_hod_ev.self_of_nhds,
    ermakovPotential_eq_hodographTravellingPotential hb hd P_hod Z hPz_pos hdP_hod_ne
      hP_hod_diff hdP_hod_diff hP_hod_ev⟩

/-- **Theorem 2.1 (, repaired parametric reconstruction)**: given two
solutions $\psi_+, \psi_-$ of $(\partial_Z^2 + V(Z))\psi_\pm = 0$ with Wronskian
$W(\psi_+, \psi_-) = 1$ and $P_{\mathrm{hod}}(Z) = \psi_+(Z)\psi_-(Z) > 0$ satisfying
$(P_{\mathrm{hod}, Z})^2 = F^*(P_{\mathrm{hod}})$ with
$V = \frac{b}{2 d (b - 1)} P_{\mathrm{hod}}^{b - 1} - \frac{e}{4}$,
inverting $z(Z) = \log(\psi_+(Z)/\psi_-(Z)) + c_0$ locally as $Z = Z(z)$ yields
$\tilde{P}(z) = P_{\mathrm{hod}}(Z(z))$ and the repaired velocity profile
$\tilde{U}(z) = c - d / \tilde{P}(z)$ satisfying $(\tilde{U} - c)\tilde{P} + d = 0$,
$\tilde{P}_z^2 = F(\tilde{P})$, the second-order ODE, $\tilde{U}_{zz} - \tilde{U} + \tilde{P}^b
= 0$, and the
$b$-family momentum density PDE. -/
theorem travellingWave_hodograph_parametric_repaired {b c d e z₀ Z₀ c₀ : ℝ}
    (hb1 : b ≠ 1) (hd : d ≠ 0)
    (ψ₁ ψ₂ Z_of_z : ℝ → ℝ)
    (hψ₁_diff : ∀ᶠ Z in 𝓝 Z₀, DifferentiableAt ℝ ψ₁ Z)
    (hdψ₁_diff : DifferentiableAt ℝ (deriv ψ₁) Z₀)
    (hψ₂_diff : ∀ᶠ Z in 𝓝 Z₀, DifferentiableAt ℝ ψ₂ Z)
    (hdψ₂_diff : DifferentiableAt ℝ (deriv ψ₂) Z₀)
    (hψ₁_ne : ψ₁ Z₀ ≠ 0)
    (hψ₂_ne : ψ₂ Z₀ ≠ 0)
    (hP_pos : 0 < ψ₁ Z₀ * ψ₂ Z₀)
    (hW : ∀ᶠ Z in 𝓝 Z₀, schrodingerWronskian ψ₁ ψ₂ Z = 1)
    (hschro₁ : deriv (deriv ψ₁) Z₀ +
      hodographTravellingPotential b d e (ψ₁ Z₀ * ψ₂ Z₀) * ψ₁ Z₀ = 0)
    (hschro₂ : deriv (deriv ψ₂) Z₀ +
      hodographTravellingPotential b d e (ψ₁ Z₀ * ψ₂ Z₀) * ψ₂ Z₀ = 0)
    (hP_hod_first : (deriv (fun Z ↦ ψ₁ Z * ψ₂ Z) Z₀) ^ 2 =
      hodographPolyFStar b c d e (ψ₁ Z₀ * ψ₂ Z₀))
    (hZ_at : Z_of_z z₀ = Z₀)
    (hZ_right : ∀ᶠ y in 𝓝 z₀, Real.log (ψ₁ (Z_of_z y) / ψ₂ (Z_of_z y)) + c₀ = y)
    (hZ_diff : ∀ᶠ y in 𝓝 z₀, DifferentiableAt ℝ Z_of_z y) :
    let P_hod := fun Z ↦ ψ₁ Z * ψ₂ Z
    let P := fun y ↦ P_hod (Z_of_z y)
    let U := fun y ↦ c - d / P y
    (U z₀ - c) * P z₀ + d = 0 ∧
      (deriv P z₀) ^ 2 = travellingWavePolyF b c d e (P z₀) ∧
      travellingWaveSecondOrderODE b c d P z₀ = 0 ∧
      travellingWaveVelocityODE b U P z₀ = 0 ∧
      ∀ x t : ℝ, x - c * t = z₀ →
        spacetimeMomentum (travellingWaveField c U) x t = (P (x - c * t)) ^ b ∧
          momentumEquationResidual b (travellingWaveField c U)
            (travellingWaveField c (fun y ↦ (P y) ^ b)) x t = 0 := by
  intro P_hod P U
  have hb1_ne : b - 1 ≠ 0 := sub_ne_zero.mpr hb1
  have hP0_pos : 0 < P z₀ := by simpa [P, P_hod, hZ_at] using hP_pos
  have hP0_ne : P z₀ ≠ 0 := hP0_pos.ne'
  have hP_hod_diff : ∀ᶠ Z in 𝓝 Z₀, DifferentiableAt ℝ P_hod Z := by
    filter_upwards [hψ₁_diff, hψ₂_diff] with Z h1Z h2Z
    exact h1Z.mul h2Z
  have hdP_hod_diff : DifferentiableAt ℝ (deriv P_hod) Z₀ := by
    have h1 : deriv P_hod =ᶠ[𝓝 Z₀] fun Z ↦ deriv ψ₁ Z * ψ₂ Z + ψ₁ Z * deriv ψ₂ Z := by
      filter_upwards [hψ₁_diff, hψ₂_diff] with Z h1Z h2Z
      exact deriv_mul h1Z h2Z
    refine DifferentiableAt.congr_of_eventuallyEq ?_ h1
    exact (hdψ₁_diff.fun_mul hψ₂_diff.self_of_nhds).add (hψ₁_diff.self_of_nhds.fun_mul hdψ₂_diff)
  have hZ_cont : ContinuousAt Z_of_z z₀ := hZ_diff.self_of_nhds.continuousAt
  have hZ_tendsto : Tendsto Z_of_z (𝓝 z₀) (𝓝 Z₀) := by
    rw [← hZ_at]
    exact hZ_cont
  have hZ_right_nhds : ∀ᶠ y in 𝓝 z₀,
      (fun w ↦ Real.log (ψ₁ (Z_of_z w) / ψ₂ (Z_of_z w)) + c₀) =ᶠ[𝓝 y] fun w ↦ w :=
    hZ_right.eventually_nhds
  have hZ_deriv_ev : ∀ᶠ y in 𝓝 z₀, deriv Z_of_z y = P y := by
    filter_upwards [hZ_tendsto.eventually hψ₁_diff, hZ_tendsto.eventually hψ₂_diff,
      hZ_tendsto.eventually (hψ₁_diff.self_of_nhds.continuousAt.eventually
        (isOpen_ne.mem_nhds hψ₁_ne)),
      hZ_tendsto.eventually (hψ₂_diff.self_of_nhds.continuousAt.eventually
        (isOpen_ne.mem_nhds hψ₂_ne)),
      hZ_tendsto.eventually hW, hZ_right_nhds, hZ_diff] with y h1y h2y h1_ne h2_ne hWy hry hZy
    have hz_log : HasDerivAt (fun Z ↦ Real.log (ψ₁ Z / ψ₂ Z) + c₀)
        (1 / P_hod (Z_of_z y)) (Z_of_z y) :=
      (hasDerivAt_log_div_psi_eq_inv h1y h2y h1_ne h2_ne hWy).add_const c₀
    have hcomp : HasDerivAt (fun w ↦ Real.log (ψ₁ (Z_of_z w) / ψ₂ (Z_of_z w)) + c₀)
        ((1 / P_hod (Z_of_z y)) * deriv Z_of_z y) y :=
      hz_log.comp y hZy.hasDerivAt
    have hid : deriv (fun w ↦ Real.log (ψ₁ (Z_of_z w) / ψ₂ (Z_of_z w)) + c₀) y = 1 := by
      rw [hry.deriv_eq, deriv_id'']
    rw [hcomp.deriv] at hid
    have hP_hod_ne : P_hod (Z_of_z y) ≠ 0 := mul_ne_zero h1_ne h2_ne
    dsimp only [P]
    calc
      deriv Z_of_z y = P_hod (Z_of_z y) * ((1 / P_hod (Z_of_z y)) * deriv Z_of_z y) := by
        field_simp [hP_hod_ne]
      _ = P_hod (Z_of_z y) * 1 := by rw [hid]
      _ = P_hod (Z_of_z y) := mul_one _
  have hP_diff_ev : ∀ᶠ y in 𝓝 z₀, DifferentiableAt ℝ P y := by
    filter_upwards [hZ_tendsto.eventually hP_hod_diff, hZ_diff] with y hPy hZy
    exact hPy.comp y hZy
  have hdZ_diff : DifferentiableAt ℝ (deriv Z_of_z) z₀ :=
    hP_diff_ev.self_of_nhds.congr_of_eventuallyEq hZ_deriv_ev
  have hZ_deriv0 : deriv Z_of_z z₀ = P z₀ := hZ_deriv_ev.self_of_nhds
  have hdP_comp : deriv P z₀ = deriv P_hod Z₀ * P z₀ := by
    have hcomp : HasDerivAt P (deriv P_hod (Z_of_z z₀) * deriv Z_of_z z₀) z₀ :=
      (hZ_at ▸ hP_hod_diff.self_of_nhds).hasDerivAt.comp z₀ hZ_diff.self_of_nhds.hasDerivAt
    rw [hcomp.deriv, hZ_at, hZ_deriv0]
  have hchain0 : deriv P_hod Z₀ = deriv P z₀ / P z₀ :=
    eq_div_of_mul_eq hP0_ne hdP_comp.symm
  have hP_first0 : (deriv P z₀) ^ 2 = travellingWavePolyF b c d e (P z₀) := by
    have h1 : (deriv P_hod Z₀) ^ 2 = hodographPolyFStar b c d e (P z₀) := by
      simpa [P_hod, P, hZ_at] using hP_hod_first
    rw [hdP_comp, mul_pow, travellingWavePolyF_eq_sq_mul_hodographPolyFStar b c d e hP0_pos, h1]
    ring
  have hep : ermakovPinneyResidual
      (fun Z ↦ hodographTravellingPotential b d e (P_hod Z)) P_hod Z₀ = 0 := by
    refine ermakovPinney_of_schrodinger_product hψ₁_diff hdψ₁_diff hψ₂_diff hdψ₂_diff
      hschro₁ hschro₂ ?_
    rw [hW.self_of_nhds]
    norm_num
  have hermakov : ermakovPotential P_hod Z₀ = hodographTravellingPotential b d e (P_hod Z₀) :=
    ((ermakovPinneyResidual_eq_zero_iff_ermakovPotential (by simpa [P_hod] using hP_pos.ne')).mp
      hep).symm
  have hP_hod_ZZ : deriv (deriv P_hod) Z₀ =
      -c * d⁻¹ + e * P z₀ - (b + 1) * (P z₀) ^ b / (d * (b - 1)) := by
    have hPz_eq : P_hod Z₀ = P z₀ := by simp [P, hZ_at]
    have hfirst_eq : (deriv P_hod Z₀) ^ 2 = hodographPolyFStar b c d e (P z₀) := by
      simpa [P_hod, hPz_eq] using hP_hod_first
    have hrpow_b : (P z₀) ^ b = (P z₀) ^ (b - 1) * P z₀ := by
      rw [← Real.rpow_add_one hP0_ne, sub_add_cancel]
    have hrpow_b1 : (P z₀) ^ (b + 1) = (P z₀) ^ (b - 1) * (P z₀) ^ 2 := by
      have h1 : b + 1 = (b - 1) + 2 := by ring
      rw [h1, Real.rpow_add hP0_pos, Real.rpow_two]
    rw [ermakovPotential_def, hodographTravellingPotential_def, hPz_eq, hfirst_eq,
      hodographPolyFStar_def, hrpow_b1] at hermakov
    have hlin : -1 / (2 * P z₀) * deriv (deriv P_hod) Z₀ =
        -1 / (2 * P z₀) * (-c * d⁻¹ + e * P z₀ - (b + 1) * ((P z₀) ^ (b - 1) * P z₀) /
          (d * (b - 1))) := by
      have hdiff : -(1 / (2 * P z₀)) * deriv (deriv P_hod) Z₀ +
          1 / (4 * (P z₀) ^ 2) *
            (1 - 2 * c * d⁻¹ * P z₀ + e * (P z₀) ^ 2 -
              2 * ((P z₀) ^ (b - 1) * (P z₀) ^ 2) / (d * (b - 1)) - 1) -
          (b / (2 * d * (b - 1)) * (P z₀) ^ (b - 1) - e / 4) = 0 := sub_eq_zero.mpr hermakov
      have halg : -1 / (2 * P z₀) * deriv (deriv P_hod) Z₀ -
          (-1 / (2 * P z₀) * (-c * d⁻¹ + e * P z₀ - (b + 1) * ((P z₀) ^ (b - 1) * P z₀) /
            (d * (b - 1)))) = 0 := by
        calc
          -1 / (2 * P z₀) * deriv (deriv P_hod) Z₀ -
              (-1 / (2 * P z₀) * (-c * d⁻¹ + e * P z₀ - (b + 1) * ((P z₀) ^ (b - 1) * P z₀) /
                (d * (b - 1))))
              = -(1 / (2 * P z₀)) * deriv (deriv P_hod) Z₀ +
                  1 / (4 * (P z₀) ^ 2) *
                    (1 - 2 * c * d⁻¹ * P z₀ + e * (P z₀) ^ 2 -
                      2 * ((P z₀) ^ (b - 1) * (P z₀) ^ 2) / (d * (b - 1)) - 1) -
                  (b / (2 * d * (b - 1)) * (P z₀) ^ (b - 1) - e / 4) := by
                field_simp [hb1_ne, hd, hP0_ne]
                ring
          _ = 0 := hdiff
      exact sub_eq_zero.mp halg
    have hfac_ne : -1 / (2 * P z₀) ≠ 0 :=
      div_ne_zero (by norm_num) (mul_ne_zero two_ne_zero hP0_ne)
    rw [hrpow_b]
    exact mul_left_cancel₀ hfac_ne hlin
  have hdZ_deriv0 : deriv (deriv Z_of_z) z₀ = deriv P z₀ :=
    EventuallyEq.deriv_eq hZ_deriv_ev
  have hdP_comp_2 := hasDerivAt_deriv_comp
    (hf := by simpa [hZ_at] using hP_hod_diff)
    (hdf := by simpa [hZ_at] using hdP_hod_diff)
    hZ_diff hdZ_diff
  have hdP_diff : DifferentiableAt ℝ (deriv P) z₀ := hdP_comp_2.differentiableAt
  have hP_zz : deriv (deriv P) z₀ =
      deriv (deriv P_hod) Z₀ * (P z₀) ^ 2 + (deriv P z₀) ^ 2 / P z₀ := by
    rw [hdP_comp_2.deriv, hZ_at, hZ_deriv0, hdZ_deriv0, hchain0]
    ring
  have hP_ode : travellingWaveSecondOrderODE b c d P z₀ = 0 := by
    have hrpow2 : (P z₀) ^ (b + 2) = (P z₀) ^ b * (P z₀) ^ 2 := by
      rw [Real.rpow_add hP0_pos, Real.rpow_two]
    have hrpow3 : (P z₀) ^ (b + 3) = (P z₀) ^ b * (P z₀) ^ 3 := by
      rw [show b + 3 = (b + 2) + 1 by ring, Real.rpow_add_one hP0_ne, hrpow2]
      ring
    rw [travellingWaveSecondOrderODE_def, hP_zz, hP_hod_ZZ, hP_first0,
      travellingWavePolyF_def, hrpow2, hrpow3]
    field_simp [hb1_ne, hd, hP0_ne]
    ring
  have hU_ode : travellingWaveVelocityODE b U P z₀ = 0 :=
    (travellingWaveVelocityODE_eq_zero_iff_secondOrderODE hd U P z₀ hP0_ne
      hP_diff_ev hdP_diff (EventuallyEq.rfl)).mpr hP_ode
  have hcons0 : (U z₀ - c) * P z₀ + d = 0 :=
    travellingWave_conservation_of_U_eq_sub_div hP0_ne rfl
  refine ⟨hcons0, hP_first0, hP_ode, hU_ode, fun x t hxt ↦ ?_⟩
  have hU_diff_ev : ∀ᶠ z in 𝓝 (x - c * t), DifferentiableAt ℝ U z := by
    rw [hxt]
    filter_upwards [hP_diff_ev, hP_diff_ev.self_of_nhds.continuousAt.eventually
      (isOpen_ne.mem_nhds hP0_ne)] with y hPy hPy_ne
    exact (differentiableAt_const c).sub ((differentiableAt_const d).div hPy hPy_ne)
  have hdU_diff : DifferentiableAt ℝ (deriv U) (x - c * t) := by
    rw [hxt]
    have h1 : deriv U =ᶠ[𝓝 z₀] fun y ↦ d * deriv P y / (P y) ^ 2 := by
      filter_upwards [hP_diff_ev, hP_diff_ev.self_of_nhds.continuousAt.eventually
        (isOpen_ne.mem_nhds hP0_ne)] with y hPy hPy_ne
      have hd_y : HasDerivAt U (d * deriv P y / (P y) ^ 2) y := by
        refine ((hasDerivAt_const y c).sub
          ((hasDerivAt_const y d).div hPy.hasDerivAt hPy_ne)).congr_deriv ?_
        ring
      exact hd_y.deriv
    refine DifferentiableAt.congr_of_eventuallyEq ?_ h1
    exact ((differentiableAt_const d).mul hdP_diff).div
      (hP_diff_ev.self_of_nhds.pow 2) (pow_ne_zero 2 hP0_ne)
  have hmom : spacetimeMomentum (travellingWaveField c U) x t = (P (x - c * t)) ^ b := by
    rw [travellingWaveMomentum_eq c U x t hU_diff_ev hdU_diff, hxt, momentumDensity_def]
    have hvel : deriv (deriv U) z₀ - U z₀ + (P z₀) ^ b = 0 := by
      rw [← travellingWaveVelocityODE_def]
      exact hU_ode
    linarith
  have hcons_deriv : deriv (fun z ↦ (U z - c) * P z) (x - c * t) = 0 := by
    rw [hxt]
    have h1 : (fun z ↦ (U z - c) * P z) =ᶠ[𝓝 z₀] fun _ ↦ -d := by
      filter_upwards [hP_diff_ev.self_of_nhds.continuousAt.eventually
        (isOpen_ne.mem_nhds hP0_ne)] with y hPy_ne
      dsimp only [U]
      have hsub : c - d / P y - c = -(d / P y) := by ring
      rw [hsub, neg_mul, div_mul_cancel₀ _ hPy_ne]
    rw [h1.deriv_eq, deriv_const]
  have hpde : momentumEquationResidual b (travellingWaveField c U)
      (travellingWaveField c (fun y ↦ (P y) ^ b)) x t = 0 := by
    by_cases hb0 : b = 0
    · subst hb0
      have hPt : DifferentiableAt ℝ (travellingWaveField c P x) t := by
        rw [show travellingWaveField c P x = fun s ↦ P (x - c * s) from
          funext (travellingWaveField_apply c P x)]
        exact (hxt ▸ hP_diff_ev.self_of_nhds).comp t
          ((differentiableAt_const x).sub (differentiableAt_id.const_mul c))
      have hPx : DifferentiableAt ℝ (fun y ↦ travellingWaveField c P y t) x := by
        rw [show (fun y ↦ travellingWaveField c P y t) = fun y ↦ P (y - c * t) from
          funext fun y ↦ travellingWaveField_apply c P y t]
        exact (hxt ▸ hP_diff_ev.self_of_nhds).comp x (differentiableAt_id.sub_const (c * t))
      have hUx : DifferentiableAt ℝ (fun y ↦ travellingWaveField c U y t) x := by
        rw [show (fun y ↦ travellingWaveField c U y t) = fun y ↦ U (y - c * t) from
          funext fun y ↦ travellingWaveField_apply c U y t]
        have hg : HasDerivAt (fun y : ℝ ↦ y - c * t) 1 x := (hasDerivAt_id' x).sub_const (c * t)
        exact (hU_diff_ev.self_of_nhds.hasDerivAt.comp x hg).differentiableAt
      rw [show travellingWaveField c (fun y ↦ (P y) ^ (0 : ℝ)) =
          fun y s ↦ (travellingWaveField c P y s) ^ (0 : ℝ) from
        funext₂ fun y s ↦ by simp only [travellingWaveField_apply]]
      rw [momentumEquationResidual_rpow_eq 0 (travellingWaveField c U)
        (travellingWaveField c P) x t (by simpa [travellingWaveField_apply, hxt] using hP0_pos)
        hPt hPx hUx, travellingWave_conservation_deriv c U P x t
        hU_diff_ev.self_of_nhds (hxt ▸ hP_diff_ev.self_of_nhds), hcons_deriv, mul_zero]
    · exact (travellingWave_momentum_iff_conservation_deriv hb0 U P x t
        (by simpa [hxt] using hP0_pos) hU_diff_ev.self_of_nhds
        (hxt ▸ hP_diff_ev.self_of_nhds)).mpr hcons_deriv
  exact ⟨hmom, hpde⟩

/-- **Constructive Theorem 2.1 (, eqs. 2.12–2.13)**: starting solely from a
positive twice-differentiable profile $P_{\mathrm{hod}}$ on an open interval $(\alpha, \beta)$
containing $Z_0$ with $(P_{\mathrm{hod}, Z})^2 = F^*(P_{\mathrm{hod}})$ on $(\alpha, \beta)$ and
$P_{\mathrm{hod}, Z}(Z_0) \ne 0$, `exists_schrodinger_product_of_pos` constructs unit-Wronskian
Schrödinger wavefunctions $\psi_\pm$ with $P_{\mathrm{hod}} = \psi_+ \psi_-$, and
`ContDiffAt.localInverse` inverts $z(Z) = \log(\psi_+(Z) / \psi_-(Z)) + c_0$ at $Z_0$ to yield
local coordinates $Z(z)$ satisfying the repaired travelling wave conservation law, ODEs, and
$b$-family momentum density PDE. -/
theorem travellingWave_hodograph_repaired_constructive {b c d e α β Z₀ z₀ : ℝ}
    (hb1 : b ≠ 1) (hd : d ≠ 0) (hZ₀ : Z₀ ∈ Ioo α β)
    (P_hod : ℝ → ℝ)
    (hP_pos : ∀ Z ∈ Ioo α β, 0 < P_hod Z)
    (hP_diff : ∀ Z ∈ Ioo α β, DifferentiableAt ℝ P_hod Z)
    (hdP_diff : ∀ Z ∈ Ioo α β, DifferentiableAt ℝ (deriv P_hod) Z)
    (hdP_ne : deriv P_hod Z₀ ≠ 0)
    (hfirst : ∀ Z ∈ Ioo α β, (deriv P_hod Z) ^ 2 = hodographPolyFStar b c d e (P_hod Z)) :
    ∃ (ψ₁ ψ₂ Z_of_z : ℝ → ℝ) (c₀ : ℝ),
      (∀ Z ∈ Ioo α β,
        0 < ψ₁ Z ∧ 0 < ψ₂ Z ∧
          ψ₁ Z * ψ₂ Z = P_hod Z ∧
          schrodingerWronskian ψ₁ ψ₂ Z = 1 ∧
          deriv (deriv ψ₁) Z + ermakovPotential P_hod Z * ψ₁ Z = 0 ∧
          deriv (deriv ψ₂) Z + ermakovPotential P_hod Z * ψ₂ Z = 0) ∧
      Z_of_z z₀ = Z₀ ∧
      (∀ᶠ y in 𝓝 z₀, Real.log (ψ₁ (Z_of_z y) / ψ₂ (Z_of_z y)) + c₀ = y) ∧
      (∀ᶠ y in 𝓝 z₀, DifferentiableAt ℝ Z_of_z y) ∧
      let P := fun y ↦ P_hod (Z_of_z y)
      let U := fun y ↦ c - d / P y
      (U z₀ - c) * P z₀ + d = 0 ∧
        (deriv P z₀) ^ 2 = travellingWavePolyF b c d e (P z₀) ∧
        travellingWaveSecondOrderODE b c d P z₀ = 0 ∧
        travellingWaveVelocityODE b U P z₀ = 0 ∧
        ∀ x t : ℝ, x - c * t = z₀ →
          spacetimeMomentum (travellingWaveField c U) x t = (P (x - c * t)) ^ b ∧
            momentumEquationResidual b (travellingWaveField c U)
              (travellingWaveField c (fun y ↦ (P y) ^ b)) x t = 0 := by
  obtain ⟨ψ₁, ψ₂, hψ_prop, _⟩ := exists_schrodinger_product_of_pos hZ₀ P_hod fun Z hZ ↦
    ⟨hP_pos Z hZ, hP_diff Z hZ, hdP_diff Z hZ⟩
  let c₀ : ℝ := z₀ - Real.log (ψ₁ Z₀ / ψ₂ Z₀)
  let z_of_Z : ℝ → ℝ := fun Z ↦ Real.log (ψ₁ Z / ψ₂ Z) + c₀
  have hz0 : z_of_Z Z₀ = z₀ := by
    dsimp only [z_of_Z, c₀]
    ring
  have hz_deriv : ∀ Z ∈ Ioo α β, HasDerivAt z_of_Z (1 / P_hod Z) Z := fun Z hZ ↦ by
    rcases hψ_prop Z hZ with ⟨h1pos, h2pos, hprod, hW, h1d, _, h2d, _⟩
    have hlog := (hasDerivAt_log_div_psi_eq_inv h1d h2d h1pos.ne' h2pos.ne' hW).add_const c₀
    rwa [hprod] at hlog
  have hz_c1 : ContDiffAt ℝ 1 z_of_Z Z₀ := by
    rw [show (1 : ℕ∞ω) = ((0 : ℕ) : ℕ∞ω) + 1 by rfl, contDiffAt_succ_iff_hasFDerivAt]
    let f' : ℝ → ℝ →L[ℝ] ℝ := fun Z ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (1 / P_hod Z)
    refine ⟨f', ⟨Ioo α β, isOpen_Ioo.mem_nhds hZ₀, fun Z hZ ↦ (hz_deriv Z hZ).hasFDerivAt⟩, ?_⟩
    rw [show ((0 : ℕ) : ℕ∞ω) = 0 by rfl, contDiffAt_zero]
    have hP_cont : ContinuousOn P_hod (Ioo α β) :=
      continuousOn_of_forall_continuousAt fun Z hZ ↦ (hP_diff Z hZ).continuousAt
    have hinv_cont : ContinuousOn (fun Z ↦ 1 / P_hod Z) (Ioo α β) :=
      continuousOn_const.div hP_cont fun Z hZ ↦ (hP_pos Z hZ).ne'
    have hf'_eq : f' = fun Z ↦ (1 / P_hod Z) • ContinuousLinearMap.id ℝ ℝ := by
      funext Z
      apply ContinuousLinearMap.ext
      intro x
      simp [f', mul_comm]
    rw [hf'_eq]
    exact ⟨Ioo α β, isOpen_Ioo.mem_nhds hZ₀, hinv_cont.smul continuousOn_const⟩
  have hP0_ne : P_hod Z₀ ≠ 0 := (hP_pos Z₀ hZ₀).ne'
  let L_equiv : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun x ↦ (1 / P_hod Z₀) * x
      invFun := fun x ↦ P_hod Z₀ * x
      map_add' := fun x y ↦ mul_add _ x y
      map_smul' := fun r x ↦ by simp only [smul_eq_mul, RingHom.id_apply]; ring
      left_inv := fun x ↦ by dsimp; field_simp [hP0_ne]
      right_inv := fun x ↦ by dsimp; field_simp [hP0_ne]
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hL_fderiv : HasFDerivAt z_of_Z (L_equiv : ℝ →L[ℝ] ℝ) Z₀ := by
    convert (hz_deriv Z₀ hZ₀).hasFDerivAt using 1
    apply ContinuousLinearMap.ext
    intro x
    simp [L_equiv, mul_comm]
  let Z_of_z : ℝ → ℝ := hz_c1.localInverse hL_fderiv (by decide : (1 : WithTop ℕ∞) ≠ 0)
  have hZ_at : Z_of_z z₀ = Z₀ := by
    conv_lhs => rw [← hz0]
    exact hz_c1.localInverse_apply_image hL_fderiv (by decide : (1 : WithTop ℕ∞) ≠ 0)
  have hZ_right : ∀ᶠ y in 𝓝 z₀, Real.log (ψ₁ (Z_of_z y) / ψ₂ (Z_of_z y)) + c₀ = y := by
    have h := (hz_c1.hasStrictFDerivAt hL_fderiv
      (by decide : (1 : WithTop ℕ∞) ≠ 0)).eventually_right_inverse
    dsimp only [Z_of_z, ContDiffAt.localInverse]
    simpa [z_of_Z, hz0] using h
  have hZ_c1 : ContDiffAt ℝ 1 Z_of_z z₀ := by
    have h := hz_c1.to_localInverse hL_fderiv (by decide : (1 : WithTop ℕ∞) ≠ 0)
    rwa [hz0] at h
  have hZ_diff : ∀ᶠ y in 𝓝 z₀, DifferentiableAt ℝ Z_of_z y :=
    (hZ_c1.eventually (by decide : (1 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞))).mono fun y hy ↦
      hy.differentiableAt (by decide : (1 : WithTop ℕ∞) ≠ 0)
  have hV_Z₀ : ermakovPotential P_hod Z₀ = hodographTravellingPotential b d e (P_hod Z₀) :=
    ermakovPotential_eq_hodographTravellingPotential hb1 hd P_hod Z₀ (hP_pos Z₀ hZ₀) hdP_ne
      (hP_diff Z₀ hZ₀) (hdP_diff Z₀ hZ₀) (eventually_of_mem (isOpen_Ioo.mem_nhds hZ₀) hfirst)
  rcases hψ_prop Z₀ hZ₀ with
    ⟨h1_pos0, h2_pos0, hprod0, _, h1d0, h1dd0, h2d0, h2dd0, hschro1_0, hschro2_0, _⟩
  have hP_prod_ev : (fun Z ↦ ψ₁ Z * ψ₂ Z) =ᶠ[𝓝 Z₀] P_hod :=
    eventually_of_mem (isOpen_Ioo.mem_nhds hZ₀) fun Z hZ ↦ (hψ_prop Z hZ).2.2.1
  have hrep := travellingWave_hodograph_parametric_repaired (b := b) (c := c) (d := d) (e := e)
    (z₀ := z₀) (Z₀ := Z₀) (c₀ := c₀) hb1 hd ψ₁ ψ₂ Z_of_z
    (eventually_of_mem (isOpen_Ioo.mem_nhds hZ₀) fun Z hZ ↦ (hψ_prop Z hZ).2.2.2.2.1) h1dd0
    (eventually_of_mem (isOpen_Ioo.mem_nhds hZ₀) fun Z hZ ↦ (hψ_prop Z hZ).2.2.2.2.2.2.1) h2dd0
    h1_pos0.ne' h2_pos0.ne' (by rw [hprod0]; exact hP_pos Z₀ hZ₀)
    (eventually_of_mem (isOpen_Ioo.mem_nhds hZ₀) fun Z hZ ↦ (hψ_prop Z hZ).2.2.2.1)
    (by rwa [hprod0, ← hV_Z₀]) (by rwa [hprod0, ← hV_Z₀])
    (by rw [hP_prod_ev.deriv_eq, hprod0]; exact hfirst Z₀ hZ₀)
    hZ_at hZ_right hZ_diff
  rcases hrep with ⟨hcons_r, hfirst_r, hode2_r, hvel_r, hpde_r⟩
  have hZ_in_Ioo : ∀ᶠ y in 𝓝 z₀, Z_of_z y ∈ Ioo α β := by
    have hcont : ContinuousAt Z_of_z z₀ := hZ_diff.self_of_nhds.continuousAt
    exact hcont.tendsto.eventually (hZ_at ▸ isOpen_Ioo.mem_nhds hZ₀)
  have hP_ev : (fun y ↦ ψ₁ (Z_of_z y) * ψ₂ (Z_of_z y)) =ᶠ[𝓝 z₀] fun y ↦ P_hod (Z_of_z y) :=
    hZ_in_Ioo.mono fun y hy ↦ (hψ_prop (Z_of_z y) hy).2.2.1
  have hU_ev : (fun y ↦ c - d / (ψ₁ (Z_of_z y) * ψ₂ (Z_of_z y))) =ᶠ[𝓝 z₀]
      fun y ↦ c - d / P_hod (Z_of_z y) :=
    hP_ev.mono fun y hy ↦ by simp only [hy]
  refine ⟨ψ₁, ψ₂, Z_of_z, c₀, fun Z hZ ↦ ?_, hZ_at, hZ_right, hZ_diff, ?_⟩
  · rcases hψ_prop Z hZ with ⟨h1p, h2p, hpr, hWr, _, _, _, _, hs1, hs2, _⟩
    exact ⟨h1p, h2p, hpr, hWr, hs1, hs2⟩
  intro P U
  have hPz0 : ψ₁ (Z_of_z z₀) * ψ₂ (Z_of_z z₀) = P z₀ := hP_ev.self_of_nhds
  have hUz0 : c - d / (ψ₁ (Z_of_z z₀) * ψ₂ (Z_of_z z₀)) = U z₀ := hU_ev.self_of_nhds
  refine ⟨?_, ?_, ?_, ?_, fun x t hxt ↦ ?_⟩
  · rw [← hUz0, ← hPz0]
    exact hcons_r
  · rw [← hP_ev.deriv_eq, ← hPz0]
    exact hfirst_r
  · rw [travellingWaveSecondOrderODE_def] at hode2_r
    rw [travellingWaveSecondOrderODE_def, ← hPz0, ← hP_ev.deriv_eq, ← hP_ev.deriv.deriv_eq]
    exact hode2_r
  · rw [travellingWaveVelocityODE_def] at hvel_r
    rw [travellingWaveVelocityODE_def, ← hUz0, ← hPz0, ← hU_ev.deriv.deriv_eq]
    exact hvel_r
  · rcases hpde_r x t hxt with ⟨hmom_r, hpde_r0⟩
    let P_prod := fun y ↦ ψ₁ (Z_of_z y) * ψ₂ (Z_of_z y)
    let U_prod := fun y ↦ c - d / P_prod y
    have hx_tend : Tendsto (fun y : ℝ ↦ y - c * t) (𝓝 x) (𝓝 z₀) := by
      rw [← hxt]
      exact continuousAt_id.sub continuousAt_const
    have ht_tend : Tendsto (fun s : ℝ ↦ x - c * s) (𝓝 t) (𝓝 z₀) := by
      rw [← hxt]
      exact continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
    have hU_fx : (fun y ↦ travellingWaveField c U_prod y t) =ᶠ[𝓝 x]
        fun y ↦ travellingWaveField c U y t := by
      filter_upwards [hx_tend.eventually hU_ev] with y hy
      simpa only [travellingWaveField_apply] using hy
    have hm_fx : (fun y ↦ travellingWaveField c (fun w ↦ (P_prod w) ^ b) y t) =ᶠ[𝓝 x]
        fun y ↦ travellingWaveField c (fun w ↦ (P w) ^ b) y t := by
      filter_upwards [hx_tend.eventually hP_ev] with y hy
      rw [travellingWaveField_apply, travellingWaveField_apply]
      exact congrArg (· ^ b) hy
    have hm_ft : (fun s ↦ travellingWaveField c (fun w ↦ (P_prod w) ^ b) x s) =ᶠ[𝓝 t]
        fun s ↦ travellingWaveField c (fun w ↦ (P w) ^ b) x s := by
      filter_upwards [ht_tend.eventually hP_ev] with s hs
      rw [travellingWaveField_apply, travellingWaveField_apply]
      exact congrArg (· ^ b) hs
    have hU_0 : travellingWaveField c U x t = travellingWaveField c U_prod x t :=
      hU_fx.self_of_nhds.symm
    have hU_x : deriv (fun y ↦ travellingWaveField c U y t) x =
        deriv (fun y ↦ travellingWaveField c U_prod y t) x :=
      hU_fx.deriv_eq.symm
    have hU_xx : deriv (deriv (fun y ↦ travellingWaveField c U y t)) x =
        deriv (deriv (fun y ↦ travellingWaveField c U_prod y t)) x :=
      hU_fx.deriv.deriv_eq.symm
    have hm_0 : travellingWaveField c (fun w ↦ (P w) ^ b) x t =
        travellingWaveField c (fun w ↦ (P_prod w) ^ b) x t :=
      hm_fx.self_of_nhds.symm
    have hm_t : deriv (travellingWaveField c (fun w ↦ (P w) ^ b) x) t =
        deriv (travellingWaveField c (fun w ↦ (P_prod w) ^ b) x) t :=
      hm_ft.deriv_eq.symm
    have hm_x : deriv (fun y ↦ travellingWaveField c (fun w ↦ (P w) ^ b) y t) x =
        deriv (fun y ↦ travellingWaveField c (fun w ↦ (P_prod w) ^ b) y t) x :=
      hm_fx.deriv_eq.symm
    have hmom_r' : spacetimeMomentum (travellingWaveField c U_prod) x t =
        (P_prod (x - c * t)) ^ b :=
      hmom_r
    have hpde_r0' : momentumEquationResidual b (travellingWaveField c U_prod)
        (travellingWaveField c (fun w ↦ (P_prod w) ^ b)) x t = 0 :=
      hpde_r0
    have hP_xz : P_prod (x - c * t) = P (x - c * t) := by
      rw [hxt]
      exact hPz0
    refine ⟨?_, ?_⟩
    · rw [spacetimeMomentum_def, hU_0, hU_xx, ← spacetimeMomentum_def, hmom_r', hP_xz]
    · rw [momentumEquationResidual_def, hm_t, hU_0, hm_x, hU_x, hm_0,
        ← momentumEquationResidual_def]
      exact hpde_r0'

/-- **Counterexample to the printed sign $U(Z) = c + d / P(Z)$ in Theorem 2.1 (,
line 543)**: at $b = -1$, $c = 0$, $d = -4 / 3$, $e = -1 / 4$ on the open interval $(0, \pi)$
containing $Z_0 = \pi / 2$ (with $z_0 = 0$), the profile $P_{\mathrm{hod}}(Z) = \sin(Z / 2)$ solves
$(P_{\mathrm{hod}, Z})^2 = F^*(P_{\mathrm{hod}}) = \frac{1}{4}(1 - P_{\mathrm{hod}}^2)$
identically on $(0, \pi)$ with $P_{\mathrm{hod}, Z}(\pi / 2) \ne 0$. Applying
`travellingWave_hodograph_repaired_constructive` yields positive unit-Wronskian Schrödinger
wavefunctions $\psi_\pm$ on $(0, \pi)$ and local inverse $Z(z)$ near $z_0 = 0$ satisfying all
hypotheses of Theorem 2.1 on $(0, \pi)$; the printed profile
$\tilde{U}_{\mathrm{print}}(z) = c + d / \tilde{P}(z)$ fails both $(\tilde{U} - c)\tilde{P} + d = 0$
and the travelling-wave ODE $\tilde{U}_{zz} - \tilde{U} + \tilde{P}^{-1} = 0$, whereas the
repaired profile $\tilde{U}_{\mathrm{rep}}(z) = c - d / \tilde{P}(z)$ satisfies both. -/
theorem travellingWave_hodograph_printed_sign_counterexample :
    ∃ (ψ₁ ψ₂ Z_of_z : ℝ → ℝ) (c₀ : ℝ),
      let b : ℝ := -1
      let c : ℝ := 0
      let d : ℝ := -4 / 3
      let e : ℝ := -1 / 4
      let P_hod := fun Z ↦ ψ₁ Z * ψ₂ Z
      let P := fun y ↦ P_hod (Z_of_z y)
      let U_rep := fun y ↦ c - d / P y
      let U_print := fun y ↦ c + d / P y
      (∀ Z ∈ Ioo 0 Real.pi,
        0 < ψ₁ Z ∧ 0 < ψ₂ Z ∧
          schrodingerWronskian ψ₁ ψ₂ Z = 1 ∧
          deriv (deriv ψ₁) Z + hodographTravellingPotential b d e (P_hod Z) * ψ₁ Z = 0 ∧
          deriv (deriv ψ₂) Z + hodographTravellingPotential b d e (P_hod Z) * ψ₂ Z = 0 ∧
          (deriv P_hod Z) ^ 2 = hodographPolyFStar b c d e (P_hod Z)) ∧
        Z_of_z 0 = Real.pi / 2 ∧
        (∀ᶠ y in 𝓝 0, Real.log (ψ₁ (Z_of_z y) / ψ₂ (Z_of_z y)) + c₀ = y) ∧
        (U_rep 0 - c) * P 0 + d = 0 ∧
        travellingWaveVelocityODE b U_rep P 0 = 0 ∧
        (U_print 0 - c) * P 0 + d ≠ 0 ∧
        travellingWaveVelocityODE b U_print P 0 ≠ 0 := by
  let b : ℝ := -1
  let c : ℝ := 0
  let d : ℝ := -4 / 3
  let e : ℝ := -1 / 4
  let P_true : ℝ → ℝ := fun Z ↦ Real.sin (Z / 2)
  have hZ₀ : Real.pi / 2 ∈ Ioo 0 Real.pi := ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
  have hP_pos : ∀ Z ∈ Ioo 0 Real.pi, 0 < P_true Z := fun Z hZ ↦
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hZ.1]) (by linarith [hZ.2, Real.pi_pos])
  have hP_hd : ∀ Z : ℝ, HasDerivAt P_true ((1 / 2) * Real.cos (Z / 2)) Z := fun Z ↦ by
    refine ((Real.hasDerivAt_sin (Z / 2)).comp Z ((hasDerivAt_id' Z).div_const 2)).congr_deriv ?_
    ring
  have hP_diff : ∀ Z ∈ Ioo 0 Real.pi, DifferentiableAt ℝ P_true Z := fun Z _ ↦
    (hP_hd Z).differentiableAt
  have hdP_fun : deriv P_true = fun Z ↦ (1 / 2) * Real.cos (Z / 2) :=
    funext fun Z ↦ (hP_hd Z).deriv
  have hdP_diff : ∀ Z ∈ Ioo 0 Real.pi, DifferentiableAt ℝ (deriv P_true) Z := fun Z _ ↦ by
    rw [hdP_fun]
    exact (((Real.hasDerivAt_cos (Z / 2)).comp Z ((hasDerivAt_id' Z).div_const 2)).const_mul
      (1 / 2)).differentiableAt
  have hdP_ne_all : ∀ Z ∈ Ioo 0 Real.pi, deriv P_true Z ≠ 0 := fun Z hZ ↦ by
    rw [hdP_fun]
    have hcos : 0 < Real.cos (Z / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hZ.1, Real.pi_pos], by linarith [hZ.2]⟩
    positivity
  have hfirst : ∀ Z ∈ Ioo 0 Real.pi,
      (deriv P_true Z) ^ 2 = hodographPolyFStar b c d e (P_true Z) := fun Z hZ ↦ by
    rw [hdP_fun, hodographPolyFStar_def]
    dsimp only [b, c, d, e, P_true]
    have hpow0 : (Real.sin (Z / 2)) ^ ((-1 : ℝ) + 1) = 1 := by
      rw [show (-1 : ℝ) + 1 = 0 by ring, Real.rpow_zero]
    rw [hpow0]
    have hsq := Real.sin_sq_add_cos_sq (Z / 2)
    linarith
  obtain ⟨ψ₁, ψ₂, Z_of_z, c₀, hψ_all, hZ_at, hZ_right, hZ_diff, hrep⟩ :=
    travellingWave_hodograph_repaired_constructive (b := b) (c := c) (d := d) (e := e)
      (α := 0) (β := Real.pi) (Z₀ := Real.pi / 2) (z₀ := 0) (by norm_num) (by norm_num) hZ₀
      P_true hP_pos hP_diff hdP_diff (hdP_ne_all (Real.pi / 2) hZ₀) hfirst
  have hZ_in_Ioo : ∀ᶠ y in 𝓝 (0 : ℝ), Z_of_z y ∈ Ioo 0 Real.pi := by
    have hcont : ContinuousAt Z_of_z 0 := hZ_diff.self_of_nhds.continuousAt
    exact hcont.tendsto.eventually (hZ_at ▸ isOpen_Ioo.mem_nhds hZ₀)
  refine ⟨ψ₁, ψ₂, Z_of_z, c₀, ?_⟩
  intro b' c' d' e' P_hod P U_rep U_print
  have hb_eq : b' = b := rfl
  have hc_eq : c' = c := rfl
  have hd_eq : d' = d := rfl
  have he_eq : e' = e := rfl
  have hP_ev : P =ᶠ[𝓝 0] fun y ↦ P_true (Z_of_z y) :=
    hZ_in_Ioo.mono fun y hy ↦ (hψ_all (Z_of_z y) hy).2.2.1
  have hU_ev : U_rep =ᶠ[𝓝 0] fun y ↦ c - d / P_true (Z_of_z y) :=
    hP_ev.mono fun y hy ↦ by dsimp only [U_rep]; rw [hy, hc_eq, hd_eq]
  have hP0_pos : 0 < P 0 := by
    rw [hP_ev.self_of_nhds]
    dsimp only
    rw [hZ_at]
    exact hP_pos (Real.pi / 2) hZ₀
  refine ⟨fun Z hZ ↦ ?_, hZ_at, hZ_right, ?_, ?_, ?_, ?_⟩
  · rcases hψ_all Z hZ with ⟨h1p, h2p, hprod, hWr, hs1, hs2⟩
    have hev : P_hod =ᶠ[𝓝 Z] P_true :=
      eventually_of_mem (isOpen_Ioo.mem_nhds hZ) fun W hW ↦ (hψ_all W hW).2.2.1
    have hV : ermakovPotential P_true Z = hodographTravellingPotential b' d' e' (P_hod Z) := by
      dsimp only [P_hod]
      rw [hb_eq, hd_eq, he_eq, hprod]
      exact ermakovPotential_eq_hodographTravellingPotential (b := b) (d := d) (e := e)
        (by norm_num) (by norm_num) P_true Z (hP_pos Z hZ) (hdP_ne_all Z hZ) (hP_diff Z hZ)
        (hdP_diff Z hZ) (eventually_of_mem (isOpen_Ioo.mem_nhds hZ) hfirst)
    have hd_eq_Z : deriv P_hod Z = deriv P_true Z := hev.deriv_eq
    refine ⟨h1p, h2p, hWr, ?_, ?_, ?_⟩
    · rwa [← hV]
    · rwa [← hV]
    · dsimp only [P_hod] at hd_eq_Z ⊢
      rw [hd_eq_Z, hprod, hb_eq, hc_eq, hd_eq, he_eq]
      exact hfirst Z hZ
  · rw [hU_ev.self_of_nhds, hP_ev.self_of_nhds, hc_eq, hd_eq]
    exact hrep.1
  · rw [travellingWaveVelocityODE_def, hU_ev.deriv.deriv_eq, hU_ev.self_of_nhds,
      hP_ev.self_of_nhds, hb_eq]
    simpa only [travellingWaveVelocityODE_def] using hrep.2.2.2.1
  · have hcons_print : (U_print 0 - c') * P 0 + d' = 2 * d' := by
      dsimp only [U_print]
      field_simp [hP0_pos.ne']
      ring
    rw [hcons_print, hd_eq]
    dsimp only [d]
    norm_num
  · have hU_neg : U_print = fun y ↦ -U_rep y := by
      ext y
      dsimp only [U_print, U_rep, c']
      ring
    have hU_dd : deriv (deriv U_print) 0 = -deriv (deriv U_rep) 0 := by
      rw [hU_neg,
        show deriv (fun y ↦ -U_rep y) = fun y ↦ -deriv U_rep y from funext fun _ ↦ deriv.neg,
        show (fun y ↦ -deriv U_rep y) = -deriv U_rep from rfl, deriv.neg]
    have hrep_ode : deriv (deriv U_rep) 0 - U_rep 0 + (P 0) ^ b' = 0 := by
      rw [hU_ev.deriv.deriv_eq, hU_ev.self_of_nhds, hP_ev.self_of_nhds, hb_eq]
      simpa only [travellingWaveVelocityODE_def] using hrep.2.2.2.1
    rw [travellingWaveVelocityODE_def, hU_dd, hU_neg]
    change -deriv (deriv U_rep) 0 - -U_rep 0 + (P 0) ^ b' ≠ 0
    have hrhs : -deriv (deriv U_rep) 0 - -U_rep 0 + (P 0) ^ b' = 2 * (P 0) ^ b' := by
      linarith
    rw [hrhs]
    exact mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos hP0_pos b').ne'

end Papers.arxiv_2201_00265

end
