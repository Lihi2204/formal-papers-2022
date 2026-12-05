module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lucy E. Barnes and Andrew N. W. Hone,
"Similarity reductions of peakon equations: the $b$-family", arXiv:2201.00265 (v1),
https://arxiv.org/abs/2201.00265 (DOI: 10.1134/S0040577922080104). Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2201_00265.CamassaHolmPainleve

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Section 3 (Table 1, ): Camassa–Holm Algebraic Solutions and Tau Functions

Formalization of the explicit Table 1 rational solutions and normalized tau
functions for the Camassa–Holm ($b = 2$) Painlevé III `(2, a, 0, -1)` reduction at
$a = 2n \in \{0, \pm 2, \pm 4, \pm 6\}$, from Section 3, Example 3.3 (lines 930–982) of Lucy E.
Barnes and Andrew N. W. Hone, *"Similarity reductions of peakon equations: the $b$-family"*
(`arXiv:2201.00265v1`):
* explicit Table 1 definitions `chZeta`, `chAlgP0`, `chAlgP2Pos`, ..., `chAlgTau6Neg`,
* Bäcklund-step identities and Painlevé III `(2, 2n, 0, -1)` verification on each domain,
* joint non-vacuity witness `chAlg_table1_nonvacuous` at $Z = 16$ ($\zeta = 2$),
* tau-profile relations $P_{2n} = -\frac{\mathrm{d}}{\mathrm{d}Z}(Z \sigma_{2n,Z} / \sigma_{2n})$
  and Schrödinger potentials $\bar{V}_{2n} = 2 (\log |\sigma_{2n}|)_{ZZ}$ via the Darboux–Crum link,
* explicit Toda lattice ratios `1` ($n$ even) and `3` ($n$ odd),
* ramp asymptotics $P_{2n}(Z) / P_0(Z) \to 1$ as $Z \to \infty$ (line 980).
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2201_00265

private lemma hasDerivAt_poly6 (c₆ c₅ c₄ c₃ c₂ c₁ c₀ θ : ℝ) :
    HasDerivAt
      (fun x ↦ c₆ * x ^ 6 + c₅ * x ^ 5 + c₄ * x ^ 4 + c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x + c₀)
      (6 * c₆ * θ ^ 5 + 5 * c₅ * θ ^ 4 + 4 * c₄ * θ ^ 3 + 3 * c₃ * θ ^ 2 + 2 * c₂ * θ + c₁) θ :=
  (((((((hasDerivAt_pow 6 θ).const_mul c₆).fun_add ((hasDerivAt_pow 5 θ).const_mul c₅)).fun_add
    ((hasDerivAt_pow 4 θ).const_mul c₄)).fun_add ((hasDerivAt_pow 3 θ).const_mul c₃)).fun_add
    ((hasDerivAt_pow 2 θ).const_mul c₂)).fun_add ((hasDerivAt_id' θ).const_mul c₁)).add_const c₀
    |>.congr_deriv (by ring)

private lemma hasDerivAt_fun_sq {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ (f y) ^ 2) (2 * f x * f') x := (hf.pow 2).congr_deriv (by ring)

private lemma hasDerivAt_fun_cube {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ (f y) ^ 3) (3 * (f x) ^ 2 * f') x := (hf.pow 3).congr_deriv (by ring)

private lemma hasDerivAt_fun_pow4 {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ (f y) ^ 4) (4 * (f x) ^ 3 * f') x := (hf.pow 4).congr_deriv (by ring)

/-! ### Table 1: Algebraic solutions and tau functions -/

/-- Auxiliary similarity variable $\zeta = (Z / 2)^{1/3}$ in Table 1. -/
def chZeta (Z : ℝ) : ℝ := (Z / 2) ^ (1 / 3 : ℝ)

@[simp, grind =]
theorem chZeta_apply (Z : ℝ) : chZeta Z = (Z / 2) ^ (1 / 3 : ℝ) := by rfl

private lemma chZeta_pos {Z : ℝ} (hZ : 0 < Z) : 0 < chZeta Z := Real.rpow_pos_of_pos (half_pos hZ) _

private lemma two_mul_chZeta_cube {Z : ℝ} (hZ : 0 < Z) : 2 * (chZeta Z) ^ 3 = Z := by
  have h1 : (chZeta Z) ^ 3 = Z / 2 := by
    rw [chZeta_apply, ← Real.rpow_natCast, ← Real.rpow_mul (half_pos hZ).le]; norm_num
  linarith

private lemma hasDerivAt_chZeta {Z : ℝ} (hZ : 0 < Z) :
    HasDerivAt chZeta (1 / (6 * (chZeta Z) ^ 2)) Z := by
  have hζ := chZeta_pos hZ
  have hpow : (Z / 2) ^ (1 / 3 - 1 : ℝ) * (chZeta Z) ^ 2 = 1 := by
    rw [chZeta_apply, ← Real.rpow_natCast, ← Real.rpow_mul (half_pos hZ).le,
      ← Real.rpow_add (half_pos hZ)]; norm_num
  refine (((hasDerivAt_id' Z).div_const 2).rpow_const (p := 1 / 3)
    (Or.inl (half_pos hZ).ne')).congr_deriv ?_
  have hmul : (1 / 2 * (1 / 3) * (Z / 2) ^ (1 / 3 - 1 : ℝ)) * (6 * (chZeta Z) ^ 2) = 1 := by
    linear_combination hpow
  exact eq_div_of_mul_eq (mul_ne_zero (by norm_num) (pow_ne_zero 2 hζ.ne')) hmul

private lemma contDiffAt_chZeta {Z : ℝ} (hZ : 0 < Z) : ContDiffAt ℝ 2 chZeta Z := by
  have hfun : chZeta = fun W ↦ (W / 2) ^ (1 / 3 : ℝ) := funext chZeta_apply
  rw [hfun]
  exact (contDiffAt_id.div_const 2).rpow_const_of_ne (half_pos hZ).ne'

/-- Table 1 algebraic seed solution $P_0(Z) = \zeta = (Z/2)^{1/3}$ at $a = 0$. -/
def chAlgP0 (Z : ℝ) : ℝ := chZeta Z

@[simp, grind =]
theorem chAlgP0_apply (Z : ℝ) : chAlgP0 Z = chZeta Z := by rfl

/-- Table 1 algebraic solution $P_{+2}(Z) = \frac{3\zeta^2 - 1}{3\zeta}$ at $a = 2$. -/
def chAlgP2Pos (Z : ℝ) : ℝ := (3 * (chZeta Z) ^ 2 - 1) / (3 * chZeta Z)

@[simp, grind =]
theorem chAlgP2Pos_apply (Z : ℝ) :
    chAlgP2Pos Z = (3 * (chZeta Z) ^ 2 - 1) / (3 * chZeta Z) := by rfl

/-- Table 1 algebraic solution $P_{-2}(Z) = \frac{3\zeta^2 + 1}{3\zeta}$ at $a = -2$. -/
def chAlgP2Neg (Z : ℝ) : ℝ := (3 * (chZeta Z) ^ 2 + 1) / (3 * chZeta Z)

@[simp, grind =]
theorem chAlgP2Neg_apply (Z : ℝ) :
    chAlgP2Neg Z = (3 * (chZeta Z) ^ 2 + 1) / (3 * chZeta Z) := by rfl

/-- Table 1 algebraic solution $P_{+4}(Z)$ at $a = 4$. -/
def chAlgP4Pos (Z : ℝ) : ℝ :=
  chZeta Z * (9 * (chZeta Z) ^ 4 - 12 * (chZeta Z) ^ 2 + 5) / (3 * (chZeta Z) ^ 2 - 1) ^ 2

@[simp, grind =]
theorem chAlgP4Pos_apply (Z : ℝ) :
    chAlgP4Pos Z =
      chZeta Z * (9 * (chZeta Z) ^ 4 - 12 * (chZeta Z) ^ 2 + 5) /
        (3 * (chZeta Z) ^ 2 - 1) ^ 2 := by rfl

/-- Table 1 algebraic solution $P_{-4}(Z)$ at $a = -4$. -/
def chAlgP4Neg (Z : ℝ) : ℝ :=
  chZeta Z * (9 * (chZeta Z) ^ 4 + 12 * (chZeta Z) ^ 2 + 5) / (3 * (chZeta Z) ^ 2 + 1) ^ 2

@[simp, grind =]
theorem chAlgP4Neg_apply (Z : ℝ) :
    chAlgP4Neg Z =
      chZeta Z * (9 * (chZeta Z) ^ 4 + 12 * (chZeta Z) ^ 2 + 5) /
        (3 * (chZeta Z) ^ 2 + 1) ^ 2 := by rfl

/-- Table 1 algebraic solution $P_{+6}(Z)$ at $a = 6$. -/
def chAlgP6Pos (Z : ℝ) : ℝ :=
  (243 * (chZeta Z) ^ 10 - 891 * (chZeta Z) ^ 8 + 1350 * (chZeta Z) ^ 6 -
      990 * (chZeta Z) ^ 4 + 315 * (chZeta Z) ^ 2 - 35) /
    (3 * chZeta Z * (9 * (chZeta Z) ^ 4 - 12 * (chZeta Z) ^ 2 + 5) ^ 2)

@[simp, grind =]
theorem chAlgP6Pos_apply (Z : ℝ) :
    chAlgP6Pos Z =
      (243 * (chZeta Z) ^ 10 - 891 * (chZeta Z) ^ 8 + 1350 * (chZeta Z) ^ 6 -
          990 * (chZeta Z) ^ 4 + 315 * (chZeta Z) ^ 2 - 35) /
        (3 * chZeta Z * (9 * (chZeta Z) ^ 4 - 12 * (chZeta Z) ^ 2 + 5) ^ 2) := by rfl

/-- Table 1 algebraic solution $P_{-6}(Z)$ at $a = -6$. -/
def chAlgP6Neg (Z : ℝ) : ℝ :=
  (243 * (chZeta Z) ^ 10 + 891 * (chZeta Z) ^ 8 + 1350 * (chZeta Z) ^ 6 +
      990 * (chZeta Z) ^ 4 + 315 * (chZeta Z) ^ 2 + 35) /
    (3 * chZeta Z * (9 * (chZeta Z) ^ 4 + 12 * (chZeta Z) ^ 2 + 5) ^ 2)

@[simp, grind =]
theorem chAlgP6Neg_apply (Z : ℝ) :
    chAlgP6Neg Z =
      (243 * (chZeta Z) ^ 10 + 891 * (chZeta Z) ^ 8 + 1350 * (chZeta Z) ^ 6 +
          990 * (chZeta Z) ^ 4 + 315 * (chZeta Z) ^ 2 + 35) /
        (3 * chZeta Z * (9 * (chZeta Z) ^ 4 + 12 * (chZeta Z) ^ 2 + 5) ^ 2) := by rfl

/-- Table 1 normalized tau function $\sigma_0(Z)$ at $a = 0$. -/
def chAlgTau0 (Z : ℝ) : ℝ := (chZeta Z) ^ (-5 / 24 : ℝ) * Real.exp (-(9 / 8) * (chZeta Z) ^ 4)

@[simp, grind =]
theorem chAlgTau0_apply (Z : ℝ) :
    chAlgTau0 Z = (chZeta Z) ^ (-5 / 24 : ℝ) * Real.exp (-(9 / 8) * (chZeta Z) ^ 4) := by rfl

/-- Table 1 normalized tau function $\sigma_{+2}(Z)$ at $a = 2$. -/
def chAlgTau2Pos (Z : ℝ) : ℝ :=
  (chZeta Z) ^ (7 / 24 : ℝ) * Real.exp (-(9 / 8) * (chZeta Z) ^ 4 + (3 / 2) * (chZeta Z) ^ 2)

@[simp, grind =]
theorem chAlgTau2Pos_apply (Z : ℝ) :
    chAlgTau2Pos Z =
      (chZeta Z) ^ (7 / 24 : ℝ) *
        Real.exp (-(9 / 8) * (chZeta Z) ^ 4 + (3 / 2) * (chZeta Z) ^ 2) := by rfl

/-- Table 1 normalized tau function $\sigma_{-2}(Z)$ at $a = -2$. -/
def chAlgTau2Neg (Z : ℝ) : ℝ :=
  (chZeta Z) ^ (7 / 24 : ℝ) * Real.exp (-(9 / 8) * (chZeta Z) ^ 4 - (3 / 2) * (chZeta Z) ^ 2)

@[simp, grind =]
theorem chAlgTau2Neg_apply (Z : ℝ) :
    chAlgTau2Neg Z =
      (chZeta Z) ^ (7 / 24 : ℝ) *
        Real.exp (-(9 / 8) * (chZeta Z) ^ 4 - (3 / 2) * (chZeta Z) ^ 2) := by rfl

/-- Table 1 normalized tau function $\sigma_{+4}(Z)$ at $a = 4$. -/
def chAlgTau4Pos (Z : ℝ) : ℝ :=
  (chZeta Z) ^ (-5 / 24 : ℝ) * (3 * (chZeta Z) ^ 2 - 1) *
    Real.exp (-(9 / 8) * (chZeta Z) ^ 4 + 3 * (chZeta Z) ^ 2)

@[simp, grind =]
theorem chAlgTau4Pos_apply (Z : ℝ) :
    chAlgTau4Pos Z =
      (chZeta Z) ^ (-5 / 24 : ℝ) * (3 * (chZeta Z) ^ 2 - 1) *
        Real.exp (-(9 / 8) * (chZeta Z) ^ 4 + 3 * (chZeta Z) ^ 2) := by rfl

/-- Table 1 normalized tau function $\sigma_{-4}(Z)$ at $a = -4$. -/
def chAlgTau4Neg (Z : ℝ) : ℝ :=
  (chZeta Z) ^ (-5 / 24 : ℝ) * (3 * (chZeta Z) ^ 2 + 1) *
    Real.exp (-(9 / 8) * (chZeta Z) ^ 4 - 3 * (chZeta Z) ^ 2)

@[simp, grind =]
theorem chAlgTau4Neg_apply (Z : ℝ) :
    chAlgTau4Neg Z =
      (chZeta Z) ^ (-5 / 24 : ℝ) * (3 * (chZeta Z) ^ 2 + 1) *
        Real.exp (-(9 / 8) * (chZeta Z) ^ 4 - 3 * (chZeta Z) ^ 2) := by rfl

/-- Table 1 normalized tau function $\sigma_{+6}(Z)$ at $a = 6$. -/
def chAlgTau6Pos (Z : ℝ) : ℝ :=
  (chZeta Z) ^ (7 / 24 : ℝ) * (9 * (chZeta Z) ^ 4 - 12 * (chZeta Z) ^ 2 + 5) *
    Real.exp (-(9 / 8) * (chZeta Z) ^ 4 + (9 / 2) * (chZeta Z) ^ 2)

@[simp, grind =]
theorem chAlgTau6Pos_apply (Z : ℝ) :
    chAlgTau6Pos Z =
      (chZeta Z) ^ (7 / 24 : ℝ) * (9 * (chZeta Z) ^ 4 - 12 * (chZeta Z) ^ 2 + 5) *
        Real.exp (-(9 / 8) * (chZeta Z) ^ 4 + (9 / 2) * (chZeta Z) ^ 2) := by rfl

/-- Table 1 normalized tau function $\sigma_{-6}(Z)$ at $a = -6$. -/
def chAlgTau6Neg (Z : ℝ) : ℝ :=
  (chZeta Z) ^ (7 / 24 : ℝ) * (9 * (chZeta Z) ^ 4 + 12 * (chZeta Z) ^ 2 + 5) *
    Real.exp (-(9 / 8) * (chZeta Z) ^ 4 - (9 / 2) * (chZeta Z) ^ 2)

@[simp, grind =]
theorem chAlgTau6Neg_apply (Z : ℝ) :
    chAlgTau6Neg Z =
      (chZeta Z) ^ (7 / 24 : ℝ) * (9 * (chZeta Z) ^ 4 + 12 * (chZeta Z) ^ 2 + 5) *
        Real.exp (-(9 / 8) * (chZeta Z) ^ 4 - (9 / 2) * (chZeta Z) ^ 2) := by rfl

/-! #### Painlevé III verification for Table 1 solutions -/

/-- `chAlgP0` solves Painlevé III `(2, 0, 0, -1)` on $(0, \infty)$. -/
theorem chAlgP0_solves_painleveIII : IsPainleveIIISol 2 0 0 (-1) chAlgP0 (Ioi 0) := by
  rw [← chSimilaritySol_iff_painleveIII, isSimilarityPainleveLikeSol_iff]
  intro Z hZ
  have hev : chAlgP0 =ᶠ[𝓝 Z] algebraicRampSeedP 2 := by
    filter_upwards [lt_mem_nhds hZ] with W hW
    rw [chAlgP0_apply, chZeta_apply, algebraicRampSeedP_apply, Real.div_rpow hW.le zero_le_two,
      div_eq_mul_inv, mul_comm, ← Real.rpow_neg zero_le_two, neg_div]
    norm_num
  rcases isSimilarityPainleveLikeSol_iff.mp
      (isSimilarityPainleveLikeSol_algebraicRampSeedP (b := 2) two_pos) Z hZ with
    ⟨h1, h2, h3, h4, h5⟩
  have hdiff : DifferentiableAt ℝ chAlgP0 Z := h3.congr_of_eventuallyEq hev
  have hddiff : DifferentiableAt ℝ (deriv chAlgP0) Z :=
    h4.congr_of_eventuallyEq (hev.eventuallyEq_nhds.mono fun _ h ↦ h.deriv_eq)
  refine ⟨h1, hev.self_of_nhds ▸ h2, hdiff, hddiff, ?_⟩
  rw [Filter.EventuallyEq.deriv_eq (hev.eventuallyEq_nhds.mono fun _ h ↦ h.deriv_eq),
    Filter.EventuallyEq.deriv_eq hev, hev.self_of_nhds]
  exact h5

private lemma deriv_chAlgP0 {Z : ℝ} (hZ : 0 < Z) :
    deriv chAlgP0 Z = 1 / (6 * (chZeta Z) ^ 2) := (hasDerivAt_chZeta hZ).deriv

private abbrev chAlgP2_gen (s Z : ℝ) : ℝ := (3 * (chZeta Z) ^ 2 + s) / (3 * chZeta Z)

private lemma chAlgP2Pos_eq : chAlgP2Pos = chAlgP2_gen (-1) := by
  ext Z; simp only [chAlgP2Pos_apply, chAlgP2_gen]; ring

private lemma chAlgP2Neg_eq : chAlgP2Neg = chAlgP2_gen 1 := by
  ext Z; simp only [chAlgP2Neg_apply, chAlgP2_gen]

private lemma deriv_chAlgP2_gen (s : ℝ) {Z : ℝ} (hZ : 0 < Z) :
    deriv (chAlgP2_gen s) Z = (3 * (chZeta Z) ^ 2 - s) / (18 * (chZeta Z) ^ 4) := by
  have hζ := chZeta_pos hZ
  have hd := (((hasDerivAt_fun_sq (hasDerivAt_chZeta hZ)).const_mul 3).add_const s).fun_div
    ((hasDerivAt_chZeta hZ).const_mul 3) (mul_ne_zero three_ne_zero hζ.ne')
  rw [hd.deriv]; generalize chZeta Z = ζ at *; field_simp [hζ.ne']; ring

private abbrev chAlgP4_gen (s Z : ℝ) : ℝ :=
  chZeta Z * (9 * (chZeta Z) ^ 4 + 12 * s * (chZeta Z) ^ 2 + 5) / (3 * (chZeta Z) ^ 2 + s) ^ 2

private lemma chAlgP4Pos_eq : chAlgP4Pos = chAlgP4_gen (-1) := by
  ext Z; simp only [chAlgP4Pos_apply, chAlgP4_gen]; ring

private lemma chAlgP4Neg_eq : chAlgP4Neg = chAlgP4_gen 1 := by
  ext Z; simp only [chAlgP4Neg_apply, chAlgP4_gen]; ring

private lemma deriv_chAlgP4_gen (s : ℝ) {Z : ℝ} (hZ : 0 < Z) (hden : 3 * (chZeta Z) ^ 2 + s ≠ 0) :
    deriv (chAlgP4_gen s) Z =
      ((9 * (chZeta Z) ^ 4 + 12 * s * (chZeta Z) ^ 2 + 5 +
          chZeta Z * (36 * (chZeta Z) ^ 3 + 24 * s * chZeta Z)) * (3 * (chZeta Z) ^ 2 + s) -
        (chZeta Z * (9 * (chZeta Z) ^ 4 + 12 * s * (chZeta Z) ^ 2 + 5)) * (12 * chZeta Z)) /
        (6 * (chZeta Z) ^ 2 * (3 * (chZeta Z) ^ 2 + s) ^ 3) := by
  have hζ := chZeta_pos hZ; have hz := hasDerivAt_chZeta hZ
  have hN := (((hasDerivAt_fun_pow4 hz).const_mul 9).fun_add
    ((hasDerivAt_fun_sq hz).const_mul (12 * s))).add_const 5
  have hD := ((hasDerivAt_fun_sq hz).const_mul 3).add_const s
  have hd := (hz.fun_mul hN).fun_div (hasDerivAt_fun_sq hD) (pow_ne_zero 2 hden)
  rw [hd.deriv]; generalize chZeta Z = ζ at *; field_simp [hζ.ne', hden]; ring

/-- $P_{+2}$ arises from $P_0$ via `chBacklundPos` at $a = 0$. -/
theorem chBacklundPos_chAlgP0_eq {Z : ℝ} (hZ : 0 < Z) :
    chBacklundPos 0 Z (chAlgP0 Z) (deriv chAlgP0 Z) = chAlgP2Pos Z := by
  have hζ := chZeta_pos hZ
  rw [chBacklundPos_apply, deriv_chAlgP0 hZ, chAlgP0_apply, chAlgP2Pos_apply]
  conv_lhs => arg 1; arg 1; arg 1; rw [← two_mul_chZeta_cube hZ]
  generalize chZeta Z = ζ at *; field_simp [hζ.ne']; ring

/-- $P_{-2}$ arises from $P_0$ via `chBacklundNeg` at $a = 0$. -/
theorem chBacklundNeg_chAlgP0_eq {Z : ℝ} (hZ : 0 < Z) :
    chBacklundNeg 0 Z (chAlgP0 Z) (deriv chAlgP0 Z) = chAlgP2Neg Z := by
  have hζ := chZeta_pos hZ
  rw [chBacklundNeg_apply, deriv_chAlgP0 hZ, chAlgP0_apply, chAlgP2Neg_apply]
  conv_lhs => arg 1; arg 1; arg 1; rw [← two_mul_chZeta_cube hZ]
  generalize chZeta Z = ζ at *; field_simp [hζ.ne']; ring

/-- $P_{+4}$ arises from $P_{+2}$ via `chBacklundPos` at $a = 2$. -/
theorem chBacklundPos_chAlgP2Pos_eq {Z : ℝ} (hZ : 0 < Z) :
    chBacklundPos 2 Z (chAlgP2Pos Z) (deriv chAlgP2Pos Z) = chAlgP4Pos Z := by
  have hζ := chZeta_pos hZ
  rw [chBacklundPos_apply, chAlgP2Pos_eq, chAlgP2_gen, deriv_chAlgP2_gen (-1) hZ, chAlgP4Pos_apply]
  conv_lhs => arg 1; arg 1; arg 1; rw [← two_mul_chZeta_cube hZ]
  generalize hζ_eq : chZeta Z = ζ; rw [hζ_eq] at hζ; field_simp [hζ.ne']; ring

/-- $P_{-4}$ arises from $P_{-2}$ via `chBacklundNeg` at $a = -2$. -/
theorem chBacklundNeg_chAlgP2Neg_eq {Z : ℝ} (hZ : 0 < Z) :
    chBacklundNeg (-2) Z (chAlgP2Neg Z) (deriv chAlgP2Neg Z) = chAlgP4Neg Z := by
  have hζ := chZeta_pos hZ; have hden : 3 * (chZeta Z) ^ 2 + 1 ≠ 0 := by positivity
  rw [chBacklundNeg_apply, chAlgP2Neg_eq, chAlgP2_gen, deriv_chAlgP2_gen 1 hZ, chAlgP4Neg_apply]
  conv_lhs => arg 1; arg 1; arg 1; rw [← two_mul_chZeta_cube hZ]
  generalize hζ_eq : chZeta Z = ζ; rw [hζ_eq] at hζ hden; field_simp [hζ.ne', hden]; ring

/-- $P_{+6}$ arises from $P_{+4}$ via `chBacklundPos` at $a = 4$. -/
theorem chBacklundPos_chAlgP4Pos_eq {Z : ℝ} (hZ : 0 < Z) (hden : 3 * (chZeta Z) ^ 2 - 1 ≠ 0) :
    chBacklundPos 4 Z (chAlgP4Pos Z) (deriv chAlgP4Pos Z) = chAlgP6Pos Z := by
  have hζ := chZeta_pos hZ
  have hq : 9 * (chZeta Z) ^ 4 - 12 * (chZeta Z) ^ 2 + 5 ≠ 0 := by
    nlinarith [sq_nonneg (3 * (chZeta Z) ^ 2 - 2)]
  rw [chBacklundPos_apply, chAlgP4Pos_eq, chAlgP4_gen,
    deriv_chAlgP4_gen (-1) hZ (by simpa [sub_eq_add_neg] using hden), chAlgP6Pos_apply]
  conv_lhs => arg 1; arg 1; arg 1; rw [← two_mul_chZeta_cube hZ]
  generalize hζ_eq : chZeta Z = ζ; rw [hζ_eq] at hζ hden hq
  rw [show 3 * ζ ^ 2 + -1 = 3 * ζ ^ 2 - 1 by ring,
    show 9 * ζ ^ 4 + 12 * -1 * ζ ^ 2 + 5 = 9 * ζ ^ 4 - 12 * ζ ^ 2 + 5 by ring]
  generalize hA : 3 * ζ ^ 2 - 1 = A at hden ⊢
  generalize hB : 9 * ζ ^ 4 - 12 * ζ ^ 2 + 5 = B at hq ⊢
  field_simp [hζ.ne', hden, hq]; rw [← hA, ← hB]; ring

/-- $P_{-6}$ arises from $P_{-4}$ via `chBacklundNeg` at $a = -4$. -/
theorem chBacklundNeg_chAlgP4Neg_eq {Z : ℝ} (hZ : 0 < Z) :
    chBacklundNeg (-4) Z (chAlgP4Neg Z) (deriv chAlgP4Neg Z) = chAlgP6Neg Z := by
  have hζ := chZeta_pos hZ; have hden : 3 * (chZeta Z) ^ 2 + 1 ≠ 0 := by positivity
  have hq : 9 * (chZeta Z) ^ 4 + 12 * (chZeta Z) ^ 2 + 5 ≠ 0 := by positivity
  rw [chBacklundNeg_apply, chAlgP4Neg_eq, chAlgP4_gen,
    deriv_chAlgP4_gen 1 hZ (by positivity), chAlgP6Neg_apply]
  conv_lhs => arg 1; arg 1; arg 1; rw [← two_mul_chZeta_cube hZ]
  generalize hζ_eq : chZeta Z = ζ; rw [hζ_eq] at hζ hden hq; field_simp [hζ.ne', hden, hq]; ring

private lemma contDiffAt_chAlgP2 (s : ℝ) {Z : ℝ} (hZ : 0 < Z) :
    ContDiffAt ℝ 2 (chAlgP2_gen s) Z := by
  have hζ := contDiffAt_chZeta hZ
  exact ((contDiffAt_const.mul (hζ.pow 2)).add contDiffAt_const).div (contDiffAt_const.mul hζ)
    (mul_ne_zero three_ne_zero (chZeta_pos hZ).ne')

private lemma contDiffAt_chAlgP4 (s : ℝ) {Z : ℝ} (hZ : 0 < Z) (hden : 3 * (chZeta Z) ^ 2 + s ≠ 0) :
    ContDiffAt ℝ 2 (chAlgP4_gen s) Z := by
  have hζ := contDiffAt_chZeta hZ
  have hN : ContDiffAt ℝ 2 (fun W ↦ 9 * (chZeta W) ^ 4 + 12 * s * (chZeta W) ^ 2 + 5) Z :=
    ((contDiffAt_const.mul (hζ.pow 4)).add (contDiffAt_const.mul (hζ.pow 2))).add contDiffAt_const
  have hD : ContDiffAt ℝ 2 (fun W ↦ 3 * (chZeta W) ^ 2 + s) Z :=
    (contDiffAt_const.mul (hζ.pow 2)).add contDiffAt_const
  exact (hζ.mul hN).div (hD.pow 2) (pow_ne_zero 2 hden)

private lemma contDiffAt_chAlgP6Pos {Z : ℝ} (hZ : 0 < Z) : ContDiffAt ℝ 2 chAlgP6Pos Z := by
  have hζ := contDiffAt_chZeta hZ
  have hq : 9 * (chZeta Z) ^ 4 - 12 * (chZeta Z) ^ 2 + 5 ≠ 0 := by
    nlinarith [sq_nonneg (3 * (chZeta Z) ^ 2 - 2)]
  have hfun : chAlgP6Pos = fun W ↦
      (243 * (chZeta W) ^ 10 - 891 * (chZeta W) ^ 8 + 1350 * (chZeta W) ^ 6 -
          990 * (chZeta W) ^ 4 + 315 * (chZeta W) ^ 2 - 35) /
        (3 * chZeta W * (9 * (chZeta W) ^ 4 - 12 * (chZeta W) ^ 2 + 5) ^ 2) :=
    funext chAlgP6Pos_apply
  rw [hfun]
  refine ContDiffAt.div ?_ ?_
    (mul_ne_zero (mul_ne_zero three_ne_zero (chZeta_pos hZ).ne') (pow_ne_zero 2 hq))
  · exact ((((((contDiffAt_const.mul (hζ.pow 10)).sub (contDiffAt_const.mul (hζ.pow 8))).add
      (contDiffAt_const.mul (hζ.pow 6))).sub (contDiffAt_const.mul (hζ.pow 4))).add
      (contDiffAt_const.mul (hζ.pow 2))).sub contDiffAt_const)
  · exact (contDiffAt_const.mul hζ).mul
      ((((contDiffAt_const.mul (hζ.pow 4)).sub
        (contDiffAt_const.mul (hζ.pow 2))).add contDiffAt_const).pow 2)

private lemma contDiffAt_chAlgP6Neg {Z : ℝ} (hZ : 0 < Z) : ContDiffAt ℝ 2 chAlgP6Neg Z := by
  have hζ := contDiffAt_chZeta hZ
  have hq : 9 * (chZeta Z) ^ 4 + 12 * (chZeta Z) ^ 2 + 5 ≠ 0 := by positivity
  have hfun : chAlgP6Neg = fun W ↦
      (243 * (chZeta W) ^ 10 + 891 * (chZeta W) ^ 8 + 1350 * (chZeta W) ^ 6 +
          990 * (chZeta W) ^ 4 + 315 * (chZeta W) ^ 2 + 35) /
        (3 * chZeta W * (9 * (chZeta W) ^ 4 + 12 * (chZeta W) ^ 2 + 5) ^ 2) :=
    funext chAlgP6Neg_apply
  rw [hfun]
  refine ContDiffAt.div ?_ ?_
    (mul_ne_zero (mul_ne_zero three_ne_zero (chZeta_pos hZ).ne') (pow_ne_zero 2 hq))
  · exact ((((((contDiffAt_const.mul (hζ.pow 10)).add (contDiffAt_const.mul (hζ.pow 8))).add
      (contDiffAt_const.mul (hζ.pow 6))).add (contDiffAt_const.mul (hζ.pow 4))).add
      (contDiffAt_const.mul (hζ.pow 2))).add contDiffAt_const)
  · exact (contDiffAt_const.mul hζ).mul
      ((((contDiffAt_const.mul (hζ.pow 4)).add
        (contDiffAt_const.mul (hζ.pow 2))).add contDiffAt_const).pow 2)

private lemma chBacklund_step_solves {op : ℝ → ℝ → ℝ → ℝ → ℝ} {a a' : ℝ} {P Q : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hP_sol : IsPainleveIIISol 2 a 0 (-1) P U)
    (hQd : ∀ Z ∈ U, DifferentiableAt ℝ Q Z) (hdQd : ∀ Z ∈ U, DifferentiableAt ℝ (deriv Q) Z)
    (hstep : ∀ Z ∈ U, op a Z (P Z) (deriv P Z) = Q Z) (hQ_ne : ∀ Z ∈ U, Q Z ≠ 0)
    (hop : ∀ {Z : ℝ}, Z ≠ 0 → P Z ≠ 0 → op a Z (P Z) (deriv P Z) ≠ 0 →
      (∀ᶠ W in 𝓝 Z, DifferentiableAt ℝ P W) → (∀ᶠ W in 𝓝 Z, DifferentiableAt ℝ (deriv P) W) →
      (∀ᶠ W in 𝓝 Z, deriv (deriv P) W = painleveIIIRHS 2 a 0 (-1) W (P W) (deriv P W)) →
      deriv (deriv (fun W ↦ op a W (P W) (deriv P W))) Z =
        painleveIIIRHS 2 a' 0 (-1) Z (op a Z (P Z) (deriv P Z))
          (deriv (fun W ↦ op a W (P W) (deriv P W)) Z)) :
    IsPainleveIIISol 2 a' 0 (-1) Q U := by
  rw [isPainleveIIISol_iff] at hP_sol ⊢
  intro Z hZ; have hU_nhds : U ∈ 𝓝 Z := hU.mem_nhds hZ
  have hev : (fun W ↦ op a W (P W) (deriv P W)) =ᶠ[𝓝 Z] Q :=
    Filter.eventuallyEq_of_mem hU_nhds hstep
  have hd_ev := hev.eventuallyEq_nhds.mono fun _ h ↦ Filter.EventuallyEq.deriv_eq h
  rcases hP_sol Z hZ with ⟨hZ0, hPZ, hPd, hdPd, hP_ode⟩
  have hode := hop hZ0 hPZ (by rw [hstep Z hZ]; exact hQ_ne Z hZ)
    (Filter.eventually_of_mem hU_nhds fun W hW ↦ (hP_sol W hW).2.2.1)
    (Filter.eventually_of_mem hU_nhds fun W hW ↦ (hP_sol W hW).2.2.2.1)
    (Filter.eventually_of_mem hU_nhds fun W hW ↦ (hP_sol W hW).2.2.2.2)
  rw [Filter.EventuallyEq.deriv_eq hd_ev, Filter.EventuallyEq.deriv_eq hev, hstep Z hZ] at hode
  exact ⟨hZ0, hQ_ne Z hZ, hQd Z hZ, hdQd Z hZ, hode⟩

private lemma chAlg_open_pos_locus : IsOpen {Z ∈ Ioi (0 : ℝ) | 3 * (chZeta Z) ^ 2 - 1 ≠ 0} := by
  rw [isOpen_iff_mem_nhds]; rintro Z ⟨hZ1, hZ2⟩
  have hc : ContinuousAt (fun W ↦ 3 * (chZeta W) ^ 2 - 1) Z :=
    ((contDiffAt_const.mul ((contDiffAt_chZeta hZ1).pow 2)).sub contDiffAt_const).continuousAt
  exact Filter.inter_mem (lt_mem_nhds hZ1) (hc.eventually_ne hZ2)

/-- `chAlgP2Pos` solves Painlevé III `(2, 2, 0, -1)` on $\{Z > 0 : 3\zeta^2 - 1 \ne 0\}$. -/
theorem chAlgP2Pos_solves_painleveIII :
    IsPainleveIIISol 2 2 0 (-1) chAlgP2Pos {Z ∈ Ioi 0 | 3 * (chZeta Z) ^ 2 - 1 ≠ 0} := by
  suffices h : IsPainleveIIISol 2 (0 + 2) 0 (-1) chAlgP2Pos
      {Z ∈ Ioi 0 | 3 * (chZeta Z) ^ 2 - 1 ≠ 0} by
    simpa [show (0 : ℝ) + 2 = 2 by norm_num] using h
  have hP0_sub : IsPainleveIIISol 2 0 0 (-1) chAlgP0
      {Z ∈ Ioi 0 | 3 * (chZeta Z) ^ 2 - 1 ≠ 0} := by
    rw [isPainleveIIISol_iff]
    exact fun Z hZ ↦ (isPainleveIIISol_iff.mp chAlgP0_solves_painleveIII) Z hZ.1
  exact chBacklund_step_solves chAlg_open_pos_locus hP0_sub
    (fun _ hZ ↦ chAlgP2Pos_eq ▸ (contDiffAt_chAlgP2 (-1) hZ.1).differentiableAt (by norm_num))
    (fun _ hZ ↦ chAlgP2Pos_eq ▸
      ((contDiffAt_chAlgP2 (-1) hZ.1).derivWithin (m := 1) (by norm_num)).differentiableAt
        (by simp))
    (fun _ hZ ↦ chBacklundPos_chAlgP0_eq hZ.1)
    (fun _ hZ ↦ by
      rw [chAlgP2Pos_apply]
      exact div_ne_zero hZ.2 (mul_ne_zero three_ne_zero (chZeta_pos hZ.1).ne'))
    fun hZ hP hQ h1 h2 h3 ↦ chBacklundPos_solves_painleveIII hZ hP hQ h1 h2 h3

/-- `chAlgP2Neg` solves Painlevé III `(2, -2, 0, -1)` on $(0, \infty)$. -/
theorem chAlgP2Neg_solves_painleveIII : IsPainleveIIISol 2 (-2) 0 (-1) chAlgP2Neg (Ioi 0) := by
  have ha : (-2 : ℝ) = 0 - 2 := by norm_num
  exact ha ▸ chBacklund_step_solves isOpen_Ioi chAlgP0_solves_painleveIII
    (fun _ hZ ↦ chAlgP2Neg_eq ▸ (contDiffAt_chAlgP2 1 hZ).differentiableAt (by norm_num))
    (fun _ hZ ↦ chAlgP2Neg_eq ▸
      ((contDiffAt_chAlgP2 1 hZ).derivWithin (m := 1) (by norm_num)).differentiableAt (by simp))
    (fun _ hZ ↦ chBacklundNeg_chAlgP0_eq hZ)
    (fun _ hZ ↦ by have hζ := chZeta_pos hZ; rw [chAlgP2Neg_apply]; positivity)
    fun hZ hP hQ h1 h2 h3 ↦ chBacklundNeg_solves_painleveIII hZ hP hQ h1 h2 h3

/-- `chAlgP4Pos` solves Painlevé III `(2, 4, 0, -1)` on $\{Z > 0 : 3\zeta^2 - 1 \ne 0\}$. -/
theorem chAlgP4Pos_solves_painleveIII :
    IsPainleveIIISol 2 4 0 (-1) chAlgP4Pos {Z ∈ Ioi 0 | 3 * (chZeta Z) ^ 2 - 1 ≠ 0} := by
  have ha : (4 : ℝ) = 2 + 2 := by norm_num
  refine ha ▸ chBacklund_step_solves chAlg_open_pos_locus chAlgP2Pos_solves_painleveIII
    (fun _ hZ ↦ chAlgP4Pos_eq ▸
      (contDiffAt_chAlgP4 (-1) hZ.1 (by simpa [sub_eq_add_neg] using hZ.2)).differentiableAt
        (by norm_num))
    (fun _ hZ ↦ chAlgP4Pos_eq ▸
      ((contDiffAt_chAlgP4 (-1) hZ.1 (by simpa [sub_eq_add_neg] using hZ.2)).derivWithin
        (m := 1) (by norm_num)).differentiableAt (by simp))
    (fun _ hZ ↦ chBacklundPos_chAlgP2Pos_eq hZ.1) (fun Z hZ ↦ ?_)
    fun hZ hP hQ h1 h2 h3 ↦ chBacklundPos_solves_painleveIII hZ hP hQ h1 h2 h3
  have hζ := chZeta_pos hZ.1
  have hq : 9 * (chZeta Z) ^ 4 - 12 * (chZeta Z) ^ 2 + 5 ≠ 0 := by
    nlinarith [sq_nonneg (3 * (chZeta Z) ^ 2 - 2)]
  rw [chAlgP4Pos_apply]
  exact div_ne_zero (mul_ne_zero hζ.ne' hq) (pow_ne_zero 2 hZ.2)

/-- `chAlgP4Neg` solves Painlevé III `(2, -4, 0, -1)` on $(0, \infty)$. -/
theorem chAlgP4Neg_solves_painleveIII : IsPainleveIIISol 2 (-4) 0 (-1) chAlgP4Neg (Ioi 0) := by
  have ha : (-4 : ℝ) = -2 - 2 := by norm_num
  exact ha ▸ chBacklund_step_solves isOpen_Ioi chAlgP2Neg_solves_painleveIII
    (fun _ hZ ↦ chAlgP4Neg_eq ▸
      (contDiffAt_chAlgP4 1 hZ (by positivity)).differentiableAt (by norm_num))
    (fun _ hZ ↦ chAlgP4Neg_eq ▸
      ((contDiffAt_chAlgP4 1 hZ (by positivity)).derivWithin (m := 1)
        (by norm_num)).differentiableAt (by simp))
    (fun _ hZ ↦ chBacklundNeg_chAlgP2Neg_eq hZ)
    (fun _ hZ ↦ by have hζ := chZeta_pos hZ; rw [chAlgP4Neg_apply]; positivity)
    fun hZ hP hQ h1 h2 h3 ↦ chBacklundNeg_solves_painleveIII hZ hP hQ h1 h2 h3

/-- `chAlgP6Pos` solves Painlevé III `(2, 6, 0, -1)` on
$\{Z > 0 : 3\zeta^2 - 1 \ne 0 \land P_{+6}(Z) \ne 0\}$. -/
theorem chAlgP6Pos_solves_painleveIII :
    IsPainleveIIISol 2 6 0 (-1) chAlgP6Pos
      {Z ∈ Ioi 0 | 3 * (chZeta Z) ^ 2 - 1 ≠ 0 ∧ chAlgP6Pos Z ≠ 0} := by
  have hopen : IsOpen {Z ∈ Ioi (0 : ℝ) | 3 * (chZeta Z) ^ 2 - 1 ≠ 0 ∧ chAlgP6Pos Z ≠ 0} := by
    rw [isOpen_iff_mem_nhds]; rintro Z ⟨hZ1, hZ2, hZ3⟩
    have hc : ContinuousAt chAlgP6Pos Z := (contDiffAt_chAlgP6Pos hZ1).continuousAt
    simpa [Set.inter_def, and_assoc] using
      Filter.inter_mem (chAlg_open_pos_locus.mem_nhds ⟨hZ1, hZ2⟩) (hc.eventually_ne hZ3)
  have hP4_sub : IsPainleveIIISol 2 4 0 (-1) chAlgP4Pos
      {Z ∈ Ioi 0 | 3 * (chZeta Z) ^ 2 - 1 ≠ 0 ∧ chAlgP6Pos Z ≠ 0} := by
    rw [isPainleveIIISol_iff]
    exact fun Z hZ ↦ (isPainleveIIISol_iff.mp chAlgP4Pos_solves_painleveIII) Z ⟨hZ.1, hZ.2.1⟩
  have ha : (6 : ℝ) = 4 + 2 := by norm_num
  exact ha ▸ chBacklund_step_solves hopen hP4_sub
    (fun _ hZ ↦ (contDiffAt_chAlgP6Pos hZ.1).differentiableAt (by norm_num))
    (fun _ hZ ↦ ((contDiffAt_chAlgP6Pos hZ.1).derivWithin (m := 1)
      (by norm_num)).differentiableAt (by simp))
    (fun _ hZ ↦ chBacklundPos_chAlgP4Pos_eq hZ.1 hZ.2.1) (fun _ hZ ↦ hZ.2.2)
    fun hZ hP hQ h1 h2 h3 ↦ chBacklundPos_solves_painleveIII hZ hP hQ h1 h2 h3

/-- `chAlgP6Neg` solves Painlevé III `(2, -6, 0, -1)` on $(0, \infty)$. -/
theorem chAlgP6Neg_solves_painleveIII : IsPainleveIIISol 2 (-6) 0 (-1) chAlgP6Neg (Ioi 0) := by
  have ha : (-6 : ℝ) = -4 - 2 := by norm_num
  exact ha ▸ chBacklund_step_solves isOpen_Ioi chAlgP4Neg_solves_painleveIII
    (fun _ hZ ↦ (contDiffAt_chAlgP6Neg hZ).differentiableAt (by norm_num))
    (fun _ hZ ↦ ((contDiffAt_chAlgP6Neg hZ).derivWithin (m := 1)
      (by norm_num)).differentiableAt (by simp))
    (fun _ hZ ↦ chBacklundNeg_chAlgP4Neg_eq hZ)
    (fun _ hZ ↦ by have hζ := chZeta_pos hZ; rw [chAlgP6Neg_apply]; positivity)
    fun hZ hP hQ h1 h2 h3 ↦ chBacklundNeg_solves_painleveIII hZ hP hQ h1 h2 h3

/-! #### Joint non-vacuity witness for all seven Table 1 domains -/

private lemma chZeta_sixteen : chZeta 16 = 2 := by
  rw [chZeta_apply, show (16 : ℝ) / 2 = 2 ^ 3 by norm_num, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- **Joint non-vacuity witness for Table 1**: at $Z = 16$ ($\zeta = 2$), every
Table 1 domain condition holds simultaneously and all seven solutions and tau functions are
strictly positive. -/
theorem chAlg_table1_nonvacuous :
    ∃ Z : ℝ,
      Z ∈ Ioi 0 ∧
      Z ∈ {W ∈ Ioi 0 | 3 * (chZeta W) ^ 2 - 1 ≠ 0} ∧
      Z ∈ {W ∈ Ioi 0 | 3 * (chZeta W) ^ 2 - 1 ≠ 0 ∧ chAlgP6Pos W ≠ 0} ∧
      0 < chAlgP0 Z ∧ 0 < chAlgP2Pos Z ∧ 0 < chAlgP2Neg Z ∧
      0 < chAlgP4Pos Z ∧ 0 < chAlgP4Neg Z ∧
      0 < chAlgP6Pos Z ∧ 0 < chAlgP6Neg Z ∧
      0 < chAlgTau0 Z ∧ 0 < chAlgTau2Pos Z ∧ 0 < chAlgTau2Neg Z ∧
      0 < chAlgTau4Pos Z ∧ 0 < chAlgTau4Neg Z ∧
      0 < chAlgTau6Pos Z ∧ 0 < chAlgTau6Neg Z := by
  refine ⟨16, by norm_num, ⟨by norm_num, by rw [chZeta_sixteen]; norm_num⟩,
    ⟨by norm_num, by rw [chZeta_sixteen]; norm_num,
      by rw [chAlgP6Pos_apply, chZeta_sixteen]; norm_num⟩, ?_⟩
  simp only [chAlgP0_apply, chAlgP2Pos_apply, chAlgP2Neg_apply, chAlgP4Pos_apply, chAlgP4Neg_apply,
    chAlgP6Pos_apply, chAlgP6Neg_apply, chAlgTau0_apply, chAlgTau2Pos_apply, chAlgTau2Neg_apply,
    chAlgTau4Pos_apply, chAlgTau4Neg_apply, chAlgTau6Pos_apply, chAlgTau6Neg_apply, chZeta_sixteen]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by positivity, by positivity, by positivity, by positivity, by positivity, by positivity,
    by positivity⟩

/-! #### Tau-profile identities and Darboux–Crum Schrödinger potentials -/

private lemma hasDerivAt_table1_tau (α c₂ : ℝ) (Q Q' : ℝ → ℝ)
    (hQ : ∀ {Z : ℝ}, 0 < Z → HasDerivAt (fun W ↦ Q (chZeta W))
      (Q' (chZeta Z) / (6 * (chZeta Z) ^ 2)) Z) {Z : ℝ} (hZ : 0 < Z) :
    HasDerivAt (fun W ↦ (chZeta W) ^ α * Q (chZeta W) *
      Real.exp (-(9 / 8) * (chZeta W) ^ 4 + c₂ * (chZeta W) ^ 2))
      ((chZeta Z) ^ α * Real.exp (-(9 / 8) * (chZeta Z) ^ 4 + c₂ * (chZeta Z) ^ 2) *
        (1 / (6 * (chZeta Z) ^ 2)) * (α * (chZeta Z)⁻¹ * Q (chZeta Z) + Q' (chZeta Z) +
          Q (chZeta Z) * (-(9 / 2) * (chZeta Z) ^ 3 + 2 * c₂ * chZeta Z))) Z := by
  have hζ := chZeta_pos hZ; have hz := hasDerivAt_chZeta hZ
  have hp : HasDerivAt (fun W ↦ (chZeta W) ^ α)
      ((chZeta Z) ^ α * (α * (chZeta Z)⁻¹ * (1 / (6 * (chZeta Z) ^ 2)))) Z := by
    refine (hz.rpow_const (p := α) (Or.inl hζ.ne')).congr_deriv ?_
    rw [sub_eq_add_neg, Real.rpow_add hζ, Real.rpow_neg_one]; ring
  have he : HasDerivAt (fun W ↦ Real.exp (-(9 / 8) * (chZeta W) ^ 4 + c₂ * (chZeta W) ^ 2))
      (Real.exp (-(9 / 8) * (chZeta Z) ^ 4 + c₂ * (chZeta Z) ^ 2) *
        (-(9 / 2) * (chZeta Z) ^ 3 + 2 * c₂ * chZeta Z) * (1 / (6 * (chZeta Z) ^ 2))) Z :=
    (((hasDerivAt_fun_pow4 hz).const_mul (-(9 / 8))).fun_add
      ((hasDerivAt_fun_sq hz).const_mul c₂)).exp.congr_deriv (by ring)
  refine ((hp.fun_mul (hQ hZ)).fun_mul he).congr_deriv ?_
  generalize chZeta Z = ζ at *; field_simp [hζ.ne']

private lemma contDiffAt_table1_tau (τ : ℝ → ℝ) (α c₂ : ℝ) (Q : ℝ → ℝ) (hQ : ContDiff ℝ 2 Q)
    (hτ : ∀ W, τ W = (chZeta W) ^ α * Q (chZeta W) *
      Real.exp (-(9 / 8) * (chZeta W) ^ 4 + c₂ * (chZeta W) ^ 2))
    {Z : ℝ} (hZ : 0 < Z) : ContDiffAt ℝ 2 τ Z := by
  have hfn : τ = fun W ↦ (chZeta W) ^ α * Q (chZeta W) *
      Real.exp (-(9 / 8) * (chZeta W) ^ 4 + c₂ * (chZeta W) ^ 2) := funext hτ
  rw [hfn]
  have hζ := contDiffAt_chZeta hZ
  have h1 : ContDiffAt ℝ 2 (fun W ↦ (chZeta W) ^ α) Z :=
    hζ.rpow_const_of_ne (chZeta_pos hZ).ne'
  have h2 : ContDiffAt ℝ 2 (fun W ↦ Q (chZeta W)) Z := hQ.contDiffAt.comp Z hζ
  have h3 : ContDiffAt ℝ 2 (fun W ↦ Real.exp (-(9 / 8) * (chZeta W) ^ 4 + c₂ * (chZeta W) ^ 2)) Z :=
    Real.contDiff_exp.contDiffAt.comp Z
      ((contDiffAt_const.mul (hζ.pow 4)).add (contDiffAt_const.mul (hζ.pow 2)))
  exact (h1.mul h2).mul h3

private lemma logDeriv_table1_tau (τ : ℝ → ℝ) (α c₂ : ℝ) (Q Q' : ℝ → ℝ)
    (hτ : ∀ W, τ W = (chZeta W) ^ α * Q (chZeta W) *
      Real.exp (-(9 / 8) * (chZeta W) ^ 4 + c₂ * (chZeta W) ^ 2))
    (hQ : ∀ {Z : ℝ}, 0 < Z → HasDerivAt (fun W ↦ Q (chZeta W))
      (Q' (chZeta Z) / (6 * (chZeta Z) ^ 2)) Z)
    {Z : ℝ} (hZ : 0 < Z) (hQZ : Q (chZeta Z) ≠ 0) :
    deriv τ Z / τ Z = (1 / (6 * (chZeta Z) ^ 2)) *
      (α * (chZeta Z)⁻¹ + Q' (chZeta Z) / Q (chZeta Z) -
        (9 / 2) * (chZeta Z) ^ 3 + 2 * c₂ * chZeta Z) := by
  have hζ := chZeta_pos hZ
  have hd := (hasDerivAt_table1_tau α c₂ Q Q' hQ hZ).congr_of_eventuallyEq
    (Eventually.of_forall hτ)
  rw [hd.deriv, hτ Z]
  generalize chZeta Z = ζ at *
  field_simp [hζ.ne', hQZ, (Real.rpow_pos_of_pos hζ α).ne', Real.exp_ne_zero _]; ring

private lemma chTauProfile_table1_family (τ : ℝ → ℝ) (α c₂ : ℝ) (Q Q' Q'' : ℝ → ℝ)
    (hτ : ∀ W, τ W = (chZeta W) ^ α * Q (chZeta W) *
      Real.exp (-(9 / 8) * (chZeta W) ^ 4 + c₂ * (chZeta W) ^ 2))
    (hQ : ∀ {Z : ℝ}, 0 < Z → HasDerivAt (fun W ↦ Q (chZeta W))
      (Q' (chZeta Z) / (6 * (chZeta Z) ^ 2)) Z)
    (hQ' : ∀ {Z : ℝ}, 0 < Z → HasDerivAt (fun W ↦ Q' (chZeta W))
      (Q'' (chZeta Z) / (6 * (chZeta Z) ^ 2)) Z)
    {Z : ℝ} (hZ : 0 < Z) (hQZ : Q (chZeta Z) ≠ 0) :
    chTauProfile τ Z =
      -((chZeta Z * Q'' (chZeta Z) + Q' (chZeta Z)) * Q (chZeta Z) -
          chZeta Z * (Q' (chZeta Z)) ^ 2) / (18 * (chZeta Z) ^ 2 * (Q (chZeta Z)) ^ 2) +
        chZeta Z - (2 / 9) * c₂ / chZeta Z := by
  have hζ := chZeta_pos hZ; have hz := hasDerivAt_chZeta hZ
  have hev : (fun W ↦ W * (deriv τ W / τ W)) =ᶠ[𝓝 Z]
      fun W ↦ α / 3 + chZeta W * Q' (chZeta W) / (3 * Q (chZeta W)) -
        (3 / 2) * (chZeta W) ^ 4 + (2 / 3) * c₂ * (chZeta W) ^ 2 := by
    filter_upwards [lt_mem_nhds hZ, (hQ hZ).continuousAt.eventually_ne hQZ] with W hW hQW
    have hζW := chZeta_pos hW
    rw [logDeriv_table1_tau τ α c₂ Q Q' hτ hQ hW hQW]
    conv_lhs => arg 1; rw [← two_mul_chZeta_cube hW]
    generalize chZeta W = ζ at *; field_simp [hζW.ne', hQW]; ring
  have hterm := (hz.fun_mul (hQ' hZ)).fun_div ((hQ hZ).const_mul 3)
    (mul_ne_zero three_ne_zero hQZ)
  have hd_all := (((hasDerivAt_const Z (α / 3)).fun_add hterm).fun_sub
    ((hasDerivAt_fun_pow4 hz).const_mul (3 / 2))).fun_add
      ((hasDerivAt_fun_sq hz).const_mul ((2 / 3) * c₂))
  rw [chTauProfile_apply, Filter.EventuallyEq.deriv_eq hev, hd_all.deriv]
  generalize chZeta Z = ζ at *; field_simp [hζ.ne', hQZ]; ring

private lemma chTauProfile_table1_constQ (τ : ℝ → ℝ) (α c₂ : ℝ)
    (hτ : ∀ W, τ W = (chZeta W) ^ α * Real.exp (-(9 / 8) * (chZeta W) ^ 4 + c₂ * (chZeta W) ^ 2))
    {Z : ℝ} (hZ : 0 < Z) : chTauProfile τ Z = chZeta Z - (2 / 9) * c₂ / chZeta Z := by
  have hζ := chZeta_pos hZ
  rw [chTauProfile_table1_family τ α c₂ (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
    (fun W ↦ by rw [hτ W]; ring)
    (fun {_} _ ↦ (hasDerivAt_const _ 1).congr_deriv (by ring))
    (fun {_} _ ↦ (hasDerivAt_const _ 0).congr_deriv (by ring)) hZ one_ne_zero]
  generalize chZeta Z = ζ at *; field_simp [hζ.ne']; ring

/-- Tau-profile identity $P_0 = -\frac{\mathrm{d}}{\mathrm{d}Z}(Z \sigma_{0,Z} / \sigma_0)$. -/
theorem chTauProfile_chAlgTau0_eq {Z : ℝ} (hZ : 0 < Z) : chTauProfile chAlgTau0 Z = chAlgP0 Z := by
  rw [chTauProfile_table1_constQ chAlgTau0 (-5 / 24) 0
    (fun W ↦ by rw [chAlgTau0_apply]; ring_nf) hZ, chAlgP0_apply]
  ring

/-- Tau-profile identity
$P_{+2} = -\frac{\mathrm{d}}{\mathrm{d}Z}(Z \sigma_{+2,Z} / \sigma_{+2})$. -/
theorem chTauProfile_chAlgTau2Pos_eq {Z : ℝ} (hZ : 0 < Z) :
    chTauProfile chAlgTau2Pos Z = chAlgP2Pos Z := by
  have hζ := chZeta_pos hZ
  rw [chTauProfile_table1_constQ chAlgTau2Pos (7 / 24) (3 / 2)
    (fun W ↦ by rw [chAlgTau2Pos_apply]) hZ, chAlgP2Pos_apply]
  generalize chZeta Z = ζ at *; field_simp [hζ.ne']; ring

/-- Tau-profile identity
$P_{-2} = -\frac{\mathrm{d}}{\mathrm{d}Z}(Z \sigma_{-2,Z} / \sigma_{-2})$. -/
theorem chTauProfile_chAlgTau2Neg_eq {Z : ℝ} (hZ : 0 < Z) :
    chTauProfile chAlgTau2Neg Z = chAlgP2Neg Z := by
  have hζ := chZeta_pos hZ
  rw [chTauProfile_table1_constQ chAlgTau2Neg (7 / 24) (-3 / 2)
    (fun W ↦ by rw [chAlgTau2Neg_apply]; ring_nf) hZ, chAlgP2Neg_apply]
  generalize chZeta Z = ζ at *; field_simp [hζ.ne']; ring

private lemma chTauProfile_table1_quadQ (τ : ℝ → ℝ) (s : ℝ) (hs : s ^ 2 = 1)
    (hτ : ∀ W, τ W = (chZeta W) ^ (-5 / 24 : ℝ) * (3 * (chZeta W) ^ 2 + s) *
      Real.exp (-(9 / 8) * (chZeta W) ^ 4 + (-3 * s) * (chZeta W) ^ 2))
    {Z : ℝ} (hZ : 0 < Z) (hden : 3 * (chZeta Z) ^ 2 + s ≠ 0) :
    chTauProfile τ Z =
      chZeta Z * (9 * (chZeta Z) ^ 4 + 12 * s * (chZeta Z) ^ 2 + 5) /
        (3 * (chZeta Z) ^ 2 + s) ^ 2 := by
  have hζ := chZeta_pos hZ
  rw [chTauProfile_table1_family τ (-5 / 24) (-3 * s)
    (fun x ↦ 3 * x ^ 2 + s) (fun x ↦ 6 * x) (fun _ ↦ 6) hτ
    (fun {W} hW ↦ (((hasDerivAt_fun_sq (hasDerivAt_chZeta hW)).const_mul 3).add_const s).congr_deriv
      (by ring))
    (fun {W} hW ↦ ((hasDerivAt_chZeta hW).const_mul 6).congr_deriv (by ring)) hZ hden]
  generalize chZeta Z = ζ at *; generalize hD : 3 * ζ ^ 2 + s = D at hden ⊢
  field_simp [hζ.ne', hden]; rw [← hD]
  rcases eq_or_eq_neg_of_sq_eq_sq s 1 (by linarith) with rfl | rfl <;> ring

/-- Tau-profile identity
$P_{+4} = -\frac{\mathrm{d}}{\mathrm{d}Z}(Z \sigma_{+4,Z} / \sigma_{+4})$. -/
theorem chTauProfile_chAlgTau4Pos_eq {Z : ℝ} (hZ : 0 < Z) (hden : 3 * (chZeta Z) ^ 2 - 1 ≠ 0) :
    chTauProfile chAlgTau4Pos Z = chAlgP4Pos Z := by
  rw [chAlgP4Pos_apply]
  convert chTauProfile_table1_quadQ chAlgTau4Pos (-1) (by norm_num)
    (fun W ↦ by rw [chAlgTau4Pos_apply]; ring_nf) hZ hden using 2; ring

/-- Tau-profile identity
$P_{-4} = -\frac{\mathrm{d}}{\mathrm{d}Z}(Z \sigma_{-4,Z} / \sigma_{-4})$. -/
theorem chTauProfile_chAlgTau4Neg_eq {Z : ℝ} (hZ : 0 < Z) :
    chTauProfile chAlgTau4Neg Z = chAlgP4Neg Z := by
  have hζ := chZeta_pos hZ; rw [chAlgP4Neg_apply]
  convert chTauProfile_table1_quadQ chAlgTau4Neg 1 (by norm_num)
    (fun W ↦ by rw [chAlgTau4Neg_apply]; ring_nf) hZ (by positivity) using 2; ring

private lemma chTauProfile_table1_quartQ (τ : ℝ → ℝ) (s : ℝ) (hs : s ^ 2 = 1)
    (hτ : ∀ W, τ W = (chZeta W) ^ (7 / 24 : ℝ) *
      (9 * (chZeta W) ^ 4 + 12 * s * (chZeta W) ^ 2 + 5) *
      Real.exp (-(9 / 8) * (chZeta W) ^ 4 + (-9 / 2 * s) * (chZeta W) ^ 2))
    {Z : ℝ} (hZ : 0 < Z) (hq : 9 * (chZeta Z) ^ 4 + 12 * s * (chZeta Z) ^ 2 + 5 ≠ 0) :
    chTauProfile τ Z =
      (243 * (chZeta Z) ^ 10 + 891 * s * (chZeta Z) ^ 8 + 1350 * (chZeta Z) ^ 6 +
          990 * s * (chZeta Z) ^ 4 + 315 * (chZeta Z) ^ 2 + 35 * s) /
        (3 * chZeta Z * (9 * (chZeta Z) ^ 4 + 12 * s * (chZeta Z) ^ 2 + 5) ^ 2) := by
  have hζ := chZeta_pos hZ
  rw [chTauProfile_table1_family τ (7 / 24) (-9 / 2 * s)
    (fun x ↦ 9 * x ^ 4 + 12 * s * x ^ 2 + 5) (fun x ↦ 36 * x ^ 3 + 24 * s * x)
    (fun x ↦ 108 * x ^ 2 + 24 * s) hτ
    (fun {W} hW ↦ (((hasDerivAt_poly6 0 0 9 0 (12 * s) 0 5 (chZeta W)).comp W
      (hasDerivAt_chZeta hW)).congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by dsimp; ring))
    (fun {W} hW ↦ (((hasDerivAt_poly6 0 0 0 36 0 (24 * s) 0 (chZeta W)).comp W
      (hasDerivAt_chZeta hW)).congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by dsimp; ring)) hZ hq]
  generalize chZeta Z = ζ at *; generalize hQ : 9 * ζ ^ 4 + 12 * s * ζ ^ 2 + 5 = Q at hq ⊢
  field_simp [hζ.ne', hq]; rw [← hQ]
  rcases eq_or_eq_neg_of_sq_eq_sq s 1 (by linarith) with rfl | rfl <;> ring

/-- Tau-profile identity
$P_{+6} = -\frac{\mathrm{d}}{\mathrm{d}Z}(Z \sigma_{+6,Z} / \sigma_{+6})$. -/
theorem chTauProfile_chAlgTau6Pos_eq {Z : ℝ} (hZ : 0 < Z) :
    chTauProfile chAlgTau6Pos Z = chAlgP6Pos Z := by
  have hζ := chZeta_pos hZ
  have hq : 9 * (chZeta Z) ^ 4 + 12 * (-1) * (chZeta Z) ^ 2 + 5 ≠ 0 := by
    nlinarith [sq_nonneg (3 * (chZeta Z) ^ 2 - 2)]
  rw [chAlgP6Pos_apply]
  convert chTauProfile_table1_quartQ chAlgTau6Pos (-1) (by norm_num)
    (fun W ↦ by rw [chAlgTau6Pos_apply]; ring_nf) hZ hq using 4 <;> ring

/-- Tau-profile identity
$P_{-6} = -\frac{\mathrm{d}}{\mathrm{d}Z}(Z \sigma_{-6,Z} / \sigma_{-6})$. -/
theorem chTauProfile_chAlgTau6Neg_eq {Z : ℝ} (hZ : 0 < Z) :
    chTauProfile chAlgTau6Neg Z = chAlgP6Neg Z := by
  have hζ := chZeta_pos hZ; rw [chAlgP6Neg_apply]
  convert chTauProfile_table1_quartQ chAlgTau6Neg 1 (by norm_num)
    (fun W ↦ by rw [chAlgTau6Neg_apply]; ring_nf) hZ (by positivity) using 4 <;> ring

private lemma deriv_deriv_log_abs_eq_log {τ : ℝ → ℝ} {Z : ℝ} (hτ_pos : ∀ᶠ W in 𝓝 Z, 0 < τ W) :
    deriv (deriv (fun W ↦ Real.log |τ W|)) Z = deriv (deriv (fun W ↦ Real.log (τ W))) Z := by
  have hev : (fun W ↦ Real.log |τ W|) =ᶠ[𝓝 Z] fun W ↦ Real.log (τ W) :=
    hτ_pos.mono fun _ h ↦ congrArg Real.log (abs_of_pos h)
  exact hev.deriv.deriv_eq

/-- Schrödinger potential formula $\bar{V}_0(Z) = 2 (\log \sigma_0)_{ZZ}$ (line 934). -/
theorem similarityBarPotential_chAlgP0_eq {Z : ℝ} (hZ : 0 < Z) :
    similarityBarPotential 2 0 Z (chAlgP0 Z) (deriv chAlgP0 Z) =
      2 * deriv (deriv (fun W ↦ Real.log (chAlgTau0 W))) Z := by
  have hζ := chZeta_pos hZ; have hz := hasDerivAt_chZeta hZ
  have hd_inv := (hasDerivAt_const Z (1 : ℝ)).fun_div ((hasDerivAt_fun_sq hz).const_mul 6)
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 hζ.ne'))
  have hev : deriv (fun W ↦ Real.log (chAlgTau0 W)) =ᶠ[𝓝 Z]
      fun W ↦ (-5 / 24) * (chZeta W)⁻¹ * (1 / (6 * (chZeta W) ^ 2)) -
        (9 / 2) * (chZeta W) ^ 3 * (1 / (6 * (chZeta W) ^ 2)) := by
    filter_upwards [lt_mem_nhds hZ] with W hW
    have hζW := chZeta_pos hW
    have hd := hasDerivAt_table1_tau (-5 / 24) 0 (fun _ ↦ 1) (fun _ ↦ 0)
      (fun {_} _ ↦ hasDerivAt_const _ 1 |>.congr_deriv (by ring)) hW
    have hτW : chAlgTau0 W ≠ 0 := mul_ne_zero (Real.rpow_pos_of_pos hζW _).ne' (Real.exp_ne_zero _)
    have hlog := (Real.hasDerivAt_log hτW).comp W (hd.congr_of_eventuallyEq
      (Eventually.of_forall fun Y ↦ by rw [chAlgTau0_apply]; ring_nf))
    dsimp only [Function.comp_def] at hlog
    rw [hlog.deriv, chAlgTau0_apply]; generalize chZeta W = ζ at *
    field_simp [hζW.ne', Real.exp_ne_zero _]; ring
  have hd2 := (((hz.inv hζ.ne').const_mul (-5 / 24)).fun_mul hd_inv).fun_sub
    (((hasDerivAt_fun_cube hz).const_mul (9 / 2)).fun_mul hd_inv)
  simp only [Pi.inv_apply] at hd2
  rw [Filter.EventuallyEq.deriv_eq hev, hd2.deriv, similarityBarPotential_apply,
    deriv_chAlgP0 hZ, chAlgP0_apply, Real.rpow_two]
  have hZ_cube : Z = 2 * (chZeta Z) ^ 3 := (two_mul_chZeta_cube hZ).symm
  generalize chZeta Z = ζ at *; rw [hZ_cube]; field_simp [hζ.ne']; ring

/-- Absolute-value logarithmic form of `similarityBarPotential_chAlgP0_eq`. -/
theorem similarityBarPotential_chAlgP0_abs_eq {Z : ℝ} (hZ : 0 < Z) :
    similarityBarPotential 2 0 Z (chAlgP0 Z) (deriv chAlgP0 Z) =
      2 * deriv (deriv (fun W ↦ Real.log |chAlgTau0 W|)) Z := by
  rw [similarityBarPotential_chAlgP0_eq hZ]
  refine congrArg (2 * ·) (deriv_deriv_log_abs_eq_log ?_).symm
  filter_upwards [lt_mem_nhds hZ] with W hW
  rw [chAlgTau0_apply]; exact mul_pos (Real.rpow_pos_of_pos (chZeta_pos hW) _) (Real.exp_pos _)

private lemma logDeriv_div_eq_nhds {τP τQ rhs : ℝ → ℝ} {Z : ℝ}
    (hτP_cd : ContDiffAt ℝ 2 τP Z) (hτQ_cd : ContDiffAt ℝ 2 τQ Z)
    (hτP_ne : τP Z ≠ 0) (hτQ_ne : τQ Z ≠ 0)
    (hlog : ∀ᶠ W in 𝓝 Z, deriv τQ W / τQ W - deriv τP W / τP W = rhs W) :
    (∀ᶠ W in 𝓝 Z, DifferentiableAt ℝ (fun Y ↦ τQ Y / τP Y) W) ∧
      ∀ᶠ W in 𝓝 Z, deriv (fun Y ↦ τQ Y / τP Y) W / (τQ W / τP W) = rhs W := by
  have hψ_ev : ∀ᶠ W in 𝓝 Z, DifferentiableAt ℝ (fun Y ↦ τQ Y / τP Y) W :=
    ((hτQ_cd.div hτP_cd hτP_ne).eventually (by simp)).mono
      fun _ h ↦ h.differentiableAt (by norm_num)
  have hτP_ev : ∀ᶠ W in 𝓝 Z, DifferentiableAt ℝ τP W :=
    (hτP_cd.eventually (by simp)).mono fun _ h ↦ h.differentiableAt (by norm_num)
  have hτQ_ev : ∀ᶠ W in 𝓝 Z, DifferentiableAt ℝ τQ W :=
    (hτQ_cd.eventually (by simp)).mono fun _ h ↦ h.differentiableAt (by norm_num)
  refine ⟨hψ_ev, ?_⟩
  filter_upwards [hτQ_ev, hτP_ev, hτQ_cd.continuousAt.eventually_ne hτQ_ne,
    hτP_cd.continuousAt.eventually_ne hτP_ne, hlog] with W hQd hPd' hQne hPne hWlog
  rw [(hQd.hasDerivAt.fun_div hPd'.hasDerivAt hPne).deriv]
  calc
    (deriv τQ W * τP W - τQ W * deriv τP W) / (τP W) ^ 2 / (τQ W / τP W) =
        deriv τQ W / τQ W - deriv τP W / τP W := by field_simp [hQne, hPne]
    _ = rhs W := hWlog

private lemma similarityBarPotential_chBacklundPos_step {a : ℝ} {P Q τP τQ : ℝ → ℝ} {Z : ℝ}
    (hZ : Z ≠ 0) (hP : P Z ≠ 0) (hQ : Q Z ≠ 0)
    (hstep : (fun W ↦ chBacklundPos a W (P W) (deriv P W)) =ᶠ[𝓝 Z] Q)
    (hPd : DifferentiableAt ℝ P Z) (hdPd : DifferentiableAt ℝ (deriv P) Z)
    (hode : deriv (deriv P) Z = painleveIIIRHS 2 a 0 (-1) Z (P Z) (deriv P Z))
    (hτP_cd : ContDiffAt ℝ 2 τP Z) (hτQ_cd : ContDiffAt ℝ 2 τQ Z)
    (hτP_ne : τP Z ≠ 0) (hτQ_ne : τQ Z ≠ 0)
    (hV : similarityBarPotential 2 a Z (P Z) (deriv P Z) =
      2 * deriv (deriv (fun W ↦ Real.log |τP W|)) Z)
    (hlog : ∀ᶠ W in 𝓝 Z, deriv τQ W / τQ W - deriv τP W / τP W = (deriv P W + 1) / (2 * P W)) :
    similarityBarPotential 2 (a + 2) Z (Q Z) (deriv Q Z) =
      2 * deriv (deriv (fun W ↦ Real.log |τQ W|)) Z := by
  have hQ_Z : chBacklundPos a Z (P Z) (deriv P Z) = Q Z := hstep.eq_of_nhds
  have hdQ_Z : deriv (fun W ↦ chBacklundPos a W (P W) (deriv P W)) Z = deriv Q Z := hstep.deriv_eq
  obtain ⟨hψ_ev, hψ_log⟩ := logDeriv_div_eq_nhds hτP_cd hτQ_cd hτP_ne hτQ_ne hlog
  have hpot := darbouxPotential_similarityBarPotential_pos hZ hP (hQ_Z ▸ hQ) hPd hdPd hode
    hψ_ev (div_ne_zero hτQ_ne hτP_ne) hψ_log
  rw [ODE.darbouxPotential_def, ODE.deriv_deriv_log_abs_div hτQ_cd hτP_cd hτQ_ne hτP_ne,
    hV, hQ_Z, hdQ_Z] at hpot
  linarith

private lemma similarityBarPotential_chBacklundNeg_step {a : ℝ} {P Q τP τQ : ℝ → ℝ} {Z : ℝ}
    (hZ : Z ≠ 0) (hP : P Z ≠ 0) (hQ : Q Z ≠ 0)
    (hstep : (fun W ↦ chBacklundNeg a W (P W) (deriv P W)) =ᶠ[𝓝 Z] Q)
    (hPd : DifferentiableAt ℝ P Z) (hdPd : DifferentiableAt ℝ (deriv P) Z)
    (hode : deriv (deriv P) Z = painleveIIIRHS 2 a 0 (-1) Z (P Z) (deriv P Z))
    (hτP_cd : ContDiffAt ℝ 2 τP Z) (hτQ_cd : ContDiffAt ℝ 2 τQ Z)
    (hτP_ne : τP Z ≠ 0) (hτQ_ne : τQ Z ≠ 0)
    (hV : similarityBarPotential 2 a Z (P Z) (deriv P Z) =
      2 * deriv (deriv (fun W ↦ Real.log |τP W|)) Z)
    (hlog : ∀ᶠ W in 𝓝 Z, deriv τQ W / τQ W - deriv τP W / τP W = (deriv P W - 1) / (2 * P W)) :
    similarityBarPotential 2 (a - 2) Z (Q Z) (deriv Q Z) =
      2 * deriv (deriv (fun W ↦ Real.log |τQ W|)) Z := by
  have hQ_Z : chBacklundNeg a Z (P Z) (deriv P Z) = Q Z := hstep.eq_of_nhds
  have hdQ_Z : deriv (fun W ↦ chBacklundNeg a W (P W) (deriv P W)) Z = deriv Q Z := hstep.deriv_eq
  obtain ⟨hψ_ev, hψ_log⟩ := logDeriv_div_eq_nhds hτP_cd hτQ_cd hτP_ne hτQ_ne hlog
  have hpot := darbouxPotential_similarityBarPotential_neg hZ hP (hQ_Z ▸ hQ) hPd hdPd hode
    hψ_ev (div_ne_zero hτQ_ne hτP_ne) hψ_log
  rw [ODE.darbouxPotential_def, ODE.deriv_deriv_log_abs_div hτQ_cd hτP_cd hτQ_ne hτP_ne,
    hV, hQ_Z, hdQ_Z] at hpot
  linarith

private lemma contDiffAt_chAlgTau0 {Z : ℝ} (hZ : 0 < Z) : ContDiffAt ℝ 2 chAlgTau0 Z :=
  contDiffAt_table1_tau chAlgTau0 (-5 / 24) 0 (fun _ ↦ 1) contDiff_const
    (fun W ↦ by rw [chAlgTau0_apply]; ring_nf) hZ

private lemma contDiffAt_chAlgTau2Pos {Z : ℝ} (hZ : 0 < Z) : ContDiffAt ℝ 2 chAlgTau2Pos Z :=
  contDiffAt_table1_tau chAlgTau2Pos (7 / 24) (3 / 2) (fun _ ↦ 1) contDiff_const
    (fun W ↦ by rw [chAlgTau2Pos_apply, mul_one]) hZ

private lemma contDiffAt_chAlgTau2Neg {Z : ℝ} (hZ : 0 < Z) : ContDiffAt ℝ 2 chAlgTau2Neg Z :=
  contDiffAt_table1_tau chAlgTau2Neg (7 / 24) (-3 / 2) (fun _ ↦ 1) contDiff_const
    (fun W ↦ by rw [chAlgTau2Neg_apply]; ring_nf) hZ

private lemma contDiffAt_chAlgTau4Pos {Z : ℝ} (hZ : 0 < Z) : ContDiffAt ℝ 2 chAlgTau4Pos Z :=
  contDiffAt_table1_tau chAlgTau4Pos (-5 / 24) 3 (fun x ↦ 3 * x ^ 2 - 1)
    ((contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const)
    (fun W ↦ by rw [chAlgTau4Pos_apply]) hZ

private lemma contDiffAt_chAlgTau4Neg {Z : ℝ} (hZ : 0 < Z) : ContDiffAt ℝ 2 chAlgTau4Neg Z :=
  contDiffAt_table1_tau chAlgTau4Neg (-5 / 24) (-3) (fun x ↦ 3 * x ^ 2 + 1)
    ((contDiff_const.mul (contDiff_id.pow 2)).add contDiff_const)
    (fun W ↦ by rw [chAlgTau4Neg_apply]; ring_nf) hZ

private lemma contDiffAt_chAlgTau6Pos {Z : ℝ} (hZ : 0 < Z) : ContDiffAt ℝ 2 chAlgTau6Pos Z :=
  contDiffAt_table1_tau chAlgTau6Pos (7 / 24) (9 / 2) (fun x ↦ 9 * x ^ 4 - 12 * x ^ 2 + 5)
    (((contDiff_const.mul (contDiff_id.pow 4)).sub
      (contDiff_const.mul (contDiff_id.pow 2))).add contDiff_const)
    (fun W ↦ by rw [chAlgTau6Pos_apply]) hZ

private lemma contDiffAt_chAlgTau6Neg {Z : ℝ} (hZ : 0 < Z) : ContDiffAt ℝ 2 chAlgTau6Neg Z :=
  contDiffAt_table1_tau chAlgTau6Neg (7 / 24) (-9 / 2) (fun x ↦ 9 * x ^ 4 + 12 * x ^ 2 + 5)
    (((contDiff_const.mul (contDiff_id.pow 4)).add
      (contDiff_const.mul (contDiff_id.pow 2))).add contDiff_const)
    (fun W ↦ by rw [chAlgTau6Neg_apply]; ring_nf) hZ

private lemma chAlgTau0_pos {Z : ℝ} (hZ : 0 < Z) : 0 < chAlgTau0 Z := by
  rw [chAlgTau0_apply]; exact mul_pos (Real.rpow_pos_of_pos (chZeta_pos hZ) _) (Real.exp_pos _)

private lemma chAlgTau2Pos_pos {Z : ℝ} (hZ : 0 < Z) : 0 < chAlgTau2Pos Z := by
  rw [chAlgTau2Pos_apply]; exact mul_pos (Real.rpow_pos_of_pos (chZeta_pos hZ) _) (Real.exp_pos _)

private lemma chAlgTau2Neg_pos {Z : ℝ} (hZ : 0 < Z) : 0 < chAlgTau2Neg Z := by
  rw [chAlgTau2Neg_apply]; exact mul_pos (Real.rpow_pos_of_pos (chZeta_pos hZ) _) (Real.exp_pos _)

private lemma chAlgTau4Neg_pos {Z : ℝ} (hZ : 0 < Z) : 0 < chAlgTau4Neg Z := by
  rw [chAlgTau4Neg_apply]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos (chZeta_pos hZ) _) (by positivity)) (Real.exp_pos _)

private lemma chAlgTau6Pos_pos {Z : ℝ} (hZ : 0 < Z) : 0 < chAlgTau6Pos Z := by
  have hq : 0 < 9 * (chZeta Z) ^ 4 - 12 * (chZeta Z) ^ 2 + 5 := by
    nlinarith [sq_nonneg (3 * (chZeta Z) ^ 2 - 2)]
  rw [chAlgTau6Pos_apply]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos (chZeta_pos hZ) _) hq) (Real.exp_pos _)

private lemma chAlgTau6Neg_pos {Z : ℝ} (hZ : 0 < Z) : 0 < chAlgTau6Neg Z := by
  rw [chAlgTau6Neg_apply]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos (chZeta_pos hZ) _) (by positivity)) (Real.exp_pos _)

private lemma logDeriv_chAlgTau0 {Z : ℝ} (hZ : 0 < Z) :
    deriv chAlgTau0 Z / chAlgTau0 Z =
      (1 / (6 * (chZeta Z) ^ 2)) * ((-5 / 24) * (chZeta Z)⁻¹ - (9 / 2) * (chZeta Z) ^ 3) := by
  have h := logDeriv_table1_tau chAlgTau0 (-5 / 24) 0 (fun _ ↦ 1) (fun _ ↦ 0)
    (fun W ↦ by rw [chAlgTau0_apply]; ring_nf)
    (fun {_} _ ↦ (hasDerivAt_const _ 1).congr_deriv (by ring)) hZ one_ne_zero
  simpa using h

private lemma logDeriv_chAlgTau2Pos {Z : ℝ} (hZ : 0 < Z) :
    deriv chAlgTau2Pos Z / chAlgTau2Pos Z =
      (1 / (6 * (chZeta Z) ^ 2)) *
        ((7 / 24) * (chZeta Z)⁻¹ - (9 / 2) * (chZeta Z) ^ 3 + 3 * chZeta Z) := by
  have h := logDeriv_table1_tau chAlgTau2Pos (7 / 24) (3 / 2) (fun _ ↦ 1) (fun _ ↦ 0)
    (fun W ↦ by rw [chAlgTau2Pos_apply, mul_one])
    (fun {_} _ ↦ (hasDerivAt_const _ 1).congr_deriv (by ring)) hZ one_ne_zero
  convert h using 2; ring

private lemma logDeriv_chAlgTau2Neg {Z : ℝ} (hZ : 0 < Z) :
    deriv chAlgTau2Neg Z / chAlgTau2Neg Z =
      (1 / (6 * (chZeta Z) ^ 2)) *
        ((7 / 24) * (chZeta Z)⁻¹ - (9 / 2) * (chZeta Z) ^ 3 - 3 * chZeta Z) := by
  have h := logDeriv_table1_tau chAlgTau2Neg (7 / 24) (-3 / 2) (fun _ ↦ 1) (fun _ ↦ 0)
    (fun W ↦ by rw [chAlgTau2Neg_apply]; ring_nf)
    (fun {_} _ ↦ (hasDerivAt_const _ 1).congr_deriv (by ring)) hZ one_ne_zero
  convert h using 2; ring

private lemma logDeriv_chAlgTau4Pos {Z : ℝ} (hZ : 0 < Z) (hden : 3 * (chZeta Z) ^ 2 - 1 ≠ 0) :
    deriv chAlgTau4Pos Z / chAlgTau4Pos Z =
      (1 / (6 * (chZeta Z) ^ 2)) *
        ((-5 / 24) * (chZeta Z)⁻¹ + (6 * chZeta Z) / (3 * (chZeta Z) ^ 2 - 1) -
          (9 / 2) * (chZeta Z) ^ 3 + 6 * chZeta Z) := by
  have h := logDeriv_table1_tau chAlgTau4Pos (-5 / 24) 3 (fun x ↦ 3 * x ^ 2 - 1)
    (fun x ↦ 6 * x) (fun W ↦ by rw [chAlgTau4Pos_apply])
    (fun {W} hW ↦ (((hasDerivAt_fun_sq (hasDerivAt_chZeta hW)).const_mul 3).sub_const 1).congr_deriv
      (by ring)) hZ hden
  rw [h]; ring

private lemma logDeriv_chAlgTau4Neg {Z : ℝ} (hZ : 0 < Z) :
    deriv chAlgTau4Neg Z / chAlgTau4Neg Z =
      (1 / (6 * (chZeta Z) ^ 2)) *
        ((-5 / 24) * (chZeta Z)⁻¹ + (6 * chZeta Z) / (3 * (chZeta Z) ^ 2 + 1) -
          (9 / 2) * (chZeta Z) ^ 3 - 6 * chZeta Z) := by
  have hζ := chZeta_pos hZ
  have h := logDeriv_table1_tau chAlgTau4Neg (-5 / 24) (-3) (fun x ↦ 3 * x ^ 2 + 1)
    (fun x ↦ 6 * x) (fun W ↦ by rw [chAlgTau4Neg_apply]; ring_nf)
    (fun {W} hW ↦ (((hasDerivAt_fun_sq (hasDerivAt_chZeta hW)).const_mul 3).add_const 1).congr_deriv
      (by ring)) hZ (by positivity)
  convert h using 2; ring

private lemma logDeriv_chAlgTau6Pos {Z : ℝ} (hZ : 0 < Z) :
    deriv chAlgTau6Pos Z / chAlgTau6Pos Z =
      (1 / (6 * (chZeta Z) ^ 2)) *
        ((7 / 24) * (chZeta Z)⁻¹ +
          (36 * (chZeta Z) ^ 3 - 24 * chZeta Z) / (9 * (chZeta Z) ^ 4 - 12 * (chZeta Z) ^ 2 + 5) -
          (9 / 2) * (chZeta Z) ^ 3 + 9 * chZeta Z) := by
  have hq : 9 * (chZeta Z) ^ 4 - 12 * (chZeta Z) ^ 2 + 5 ≠ 0 := by
    nlinarith [sq_nonneg (3 * (chZeta Z) ^ 2 - 2)]
  have h := logDeriv_table1_tau chAlgTau6Pos (7 / 24) (9 / 2)
    (fun x ↦ 9 * x ^ 4 - 12 * x ^ 2 + 5) (fun x ↦ 36 * x ^ 3 - 24 * x)
    (fun W ↦ by rw [chAlgTau6Pos_apply])
    (fun {W} hW ↦ (((hasDerivAt_poly6 0 0 9 0 (-12) 0 5 (chZeta W)).comp W
      (hasDerivAt_chZeta hW)).congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by dsimp; ring)) hZ hq
  rw [h]; ring

private lemma logDeriv_chAlgTau6Neg {Z : ℝ} (hZ : 0 < Z) :
    deriv chAlgTau6Neg Z / chAlgTau6Neg Z =
      (1 / (6 * (chZeta Z) ^ 2)) *
        ((7 / 24) * (chZeta Z)⁻¹ +
          (36 * (chZeta Z) ^ 3 + 24 * chZeta Z) / (9 * (chZeta Z) ^ 4 + 12 * (chZeta Z) ^ 2 + 5) -
          (9 / 2) * (chZeta Z) ^ 3 - 9 * chZeta Z) := by
  have hζ := chZeta_pos hZ
  have h := logDeriv_table1_tau chAlgTau6Neg (7 / 24) (-9 / 2)
    (fun x ↦ 9 * x ^ 4 + 12 * x ^ 2 + 5) (fun x ↦ 36 * x ^ 3 + 24 * x)
    (fun W ↦ by rw [chAlgTau6Neg_apply]; ring_nf)
    (fun {W} hW ↦ (((hasDerivAt_poly6 0 0 9 0 12 0 5 (chZeta W)).comp W
      (hasDerivAt_chZeta hW)).congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by dsimp; ring)) hZ (by positivity)
  convert h using 2; ring

/-- Schrödinger potential formula $\bar{V}_{+2}(Z) = 2 (\log |\sigma_{+2}|)_{ZZ}$ (line 934). -/
theorem similarityBarPotential_chAlgP2Pos_eq {Z : ℝ} (hZ : 0 < Z)
    (hden : 3 * (chZeta Z) ^ 2 - 1 ≠ 0) :
    similarityBarPotential 2 2 Z (chAlgP2Pos Z) (deriv chAlgP2Pos Z) =
      2 * deriv (deriv (fun W ↦ Real.log |chAlgTau2Pos W|)) Z := by
  rcases isPainleveIIISol_iff.mp chAlgP0_solves_painleveIII Z hZ with ⟨hZ0, hP0, hPd, hdPd, hode⟩
  have hloc := chAlg_open_pos_locus.mem_nhds ⟨hZ, hden⟩
  have hstep : (fun W ↦ chBacklundPos 0 W (chAlgP0 W) (deriv chAlgP0 W)) =ᶠ[𝓝 Z] chAlgP2Pos :=
    eventually_of_mem (lt_mem_nhds hZ) fun _ hW ↦ chBacklundPos_chAlgP0_eq hW
  have hlog : ∀ᶠ W in 𝓝 Z,
      deriv chAlgTau2Pos W / chAlgTau2Pos W - deriv chAlgTau0 W / chAlgTau0 W =
        (deriv chAlgP0 W + 1) / (2 * chAlgP0 W) := by
    filter_upwards [lt_mem_nhds hZ] with W hW
    have hζW := chZeta_pos hW
    rw [logDeriv_chAlgTau2Pos hW, logDeriv_chAlgTau0 hW, deriv_chAlgP0 hW, chAlgP0_apply]
    generalize chZeta W = ζ at *; field_simp [hζW.ne']; ring
  have hQ : chAlgP2Pos Z ≠ 0 := by
    rw [chAlgP2Pos_apply]; exact div_ne_zero hden (mul_ne_zero three_ne_zero (chZeta_pos hZ).ne')
  simpa [zero_add] using similarityBarPotential_chBacklundPos_step hZ0 hP0 hQ hstep hPd hdPd hode
    (contDiffAt_chAlgTau0 hZ) (contDiffAt_chAlgTau2Pos hZ) (chAlgTau0_pos hZ).ne'
    (chAlgTau2Pos_pos hZ).ne' (similarityBarPotential_chAlgP0_abs_eq hZ) hlog

/-- Positive-tau logarithmic form of `similarityBarPotential_chAlgP2Pos_eq`. -/
theorem similarityBarPotential_chAlgP2Pos_log_eq {Z : ℝ} (hZ : 0 < Z)
    (hden : 3 * (chZeta Z) ^ 2 - 1 ≠ 0) :
    similarityBarPotential 2 2 Z (chAlgP2Pos Z) (deriv chAlgP2Pos Z) =
      2 * deriv (deriv (fun W ↦ Real.log (chAlgTau2Pos W))) Z := by
  rw [similarityBarPotential_chAlgP2Pos_eq hZ hden]
  exact congrArg (2 * ·) (deriv_deriv_log_abs_eq_log
    (eventually_of_mem (lt_mem_nhds hZ) fun _ hW ↦ chAlgTau2Pos_pos hW))

/-- Schrödinger potential formula $\bar{V}_{-2}(Z) = 2 (\log |\sigma_{-2}|)_{ZZ}$ (line 934). -/
theorem similarityBarPotential_chAlgP2Neg_eq {Z : ℝ} (hZ : 0 < Z) :
    similarityBarPotential 2 (-2) Z (chAlgP2Neg Z) (deriv chAlgP2Neg Z) =
      2 * deriv (deriv (fun W ↦ Real.log |chAlgTau2Neg W|)) Z := by
  rcases isPainleveIIISol_iff.mp chAlgP0_solves_painleveIII Z hZ with ⟨hZ0, hP0, hPd, hdPd, hode⟩
  have hstep : (fun W ↦ chBacklundNeg 0 W (chAlgP0 W) (deriv chAlgP0 W)) =ᶠ[𝓝 Z] chAlgP2Neg :=
    eventually_of_mem (lt_mem_nhds hZ) fun _ hW ↦ chBacklundNeg_chAlgP0_eq hW
  have hlog : ∀ᶠ W in 𝓝 Z,
      deriv chAlgTau2Neg W / chAlgTau2Neg W - deriv chAlgTau0 W / chAlgTau0 W =
        (deriv chAlgP0 W - 1) / (2 * chAlgP0 W) := by
    filter_upwards [lt_mem_nhds hZ] with W hW
    have hζW := chZeta_pos hW
    rw [logDeriv_chAlgTau2Neg hW, logDeriv_chAlgTau0 hW, deriv_chAlgP0 hW, chAlgP0_apply]
    generalize chZeta W = ζ at *; field_simp [hζW.ne']; ring
  have hQ : chAlgP2Neg Z ≠ 0 := by
    have hζ := chZeta_pos hZ; rw [chAlgP2Neg_apply]; positivity
  simpa [zero_sub] using similarityBarPotential_chBacklundNeg_step hZ0 hP0 hQ hstep hPd hdPd hode
    (contDiffAt_chAlgTau0 hZ) (contDiffAt_chAlgTau2Neg hZ) (chAlgTau0_pos hZ).ne'
    (chAlgTau2Neg_pos hZ).ne' (similarityBarPotential_chAlgP0_abs_eq hZ) hlog

/-- Positive-tau logarithmic form of `similarityBarPotential_chAlgP2Neg_eq`. -/
theorem similarityBarPotential_chAlgP2Neg_log_eq {Z : ℝ} (hZ : 0 < Z) :
    similarityBarPotential 2 (-2) Z (chAlgP2Neg Z) (deriv chAlgP2Neg Z) =
      2 * deriv (deriv (fun W ↦ Real.log (chAlgTau2Neg W))) Z := by
  rw [similarityBarPotential_chAlgP2Neg_eq hZ]
  exact congrArg (2 * ·) (deriv_deriv_log_abs_eq_log
    (eventually_of_mem (lt_mem_nhds hZ) fun _ hW ↦ chAlgTau2Neg_pos hW))

/-- Schrödinger potential formula $\bar{V}_{+4}(Z) = 2 (\log |\sigma_{+4}|)_{ZZ}$ (line 934). -/
theorem similarityBarPotential_chAlgP4Pos_eq {Z : ℝ} (hZ : 0 < Z)
    (hden : 3 * (chZeta Z) ^ 2 - 1 ≠ 0) :
    similarityBarPotential 2 4 Z (chAlgP4Pos Z) (deriv chAlgP4Pos Z) =
      2 * deriv (deriv (fun W ↦ Real.log |chAlgTau4Pos W|)) Z := by
  rcases isPainleveIIISol_iff.mp chAlgP2Pos_solves_painleveIII Z ⟨hZ, hden⟩ with
    ⟨hZ0, hP2, hPd, hdPd, hode⟩
  have hloc := chAlg_open_pos_locus.mem_nhds ⟨hZ, hden⟩
  have hstep :
      (fun W ↦ chBacklundPos 2 W (chAlgP2Pos W) (deriv chAlgP2Pos W)) =ᶠ[𝓝 Z] chAlgP4Pos :=
    eventually_of_mem hloc fun _ hW ↦ chBacklundPos_chAlgP2Pos_eq hW.1
  have hlog : ∀ᶠ W in 𝓝 Z,
      deriv chAlgTau4Pos W / chAlgTau4Pos W - deriv chAlgTau2Pos W / chAlgTau2Pos W =
        (deriv chAlgP2Pos W + 1) / (2 * chAlgP2Pos W) := by
    filter_upwards [hloc] with W hW
    have hζW := chZeta_pos hW.1
    rw [logDeriv_chAlgTau4Pos hW.1 hW.2, logDeriv_chAlgTau2Pos hW.1, chAlgP2Pos_eq,
      deriv_chAlgP2_gen (-1) hW.1, chAlgP2_gen]
    generalize hζ_eq : chZeta W = ζ; rw [hζ_eq] at hζW
    have hdenW : 3 * ζ ^ 2 - 1 ≠ 0 := by rw [← hζ_eq]; exact hW.2
    rw [show 3 * ζ ^ 2 + -1 = 3 * ζ ^ 2 - 1 by ring]
    generalize hA : 3 * ζ ^ 2 - 1 = A at hdenW ⊢
    field_simp [hζW.ne', hdenW]; rw [← hA]; ring
  have hτ4_ne : chAlgTau4Pos Z ≠ 0 := by
    rw [chAlgTau4Pos_apply]
    exact mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos (chZeta_pos hZ) _).ne' hden)
      (Real.exp_ne_zero _)
  have hQ : chAlgP4Pos Z ≠ 0 := by
    have hq : 9 * (chZeta Z) ^ 4 - 12 * (chZeta Z) ^ 2 + 5 ≠ 0 := by
      nlinarith [sq_nonneg (3 * (chZeta Z) ^ 2 - 2)]
    rw [chAlgP4Pos_apply]
    exact div_ne_zero (mul_ne_zero (chZeta_pos hZ).ne' hq) (pow_ne_zero 2 hden)
  simpa [show (2 : ℝ) + 2 = 4 by norm_num] using
    similarityBarPotential_chBacklundPos_step hZ0 hP2 hQ hstep hPd hdPd hode
      (contDiffAt_chAlgTau2Pos hZ) (contDiffAt_chAlgTau4Pos hZ) (chAlgTau2Pos_pos hZ).ne' hτ4_ne
      (similarityBarPotential_chAlgP2Pos_eq hZ hden) hlog

/-- Positive-tau logarithmic form of `similarityBarPotential_chAlgP4Pos_eq` on
$\{Z > 0 : 3\zeta^2 > 1\}$. -/
theorem similarityBarPotential_chAlgP4Pos_log_eq {Z : ℝ} (hZ : 0 < Z)
    (hgt : 1 < 3 * (chZeta Z) ^ 2) :
    similarityBarPotential 2 4 Z (chAlgP4Pos Z) (deriv chAlgP4Pos Z) =
      2 * deriv (deriv (fun W ↦ Real.log (chAlgTau4Pos W))) Z := by
  have hden : 3 * (chZeta Z) ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hgt.ne'
  rw [similarityBarPotential_chAlgP4Pos_eq hZ hden]
  refine congrArg (2 * ·) (deriv_deriv_log_abs_eq_log ?_)
  have hc : ContinuousAt (fun W ↦ 3 * (chZeta W) ^ 2 - 1) Z :=
    ((contDiffAt_const.mul ((contDiffAt_chZeta hZ).pow 2)).sub contDiffAt_const).continuousAt
  filter_upwards [lt_mem_nhds hZ, hc.eventually (Ioi_mem_nhds (sub_pos.mpr hgt))] with W hW hWpos
  rw [chAlgTau4Pos_apply]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos (chZeta_pos hW) _) hWpos) (Real.exp_pos _)

/-- Schrödinger potential formula $\bar{V}_{-4}(Z) = 2 (\log |\sigma_{-4}|)_{ZZ}$ (line 934). -/
theorem similarityBarPotential_chAlgP4Neg_eq {Z : ℝ} (hZ : 0 < Z) :
    similarityBarPotential 2 (-4) Z (chAlgP4Neg Z) (deriv chAlgP4Neg Z) =
      2 * deriv (deriv (fun W ↦ Real.log |chAlgTau4Neg W|)) Z := by
  rcases isPainleveIIISol_iff.mp chAlgP2Neg_solves_painleveIII Z hZ with ⟨hZ0, hP2, hPd, hdPd, hode⟩
  have hstep :
      (fun W ↦ chBacklundNeg (-2) W (chAlgP2Neg W) (deriv chAlgP2Neg W)) =ᶠ[𝓝 Z] chAlgP4Neg :=
    eventually_of_mem (lt_mem_nhds hZ) fun _ hW ↦ chBacklundNeg_chAlgP2Neg_eq hW
  have hlog : ∀ᶠ W in 𝓝 Z,
      deriv chAlgTau4Neg W / chAlgTau4Neg W - deriv chAlgTau2Neg W / chAlgTau2Neg W =
        (deriv chAlgP2Neg W - 1) / (2 * chAlgP2Neg W) := by
    filter_upwards [lt_mem_nhds hZ] with W hW
    have hζW := chZeta_pos hW
    have hdenW : 3 * (chZeta W) ^ 2 + 1 ≠ 0 := by positivity
    rw [logDeriv_chAlgTau4Neg hW, logDeriv_chAlgTau2Neg hW, chAlgP2Neg_eq,
      deriv_chAlgP2_gen 1 hW, chAlgP2_gen]
    generalize hζ_eq : chZeta W = ζ; rw [hζ_eq] at hζW hdenW
    field_simp [hζW.ne', hdenW]; ring
  have hQ : chAlgP4Neg Z ≠ 0 := by
    have hζ := chZeta_pos hZ; rw [chAlgP4Neg_apply]; positivity
  simpa [show (-2 : ℝ) - 2 = -4 by norm_num] using
    similarityBarPotential_chBacklundNeg_step hZ0 hP2 hQ hstep hPd hdPd hode
      (contDiffAt_chAlgTau2Neg hZ) (contDiffAt_chAlgTau4Neg hZ) (chAlgTau2Neg_pos hZ).ne'
      (chAlgTau4Neg_pos hZ).ne' (similarityBarPotential_chAlgP2Neg_eq hZ) hlog

/-- Positive-tau logarithmic form of `similarityBarPotential_chAlgP4Neg_eq`. -/
theorem similarityBarPotential_chAlgP4Neg_log_eq {Z : ℝ} (hZ : 0 < Z) :
    similarityBarPotential 2 (-4) Z (chAlgP4Neg Z) (deriv chAlgP4Neg Z) =
      2 * deriv (deriv (fun W ↦ Real.log (chAlgTau4Neg W))) Z := by
  rw [similarityBarPotential_chAlgP4Neg_eq hZ]
  exact congrArg (2 * ·) (deriv_deriv_log_abs_eq_log
    (eventually_of_mem (lt_mem_nhds hZ) fun _ hW ↦ chAlgTau4Neg_pos hW))

/-- Schrödinger potential formula $\bar{V}_{+6}(Z) = 2 (\log |\sigma_{+6}|)_{ZZ}$ (line 934). -/
theorem similarityBarPotential_chAlgP6Pos_eq {Z : ℝ} (hZ : 0 < Z)
    (hden : 3 * (chZeta Z) ^ 2 - 1 ≠ 0) (hP6 : chAlgP6Pos Z ≠ 0) :
    similarityBarPotential 2 6 Z (chAlgP6Pos Z) (deriv chAlgP6Pos Z) =
      2 * deriv (deriv (fun W ↦ Real.log |chAlgTau6Pos W|)) Z := by
  rcases isPainleveIIISol_iff.mp chAlgP4Pos_solves_painleveIII Z ⟨hZ, hden⟩ with
    ⟨hZ0, hP4, hPd, hdPd, hode⟩
  have hloc := chAlg_open_pos_locus.mem_nhds ⟨hZ, hden⟩
  have hstep :
      (fun W ↦ chBacklundPos 4 W (chAlgP4Pos W) (deriv chAlgP4Pos W)) =ᶠ[𝓝 Z] chAlgP6Pos :=
    eventually_of_mem hloc fun _ hW ↦ chBacklundPos_chAlgP4Pos_eq hW.1 hW.2
  have hlog : ∀ᶠ W in 𝓝 Z,
      deriv chAlgTau6Pos W / chAlgTau6Pos W - deriv chAlgTau4Pos W / chAlgTau4Pos W =
        (deriv chAlgP4Pos W + 1) / (2 * chAlgP4Pos W) := by
    filter_upwards [hloc] with W hW
    have hζW := chZeta_pos hW.1
    have hqW : 9 * (chZeta W) ^ 4 - 12 * (chZeta W) ^ 2 + 5 ≠ 0 := by
      nlinarith [sq_nonneg (3 * (chZeta W) ^ 2 - 2)]
    rw [logDeriv_chAlgTau6Pos hW.1, logDeriv_chAlgTau4Pos hW.1 hW.2, chAlgP4Pos_eq,
      deriv_chAlgP4_gen (-1) hW.1 (by simpa [sub_eq_add_neg] using hW.2), chAlgP4_gen]
    generalize hζ_eq : chZeta W = ζ; rw [hζ_eq] at hζW hqW
    have hdenW : 3 * ζ ^ 2 - 1 ≠ 0 := by rw [← hζ_eq]; exact hW.2
    rw [show 3 * ζ ^ 2 + -1 = 3 * ζ ^ 2 - 1 by ring,
      show 9 * ζ ^ 4 + 12 * -1 * ζ ^ 2 + 5 = 9 * ζ ^ 4 - 12 * ζ ^ 2 + 5 by ring]
    generalize hA : 3 * ζ ^ 2 - 1 = A at hdenW ⊢
    generalize hB : 9 * ζ ^ 4 - 12 * ζ ^ 2 + 5 = B at hqW ⊢
    field_simp [hζW.ne', hdenW, hqW]; rw [← hA, ← hB]; ring
  have hτ4_ne : chAlgTau4Pos Z ≠ 0 := by
    rw [chAlgTau4Pos_apply]
    exact mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos (chZeta_pos hZ) _).ne' hden)
      (Real.exp_ne_zero _)
  simpa [show (4 : ℝ) + 2 = 6 by norm_num] using
    similarityBarPotential_chBacklundPos_step hZ0 hP4 hP6 hstep hPd hdPd hode
      (contDiffAt_chAlgTau4Pos hZ) (contDiffAt_chAlgTau6Pos hZ) hτ4_ne (chAlgTau6Pos_pos hZ).ne'
      (similarityBarPotential_chAlgP4Pos_eq hZ hden) hlog

/-- Positive-tau logarithmic form of `similarityBarPotential_chAlgP6Pos_eq`. -/
theorem similarityBarPotential_chAlgP6Pos_log_eq {Z : ℝ} (hZ : 0 < Z)
    (hden : 3 * (chZeta Z) ^ 2 - 1 ≠ 0) (hP6 : chAlgP6Pos Z ≠ 0) :
    similarityBarPotential 2 6 Z (chAlgP6Pos Z) (deriv chAlgP6Pos Z) =
      2 * deriv (deriv (fun W ↦ Real.log (chAlgTau6Pos W))) Z := by
  rw [similarityBarPotential_chAlgP6Pos_eq hZ hden hP6]
  exact congrArg (2 * ·) (deriv_deriv_log_abs_eq_log
    (eventually_of_mem (lt_mem_nhds hZ) fun _ hW ↦ chAlgTau6Pos_pos hW))

/-- Schrödinger potential formula $\bar{V}_{-6}(Z) = 2 (\log |\sigma_{-6}|)_{ZZ}$ (line 934). -/
theorem similarityBarPotential_chAlgP6Neg_eq {Z : ℝ} (hZ : 0 < Z) :
    similarityBarPotential 2 (-6) Z (chAlgP6Neg Z) (deriv chAlgP6Neg Z) =
      2 * deriv (deriv (fun W ↦ Real.log |chAlgTau6Neg W|)) Z := by
  rcases isPainleveIIISol_iff.mp chAlgP4Neg_solves_painleveIII Z hZ with ⟨hZ0, hP4, hPd, hdPd, hode⟩
  have hstep :
      (fun W ↦ chBacklundNeg (-4) W (chAlgP4Neg W) (deriv chAlgP4Neg W)) =ᶠ[𝓝 Z] chAlgP6Neg :=
    eventually_of_mem (lt_mem_nhds hZ) fun _ hW ↦ chBacklundNeg_chAlgP4Neg_eq hW
  have hlog : ∀ᶠ W in 𝓝 Z,
      deriv chAlgTau6Neg W / chAlgTau6Neg W - deriv chAlgTau4Neg W / chAlgTau4Neg W =
        (deriv chAlgP4Neg W - 1) / (2 * chAlgP4Neg W) := by
    filter_upwards [lt_mem_nhds hZ] with W hW
    have hζW := chZeta_pos hW
    have hdenW : 3 * (chZeta W) ^ 2 + 1 ≠ 0 := by positivity
    have hqW : 9 * (chZeta W) ^ 4 + 12 * (chZeta W) ^ 2 + 5 ≠ 0 := by positivity
    rw [logDeriv_chAlgTau6Neg hW, logDeriv_chAlgTau4Neg hW, chAlgP4Neg_eq,
      deriv_chAlgP4_gen 1 hW hdenW, chAlgP4_gen]
    generalize hζ_eq : chZeta W = ζ; rw [hζ_eq] at hζW hdenW hqW
    generalize hA : 3 * ζ ^ 2 + 1 = A at hdenW ⊢
    generalize hB : 9 * ζ ^ 4 + 12 * ζ ^ 2 + 5 = B at hqW ⊢
    field_simp [hζW.ne', hdenW, hqW]; rw [← hA, ← hB]; ring
  have hQ : chAlgP6Neg Z ≠ 0 := by
    have hζ := chZeta_pos hZ; rw [chAlgP6Neg_apply]; positivity
  simpa [show (-4 : ℝ) - 2 = -6 by norm_num] using
    similarityBarPotential_chBacklundNeg_step hZ0 hP4 hQ hstep hPd hdPd hode
      (contDiffAt_chAlgTau4Neg hZ) (contDiffAt_chAlgTau6Neg hZ) (chAlgTau4Neg_pos hZ).ne'
      (chAlgTau6Neg_pos hZ).ne' (similarityBarPotential_chAlgP4Neg_eq hZ) hlog

/-- Positive-tau logarithmic form of `similarityBarPotential_chAlgP6Neg_eq`. -/
theorem similarityBarPotential_chAlgP6Neg_log_eq {Z : ℝ} (hZ : 0 < Z) :
    similarityBarPotential 2 (-6) Z (chAlgP6Neg Z) (deriv chAlgP6Neg Z) =
      2 * deriv (deriv (fun W ↦ Real.log (chAlgTau6Neg W))) Z := by
  rw [similarityBarPotential_chAlgP6Neg_eq hZ]
  exact congrArg (2 * ·) (deriv_deriv_log_abs_eq_log
    (eventually_of_mem (lt_mem_nhds hZ) fun _ hW ↦ chAlgTau6Neg_pos hW))

/-! #### Explicit Toda lattice ratios -/

private lemma chAlg_toda_ratio_gen (α₀ α₁ δ c₂ r Q Q_prev Q_next P_num P_den : ℝ) {Z : ℝ}
    (hZ : 0 < Z) (hα : 2 * α₁ - 2 * α₀ = δ)
    (hQ : Q ≠ 0) (hP_num : P_num ≠ 0) (hP_den : P_den ≠ 0)
    (hpoly : (chZeta Z) ^ δ * Q_prev * Q_next * P_den = r * Q ^ 2 * P_num) :
    ((chZeta Z) ^ α₁ * Q_prev *
        Real.exp (-(9 / 8) * (chZeta Z) ^ 4 + (c₂ - 3 / 2) * (chZeta Z) ^ 2)) *
      ((chZeta Z) ^ α₁ * Q_next *
        Real.exp (-(9 / 8) * (chZeta Z) ^ 4 + (c₂ + 3 / 2) * (chZeta Z) ^ 2)) /
      (((chZeta Z) ^ α₀ * Q *
        Real.exp (-(9 / 8) * (chZeta Z) ^ 4 + c₂ * (chZeta Z) ^ 2)) ^ 2 *
        (P_num / P_den)) = r := by
  have hζ := chZeta_pos hZ
  have hrpow : (chZeta Z) ^ α₁ * (chZeta Z) ^ α₁ = ((chZeta Z) ^ α₀) ^ 2 * (chZeta Z) ^ δ := by
    rw [← Real.rpow_add hζ, sq, ← Real.rpow_add hζ, ← Real.rpow_add hζ]; congr 1; linarith
  have hexp : Real.exp (-(9 / 8) * (chZeta Z) ^ 4 + (c₂ - 3 / 2) * (chZeta Z) ^ 2) *
      Real.exp (-(9 / 8) * (chZeta Z) ^ 4 + (c₂ + 3 / 2) * (chZeta Z) ^ 2) =
      (Real.exp (-(9 / 8) * (chZeta Z) ^ 4 + c₂ * (chZeta Z) ^ 2)) ^ 2 := by
    rw [← Real.exp_add, pow_two (Real.exp _), ← Real.exp_add]; congr 1; ring
  have hden : ((chZeta Z) ^ α₀ * Q *
      Real.exp (-(9 / 8) * (chZeta Z) ^ 4 + c₂ * (chZeta Z) ^ 2)) ^ 2 * (P_num / P_den) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos hζ _).ne' hQ)
      (Real.exp_ne_zero _))) (div_ne_zero hP_num hP_den)
  rw [div_eq_iff hden, ← mul_left_inj' hP_den]
  set E₀ := Real.exp (-(9 / 8) * (chZeta Z) ^ 4 + c₂ * (chZeta Z) ^ 2)
  set E₁ := Real.exp (-(9 / 8) * (chZeta Z) ^ 4 + (c₂ - 3 / 2) * (chZeta Z) ^ 2)
  set E₂ := Real.exp (-(9 / 8) * (chZeta Z) ^ 4 + (c₂ + 3 / 2) * (chZeta Z) ^ 2)
  have hpd : (P_num / P_den) * P_den = P_num := div_mul_cancel₀ P_num hP_den
  calc _ = ((chZeta Z) ^ α₁ * (chZeta Z) ^ α₁) * (E₁ * E₂) * (Q_prev * Q_next * P_den) := by ring
    _ = ((chZeta Z) ^ α₀) ^ 2 * E₀ ^ 2 * ((chZeta Z) ^ δ * Q_prev * Q_next * P_den) := by
          rw [hrpow, hexp]; ring
    _ = ((chZeta Z) ^ α₀) ^ 2 * E₀ ^ 2 * (r * Q ^ 2 * P_num) := by rw [hpoly]
    _ = r * ((chZeta Z) ^ α₀ * Q * E₀) ^ 2 * ((P_num / P_den) * P_den) := by rw [hpd]; ring
    _ = _ := by ring

/-- Toda lattice ratio at $n = 0$: $\frac{\sigma_{-2} \sigma_{+2}}{\sigma_0^2 P_0} = 1$. -/
theorem chAlg_toda_ratio_n0 {Z : ℝ} (hZ : 0 < Z) :
    chAlgTau2Neg Z * chAlgTau2Pos Z / ((chAlgTau0 Z) ^ 2 * chAlgP0 Z) = 1 := by
  have hζ := chZeta_pos hZ
  rw [chAlgTau2Neg_apply, chAlgTau2Pos_apply, chAlgTau0_apply, chAlgP0_apply]
  convert chAlg_toda_ratio_gen (-5 / 24) (7 / 24) 1 0 1 1 1 1 (chZeta Z) 1 hZ (by norm_num)
    one_ne_zero hζ.ne' one_ne_zero (by simp only [Real.rpow_one]; ring) using 3 <;>
    simp only [mul_one, div_one] <;> ring

/-- Toda lattice ratio at $n = 1$: $\frac{\sigma_0 \sigma_{+4}}{\sigma_{+2}^2 P_{+2}} = 3$. -/
theorem chAlg_toda_ratio_n1_pos {Z : ℝ} (hZ : 0 < Z) (hden : 3 * (chZeta Z) ^ 2 - 1 ≠ 0) :
    chAlgTau0 Z * chAlgTau4Pos Z / ((chAlgTau2Pos Z) ^ 2 * chAlgP2Pos Z) = 3 := by
  have hζ := chZeta_pos hZ
  rw [chAlgTau0_apply, chAlgTau4Pos_apply, chAlgTau2Pos_apply, chAlgP2Pos_apply]
  convert chAlg_toda_ratio_gen (7 / 24) (-5 / 24) (-1) (3 / 2) 3 1 1 (3 * (chZeta Z) ^ 2 - 1)
    (3 * (chZeta Z) ^ 2 - 1) (3 * chZeta Z) hZ (by norm_num) one_ne_zero hden
    (mul_ne_zero three_ne_zero hζ.ne') (by simp only [Real.rpow_neg_one]; field_simp [hζ.ne'])
    using 3 <;> (try simp only [mul_one]) <;> ring

/-- Toda lattice ratio at $n = -1$: $\frac{\sigma_{-4} \sigma_0}{\sigma_{-2}^2 P_{-2}} = 3$. -/
theorem chAlg_toda_ratio_n1_neg {Z : ℝ} (hZ : 0 < Z) :
    chAlgTau4Neg Z * chAlgTau0 Z / ((chAlgTau2Neg Z) ^ 2 * chAlgP2Neg Z) = 3 := by
  have hζ := chZeta_pos hZ; have hnum : 3 * (chZeta Z) ^ 2 + 1 ≠ 0 := by positivity
  rw [chAlgTau4Neg_apply, chAlgTau0_apply, chAlgTau2Neg_apply, chAlgP2Neg_apply]
  convert chAlg_toda_ratio_gen (7 / 24) (-5 / 24) (-1) (-3 / 2) 3 1 (3 * (chZeta Z) ^ 2 + 1) 1
    (3 * (chZeta Z) ^ 2 + 1) (3 * chZeta Z) hZ (by norm_num) one_ne_zero hnum
    (mul_ne_zero three_ne_zero hζ.ne') (by simp only [Real.rpow_neg_one]; field_simp [hζ.ne'])
    using 3 <;> ((try simp only [mul_one]); ring)

/-- Toda lattice ratio at $n = 2$: $\frac{\sigma_{+2} \sigma_{+6}}{\sigma_{+4}^2 P_{+4}} = 1$. -/
theorem chAlg_toda_ratio_n2_pos {Z : ℝ} (hZ : 0 < Z) (hden : 3 * (chZeta Z) ^ 2 - 1 ≠ 0) :
    chAlgTau2Pos Z * chAlgTau6Pos Z / ((chAlgTau4Pos Z) ^ 2 * chAlgP4Pos Z) = 1 := by
  have hζ := chZeta_pos hZ
  have hq : 9 * (chZeta Z) ^ 4 - 12 * (chZeta Z) ^ 2 + 5 ≠ 0 := by
    nlinarith [sq_nonneg (3 * (chZeta Z) ^ 2 - 2)]
  rw [chAlgTau2Pos_apply, chAlgTau6Pos_apply, chAlgTau4Pos_apply, chAlgP4Pos_apply]
  convert chAlg_toda_ratio_gen (-5 / 24) (7 / 24) 1 3 1 (3 * (chZeta Z) ^ 2 - 1) 1
    (9 * (chZeta Z) ^ 4 - 12 * (chZeta Z) ^ 2 + 5)
    (chZeta Z * (9 * (chZeta Z) ^ 4 - 12 * (chZeta Z) ^ 2 + 5)) ((3 * (chZeta Z) ^ 2 - 1) ^ 2) hZ
    (by norm_num) hden (mul_ne_zero hζ.ne' hq) (pow_ne_zero 2 hden)
    (by simp only [Real.rpow_one]; ring) using 3 <;> ((try simp only [mul_one]); ring)

/-- Toda lattice ratio at $n = -2$: $\frac{\sigma_{-6} \sigma_{-2}}{\sigma_{-4}^2 P_{-4}} = 1$. -/
theorem chAlg_toda_ratio_n2_neg {Z : ℝ} (hZ : 0 < Z) :
    chAlgTau6Neg Z * chAlgTau2Neg Z / ((chAlgTau4Neg Z) ^ 2 * chAlgP4Neg Z) = 1 := by
  have hζ := chZeta_pos hZ; have hden : 3 * (chZeta Z) ^ 2 + 1 ≠ 0 := by positivity
  have hq : 9 * (chZeta Z) ^ 4 + 12 * (chZeta Z) ^ 2 + 5 ≠ 0 := by positivity
  rw [chAlgTau6Neg_apply, chAlgTau2Neg_apply, chAlgTau4Neg_apply, chAlgP4Neg_apply]
  convert chAlg_toda_ratio_gen (-5 / 24) (7 / 24) 1 (-3) 1 (3 * (chZeta Z) ^ 2 + 1)
    (9 * (chZeta Z) ^ 4 + 12 * (chZeta Z) ^ 2 + 5) 1
    (chZeta Z * (9 * (chZeta Z) ^ 4 + 12 * (chZeta Z) ^ 2 + 5)) ((3 * (chZeta Z) ^ 2 + 1) ^ 2) hZ
    (by norm_num) hden (mul_ne_zero hζ.ne' hq) (pow_ne_zero 2 hden)
    (by simp only [Real.rpow_one]; ring) using 3 <;> ((try simp only [mul_one]); ring)

/-! #### Asymptotics as $Z \to \infty$ (line 980) -/

private lemma tendsto_chZeta_atTop : Tendsto chZeta atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨2 * (max b 1) ^ 3, fun Z hZ ↦ ?_⟩
  have h1 : 0 ≤ (max b 1) ^ 3 := by positivity
  have h2 : (max b 1) ^ 3 ≤ Z / 2 := by linarith
  have h3 := Real.rpow_le_rpow h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ max b 1)] at h3
  norm_num at h3
  exact le_trans (le_max_left b 1) (by simpa [chZeta_apply] using h3)

private lemma tendsto_inv_pow_chZeta_zero (k : ℕ) (hk : k ≠ 0) :
    Tendsto (fun Z ↦ (chZeta Z)⁻¹ ^ k) atTop (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ ↦ x⁻¹ ^ k) atTop (𝓝 0) := by
    simpa [zero_pow hk] using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow k)
  exact h0.comp tendsto_chZeta_atTop

/-- Ramp asymptotics $P_0(Z) / P_0(Z) \to 1$ as $Z \to \infty$ (line 980). -/
theorem tendsto_chAlgP0_div_chAlgP0_atTop :
    Tendsto (fun Z ↦ chAlgP0 Z / chAlgP0 Z) atTop (𝓝 1) := by
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Z hZ
  rw [chAlgP0_apply, div_self (chZeta_pos hZ).ne']

private lemma tendsto_chAlgP2_gen_div_chAlgP0_atTop (s : ℝ) :
    Tendsto (fun Z ↦ chAlgP2_gen s Z / chAlgP0 Z) atTop (𝓝 1) := by
  have hlim : Tendsto (fun Z ↦ (1 : ℝ) + (s / 3) * (chZeta Z)⁻¹ ^ 2) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_inv_pow_chZeta_zero 2 (by norm_num)).const_mul (s / 3))
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Z hZ
  have hζ := chZeta_pos hZ
  rw [chAlgP0_apply]; dsimp only [chAlgP2_gen]; generalize chZeta Z = ζ at *
  field_simp [hζ.ne']

/-- Ramp asymptotics $P_{+2}(Z) / P_0(Z) \to 1$ as $Z \to \infty$ (line 980). -/
theorem tendsto_chAlgP2Pos_div_chAlgP0_atTop :
    Tendsto (fun Z ↦ chAlgP2Pos Z / chAlgP0 Z) atTop (𝓝 1) := by
  simpa only [chAlgP2Pos_eq] using tendsto_chAlgP2_gen_div_chAlgP0_atTop (-1)

/-- Ramp asymptotics $P_{-2}(Z) / P_0(Z) \to 1$ as $Z \to \infty$ (line 980). -/
theorem tendsto_chAlgP2Neg_div_chAlgP0_atTop :
    Tendsto (fun Z ↦ chAlgP2Neg Z / chAlgP0 Z) atTop (𝓝 1) := by
  simpa only [chAlgP2Neg_eq] using tendsto_chAlgP2_gen_div_chAlgP0_atTop 1

private lemma tendsto_chAlgP4_gen_div_chAlgP0_atTop (s : ℝ) :
    Tendsto (fun Z ↦ chAlgP4_gen s Z / chAlgP0 Z) atTop (𝓝 1) := by
  have hnum : Tendsto (fun Z ↦ 9 + 12 * s * (chZeta Z)⁻¹ ^ 2 + 5 * (chZeta Z)⁻¹ ^ 4)
      atTop (𝓝 9) := by
    simpa using ((tendsto_const_nhds (x := (9 : ℝ))).add
      ((tendsto_inv_pow_chZeta_zero 2 (by norm_num)).const_mul (12 * s))).add
        ((tendsto_inv_pow_chZeta_zero 4 (by norm_num)).const_mul 5)
  have hden : Tendsto (fun Z ↦ (3 + s * (chZeta Z)⁻¹ ^ 2) ^ 2) atTop (𝓝 9) := by
    have h0 : Tendsto (fun Z ↦ (3 + s * (chZeta Z)⁻¹ ^ 2) ^ 2) atTop (𝓝 ((3 + s * 0) ^ 2)) :=
      ((tendsto_const_nhds (x := (3 : ℝ))).add
        ((tendsto_inv_pow_chZeta_zero 2 (by norm_num)).const_mul s)).pow 2
    simpa [show (3 : ℝ) ^ 2 = 9 by norm_num] using h0
  have hq : Tendsto (fun Z ↦
      (9 + 12 * s * (chZeta Z)⁻¹ ^ 2 + 5 * (chZeta Z)⁻¹ ^ 4) /
        (3 + s * (chZeta Z)⁻¹ ^ 2) ^ 2) atTop (𝓝 1) := by
    rw [← div_self (by norm_num : (9 : ℝ) ≠ 0)]
    exact hnum.div hden (by norm_num)
  refine hq.congr' ?_
  filter_upwards [tendsto_chZeta_atTop.eventually_gt_atTop (max 1 |s|)] with Z hZ
  have hζ_pos : 0 < chZeta Z := lt_of_lt_of_le (by positivity) hZ.le
  have h1 : 1 < chZeta Z := lt_of_le_of_lt (le_max_left 1 |s|) hZ
  have hs : |s| < chZeta Z := lt_of_le_of_lt (le_max_right 1 |s|) hZ
  have h3s : 3 * (chZeta Z) ^ 2 + s ≠ 0 := by
    have hsq : |s| < (chZeta Z) ^ 2 := by nlinarith [abs_nonneg s]
    linarith [neg_le_abs s, le_abs_self s]
  have hden' : 3 + s * (chZeta Z)⁻¹ ^ 2 ≠ 0 := by
    intro h0; apply h3s
    calc
      3 * (chZeta Z) ^ 2 + s = (3 + s * (chZeta Z)⁻¹ ^ 2) * (chZeta Z) ^ 2 := by
        field_simp [hζ_pos.ne']
      _ = 0 := by rw [h0, zero_mul]
  rw [chAlgP0_apply]; dsimp only [chAlgP4_gen]
  generalize chZeta Z = ζ at hζ_pos h3s hden' ⊢
  field_simp [hζ_pos.ne', h3s, hden']

/-- Ramp asymptotics $P_{+4}(Z) / P_0(Z) \to 1$ as $Z \to \infty$ (line 980). -/
theorem tendsto_chAlgP4Pos_div_chAlgP0_atTop :
    Tendsto (fun Z ↦ chAlgP4Pos Z / chAlgP0 Z) atTop (𝓝 1) := by
  simpa only [chAlgP4Pos_eq] using tendsto_chAlgP4_gen_div_chAlgP0_atTop (-1)

/-- Ramp asymptotics $P_{-4}(Z) / P_0(Z) \to 1$ as $Z \to \infty$ (line 980). -/
theorem tendsto_chAlgP4Neg_div_chAlgP0_atTop :
    Tendsto (fun Z ↦ chAlgP4Neg Z / chAlgP0 Z) atTop (𝓝 1) := by
  simpa only [chAlgP4Neg_eq] using tendsto_chAlgP4_gen_div_chAlgP0_atTop 1

private lemma tendsto_chAlgP6_gen_div_chAlgP0_atTop (s : ℝ) :
    Tendsto (fun Z ↦
      ((243 * (chZeta Z) ^ 10 + 891 * s * (chZeta Z) ^ 8 + 1350 * (chZeta Z) ^ 6 +
          990 * s * (chZeta Z) ^ 4 + 315 * (chZeta Z) ^ 2 + 35 * s) /
        (3 * chZeta Z * (9 * (chZeta Z) ^ 4 + 12 * s * (chZeta Z) ^ 2 + 5) ^ 2)) /
        chAlgP0 Z) atTop (𝓝 1) := by
  have hnum : Tendsto (fun Z ↦
      243 + 891 * s * (chZeta Z)⁻¹ ^ 2 + 1350 * (chZeta Z)⁻¹ ^ 4 +
        990 * s * (chZeta Z)⁻¹ ^ 6 + 315 * (chZeta Z)⁻¹ ^ 8 + 35 * s * (chZeta Z)⁻¹ ^ 10)
      atTop (𝓝 243) := by
    simpa using (((((tendsto_const_nhds (x := (243 : ℝ))).add
      ((tendsto_inv_pow_chZeta_zero 2 (by norm_num)).const_mul (891 * s))).add
        ((tendsto_inv_pow_chZeta_zero 4 (by norm_num)).const_mul 1350)).add
          ((tendsto_inv_pow_chZeta_zero 6 (by norm_num)).const_mul (990 * s))).add
            ((tendsto_inv_pow_chZeta_zero 8 (by norm_num)).const_mul 315)).add
              ((tendsto_inv_pow_chZeta_zero 10 (by norm_num)).const_mul (35 * s))
  have hden : Tendsto (fun Z ↦
      3 * (9 + 12 * s * (chZeta Z)⁻¹ ^ 2 + 5 * (chZeta Z)⁻¹ ^ 4) ^ 2) atTop (𝓝 243) := by
    have h0 : Tendsto (fun Z ↦
        3 * (9 + 12 * s * (chZeta Z)⁻¹ ^ 2 + 5 * (chZeta Z)⁻¹ ^ 4) ^ 2)
        atTop (𝓝 (3 * (9 + 12 * s * 0 + 5 * 0) ^ 2)) :=
      ((((tendsto_const_nhds (x := (9 : ℝ))).add
        ((tendsto_inv_pow_chZeta_zero 2 (by norm_num)).const_mul (12 * s))).add
          ((tendsto_inv_pow_chZeta_zero 4 (by norm_num)).const_mul 5)).pow 2).const_mul 3
    simpa [show (3 : ℝ) * 9 ^ 2 = 243 by norm_num] using h0
  have hq : Tendsto (fun Z ↦
      (243 + 891 * s * (chZeta Z)⁻¹ ^ 2 + 1350 * (chZeta Z)⁻¹ ^ 4 +
          990 * s * (chZeta Z)⁻¹ ^ 6 + 315 * (chZeta Z)⁻¹ ^ 8 + 35 * s * (chZeta Z)⁻¹ ^ 10) /
        (3 * (9 + 12 * s * (chZeta Z)⁻¹ ^ 2 + 5 * (chZeta Z)⁻¹ ^ 4) ^ 2)) atTop (𝓝 1) := by
    rw [← div_self (by norm_num : (243 : ℝ) ≠ 0)]
    exact hnum.div hden (by norm_num)
  refine hq.congr' ?_
  filter_upwards [tendsto_chZeta_atTop.eventually_gt_atTop (max 2 (2 * |s|))] with Z hZ
  have hζ_pos : 0 < chZeta Z := lt_of_lt_of_le (by positivity) hZ.le
  have h2 : 2 < chZeta Z := lt_of_le_of_lt (le_max_left 2 (2 * |s|)) hZ
  have hs : 2 * |s| < chZeta Z := lt_of_le_of_lt (le_max_right 2 (2 * |s|)) hZ
  have hB : 9 * (chZeta Z) ^ 4 + 12 * s * (chZeta Z) ^ 2 + 5 ≠ 0 := by
    have h1 : 12 * |s| ≤ 6 * (chZeta Z) := by linarith
    have h2' : 6 * (chZeta Z) ≤ 3 * (chZeta Z) ^ 2 := by nlinarith
    nlinarith [neg_le_abs s, le_abs_self s, sq_nonneg (chZeta Z)]
  have hB' : 9 + 12 * s * (chZeta Z)⁻¹ ^ 2 + 5 * (chZeta Z)⁻¹ ^ 4 ≠ 0 := by
    intro h0; apply hB
    calc
      9 * (chZeta Z) ^ 4 + 12 * s * (chZeta Z) ^ 2 + 5 =
          (9 + 12 * s * (chZeta Z)⁻¹ ^ 2 + 5 * (chZeta Z)⁻¹ ^ 4) * (chZeta Z) ^ 4 := by
        field_simp [hζ_pos.ne']
      _ = 0 := by rw [h0, zero_mul]
  rw [chAlgP0_apply]; generalize chZeta Z = ζ at hζ_pos hB hB' ⊢
  field_simp [hζ_pos.ne', hB, hB']

/-- Ramp asymptotics $P_{+6}(Z) / P_0(Z) \to 1$ as $Z \to \infty$ (line 980). -/
theorem tendsto_chAlgP6Pos_div_chAlgP0_atTop :
    Tendsto (fun Z ↦ chAlgP6Pos Z / chAlgP0 Z) atTop (𝓝 1) := by
  have heq : (fun Z ↦ chAlgP6Pos Z / chAlgP0 Z) = fun Z ↦
      ((243 * (chZeta Z) ^ 10 + 891 * (-1) * (chZeta Z) ^ 8 + 1350 * (chZeta Z) ^ 6 +
          990 * (-1) * (chZeta Z) ^ 4 + 315 * (chZeta Z) ^ 2 + 35 * (-1)) /
        (3 * chZeta Z * (9 * (chZeta Z) ^ 4 + 12 * (-1) * (chZeta Z) ^ 2 + 5) ^ 2)) /
        chAlgP0 Z := by
    ext Z; rw [chAlgP6Pos_apply]; ring
  rw [heq]; exact tendsto_chAlgP6_gen_div_chAlgP0_atTop (-1)

/-- Ramp asymptotics $P_{-6}(Z) / P_0(Z) \to 1$ as $Z \to \infty$ (line 980). -/
theorem tendsto_chAlgP6Neg_div_chAlgP0_atTop :
    Tendsto (fun Z ↦ chAlgP6Neg Z / chAlgP0 Z) atTop (𝓝 1) := by
  have heq : (fun Z ↦ chAlgP6Neg Z / chAlgP0 Z) = fun Z ↦
      ((243 * (chZeta Z) ^ 10 + 891 * 1 * (chZeta Z) ^ 8 + 1350 * (chZeta Z) ^ 6 +
          990 * 1 * (chZeta Z) ^ 4 + 315 * (chZeta Z) ^ 2 + 35 * 1) /
        (3 * chZeta Z * (9 * (chZeta Z) ^ 4 + 12 * 1 * (chZeta Z) ^ 2 + 5) ^ 2)) /
        chAlgP0 Z := by
    ext Z; rw [chAlgP6Neg_apply]; ring
  rw [heq]; exact tendsto_chAlgP6_gen_div_chAlgP0_atTop 1

end Papers.arxiv_2201_00265

end
