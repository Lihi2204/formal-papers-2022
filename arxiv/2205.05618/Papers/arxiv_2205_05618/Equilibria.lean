module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. K. K. Vamsi, C. Bishal Chhetri, D. Bhanu
   Prakash, Seshasainath Ch., D. Surabhi Pandey, "A Mathematical Modeling Study of COVID-19 With
   Reference to Immigration from Urban to Rural Population", arXiv:2205.05618,
   https://arxiv.org/abs/2205.05618. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05618.ReproductionNumber
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.RuleOfSigns

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp

/-!
# Endemic Equilibria, Classification, and Descartes' Rule of Signs

Formalization of the endemic equilibria `E₁`, Descartes' rule of signs analysis, and full
equilibrium classifications from Chapter 3 of Vamsi et al., *A Mathematical Modeling Study of
COVID-19 With Reference to Immigration from Urban to Rural Population* (`arXiv:2205.05618`).

## Main declarations

- **Fixed-`N` endemic equilibria & Descartes' rule**: `fixedNUrbanEndemicSu`,
  `fixedNUrbanEndemicIu`, `fixedNUrbanEndemicEu`, `endemicIrQuadCoeffs`, `endemicIrPolyFixedN`,
  `fixedNUrbanEndemicIr`, `fixedNUrbanEndemic`, `fixedNRuralEndemic`,
  `fixedNUrbanEndemicIr_root`, `seirFieldFixedN_fixedNUrbanEndemic`,
  `seirFieldFixedN_fixedNRuralEndemic`, `fixedN_equilibria_classification`,
  `endemicIrPolyFixedN_signVariations`, `endemicIrPolyFixedN_pos_roots_le_one`,
  `paperPrintedCubicPoly`, `paperPrintedCubicPoly_pos_roots_le_two`.
- **Variable-`N` endemic equilibria & classification**: `urbanThresholdPop`, `endemicPopBalance`,
  `endemicPop`, `endemicEquilibrium`, `ruralEndemicEquilibrium`, `endemicPop_mem_Ioo`,
  `seirField_endemicEquilibrium`, `seirField_ruralEndemicEquilibrium`,
  `seirField_equilibria_classification`.
- **Chapter 3 endemic source discrepancies**: `erratum_chapter03_endemic_discrepancies`.

## Source correspondence & discrepancies

- `Chapters/chapter03.tex` (Chapter 3, lines 21–48).
- Source discrepancies: printed `I_{u1}^*` (`chapter03.tex:30`) has `+` instead of `-`, an extra
  factor `N` in the numerator, and omits `(\gamma + \mu_c)(k + m + \mu_c)` in the denominator;
  printed `S_{r1}^*` (`chapter03.tex:33`) has `-\mu_c` instead of `+\mu_c`; printed `R_{r1}^*`
  (`chapter03.tex:38`) is inverted; and the printed cubic (`chapter03.tex:36-37`) omits
  `(k + \mu_c)` and fails to vanish at the true equilibrium, whereas the exact fixed-`N` equation
  for `I_{r1}^*` is quadratic (`endemicIrPolyFixedN`, admitting at most one positive root) and
  the full variable-`N` model admits a unique `I_u > 0` equilibrium iff `R0u params > 1`.
-/

public section

namespace Papers.arxiv_2205_05618

open Filter Function Matrix Polynomial Real Set

/-! ## 1. Fixed-Population Endemic Equilibria and Descartes' Rule -/

section FixedNEndemic

/-- Fixed-`N` urban-active endemic susceptible urban coordinate
`S_{u1}^* = (γ + μc) * N * (k + m + μc) / (k * β)`. -/
noncomputable def fixedNUrbanEndemicSu (params : Params) (N : ℝ) : ℝ :=
  (params.γ + params.μc) * N * (params.k + params.m + params.μc) / (params.k * params.β)

/-- Fixed-`N` urban-active endemic infected urban coordinate
`I_{u1}^* = (b₁ * k * β - (μc + m) * (γ + μc) * N * (k + m + μc)) /
(β * (γ + μc) * (k + m + μc))`. -/
noncomputable def fixedNUrbanEndemicIu (params : Params) (N : ℝ) : ℝ :=
  (params.b₁ * params.k * params.β -
      (params.μc + params.m) * (params.γ + params.μc) * N * (params.k + params.m + params.μc)) /
    (params.β * (params.γ + params.μc) * (params.k + params.m + params.μc))

/-- Fixed-`N` urban-active endemic exposed urban coordinate `E_{u1}^* = (γ + μc) / k * I_{u1}^*`.
-/
noncomputable def fixedNUrbanEndemicEu (params : Params) (N : ℝ) : ℝ :=
  (params.γ + params.μc) / params.k * fixedNUrbanEndemicIu params N

/-- Quadratic coefficients `(A, B, C)` governing the fixed-`N` rural infected coordinate `I_r`
when `I_u > 0`: `A * X² + B * X + C = 0`. -/
noncomputable def endemicIrQuadCoeffs (params : Params) (N Su Eu : ℝ) : ℝ × ℝ × ℝ :=
  let a := (params.k + params.μc) * (params.γ + params.μc) * params.β / params.k
  let b := ((params.k + params.μc) * (params.γ + params.μc) * params.μc * N -
      params.k * (1 - params.p) * params.m * Eu * params.β -
      params.k * (1 - params.p) * params.m * Su * params.β) / params.k
  let c := -(1 - params.p) * params.m * Eu * N * params.μc
  (a, b, c)

/-- Quadratic polynomial `A X² + B X + C` for the fixed-`N` rural infected equilibrium value. -/
noncomputable def endemicIrPolyFixedN (params : Params) (N : ℝ) : ℝ[X] :=
  let (a, b, c) := endemicIrQuadCoeffs params N
    (fixedNUrbanEndemicSu params N) (fixedNUrbanEndemicEu params N)
  C a * X ^ 2 + C b * X + C c

/-- Canonical nonnegative root `(-B + √(B² - 4 A C)) / (2 A)` of `A I_r² + B I_r + C = 0`. -/
noncomputable def fixedNUrbanEndemicIr (params : Params) (N : ℝ) : ℝ :=
  let (a, b, c) := endemicIrQuadCoeffs params N
    (fixedNUrbanEndemicSu params N) (fixedNUrbanEndemicEu params N)
  (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)

/-- Fixed-`N` urban-active endemic equilibrium `E₁(N)` (`I_u > 0`) for
`seirFieldFixedN params N`. -/
noncomputable def fixedNUrbanEndemic (params : Params) (N : ℝ) :
    EuclideanSpace ℝ Compartment :=
  let su := fixedNUrbanEndemicSu params N
  let eu := fixedNUrbanEndemicEu params N
  let iu := fixedNUrbanEndemicIu params N
  let ir := fixedNUrbanEndemicIr params N
  let sr := (1 - params.p) * params.m * su / (params.β * ir / N + params.μc)
  let er := (params.γ + params.μc) * ir / params.k
  mkState su eu iu (params.γ * iu / params.μc)
    (params.p * params.m * (su + eu) / params.d₁) sr er ir (params.γ * ir / params.μc)

/-- Fixed-`N` rural-only endemic equilibrium (`I_u = 0`, `I_r > 0`) for `seirFieldFixedN params N`.
-/
noncomputable def fixedNRuralEndemic (params : Params) (N : ℝ) :
    EuclideanSpace ℝ Compartment :=
  let su := params.b₁ / (params.μc + params.m)
  let qr := params.p * params.b₁ * params.m / (params.d₁ * (params.μc + params.m))
  let sr := (params.γ + params.μc) * N * (params.k + params.μc) / (params.k * params.β)
  let ir := ((1 - params.p) * params.m * su - params.μc * sr) * params.k /
    ((params.γ + params.μc) * (params.k + params.μc))
  let er := (params.γ + params.μc) * ir / params.k
  mkState su 0 0 0 qr sr er ir (params.γ * ir / params.μc)

theorem fixedNUrbanEndemicSu_def (params : Params) (N : ℝ) :
    fixedNUrbanEndemicSu params N =
      (params.γ + params.μc) * N * (params.k + params.m + params.μc) /
        (params.k * params.β) := by rfl

theorem fixedNUrbanEndemicIu_def (params : Params) (N : ℝ) :
    fixedNUrbanEndemicIu params N =
      (params.b₁ * params.k * params.β -
          (params.μc + params.m) * (params.γ + params.μc) * N * (params.k + params.m + params.μc)) /
        (params.β * (params.γ + params.μc) * (params.k + params.m + params.μc)) := by rfl

theorem fixedNUrbanEndemicEu_def (params : Params) (N : ℝ) :
    fixedNUrbanEndemicEu params N =
      (params.γ + params.μc) / params.k * fixedNUrbanEndemicIu params N := by rfl

theorem endemicIrQuadCoeffs_def (params : Params) (N Su Eu : ℝ) :
    endemicIrQuadCoeffs params N Su Eu =
      ((params.k + params.μc) * (params.γ + params.μc) * params.β / params.k,
       ((params.k + params.μc) * (params.γ + params.μc) * params.μc * N -
          params.k * (1 - params.p) * params.m * Eu * params.β -
          params.k * (1 - params.p) * params.m * Su * params.β) / params.k,
       -(1 - params.p) * params.m * Eu * N * params.μc) := by rfl

theorem endemicIrPolyFixedN_def (params : Params) (N : ℝ) :
    endemicIrPolyFixedN params N =
      let (a, b, c) := endemicIrQuadCoeffs params N
        (fixedNUrbanEndemicSu params N) (fixedNUrbanEndemicEu params N)
      C a * X ^ 2 + C b * X + C c := by rfl

theorem fixedNUrbanEndemicIr_def (params : Params) (N : ℝ) :
    fixedNUrbanEndemicIr params N =
      let (a, b, c) := endemicIrQuadCoeffs params N
        (fixedNUrbanEndemicSu params N) (fixedNUrbanEndemicEu params N)
      (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) := by rfl

theorem fixedNUrbanEndemic_def (params : Params) (N : ℝ) :
    fixedNUrbanEndemic params N =
      let su := fixedNUrbanEndemicSu params N
      let eu := fixedNUrbanEndemicEu params N
      let iu := fixedNUrbanEndemicIu params N
      let ir := fixedNUrbanEndemicIr params N
      let sr := (1 - params.p) * params.m * su / (params.β * ir / N + params.μc)
      let er := (params.γ + params.μc) * ir / params.k
      mkState su eu iu (params.γ * iu / params.μc)
        (params.p * params.m * (su + eu) / params.d₁) sr er ir (params.γ * ir / params.μc) := by
  rfl

theorem fixedNRuralEndemic_def (params : Params) (N : ℝ) :
    fixedNRuralEndemic params N =
      let su := params.b₁ / (params.μc + params.m)
      let qr := params.p * params.b₁ * params.m / (params.d₁ * (params.μc + params.m))
      let sr := (params.γ + params.μc) * N * (params.k + params.μc) / (params.k * params.β)
      let ir := ((1 - params.p) * params.m * su - params.μc * sr) * params.k /
        ((params.γ + params.μc) * (params.k + params.μc))
      let er := (params.γ + params.μc) * ir / params.k
      mkState su 0 0 0 qr sr er ir (params.γ * ir / params.μc) := by rfl

private lemma endemicIrQuad_a_pos {params : Params} (hp : params.IsPos) (N Su Eu : ℝ) :
    0 < (endemicIrQuadCoeffs params N Su Eu).1 := by
  dsimp only [endemicIrQuadCoeffs]
  rcases hp with ⟨_, hβ, hμ, _, _, _, hk, hγ, _⟩; positivity

private lemma endemicIrQuad_c_nonpos {params : Params} (hp : params.IsPos) {N : ℝ}
    (hN : 0 < N) (hIu : 0 ≤ fixedNUrbanEndemicIu params N) :
    (endemicIrQuadCoeffs params N (fixedNUrbanEndemicSu params N)
      (fixedNUrbanEndemicEu params N)).2.2 ≤ 0 := by
  dsimp only [endemicIrQuadCoeffs, fixedNUrbanEndemicEu]
  have h1p := hp.isBiological.one_sub_p_nonneg
  rcases hp with ⟨_, _, hμ, hm, _, _, hk, hγ, _⟩
  have h0 : 0 ≤ (1 - params.p) * params.m *
      ((params.γ + params.μc) / params.k * fixedNUrbanEndemicIu params N) * N * params.μc := by
    positivity
  linarith

private lemma endemicIrQuad_pos_cond {params : Params} (hp : params.IsPos) {N : ℝ}
    (hN : 0 < N) (hIu : 0 < fixedNUrbanEndemicIu params N) :
    let q := endemicIrQuadCoeffs params N
      (fixedNUrbanEndemicSu params N) (fixedNUrbanEndemicEu params N)
    q.2.2 < 0 ∨ (q.2.2 = 0 ∧ 0 < q.2.1) := by
  dsimp only [endemicIrQuadCoeffs, fixedNUrbanEndemicEu]
  have h1p := hp.isBiological.one_sub_p_nonneg
  rcases hp with ⟨_, hβ, hμ, hm, _, _, hk, hγ, _⟩
  by_cases hpm : (1 - params.p) * params.m = 0
  · right
    refine ⟨by linear_combination -((params.γ + params.μc) / params.k *
        fixedNUrbanEndemicIu params N * N * params.μc) * hpm, ?_⟩
    have hb_eq : ((params.k + params.μc) * (params.γ + params.μc) * params.μc * N -
        params.k * (1 - params.p) * params.m *
          ((params.γ + params.μc) / params.k * fixedNUrbanEndemicIu params N) * params.β -
        params.k * (1 - params.p) * params.m * fixedNUrbanEndemicSu params N * params.β) /
          params.k =
        (params.k + params.μc) * (params.γ + params.μc) * params.μc * N / params.k := by
      field_simp [hk.ne']
      linear_combination -((params.γ + params.μc) * fixedNUrbanEndemicIu params N * params.β +
        params.k * fixedNUrbanEndemicSu params N * params.β) * hpm
    rw [hb_eq]; positivity
  · left
    have hpm_pos : 0 < (1 - params.p) * params.m :=
      lt_of_le_of_ne (mul_nonneg h1p hm) (Ne.symm hpm)
    have hpos : 0 < (1 - params.p) * params.m *
        ((params.γ + params.μc) / params.k * fixedNUrbanEndemicIu params N) * N * params.μc := by
      positivity
    linarith

private lemma eq_pos_root_of_quad_eq_zero {a b c x : ℝ} (ha : 0 < a)
    (hbc : c < 0 ∨ (c = 0 ∧ 0 < b)) (hx : 0 ≤ x) (hroot : a * x ^ 2 + b * x + c = 0) :
    x = (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) := by
  have hc : c ≤ 0 := hbc.elim le_of_lt fun h ↦ h.1.le
  have hdisc : 0 ≤ b ^ 2 - 4 * a * c := by nlinarith [sq_nonneg b]
  have hsq : (2 * a * x + b) ^ 2 = (Real.sqrt (b ^ 2 - 4 * a * c)) ^ 2 := by
    rw [Real.sq_sqrt hdisc]; linear_combination 4 * a * hroot
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · exact eq_div_of_mul_eq (by positivity) (by linarith)
  · have hstrict : 0 < b + Real.sqrt (b ^ 2 - 4 * a * c) := by
      rcases hbc with hc_lt | ⟨rfl, hb_pos⟩
      · have hlt : |b| < Real.sqrt (b ^ 2 - 4 * a * c) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
        linarith [neg_le_abs b]
      · rw [mul_zero, sub_zero, Real.sqrt_sq hb_pos.le]; linarith
    have h2ax : 0 ≤ 2 * a * x := by positivity
    linarith

private lemma rural_quad_iff {params : Params} (hk : params.k ≠ 0) {N : ℝ} (hN : N ≠ 0)
    {su eu ir : ℝ} (hden : params.β * ir / N + params.μc ≠ 0) :
    let (a, b, c) := endemicIrQuadCoeffs params N su eu
    let sr := (1 - params.p) * params.m * su / (params.β * ir / N + params.μc)
    let er := (params.γ + params.μc) * ir / params.k
    ((1 - params.p) * params.m * eu + params.β * sr * ir / N - params.k * er - params.μc * er = 0 ↔
      a * ir ^ 2 + b * ir + c = 0) := by
  dsimp only [endemicIrQuadCoeffs]
  have hden' : params.β * ir + N * params.μc ≠ 0 := fun h ↦ hden <| by
    field_simp [hN]; linear_combination h
  have hid :
      (1 - params.p) * params.m * eu +
        params.β * ((1 - params.p) * params.m * su / (params.β * ir / N + params.μc)) * ir / N -
        params.k * ((params.γ + params.μc) * ir / params.k) -
        params.μc * ((params.γ + params.μc) * ir / params.k) =
      -((params.k + params.μc) * (params.γ + params.μc) * params.β / params.k * ir ^ 2 +
          ((params.k + params.μc) * (params.γ + params.μc) * params.μc * N -
            params.k * (1 - params.p) * params.m * eu * params.β -
            params.k * (1 - params.p) * params.m * su * params.β) / params.k * ir +
          -(1 - params.p) * params.m * eu * N * params.μc) /
        ((params.β * ir / N + params.μc) * N) := by
    field_simp [hk, hN, hden, hden', mul_ne_zero hden hN]; ring
  rw [hid, div_eq_zero_iff, neg_eq_zero]
  have hden2 : (params.β * ir / N + params.μc) * N ≠ 0 := mul_ne_zero hden hN
  tauto

/-- `fixedNUrbanEndemicIr params N` solves the quadratic equation `A * r² + B * r + C = 0` and
is nonnegative whenever `params.IsPos`, `0 < N`, and `0 ≤ fixedNUrbanEndemicIu params N`. -/
theorem fixedNUrbanEndemicIr_root {params : Params} (hp : params.IsPos) {N : ℝ} (hN : 0 < N)
    (hIu : 0 ≤ fixedNUrbanEndemicIu params N) :
    let (a, b, c) := endemicIrQuadCoeffs params N
      (fixedNUrbanEndemicSu params N) (fixedNUrbanEndemicEu params N)
    0 ≤ fixedNUrbanEndemicIr params N ∧
      a * (fixedNUrbanEndemicIr params N) ^ 2 + b * fixedNUrbanEndemicIr params N + c = 0 := by
  have ha := endemicIrQuad_a_pos hp N
    (fixedNUrbanEndemicSu params N) (fixedNUrbanEndemicEu params N)
  have hc := endemicIrQuad_c_nonpos hp hN hIu
  dsimp only [fixedNUrbanEndemicIr]
  set q := endemicIrQuadCoeffs params N
    (fixedNUrbanEndemicSu params N) (fixedNUrbanEndemicEu params N)
  have hdisc : 0 ≤ q.2.1 ^ 2 - 4 * q.1 * q.2.2 := by
    nlinarith [sq_nonneg q.2.1, mul_nonneg ha.le (neg_nonneg.mpr hc)]
  have hsq : (Real.sqrt (q.2.1 ^ 2 - 4 * q.1 * q.2.2)) ^ 2 = q.2.1 ^ 2 - 4 * q.1 * q.2.2 :=
    Real.sq_sqrt hdisc
  have hle_sqrt : |q.2.1| ≤ Real.sqrt (q.2.1 ^ 2 - 4 * q.1 * q.2.2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg ha.le (neg_nonneg.mpr hc)])
  refine ⟨div_nonneg (by linarith [(abs_le.mp hle_sqrt).2]) (by positivity), ?_⟩
  calc q.1 * ((-q.2.1 + Real.sqrt (q.2.1 ^ 2 - 4 * q.1 * q.2.2)) / (2 * q.1)) ^ 2 +
        q.2.1 * ((-q.2.1 + Real.sqrt (q.2.1 ^ 2 - 4 * q.1 * q.2.2)) / (2 * q.1)) + q.2.2
      = ((Real.sqrt (q.2.1 ^ 2 - 4 * q.1 * q.2.2)) ^ 2 - (q.2.1 ^ 2 - 4 * q.1 * q.2.2)) /
          (4 * q.1) := by field_simp [ha.ne']; ring
    _ = 0 := by rw [hsq, sub_self, zero_div]

/-- `fixedNUrbanEndemic params N` is a nonnegative equilibrium of `seirFieldFixedN params N`
whenever `params.IsPos`, `0 < N`, and `0 ≤ fixedNUrbanEndemicIu params N`. -/
theorem seirFieldFixedN_fixedNUrbanEndemic {params : Params} (hp : params.IsPos) {N : ℝ}
    (hN : 0 < N) (hIu : 0 ≤ fixedNUrbanEndemicIu params N) :
    seirFieldFixedN params N (fixedNUrbanEndemic params N) = 0 ∧
      fixedNUrbanEndemic params N ∈ ODE.nonnegOrthant Compartment := by
  have h1p := hp.isBiological.one_sub_p_nonneg
  obtain ⟨hir_nn, hir_root⟩ := fixedNUrbanEndemicIr_root hp hN hIu
  rcases hp with ⟨hb₁, hβ, hμ, hm, hp0, hp1, hk, hγ, hd⟩
  have hden : params.β * fixedNUrbanEndemicIr params N / N + params.μc ≠ 0 := by positivity
  have hSu_nn : 0 ≤ fixedNUrbanEndemicSu params N := by
    dsimp [fixedNUrbanEndemicSu]; positivity
  have hEu_nn : 0 ≤ fixedNUrbanEndemicEu params N :=
    mul_nonneg (div_nonneg (by linarith) hk.le) hIu
  have hEr : (1 - params.p) * params.m * fixedNUrbanEndemicEu params N +
      params.β * ((1 - params.p) * params.m * fixedNUrbanEndemicSu params N /
        (params.β * fixedNUrbanEndemicIr params N / N + params.μc)) *
      fixedNUrbanEndemicIr params N / N -
      params.k * ((params.γ + params.μc) * fixedNUrbanEndemicIr params N / params.k) -
      params.μc * ((params.γ + params.μc) * fixedNUrbanEndemicIr params N / params.k) = 0 :=
    (rural_quad_iff hk.ne' hN.ne' hden).mpr hir_root
  refine ⟨?_, fun c ↦ ?_⟩
  · ext c; cases c
    · simp only [seirFieldFixedN_Su, fixedNUrbanEndemic, mkState_Su, mkState_Iu,
        fixedNUrbanEndemicSu, fixedNUrbanEndemicIu, PiLp.zero_apply]
      field_simp [hN.ne', hk.ne', hβ.ne', (by positivity : params.γ + params.μc ≠ 0),
        (by positivity : params.k + params.m + params.μc ≠ 0)]; ring
    · simp only [seirFieldFixedN_Eu, fixedNUrbanEndemic, mkState_Su, mkState_Eu, mkState_Iu,
        fixedNUrbanEndemicSu, fixedNUrbanEndemicEu, PiLp.zero_apply]
      field_simp [hN.ne', hk.ne', hβ.ne']; ring
    · simp only [seirFieldFixedN_Iu, fixedNUrbanEndemic, mkState_Eu, mkState_Iu,
        fixedNUrbanEndemicEu, PiLp.zero_apply]
      field_simp [hk.ne']; ring
    · simp only [seirFieldFixedN_Ru, fixedNUrbanEndemic, mkState_Iu, mkState_Ru, PiLp.zero_apply]
      field_simp [hμ.ne']; ring
    · simp only [seirFieldFixedN_Qr, fixedNUrbanEndemic, mkState_Su, mkState_Eu, mkState_Qr,
        PiLp.zero_apply]
      field_simp [hd.ne']; ring
    · simp only [seirFieldFixedN_Sr, fixedNUrbanEndemic, mkState_Su, mkState_Sr, mkState_Ir,
        PiLp.zero_apply]
      field_simp [hden]; ring
    · simpa only [seirFieldFixedN_Er, fixedNUrbanEndemic, mkState_Eu, mkState_Sr, mkState_Er,
        mkState_Ir, PiLp.zero_apply] using hEr
    · simp only [seirFieldFixedN_Ir, fixedNUrbanEndemic, mkState_Er, mkState_Ir, PiLp.zero_apply]
      field_simp [hk.ne']; ring
    · simp only [seirFieldFixedN_Rr, fixedNUrbanEndemic, mkState_Ir, mkState_Rr, PiLp.zero_apply]
      field_simp [hμ.ne']; ring
  · cases c <;> simp only [fixedNUrbanEndemic, mkState_Su, mkState_Eu, mkState_Iu, mkState_Ru,
      mkState_Qr, mkState_Sr, mkState_Er, mkState_Ir, mkState_Rr]
    · exact hSu_nn
    · exact hEu_nn
    · exact hIu
    · exact div_nonneg (mul_nonneg hγ.le hIu) hμ.le
    · exact div_nonneg (mul_nonneg (mul_nonneg hp0 hm) (add_nonneg hSu_nn hEu_nn)) hd.le
    · exact div_nonneg (mul_nonneg (mul_nonneg h1p hm) hSu_nn) (by positivity)
    · exact div_nonneg (mul_nonneg (by linarith) hir_nn) hk.le
    · exact hir_nn
    · exact div_nonneg (mul_nonneg hγ.le hir_nn) hμ.le

/-- `fixedNRuralEndemic params N` is a nonnegative equilibrium of `seirFieldFixedN params N`
whenever `params.IsPos`, `0 < N`, and
`(γ + μc) * N * (k + μc) / (k * β) ≤ (1 - p) * m * (b₁ / (μc + m)) / μc`. -/
theorem seirFieldFixedN_fixedNRuralEndemic {params : Params} (hp : params.IsPos) {N : ℝ}
    (hN : 0 < N)
    (hSr_le : (params.γ + params.μc) * N * (params.k + params.μc) / (params.k * params.β) ≤
      (1 - params.p) * params.m * (params.b₁ / (params.μc + params.m)) / params.μc) :
    seirFieldFixedN params N (fixedNRuralEndemic params N) = 0 ∧
      fixedNRuralEndemic params N ∈ ODE.nonnegOrthant Compartment := by
  have h1p := hp.isBiological.one_sub_p_nonneg
  rcases hp with ⟨hb₁, hβ, hμ, hm, hp0, hp1, hk, hγ, hd⟩
  have hIr_nn : 0 ≤ ((1 - params.p) * params.m * (params.b₁ / (params.μc + params.m)) -
      params.μc * ((params.γ + params.μc) * N * (params.k + params.μc) /
        (params.k * params.β))) * params.k /
      ((params.γ + params.μc) * (params.k + params.μc)) := by
    have hnum : 0 ≤ (1 - params.p) * params.m * (params.b₁ / (params.μc + params.m)) -
        params.μc * ((params.γ + params.μc) * N * (params.k + params.μc) /
          (params.k * params.β)) := by
      have := (le_div_iff₀' hμ).mp hSr_le; linarith
    positivity
  refine ⟨?_, fun c ↦ ?_⟩
  · ext c; cases c
    · simp only [seirFieldFixedN_Su, fixedNRuralEndemic, mkState_Su, mkState_Iu, PiLp.zero_apply]
      field_simp [(by positivity : params.μc + params.m ≠ 0)]; ring
    · simp [seirFieldFixedN_Eu, fixedNRuralEndemic]
    · simp [seirFieldFixedN_Iu, fixedNRuralEndemic]
    · simp [seirFieldFixedN_Ru, fixedNRuralEndemic]
    · simp only [seirFieldFixedN_Qr, fixedNRuralEndemic, mkState_Su, mkState_Eu, mkState_Qr,
        PiLp.zero_apply]
      field_simp [hd.ne', (by positivity : params.μc + params.m ≠ 0)]; ring
    · simp only [seirFieldFixedN_Sr, fixedNRuralEndemic, mkState_Su, mkState_Sr, mkState_Ir,
        PiLp.zero_apply]
      field_simp [hN.ne', hk.ne', (by positivity : params.γ + params.μc ≠ 0),
        (by positivity : params.k + params.μc ≠ 0), hβ.ne']; ring
    · simp only [seirFieldFixedN_Er, fixedNRuralEndemic, mkState_Eu, mkState_Sr, mkState_Er,
        mkState_Ir, PiLp.zero_apply]
      field_simp [hN.ne', hk.ne', (by positivity : params.γ + params.μc ≠ 0),
        (by positivity : params.k + params.μc ≠ 0), hβ.ne']; ring
    · simp only [seirFieldFixedN_Ir, fixedNRuralEndemic, mkState_Er, mkState_Ir, PiLp.zero_apply]
      field_simp [hk.ne']; ring
    · simp only [seirFieldFixedN_Rr, fixedNRuralEndemic, mkState_Ir, mkState_Rr, PiLp.zero_apply]
      field_simp [hμ.ne']; ring
  · cases c <;> simp only [fixedNRuralEndemic, mkState_Su, mkState_Eu, mkState_Iu, mkState_Ru,
      mkState_Qr, mkState_Sr, mkState_Er, mkState_Ir, mkState_Rr]
    · positivity
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · positivity
    · positivity
    · exact div_nonneg (mul_nonneg (by linarith) hIr_nn) hk.le
    · exact hIr_nn
    · exact div_nonneg (mul_nonneg hγ.le hIr_nn) hμ.le

/-- **Exact classification of nonnegative equilibria of `seirFieldFixedN params N`**:
any `x ∈ ODE.nonnegOrthant Compartment` with `seirFieldFixedN params N x = 0` (`0 < N`,
`params.IsPos`) is either `dfe params`, `fixedNRuralEndemic params N` (`Iu = 0, Ir > 0`), or
`fixedNUrbanEndemic params N` (`Iu > 0`). -/
theorem fixedN_equilibria_classification {params : Params} (hp : params.IsPos) {N : ℝ}
    (hN : 0 < N) {x : EuclideanSpace ℝ Compartment} (hx_nn : x ∈ ODE.nonnegOrthant Compartment)
    (hx_eq : seirFieldFixedN params N x = 0) :
    x = dfe params ∨
      (x .Iu = 0 ∧ 0 < x .Ir ∧ x = fixedNRuralEndemic params N) ∨
      (0 < x .Iu ∧ x = fixedNUrbanEndemic params N) := by
  have hp_pos := hp
  have hcoord (c : Compartment) : seirFieldFixedN params N x c = 0 := by
    simpa only [PiLp.zero_apply] using congrFun (congrArg WithLp.ofLp hx_eq) c
  rcases hp with ⟨hb₁, hβ, hμ, hm, hp0, hp1, hk, hγ, hd⟩
  have hRu : x .Ru = params.γ * x .Iu / params.μc := by
    have h4 := hcoord .Ru; simp only [seirFieldFixedN_Ru] at h4
    exact eq_div_of_mul_eq hμ.ne' (by linarith)
  have hRr : x .Rr = params.γ * x .Ir / params.μc := by
    have h9 := hcoord .Rr; simp only [seirFieldFixedN_Rr] at h9
    exact eq_div_of_mul_eq hμ.ne' (by linarith)
  have hEu : x .Eu = (params.γ + params.μc) * x .Iu / params.k := by
    have h3 := hcoord .Iu; simp only [seirFieldFixedN_Iu] at h3
    exact eq_div_of_mul_eq hk.ne' (by linarith)
  have hEr : x .Er = (params.γ + params.μc) * x .Ir / params.k := by
    have h8 := hcoord .Ir; simp only [seirFieldFixedN_Ir] at h8
    exact eq_div_of_mul_eq hk.ne' (by linarith)
  have hQr : x .Qr = params.p * params.m * (x .Su + x .Eu) / params.d₁ := by
    have h5 := hcoord .Qr; simp only [seirFieldFixedN_Qr] at h5
    exact eq_div_of_mul_eq hd.ne' (by linarith)
  rcases eq_or_lt_of_le (hx_nn .Iu) with hIu0 | hIu_pos
  · rcases eq_or_lt_of_le (hx_nn .Ir) with hIr0 | hIr_pos
    · exact Or.inl (eq_dfe_of_seirFieldFixedN_eq_zero hk hμ hd hm N hx_eq hIu0.symm hIr0.symm)
    · right; left; refine ⟨hIu0.symm, hIr_pos, ?_⟩
      have hEu0 : x .Eu = 0 := by rw [hEu, ← hIu0, mul_zero, zero_div]
      have hRu0 : x .Ru = 0 := by rw [hRu, ← hIu0, mul_zero, zero_div]
      have hSu : x .Su = params.b₁ / (params.μc + params.m) := by
        have h1 := hcoord .Su
        simp only [seirFieldFixedN_Su, ← hIu0, mul_zero, zero_div, sub_zero] at h1
        exact eq_div_of_mul_eq (by positivity) (by linarith)
      have hQr' : x .Qr =
          params.p * params.b₁ * params.m / (params.d₁ * (params.μc + params.m)) := by
        rw [hQr, hEu0, add_zero, hSu]
        field_simp [hd.ne', (by positivity : params.μc + params.m ≠ 0)]
      have hSr : x .Sr =
          (params.γ + params.μc) * N * (params.k + params.μc) / (params.k * params.β) := by
        have h7 := hcoord .Er
        simp only [seirFieldFixedN_Er, hEu0, mul_zero, zero_add, hEr] at h7
        have h7' : params.β * x .Sr * x .Ir / N =
            (params.k + params.μc) * ((params.γ + params.μc) * x .Ir / params.k) := by linarith
        have h7'' : (params.β * x .Sr / N -
            (params.γ + params.μc) * (params.k + params.μc) / params.k) * x .Ir = 0 := by
          linear_combination h7'
        have h7''' := (mul_eq_zero.mp h7'').resolve_right hIr_pos.ne'
        apply eq_div_of_mul_eq (mul_ne_zero hk.ne' hβ.ne')
        field_simp [hN.ne', hk.ne'] at h7'''; linarith
      have hIr_eq : x .Ir = ((1 - params.p) * params.m * (params.b₁ / (params.μc + params.m)) -
          params.μc * x .Sr) * params.k / ((params.γ + params.μc) * (params.k + params.μc)) := by
        have h6 := hcoord .Sr; simp only [seirFieldFixedN_Sr, hSu] at h6
        have h7 := hcoord .Er; simp only [seirFieldFixedN_Er, hEu0, mul_zero, zero_add, hEr] at h7
        have hadd : (1 - params.p) * params.m * (params.b₁ / (params.μc + params.m)) -
            params.μc * x .Sr -
            (params.k + params.μc) * ((params.γ + params.μc) * x .Ir / params.k) = 0 := by
          linear_combination h6 + h7
        apply eq_div_of_mul_eq (mul_ne_zero (by positivity) (by positivity))
        field_simp [hk.ne', (by positivity : params.μc + params.m ≠ 0)] at hadd ⊢; linarith
      ext c; cases c <;> simp [fixedNRuralEndemic, hSu, hEu0, ← hIu0, hRu0, hQr', hSr, hEr,
        hIr_eq, hRr]
  · right; right; refine ⟨hIu_pos, ?_⟩
    have hSu : x .Su = fixedNUrbanEndemicSu params N := by
      have h2 := hcoord .Eu; simp only [seirFieldFixedN_Eu, hEu] at h2
      have h2' : (params.β * x .Su / N -
          (params.γ + params.μc) * (params.k + params.m + params.μc) / params.k) * x .Iu = 0 := by
        field_simp [hN.ne', hk.ne'] at h2 ⊢; linarith
      have h2'' := (mul_eq_zero.mp h2').resolve_right hIu_pos.ne'
      apply eq_div_of_mul_eq (mul_ne_zero hk.ne' hβ.ne')
      field_simp [hN.ne', hk.ne'] at h2''; linarith
    have hIu : x .Iu = fixedNUrbanEndemicIu params N := by
      have h1 := hcoord .Su; simp only [seirFieldFixedN_Su, hSu, fixedNUrbanEndemicSu] at h1
      apply eq_div_of_mul_eq (mul_ne_zero (mul_ne_zero hβ.ne' (by positivity)) (by positivity))
      field_simp [hN.ne', hk.ne', hβ.ne'] at h1; linarith
    have hEu' : x .Eu = fixedNUrbanEndemicEu params N := by
      rw [hEu, hIu, fixedNUrbanEndemicEu]; ring
    have hden : params.β * x .Ir / N + params.μc ≠ 0 := by
      have := hx_nn .Ir; positivity
    have hSr : x .Sr =
        (1 - params.p) * params.m * x .Su / (params.β * x .Ir / N + params.μc) := by
      have h6 := hcoord .Sr; simp only [seirFieldFixedN_Sr] at h6
      exact eq_div_of_mul_eq hden (by linear_combination -h6)
    have hir_root :
        let (a, b, c) := endemicIrQuadCoeffs params N
          (fixedNUrbanEndemicSu params N) (fixedNUrbanEndemicEu params N)
        a * x .Ir ^ 2 + b * x .Ir + c = 0 := by
      rw [← hSu, ← hEu']
      refine (rural_quad_iff hk.ne' hN.ne' hden).mp ?_
      have h7 := hcoord .Er; simp only [seirFieldFixedN_Er, hSr, hEr] at h7; exact h7
    have hir_eq : x .Ir = fixedNUrbanEndemicIr params N :=
      eq_pos_root_of_quad_eq_zero
        (endemicIrQuad_a_pos hp_pos N
          (fixedNUrbanEndemicSu params N) (fixedNUrbanEndemicEu params N))
        (endemicIrQuad_pos_cond hp_pos hN (hIu ▸ hIu_pos))
        (hx_nn .Ir) hir_root
    ext c; cases c <;>
      simp [fixedNUrbanEndemic, hSu, hEu', hIu, hRu, hQr, hSr, hir_eq, hEr, hRr]

/-- `endemicIrPolyFixedN` has at most `1` sign variation when `params.IsPos`, `0 < N`, and
`0 < fixedNUrbanEndemicIu params N`. -/
theorem endemicIrPolyFixedN_signVariations {params : Params} (hp : params.IsPos) {N : ℝ}
    (hN : 0 < N) (hIu : 0 < fixedNUrbanEndemicIu params N) :
    (endemicIrPolyFixedN params N).signVariations ≤ 1 := by
  have ha := endemicIrQuad_a_pos hp N
    (fixedNUrbanEndemicSu params N) (fixedNUrbanEndemicEu params N)
  have hc := endemicIrQuad_c_nonpos hp hN hIu.le
  dsimp only [endemicIrPolyFixedN]
  set q := endemicIrQuadCoeffs params N
    (fixedNUrbanEndemicSu params N) (fixedNUrbanEndemicEu params N)
  have hdeg2 : (C q.1 * X ^ 2 + C q.2.1 * X + C q.2.2).coeff 2 = q.1 := by simp
  have hP0 : C q.1 * X ^ 2 + C q.2.1 * X + C q.2.2 ≠ 0 := fun h ↦ by
    have := congrArg (fun p : ℝ[X] ↦ p.coeff 2) h; rw [hdeg2, coeff_zero] at this; exact ha.ne' this
  have hnd : (C q.1 * X ^ 2 + C q.2.1 * X + C q.2.2).natDegree = 2 := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rw [hdeg2]; exact ha.ne')
    compute_degree!
  have hcl : (C q.1 * X ^ 2 + C q.2.1 * X + C q.2.2).coeffList = [q.1, q.2.1, q.2.2] := by
    rw [coeffList_of_ne_zero hP0, hnd]; simp [List.range_succ]
  rw [Polynomial.signVariations, hcl, List.signVariations]
  rcases lt_trichotomy q.2.1 0 with hb | hb | hb <;>
    rcases lt_or_eq_of_le hc with hc | hc <;>
    simp [ha, hb, hc, List.destutter]

/-- By Descartes' rule of signs (`Polynomial.roots_countP_pos_le_signVariations`), the true
fixed-`N` rural infected polynomial `endemicIrPolyFixedN params N` has at most `1` positive root. -/
theorem endemicIrPolyFixedN_pos_roots_le_one {params : Params} (hp : params.IsPos) {N : ℝ}
    (hN : 0 < N) (hIu : 0 < fixedNUrbanEndemicIu params N) :
    (endemicIrPolyFixedN params N).roots.countP (0 < ·) ≤ 1 :=
  (endemicIrPolyFixedN params N).roots_countP_pos_le_signVariations.trans
    (endemicIrPolyFixedN_signVariations hp hN hIu)

/-- The cubic polynomial in `I_{r1}^*` printed in `chapter03.tex:36-37`. -/
noncomputable def paperPrintedCubicPoly (params : Params) (N Su Eu : ℝ) : ℝ[X] :=
  C ((params.γ + params.μc) / params.k * N * params.β ^ 2) * X ^ 3 +
    C (-(N * params.β * ((params.k * (1 - params.p) * params.m * Eu * params.β +
      params.μc * (params.γ + params.μc) * N) / params.k))) * X ^ 2 +
    C (-((1 - params.p) * params.μc * params.m * Eu * N ^ 2 * params.β)) * X +
    C ((1 - params.p) * params.m * Su)

theorem paperPrintedCubicPoly_def (params : Params) (N Su Eu : ℝ) :
    paperPrintedCubicPoly params N Su Eu =
      C ((params.γ + params.μc) / params.k * N * params.β ^ 2) * X ^ 3 +
        C (-(N * params.β * ((params.k * (1 - params.p) * params.m * Eu * params.β +
          params.μc * (params.γ + params.μc) * N) / params.k))) * X ^ 2 +
        C (-((1 - params.p) * params.μc * params.m * Eu * N ^ 2 * params.β)) * X +
        C ((1 - params.p) * params.m * Su) := by rfl

/-- By Descartes' rule of signs, the cubic polynomial printed in `chapter03.tex:36-37` has at
most `2` positive roots whenever `0 < N`, `0 < Su`, `0 < Eu`, `params.IsPos`, `params.p < 1`,
and `0 < params.m`. -/
theorem paperPrintedCubicPoly_pos_roots_le_two {params : Params} (hp : params.IsPos) {N Su Eu : ℝ}
    (hN : 0 < N) (hSu : 0 < Su) (hEu : 0 < Eu) (hp1 : params.p < 1) (hm : 0 < params.m) :
    (paperPrintedCubicPoly params N Su Eu).roots.countP (0 < ·) ≤ 2 := by
  refine (paperPrintedCubicPoly params N Su Eu).roots_countP_pos_le_signVariations.trans ?_
  dsimp only [paperPrintedCubicPoly]
  have h1p : 0 < 1 - params.p := sub_pos.mpr hp1
  rcases hp with ⟨_, hβ, hμ, _, _, _, hk, hγ, _⟩
  set c3 := (params.γ + params.μc) / params.k * N * params.β ^ 2
  set c2 := -(N * params.β * ((params.k * (1 - params.p) * params.m * Eu * params.β +
    params.μc * (params.γ + params.μc) * N) / params.k))
  set c1 := -((1 - params.p) * params.μc * params.m * Eu * N ^ 2 * params.β)
  set c0 := (1 - params.p) * params.m * Su
  have hc3 : 0 < c3 := by positivity
  have hc2 : c2 < 0 := by
    dsimp [c2]
    have : 0 < N * params.β * ((params.k * (1 - params.p) * params.m * Eu * params.β +
      params.μc * (params.γ + params.μc) * N) / params.k) := by positivity
    linarith
  have hc1 : c1 < 0 := by
    dsimp [c1]
    have : 0 < (1 - params.p) * params.μc * params.m * Eu * N ^ 2 * params.β := by positivity
    linarith
  have hc0 : 0 < c0 := by positivity
  have h3 : (C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0).coeff 3 = c3 := by simp
  have hP0 : C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0 ≠ 0 := fun h ↦ by
    have := congrArg (fun p : ℝ[X] ↦ p.coeff 3) h; rw [h3, coeff_zero] at this; exact hc3.ne' this
  have hnd : (C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0).natDegree = 3 := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rw [h3]; exact hc3.ne')
    compute_degree!
  have hcl : (C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0).coeffList = [c3, c2, c1, c0] := by
    rw [coeffList_of_ne_zero hP0, hnd]; simp [List.range_succ]
  rw [Polynomial.signVariations, hcl, List.signVariations]
  simp [hc3, hc2, hc1, hc0, List.destutter]

end FixedNEndemic

/-! ## 2. Exact Variable-Population Endemic Equilibria and Classification -/

section VariableNEndemic

/-- Critical total population `N_u = b₁ * k * β / ((μc + m) * (γ + μc) * (k + m + μc))` at
which `fixedNUrbanEndemicIu params N = 0` (`N_u = totalPop (dfe params) * R0u params`). -/
noncomputable def urbanThresholdPop (params : Params) : ℝ :=
  params.b₁ * params.k * params.β /
    ((params.μc + params.m) * (params.γ + params.μc) * (params.k + params.m + params.μc))

/-- Affine total-population balance residual `b₁ - μc * N - (d₁ - μc) * Q_r(N)` for an `I_u > 0`
equilibrium at total population `N`. -/
noncomputable def endemicPopBalance (params : Params) (N : ℝ) : ℝ :=
  params.b₁ - params.μc * N -
    (params.d₁ - params.μc) * (params.p * params.m *
      (fixedNUrbanEndemicSu params N + fixedNUrbanEndemicEu params N) / params.d₁)

/-- Exact total population `N^*` of the unique variable-`N` urban-active (`I_u > 0`) endemic
equilibrium (`endemicPopBalance params (endemicPop params) = 0`). -/
noncomputable def endemicPop (params : Params) : ℝ :=
  let num := params.b₁ * (params.d₁ * (params.k + params.m + params.μc) -
    (params.d₁ - params.μc) * params.p * params.m)
  let den := params.d₁ * (params.k + params.m + params.μc) *
    (params.μc + (params.d₁ - params.μc) * params.p * params.m * (params.γ + params.μc) /
      (params.d₁ * params.β))
  num / den

/-- Variable-`N` urban-active endemic equilibrium
`E₁ = fixedNUrbanEndemic params (endemicPop params)`. -/
noncomputable def endemicEquilibrium (params : Params) : EuclideanSpace ℝ Compartment :=
  fixedNUrbanEndemic params (endemicPop params)

/-- Variable-`N` rural-only endemic equilibrium
`fixedNRuralEndemic params (totalPop (dfe params))`. -/
noncomputable def ruralEndemicEquilibrium (params : Params) : EuclideanSpace ℝ Compartment :=
  fixedNRuralEndemic params (totalPop (dfe params))

theorem urbanThresholdPop_def (params : Params) :
    urbanThresholdPop params = params.b₁ * params.k * params.β /
      ((params.μc + params.m) * (params.γ + params.μc) *
        (params.k + params.m + params.μc)) := by rfl

theorem endemicPopBalance_def (params : Params) (N : ℝ) :
    endemicPopBalance params N = params.b₁ - params.μc * N -
      (params.d₁ - params.μc) * (params.p * params.m *
        (fixedNUrbanEndemicSu params N + fixedNUrbanEndemicEu params N) / params.d₁) := by rfl

theorem endemicPop_def (params : Params) :
    endemicPop params =
      (params.b₁ * (params.d₁ * (params.k + params.m + params.μc) -
        (params.d₁ - params.μc) * params.p * params.m)) /
      (params.d₁ * (params.k + params.m + params.μc) *
        (params.μc + (params.d₁ - params.μc) * params.p * params.m * (params.γ + params.μc) /
          (params.d₁ * params.β))) := by rfl

theorem endemicEquilibrium_def (params : Params) :
    endemicEquilibrium params = fixedNUrbanEndemic params (endemicPop params) := by rfl

theorem ruralEndemicEquilibrium_def (params : Params) :
    ruralEndemicEquilibrium params = fixedNRuralEndemic params (totalPop (dfe params)) := by rfl

private lemma urbanThresholdPop_eq_totalPop_dfe_mul_R0u {params : Params} (hp : params.IsPos) :
    urbanThresholdPop params = totalPop (dfe params) * R0u params := by
  have hp_bio := hp.isBiological
  have hb₁ := hp.1.ne'; have hβ := hp.2.1.ne'; have hμ := hp.2.2.1.ne'
  have hk := hp.2.2.2.2.2.2.1.ne'; have hγ := hp.2.2.2.2.2.2.2.1.ne'
  have hd := hp.2.2.2.2.2.2.2.2.ne'
  have hmm : params.μc + params.m ≠ 0 := (add_pos_of_pos_of_nonneg hp.2.2.1 hp.2.2.2.1).ne'
  have h1p := hp_bio.one_sub_p_nonneg
  have hden : params.d₁ * params.μc + params.p * params.m * params.μc +
      (1 - params.p) * params.m * params.d₁ ≠ 0 := by
    have : 0 ≤ params.p * params.m * params.μc :=
      mul_nonneg (mul_nonneg hp.2.2.2.2.1 hp.2.2.2.1) hp.2.2.1.le
    have : 0 ≤ (1 - params.p) * params.m * params.d₁ :=
      mul_nonneg (mul_nonneg h1p hp.2.2.2.1) hp.2.2.2.2.2.2.2.2.le
    have : 0 < params.d₁ * params.μc := mul_pos hp.2.2.2.2.2.2.2.2 hp.2.2.1
    linarith
  rw [urbanThresholdPop, totalPop_dfe hp_bio, R0u_eq_explicit hp_bio hp.1]
  have ha : params.k + params.m + params.μc ≠ 0 := by
    have := hp.2.2.2.2.2.2.1; have := hp.2.2.2.1; have := hp.2.2.1; positivity
  have hc : params.γ + params.μc ≠ 0 := by
    have := hp.2.2.2.2.2.2.2.1; have := hp.2.2.1; positivity
  have hden2 : params.μc * (params.d₁ + params.m * params.p) +
      params.m * params.d₁ * (1 - params.p) ≠ 0 := fun h ↦
    hden (by linear_combination h)
  field_simp [hb₁, hβ, hμ, hk, hγ, hd, hmm, hden, hden2, ha, hc]

private lemma fixedNUrbanEndemicSu_add_Eu {params : Params} (hp : params.IsPos) (N : ℝ) :
    fixedNUrbanEndemicSu params N + fixedNUrbanEndemicEu params N =
      params.b₁ / (params.k + params.m + params.μc) +
        (params.γ + params.μc) / params.β * N := by
  rcases hp with ⟨_, hβ, hμ, hm, _, _, hk, hγ, _⟩
  have ha : params.k + params.m + params.μc ≠ 0 := by positivity
  have hc : params.γ + params.μc ≠ 0 := by positivity
  dsimp only [fixedNUrbanEndemicSu, fixedNUrbanEndemicEu, fixedNUrbanEndemicIu]
  field_simp [hk.ne', hc, ha, hβ.ne']; ring

private lemma endemicPopBalance_affine {params : Params} (hp : params.IsPos) (N : ℝ) :
    endemicPopBalance params N =
      params.b₁ * (params.d₁ * (params.k + params.m + params.μc) -
        (params.d₁ - params.μc) * params.p * params.m) /
        (params.d₁ * (params.k + params.m + params.μc)) -
      (params.μc + (params.d₁ - params.μc) * params.p * params.m * (params.γ + params.μc) /
        (params.d₁ * params.β)) * N := by
  have hd := hp.2.2.2.2.2.2.2.2.ne'; have hβ := hp.2.1.ne'
  have ha : params.k + params.m + params.μc ≠ 0 := by
    have := hp.2.2.2.2.2.2.1; have := hp.2.2.2.1; have := hp.2.2.1; positivity
  dsimp only [endemicPopBalance]
  rw [fixedNUrbanEndemicSu_add_Eu hp N]
  field_simp [hd, hβ, ha]; ring

private lemma endemicPopBalance_zero_pos {params : Params} (hp : params.IsPos) :
    0 < endemicPopBalance params 0 := by
  rw [endemicPopBalance_affine hp 0, mul_zero, sub_zero]
  rcases hp with ⟨hb₁, _, hμ, hm, hp0, hp1, hk, _, hd⟩
  have ha : 0 < params.k + params.m + params.μc := by positivity
  have h1 : (params.d₁ - params.μc) * params.p * params.m ≤ params.d₁ * params.m := by
    by_cases hdm0 : 0 ≤ params.d₁ - params.μc
    · have hdm : params.d₁ - params.μc ≤ params.d₁ := by linarith
      have hpm : params.p * params.m ≤ params.m := by nlinarith
      nlinarith
    · have hnonpos : (params.d₁ - params.μc) * params.p * params.m ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hdm0) hp0) hm
      have hdm_nn : 0 ≤ params.d₁ * params.m := mul_nonneg hd.le hm
      linarith
  have h2 : params.d₁ * params.m < params.d₁ * (params.k + params.m + params.μc) := by nlinarith
  exact div_pos (mul_pos hb₁ (by linarith)) (mul_pos hd ha)

private lemma endemicPopBalance_at_threshold {params : Params} (hp : params.IsPos) :
    endemicPopBalance params (urbanThresholdPop params) =
      params.μc * totalPop (dfe params) * (1 - R0u params) := by
  have hp_bio := hp.isBiological
  have hR_tot : params.μc * totalPop (dfe params) * R0u params =
      params.μc * params.b₁ * params.k * params.β /
        ((params.μc + params.m) * (params.γ + params.μc) * (params.k + params.m + params.μc)) := by
    rw [mul_assoc, ← urbanThresholdPop_eq_totalPop_dfe_mul_R0u hp, urbanThresholdPop]; ring
  rw [mul_sub, mul_one, hR_tot]
  have hb₁ := hp.1.ne'; have hβ := hp.2.1.ne'; have hμ := hp.2.2.1.ne'
  have hk := hp.2.2.2.2.2.2.1.ne'; have hγ := hp.2.2.2.2.2.2.2.1.ne'
  have hd := hp.2.2.2.2.2.2.2.2.ne'
  have hmm : params.μc + params.m ≠ 0 := (add_pos_of_pos_of_nonneg hp.2.2.1 hp.2.2.2.1).ne'
  have ha : params.k + params.m + params.μc ≠ 0 := by
    have := hp.2.2.2.2.2.2.1; have := hp.2.2.2.1; have := hp.2.2.1; positivity
  have hc : params.γ + params.μc ≠ 0 := by
    have := hp.2.2.2.2.2.2.2.1; have := hp.2.2.1; positivity
  rw [endemicPopBalance, fixedNUrbanEndemicSu_add_Eu hp, totalPop_dfe hp_bio, urbanThresholdPop]
  field_simp [hb₁, hβ, hμ, hk, hγ, hd, hmm, ha, hc]; ring

private lemma fixedNUrbanEndemicIu_pos_iff {params : Params} (hp : params.IsPos) {N : ℝ} :
    0 < fixedNUrbanEndemicIu params N ↔ N < urbanThresholdPop params := by
  have hβ := hp.2.1; have hμ := hp.2.2.1; have hm := hp.2.2.2.1
  have hk := hp.2.2.2.2.2.2.1; have hγ := hp.2.2.2.2.2.2.2.1
  have hden1 : 0 < params.β * (params.γ + params.μc) * (params.k + params.m + params.μc) := by
    positivity
  have hden2 : 0 < (params.μc + params.m) * (params.γ + params.μc) *
      (params.k + params.m + params.μc) := by positivity
  rw [fixedNUrbanEndemicIu, urbanThresholdPop, div_pos_iff_of_pos_right hden1, lt_div_iff₀ hden2]
  constructor <;> intro h <;> linarith

private lemma endemicPopBalance_pos_of_R0u_le_one {params : Params} (hp : params.IsPos)
    (hR : R0u params ≤ 1) {N : ℝ} (hN0 : 0 ≤ N) (hNlt : N < urbanThresholdPop params) :
    0 < endemicPopBalance params N := by
  have hNu_pos : 0 < urbanThresholdPop params :=
    (urbanThresholdPop_eq_totalPop_dfe_mul_R0u hp).symm ▸
      mul_pos (totalPop_dfe_pos hp.isBiological hp.1) (R0u_pos hp)
  have hf0 := endemicPopBalance_zero_pos hp
  have hfNu : 0 ≤ endemicPopBalance params (urbanThresholdPop params) := by
    rw [endemicPopBalance_at_threshold hp]
    exact mul_nonneg (mul_nonneg hp.2.2.1.le (totalPop_dfe_pos hp.isBiological hp.1).le)
      (sub_nonneg.mpr hR)
  have hlin : endemicPopBalance params N * urbanThresholdPop params =
      (urbanThresholdPop params - N) * endemicPopBalance params 0 +
        N * endemicPopBalance params (urbanThresholdPop params) := by
    rw [endemicPopBalance_affine hp N, endemicPopBalance_affine hp 0,
      endemicPopBalance_affine hp (urbanThresholdPop params)]
    ring
  have hprod : 0 < (urbanThresholdPop params - N) * endemicPopBalance params 0 +
      N * endemicPopBalance params (urbanThresholdPop params) :=
    add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hNlt) hf0) (mul_nonneg hN0 hfNu)
  exact pos_of_mul_pos_left (hlin.symm ▸ hprod) hNu_pos.le

private lemma endemicPop_slope_pos_of_R0u_gt_one {params : Params} (hp : params.IsPos)
    (hR : 1 < R0u params) :
    0 < params.μc + (params.d₁ - params.μc) * params.p * params.m * (params.γ + params.μc) /
      (params.d₁ * params.β) := by
  have hNu_pos : 0 < urbanThresholdPop params :=
    (urbanThresholdPop_eq_totalPop_dfe_mul_R0u hp).symm ▸
      mul_pos (totalPop_dfe_pos hp.isBiological hp.1) (R0u_pos hp)
  have hf0 := endemicPopBalance_zero_pos hp
  have hfNu : endemicPopBalance params (urbanThresholdPop params) < 0 := by
    rw [endemicPopBalance_at_threshold hp]
    exact mul_neg_of_pos_of_neg (mul_pos hp.2.2.1 (totalPop_dfe_pos hp.isBiological hp.1))
      (sub_neg.mpr hR)
  have hdiff : (params.μc + (params.d₁ - params.μc) * params.p * params.m * (params.γ + params.μc) /
      (params.d₁ * params.β)) * urbanThresholdPop params =
      endemicPopBalance params 0 - endemicPopBalance params (urbanThresholdPop params) := by
    rw [endemicPopBalance_affine hp 0, endemicPopBalance_affine hp (urbanThresholdPop params)]; ring
  exact pos_of_mul_pos_left (hdiff.symm ▸ sub_pos.mpr (hfNu.trans hf0)) hNu_pos.le

/-- When `params.IsPos` and `1 < R0u params`, `endemicPop params` lies strictly in
`(0, urbanThresholdPop params)` and is the unique zero of `endemicPopBalance params`. -/
theorem endemicPop_mem_Ioo {params : Params} (hp : params.IsPos) (hR : 1 < R0u params) :
    0 < endemicPop params ∧ endemicPop params < urbanThresholdPop params ∧
      endemicPopBalance params (endemicPop params) = 0 := by
  have hsl := endemicPop_slope_pos_of_R0u_gt_one hp hR
  have hd := hp.2.2.2.2.2.2.2.2
  have ha : 0 < params.k + params.m + params.μc := by
    have := hp.2.2.2.2.2.2.1; have := hp.2.2.2.1; have := hp.2.2.1; positivity
  have h0_eq : endemicPopBalance params 0 =
      params.b₁ * (params.d₁ * (params.k + params.m + params.μc) -
        (params.d₁ - params.μc) * params.p * params.m) /
        (params.d₁ * (params.k + params.m + params.μc)) := by
    rw [endemicPopBalance_affine hp 0, mul_zero, sub_zero]
  have hf0 := endemicPopBalance_zero_pos hp
  have heq : endemicPop params =
      endemicPopBalance params 0 / (params.μc + (params.d₁ - params.μc) * params.p * params.m *
        (params.γ + params.μc) / (params.d₁ * params.β)) := by
    rw [endemicPop, h0_eq]; field_simp [hd.ne', ha.ne', hsl.ne']
  have hpos : 0 < endemicPop params := by rw [heq]; exact div_pos hf0 hsl
  have hbal : endemicPopBalance params (endemicPop params) = 0 := by
    rw [endemicPopBalance_affine hp, heq, mul_div_cancel₀ _ hsl.ne', ← h0_eq, sub_self]
  have hfNu : endemicPopBalance params (urbanThresholdPop params) < 0 := by
    rw [endemicPopBalance_at_threshold hp]
    exact mul_neg_of_pos_of_neg (mul_pos hp.2.2.1 (totalPop_dfe_pos hp.isBiological hp.1))
      (sub_neg.mpr hR)
  have hlt : endemicPop params < urbanThresholdPop params := by
    have hdiff :
        (params.μc + (params.d₁ - params.μc) * params.p * params.m * (params.γ + params.μc) /
          (params.d₁ * params.β)) * (urbanThresholdPop params - endemicPop params) =
        endemicPopBalance params (endemicPop params) -
          endemicPopBalance params (urbanThresholdPop params) := by
      rw [endemicPopBalance_affine hp, endemicPopBalance_affine hp]; ring
    rw [hbal, zero_sub] at hdiff
    exact sub_pos.mp (pos_of_mul_pos_right (hdiff.symm ▸ neg_pos.mpr hfNu) hsl.le)
  exact ⟨hpos, hlt, hbal⟩

/-- When `params.IsPos` and `1 < R0u params`, `endemicEquilibrium params` has total population
`endemicPop params`, satisfies `seirField params (endemicEquilibrium params) = 0`, has `Iu > 0`,
and lies in `posFeasibleRegion params`. -/
theorem seirField_endemicEquilibrium {params : Params} (hp : params.IsPos) (hR : 1 < R0u params) :
    totalPop (endemicEquilibrium params) = endemicPop params ∧
      seirField params (endemicEquilibrium params) = 0 ∧
      0 < (endemicEquilibrium params) .Iu ∧
      endemicEquilibrium params ∈ posFeasibleRegion params := by
  obtain ⟨hN_pos, hN_lt, hbal⟩ := endemicPop_mem_Ioo hp hR
  have hIu : 0 < fixedNUrbanEndemicIu params (endemicPop params) :=
    (fixedNUrbanEndemicIu_pos_iff hp).mpr hN_lt
  obtain ⟨hfix_eq, hfix_nn⟩ := seirFieldFixedN_fixedNUrbanEndemic hp hN_pos hIu.le
  have hnn : ∀ c : Compartment, 0 ≤ (endemicEquilibrium params) c := hfix_nn
  have hsum : (∑ c : Compartment, seirFieldFixedN params (endemicPop params)
      (endemicEquilibrium params) c) = 0 := by
    change ∑ c : Compartment, seirFieldFixedN params (endemicPop params)
      (fixedNUrbanEndemic params (endemicPop params)) c = 0
    simp [hfix_eq]
  rw [sum_seirFieldFixedN] at hsum
  have hQr_eq : (endemicEquilibrium params) .Qr = params.p * params.m *
      (fixedNUrbanEndemicSu params (endemicPop params) +
        fixedNUrbanEndemicEu params (endemicPop params)) / params.d₁ := by
    simp [endemicEquilibrium, fixedNUrbanEndemic, mkState_Qr]
  have hpop : totalPop (endemicEquilibrium params) = endemicPop params := by
    have hdiff : params.μc * (totalPop (endemicEquilibrium params) - endemicPop params) = 0 := by
      have hb : endemicPopBalance params (endemicPop params) = 0 := hbal
      rw [endemicPopBalance, ← hQr_eq] at hb; linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hp.2.2.1.ne')
  have hfield : seirField params (endemicEquilibrium params) = 0 := by
    rw [seirField_def, hpop]; exact hfix_eq
  have hle_feas : totalPop (endemicEquilibrium params) ≤ params.b₁ / params.minDeathRate := by
    have h1 := mul_le_mul_of_nonneg_right params.minDeathRate_le_μc
      (by rw [totalPop_def, sum_compartment]; linarith [hnn .Su, hnn .Eu, hnn .Iu,
        hnn .Ru, hnn .Sr, hnn .Er, hnn .Ir, hnn .Rr] :
        0 ≤ totalPop (endemicEquilibrium params) - (endemicEquilibrium params) .Qr)
    have h2 := mul_le_mul_of_nonneg_right params.minDeathRate_le_d₁ (hnn .Qr)
    have hμd := hp.isBiological.minDeathRate_pos
    rw [le_div_iff₀ hμd]; linarith
  exact ⟨hpop, hfield, by simpa only [endemicEquilibrium, fixedNUrbanEndemic, mkState_Iu] using hIu,
    ⟨⟨hfix_nn, hle_feas⟩, mem_posPopRegion_iff.mpr (hpop ▸ hN_pos)⟩⟩

/-- When `params.IsPos` and `1 < R0r params`, `ruralEndemicEquilibrium params` has total population
`totalPop (dfe params)`, satisfies `seirField params (ruralEndemicEquilibrium params) = 0`, has
`Iu = 0` and `0 < Ir`, and lies in `posFeasibleRegion params`. -/
theorem seirField_ruralEndemicEquilibrium {params : Params} (hp : params.IsPos)
    (hR : 1 < R0r params) :
    totalPop (ruralEndemicEquilibrium params) = totalPop (dfe params) ∧
      seirField params (ruralEndemicEquilibrium params) = 0 ∧
      (ruralEndemicEquilibrium params) .Iu = 0 ∧
      0 < (ruralEndemicEquilibrium params) .Ir ∧
      ruralEndemicEquilibrium params ∈ posFeasibleRegion params := by
  have hp_pos := hp
  let N₀ := totalPop (dfe params)
  have hN₀ : 0 < N₀ := totalPop_dfe_pos hp.isBiological hp.1
  rcases hp with ⟨hb₁, hβ, hμ, hm, hp0, hp1, hk, hγ, hd⟩
  have hSr_lt : (params.γ + params.μc) * N₀ * (params.k + params.μc) / (params.k * params.β) <
      (1 - params.p) * params.m * (params.b₁ / (params.μc + params.m)) / params.μc := by
    have hR' : 1 < params.β * (dfe params .Sr / N₀) * params.k /
        ((params.γ + params.μc) * (params.k + params.μc)) := by
      rw [R0r_def, dfePropRural_def] at hR; exact hR
    have hd_pos : 0 < (params.γ + params.μc) * (params.k + params.μc) := by positivity
    rw [lt_div_iff₀ hd_pos, one_mul] at hR'
    rw [div_lt_div_iff₀ (by positivity) hμ]
    have hSr_eq : dfe params .Sr =
        (1 - params.p) * params.m * (params.b₁ / (params.μc + params.m)) / params.μc := by
      simp only [dfe_Sr]; field_simp [hμ.ne', (by positivity : params.μc + params.m ≠ 0)]
    rw [hSr_eq] at hR'
    have hR'' : (params.γ + params.μc) * (params.k + params.μc) * N₀ <
        params.β * ((1 - params.p) * params.m * (params.b₁ / (params.μc + params.m)) /
          params.μc) * params.k := by
      have : params.β * ((1 - params.p) * params.m * (params.b₁ / (params.μc + params.m)) /
          params.μc / N₀) * params.k = params.β * ((1 - params.p) * params.m *
          (params.b₁ / (params.μc + params.m)) / params.μc) * params.k / N₀ := by ring
      rw [this, lt_div_iff₀ hN₀] at hR'; exact hR'
    have hmul : (params.γ + params.μc) * (params.k + params.μc) * N₀ * params.μc <
        params.β * ((1 - params.p) * params.m * (params.b₁ / (params.μc + params.m))) *
          params.k := by
      have htmp := mul_lt_mul_of_pos_right hR'' hμ
      have hrw : params.β * ((1 - params.p) * params.m *
            (params.b₁ / (params.μc + params.m)) / params.μc) * params.k * params.μc =
          params.β * ((1 - params.p) * params.m * (params.b₁ / (params.μc + params.m))) *
            params.k := by
        field_simp [hμ.ne']
      linarith
    linarith
  obtain ⟨hfix_eq, hfix_nn⟩ := seirFieldFixedN_fixedNRuralEndemic hp_pos hN₀ hSr_lt.le
  have hIr_pos : 0 < (ruralEndemicEquilibrium params) .Ir := by
    simp only [ruralEndemicEquilibrium, fixedNRuralEndemic, mkState_Ir]
    have hnum : 0 < (1 - params.p) * params.m * (params.b₁ / (params.μc + params.m)) -
        params.μc * ((params.γ + params.μc) * N₀ * (params.k + params.μc) /
          (params.k * params.β)) := by
      have := (lt_div_iff₀' hμ).mp hSr_lt; linarith
    positivity
  have hsum : (∑ c : Compartment, seirFieldFixedN params N₀
      (ruralEndemicEquilibrium params) c) = 0 := by
    change ∑ c : Compartment, seirFieldFixedN params N₀ (fixedNRuralEndemic params N₀) c = 0
    simp [hfix_eq]
  rw [sum_seirFieldFixedN] at hsum
  have hQr_eq : (ruralEndemicEquilibrium params) .Qr = dfe params .Qr := by
    simp [ruralEndemicEquilibrium, fixedNRuralEndemic, mkState_Qr, dfe_Qr]
  have hdfe_sum : params.b₁ - params.μc * (N₀ - dfe params .Qr) -
      params.d₁ * dfe params .Qr = 0 := by
    have hds := seirField_dfe hp_pos.isBiological
    have hsum0 : (∑ c : Compartment, seirField params (dfe params) c) = 0 := by simp [hds]
    rwa [sum_seirField] at hsum0
  have hpop : totalPop (ruralEndemicEquilibrium params) = N₀ := by
    have hdiff : params.μc * (totalPop (ruralEndemicEquilibrium params) - N₀) = 0 := by
      rw [hQr_eq] at hsum; linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hμ.ne')
  have hfield : seirField params (ruralEndemicEquilibrium params) = 0 := by
    rw [seirField_def, hpop]; exact hfix_eq
  have hle_feas : totalPop (ruralEndemicEquilibrium params) ≤ params.b₁ / params.minDeathRate := by
    rw [hpop]; exact (dfe_mem_feasibleRegion hp_pos.isBiological).2
  exact ⟨hpop, hfield, by simp [ruralEndemicEquilibrium, fixedNRuralEndemic, mkState_Iu], hIr_pos,
    ⟨⟨hfix_nn, hle_feas⟩, mem_posPopRegion_iff.mpr (hpop ▸ hN₀)⟩⟩

/-- **Exact classification of equilibria of the full variable-`N` system `seirField params`**
in `ODE.nonnegOrthant Compartment ∩ posPopRegion`:
every equilibrium `x` is either `dfe params`, `ruralEndemicEquilibrium params` (`1 < R0r params`),
or `endemicEquilibrium params` (`1 < R0u params`). -/
theorem seirField_equilibria_classification {params : Params} (hp : params.IsPos)
    {x : EuclideanSpace ℝ Compartment} (hx_nn : x ∈ ODE.nonnegOrthant Compartment)
    (hx_pos : 0 < totalPop x) (hx_eq : seirField params x = 0) :
    x = dfe params ∨
      (x .Iu = 0 ∧ 0 < x .Ir ∧ 1 < R0r params ∧ x = ruralEndemicEquilibrium params) ∨
      (0 < x .Iu ∧ 1 < R0u params ∧ x = endemicEquilibrium params) := by
  rcases fixedN_equilibria_classification hp hx_pos hx_nn
      (by simpa [seirField_def] using hx_eq) with
    rfl | ⟨hIu0, hIr_pos, hfix⟩ | ⟨hIu_pos, hfix⟩
  · exact Or.inl rfl
  · right; left
    have hsum : (∑ c : Compartment, seirField params x c) = 0 := by simp [hx_eq]
    rw [sum_seirField] at hsum
    have hQr_eq : x .Qr = dfe params .Qr := by
      rw [hfix]; simp [fixedNRuralEndemic, dfe_Qr]
    have hdfe_sum : params.b₁ - params.μc * (totalPop (dfe params) - dfe params .Qr) -
        params.d₁ * dfe params .Qr = 0 := by
      have hds := seirField_dfe hp.isBiological
      have hs0 : (∑ c : Compartment, seirField params (dfe params) c) = 0 := by simp [hds]
      rwa [sum_seirField] at hs0
    have hpop : totalPop x = totalPop (dfe params) := by
      have hdiff : params.μc * (totalPop x - totalPop (dfe params)) = 0 := by
        rw [hQr_eq] at hsum; linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hp.2.2.1.ne')
    have hIr_eq : x .Ir = ((1 - params.p) * params.m * (params.b₁ / (params.μc + params.m)) -
        params.μc * ((params.γ + params.μc) * totalPop (dfe params) * (params.k + params.μc) /
          (params.k * params.β))) * params.k /
        ((params.γ + params.μc) * (params.k + params.μc)) := by
      rw [hfix, hpop]; simp [fixedNRuralEndemic, mkState_Ir]
    have hR0r : 1 < R0r params := by
      have hμ := hp.2.2.1; have hk := hp.2.2.2.2.2.2.1; have hγ := hp.2.2.2.2.2.2.2.1
      have hm := hp.2.2.2.1
      have hnum_pos : 0 < (1 - params.p) * params.m * (params.b₁ / (params.μc + params.m)) -
          params.μc * ((params.γ + params.μc) * totalPop (dfe params) * (params.k + params.μc) /
            (params.k * params.β)) := by
        have hden : 0 < (params.γ + params.μc) * (params.k + params.μc) := by positivity
        rw [hIr_eq, div_pos_iff_of_pos_right hden] at hIr_pos
        exact pos_of_mul_pos_left hIr_pos hk.le
      have hN₀ := totalPop_dfe_pos hp.isBiological hp.1
      have hβ := hp.2.1
      have hd_pos : 0 < (params.γ + params.μc) * (params.k + params.μc) := by positivity
      rw [R0r_def, dfePropRural_def, lt_div_iff₀ hd_pos, one_mul]
      have hSr_eq : dfe params .Sr =
          (1 - params.p) * params.m * (params.b₁ / (params.μc + params.m)) / params.μc := by
        simp only [dfe_Sr]; field_simp [hμ.ne', (by positivity : params.μc + params.m ≠ 0)]
      rw [hSr_eq]
      have h1 :
          params.μc * ((params.γ + params.μc) * totalPop (dfe params) * (params.k + params.μc) /
            (params.k * params.β)) <
          (1 - params.p) * params.m * (params.b₁ / (params.μc + params.m)) := by linarith
      have h2 := div_lt_div_of_pos_right h1 hμ
      rw [mul_div_cancel_left₀ _ hμ.ne'] at h2
      have h3 := mul_lt_mul_of_pos_right h2 (mul_pos hk hβ)
      rw [div_mul_cancel₀ _ (mul_ne_zero hk.ne' hβ.ne')] at h3
      have h4 := div_lt_div_of_pos_right h3 hN₀
      rwa [show (params.γ + params.μc) * totalPop (dfe params) * (params.k + params.μc) /
          totalPop (dfe params) = (params.γ + params.μc) * (params.k + params.μc) by
            field_simp [hN₀.ne'],
        show (1 - params.p) * params.m * (params.b₁ / (params.μc + params.m)) / params.μc *
          (params.k * params.β) / totalPop (dfe params) =
          params.β * ((1 - params.p) * params.m * (params.b₁ / (params.μc + params.m)) /
            params.μc / totalPop (dfe params)) * params.k by ring] at h4
    exact ⟨hIu0, hIr_pos, hR0r, by rw [hfix, hpop]; rfl⟩
  · right; right
    have hIu_eq : 0 < fixedNUrbanEndemicIu params (totalPop x) := by
      have : x .Iu = fixedNUrbanEndemicIu params (totalPop x) := by
        conv_lhs => rw [hfix]
        simp only [fixedNUrbanEndemic, mkState_Iu]
      linarith
    have hN_lt : totalPop x < urbanThresholdPop params :=
      (fixedNUrbanEndemicIu_pos_iff hp).mp hIu_eq
    have hsum : (∑ c : Compartment, seirField params x c) = 0 := by simp [hx_eq]
    rw [sum_seirField] at hsum
    have hQr_eq : x .Qr = params.p * params.m *
        (fixedNUrbanEndemicSu params (totalPop x) +
          fixedNUrbanEndemicEu params (totalPop x)) / params.d₁ := by
      conv_lhs => rw [hfix]
      simp only [fixedNUrbanEndemic, mkState_Qr]
    have hbal0 : endemicPopBalance params (totalPop x) = 0 := by
      rw [endemicPopBalance, ← hQr_eq]; linarith
    have hR0u : 1 < R0u params := by
      by_contra hle; push Not at hle
      exact (endemicPopBalance_pos_of_R0u_le_one hp hle hx_pos.le hN_lt).ne' hbal0
    have hsl := endemicPop_slope_pos_of_R0u_gt_one hp hR0u
    obtain ⟨_, _, hbal_star⟩ := endemicPop_mem_Ioo hp hR0u
    have hpop : totalPop x = endemicPop params := by
      have hdiff : (params.μc + (params.d₁ - params.μc) * params.p * params.m *
          (params.γ + params.μc) / (params.d₁ * params.β)) * (totalPop x - endemicPop params) =
          endemicPopBalance params (endemicPop params) - endemicPopBalance params (totalPop x) := by
        rw [endemicPopBalance_affine hp, endemicPopBalance_affine hp]; ring
      rw [hbal0, hbal_star, sub_self] at hdiff
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hsl.ne')
    exact ⟨hIu_pos, hR0u, by rw [hfix, hpop]; rfl⟩

end VariableNEndemic

/-! ## 3. Chapter 3 Endemic Source Discrepancy Witnesses -/

section Chapter03EndemicDiscrepancies

/-- **Source discrepancy witness for `chapter03.tex:28-38` (`E₁` formulas & cubic)**:
1. Whenever `params.IsPos`, `0 < N`, `0 < fixedNUrbanEndemicIu params N`, and
   `1 ≤ N * (γ + μc) * (k + m + μc)`, the printed `I_{u1}^*` (`chapter03.tex:30`) strictly
   exceeds `fixedNUrbanEndemicIu params N`.
2. Whenever `params.IsPos`, `0 < N`, `0 < fixedNUrbanEndemicIu params N`, and `0 < (1 - p) * m`,
   we have `0 < ir` (`ir = fixedNUrbanEndemicIr params N`) and the printed `S_{r1}^*`
   (`chapter03.tex:33`, with `- μc`) differs unconditionally from
   `(fixedNUrbanEndemic params N) .Sr`.
3. There exist `params.IsPos` and `N > 0` with `0 < fixedNUrbanEndemicIu params N` at which the
   printed `I_{u1}^*`, `S_{r1}^*`, `R_{r1}^*` (`chapter03.tex:38`), and cubic
   (`chapter03.tex:36-37`) all disagree with the true equilibrium. -/
theorem erratum_chapter03_endemic_discrepancies :
    (∀ {params : Params} {N : ℝ}, params.IsPos → 0 < N → 0 < fixedNUrbanEndemicIu params N →
      1 ≤ N * (params.γ + params.μc) * (params.k + params.m + params.μc) →
      fixedNUrbanEndemicIu params N <
        N * (params.b₁ * params.k * params.β +
          (params.μc + params.m) * (params.γ + params.μc) *
            (N * (params.μc + params.m + params.k))) / params.β) ∧
    (∀ {params : Params} {N : ℝ}, params.IsPos → 0 < N → 0 < fixedNUrbanEndemicIu params N →
      0 < (1 - params.p) * params.m →
      let ir := fixedNUrbanEndemicIr params N
      0 < ir ∧
        (1 - params.p) * params.m * fixedNUrbanEndemicSu params N /
          (params.β * ir / N - params.μc) ≠ (fixedNUrbanEndemic params N) .Sr) ∧
    (∃ (params : Params) (N : ℝ), params.IsPos ∧ 0 < N ∧ 0 < fixedNUrbanEndemicIu params N ∧
      N * (params.b₁ * params.k * params.β +
        (params.μc + params.m) * (params.γ + params.μc) *
          (N * (params.μc + params.m + params.k))) / params.β ≠
        fixedNUrbanEndemicIu params N ∧
      params.μc / (params.γ * fixedNUrbanEndemicIr params N) ≠
        (fixedNUrbanEndemic params N) .Rr ∧
      (paperPrintedCubicPoly params N (fixedNUrbanEndemicSu params N)
        (fixedNUrbanEndemicEu params N)).eval (fixedNUrbanEndemicIr params N) ≠ 0) := by
  refine ⟨fun {params} {N} hp hN hIu hscale ↦ ?_, fun {params} {N} hp hN hIu hpm ↦ ?_, ?_⟩
  · rcases hp with ⟨hb₁, hβ, hμ, hm, _, _, hk, hγ, _⟩
    have hden : 0 < params.β * (params.γ + params.μc) * (params.k + params.m + params.μc) := by
      positivity
    have h1 : fixedNUrbanEndemicIu params N <
        params.b₁ * params.k * params.β /
          (params.β * (params.γ + params.μc) * (params.k + params.m + params.μc)) := by
      rw [fixedNUrbanEndemicIu, div_lt_div_iff₀ hden hden]
      have hpos : 0 < (params.μc + params.m) * (params.γ + params.μc) * N *
          (params.k + params.m + params.μc) := by positivity
      nlinarith
    have h2 : params.b₁ * params.k * params.β /
          (params.β * (params.γ + params.μc) * (params.k + params.m + params.μc)) ≤
        N * (params.b₁ * params.k * params.β) / params.β := by
      rw [div_le_div_iff₀ hden hβ]
      have hpos : 0 ≤ params.b₁ * params.k * params.β ^ 2 := by positivity
      calc params.b₁ * params.k * params.β * params.β
          = (params.b₁ * params.k * params.β ^ 2) * 1 := by ring
        _ ≤ (params.b₁ * params.k * params.β ^ 2) *
            (N * (params.γ + params.μc) * (params.k + params.m + params.μc)) :=
              mul_le_mul_of_nonneg_left hscale hpos
        _ = (N * (params.b₁ * params.k * params.β)) *
            (params.β * (params.γ + params.μc) * (params.k + params.m + params.μc)) := by ring
    have h3 : N * (params.b₁ * params.k * params.β) / params.β <
        N * (params.b₁ * params.k * params.β +
          (params.μc + params.m) * (params.γ + params.μc) *
            (N * (params.μc + params.m + params.k))) / params.β := by
      rw [div_lt_div_iff₀ hβ hβ]
      have hpos : 0 < N * ((params.μc + params.m) * (params.γ + params.μc) *
          (N * (params.μc + params.m + params.k))) * params.β := by positivity
      linarith
    exact h1.trans (h2.trans_lt h3)
  · obtain ⟨hir_nn, hir_root⟩ := fixedNUrbanEndemicIr_root hp hN hIu.le
    rcases hp with ⟨_, hβ, hμ, hm, _, _, hk, hγ, _⟩
    have hir_pos : 0 < fixedNUrbanEndemicIr params N := by
      refine lt_of_le_of_ne hir_nn fun hir0 ↦ ?_
      rw [← hir0] at hir_root
      have hEu : 0 < fixedNUrbanEndemicEu params N := mul_pos (div_pos (by positivity) hk) hIu
      have hc0 :
          -(1 - params.p) * params.m * fixedNUrbanEndemicEu params N * N * params.μc < 0 := by
        have : 0 < (1 - params.p) * params.m * fixedNUrbanEndemicEu params N * N * params.μc := by
          positivity
        linarith
      linarith
    refine ⟨hir_pos, fun heq ↦ ?_⟩
    have hSu_pos : 0 < fixedNUrbanEndemicSu params N := by dsimp [fixedNUrbanEndemicSu]; positivity
    have hSr_pos : 0 < (fixedNUrbanEndemic params N) .Sr := by
      simp only [fixedNUrbanEndemic, mkState_Sr]
      exact div_pos (mul_pos hpm hSu_pos) (by positivity)
    rcases eq_or_ne (params.β * fixedNUrbanEndemicIr params N / N - params.μc) 0 with h0 | hne
    · rw [h0, div_zero] at heq; exact hSr_pos.ne' heq.symm
    · have hden2 : params.β * fixedNUrbanEndemicIr params N / N + params.μc ≠ 0 := by positivity
      simp only [fixedNUrbanEndemic, mkState_Sr] at heq
      rw [div_eq_div_iff hne hden2] at heq
      have hnum : (1 - params.p) * params.m * fixedNUrbanEndemicSu params N ≠ 0 :=
        (mul_pos hpm hSu_pos).ne'
      have hden_eq := mul_left_cancel₀ hnum heq
      linarith
  · let q : Params := ⟨100, 1, 1, 1, 1 / 2, 1, 1, 1⟩
    have hq : q.IsPos := ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num⟩
    have hIu : 0 < fixedNUrbanEndemicIu q 1 := by simp [fixedNUrbanEndemicIu, q]; norm_num
    have h1 : (1 : ℝ) * (q.b₁ * q.k * q.β +
        (q.μc + q.m) * (q.γ + q.μc) * ((1 : ℝ) * (q.μc + q.m + q.k))) / q.β ≠
        fixedNUrbanEndemicIu q 1 := by
      simp [fixedNUrbanEndemicIu, q]; norm_num
    have hir_gt : 1 < fixedNUrbanEndemicIr q 1 := by
      dsimp [fixedNUrbanEndemicIr, endemicIrQuadCoeffs, fixedNUrbanEndemicSu,
        fixedNUrbanEndemicEu, fixedNUrbanEndemicIu, q]
      norm_num
      have hsqrt_nn : 0 ≤ Real.sqrt 3793 / Real.sqrt 9 := by positivity
      linarith
    have h2 : q.μc / (q.γ * fixedNUrbanEndemicIr q 1) ≠ (fixedNUrbanEndemic q 1) .Rr := by
      simp only [fixedNUrbanEndemic, mkState_Rr]
      change 1 / (1 * fixedNUrbanEndemicIr q 1) ≠ 1 * fixedNUrbanEndemicIr q 1 / 1
      rw [one_mul, div_one, one_div]
      intro hinv
      have hsq : fixedNUrbanEndemicIr q 1 ^ 2 = 1 := by
        calc fixedNUrbanEndemicIr q 1 ^ 2
            = (fixedNUrbanEndemicIr q 1)⁻¹ * fixedNUrbanEndemicIr q 1 := by rw [hinv, sq]
          _ = 1 := inv_mul_cancel₀ (by linarith)
      nlinarith
    have h3 : (paperPrintedCubicPoly q 1 (fixedNUrbanEndemicSu q 1)
        (fixedNUrbanEndemicEu q 1)).eval (fixedNUrbanEndemicIr q 1) ≠ 0 := by
      set r := fixedNUrbanEndemicIr q 1
      obtain ⟨_, hroot⟩ := fixedNUrbanEndemicIr_root hq one_pos hIu.le
      have hsu : fixedNUrbanEndemicSu q 1 = 6 := by simp [fixedNUrbanEndemicSu, q]; norm_num
      have heu : fixedNUrbanEndemicEu q 1 = 88 / 3 := by
        simp [fixedNUrbanEndemicEu, fixedNUrbanEndemicIu, q]; norm_num
      rw [hsu, heu] at hroot
      have hquad : 4 * r ^ 2 - (41 / 3) * r - 44 / 3 = 0 := by
        norm_num [q] at hroot; linarith
      have hr2 : r ^ 2 = (41 / 12) * r + 11 / 3 := by linarith
      have hr3 : r ^ 3 = (41 / 12) * r ^ 2 + (11 / 3) * r := by linear_combination r * hr2
      dsimp only [paperPrintedCubicPoly]
      simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, hsu, heu]
      simp only [q]
      intro hev
      have hlin : (2 * r ^ 3 - (50 / 3) * r ^ 2 - (44 / 3) * r + 3 : ℝ) = 0 := by linarith
      rw [hr3] at hlin
      nlinarith
    exact ⟨q, 1, hq, one_pos, hIu, h1, h2, h3⟩

end Chapter03EndemicDiscrepancies

end Papers.arxiv_2205_05618
