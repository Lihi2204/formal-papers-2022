module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin-Hui Fang and Csaba Sándor,
   "On function SX of additive complements", arXiv:2210.09680 (2022-10-18),
   https://arxiv.org/abs/2210.09680. Original paper copyright (c) 2022 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.AdditiveComplement
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The Erdős–Freud Function $SX(A, B)$, Threshold Constant $C_0$, and Analytic Helpers

Formalization of the Erdős–Freud function $SX(A, B)$, the threshold constant
$C_0 = \frac{1}{2}(-3 - \sqrt{2} + \sqrt{3 + 12\sqrt{2}})$, the discriminant
$\Delta(\delta) = (3 - 2\delta)^2 - 8(1+\delta)^3$, the quadratic roots $r_1(\delta) < r_2(\delta)$,
the exponent function $f(\delta)$, and the perturbed-quadratic dichotomy used in Fang–Sándor,
*On function $SX$ of additive complements* (`main.tex`).

## Main declarations

- **Erdős–Freud function $SX(A, B)$**:
  - `Papers.arxiv_2210_09680.sxValue`, `Papers.arxiv_2210_09680.sxValue_def`,
    `Papers.arxiv_2210_09680.sxValue_comm`, `Papers.arxiv_2210_09680.sxValue_eq_max_limsup`,
    `Papers.arxiv_2210_09680.sxValue_eq_top_of_tendsto_atTop`,
    `Papers.arxiv_2210_09680.sxValue_eq_coe_limsup_of_isBoundedUnder`,
    `Papers.arxiv_2210_09680.sxValue_nonneg`.
- **Threshold constant $C_0$ and numerical bounds**:
  - `Papers.arxiv_2210_09680.constC0`, `Papers.arxiv_2210_09680.constC0_def`,
    `Papers.arxiv_2210_09680.constC0_pos`, `Papers.arxiv_2210_09680.constC0_bounds`,
    `Papers.arxiv_2210_09680.sqrt_one_add_constC0_bounds`,
    `Papers.arxiv_2210_09680.constC0_quad_eq`,
    `Papers.arxiv_2210_09680.two_mul_one_add_constC0_sq_eq`.
- **Discriminant, roots $r_1(\delta), r_2(\delta)$, exponent $f(\delta)$, and dichotomy**:
  - `Papers.arxiv_2210_09680.discDelta`, `Papers.arxiv_2210_09680.discDelta_def`,
    `Papers.arxiv_2210_09680.discDelta_eq`, `Papers.arxiv_2210_09680.strictAntiOn_discDelta`,
    `Papers.arxiv_2210_09680.discDelta_pos_of_mem_Icc`, `Papers.arxiv_2210_09680.fDelta`,
    `Papers.arxiv_2210_09680.fDelta_def`, `Papers.arxiv_2210_09680.fDelta_zero`,
    `Papers.arxiv_2210_09680.fDelta_constC0`, `Papers.arxiv_2210_09680.strictMonoOn_fDelta`,
    `Papers.arxiv_2210_09680.fDelta_nonneg`, `Papers.arxiv_2210_09680.fDelta_lt_half`,
    `Papers.arxiv_2210_09680.rootOne`, `Papers.arxiv_2210_09680.rootTwo`,
    `Papers.arxiv_2210_09680.rootOne_def`, `Papers.arxiv_2210_09680.rootTwo_def`,
    `Papers.arxiv_2210_09680.rootOne_lt_rootTwo`, `Papers.arxiv_2210_09680.rootTwo_constC0`,
    `Papers.arxiv_2210_09680.strictAntiOn_rootTwo`,
    `Papers.arxiv_2210_09680.strictMonoOn_rootOne`,
    `Papers.arxiv_2210_09680.sqrt_two_lt_rootTwo`, `Papers.arxiv_2210_09680.one_le_rootOne`,
    `Papers.arxiv_2210_09680.rootOne_mul_rootTwo`,
    `Papers.arxiv_2210_09680.fDelta_eq_one_sub_logb_rootTwo`,
    `Papers.arxiv_2210_09680.logb_rootOne_le_fDelta`,
    `Papers.arxiv_2210_09680.exists_perturbed_quad_dichotomy`.

## Source correspondence

- `main.tex` (lines 251–281, 340–355):
  - Definition of $SX(A, B)$ and characterization as a maximum of upper limits: `sxValue`,
    `sxValue_comm`, `sxValue_eq_max_limsup`, `sxValue_eq_top_of_tendsto_atTop`,
    `sxValue_eq_coe_limsup_of_isBoundedUnder`.
  - Threshold constant $C_0$, quadratic equation, and $\sqrt{1 + C_0}$ approximation: `constC0`,
    `constC0_pos`, `constC0_bounds`, `sqrt_one_add_constC0_bounds`, `constC0_quad_eq`,
    `two_mul_one_add_constC0_sq_eq`.
  - Discriminant, monotonicity and values of $f(\delta)$ and roots $r_1(\delta), r_2(\delta)$,
    Vieta product, and perturbed-quadratic dichotomy: `discDelta`, `strictAntiOn_discDelta`,
    `discDelta_pos_of_mem_Icc`, `fDelta`, `fDelta_zero`, `fDelta_constC0`, `strictMonoOn_fDelta`,
    `fDelta_nonneg`, `fDelta_lt_half`, `rootOne`, `rootTwo`, `rootOne_lt_rootTwo`,
    `rootTwo_constC0`, `sqrt_two_lt_rootTwo`, `one_le_rootOne`, `rootOne_mul_rootTwo`,
    `fDelta_eq_one_sub_logb_rootTwo`, `logb_rootOne_le_fDelta`, `exists_perturbed_quad_dichotomy`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_09680

/-! ### 1. The Erdős–Freud function `SX(A, B)` -/

section SXValue

/-- The Erdős–Freud function `SX(A, B) = limsup_{x → ∞} max(A(x), B(x)) / √x` taking values
in `EReal`. -/
noncomputable def sxValue (A B : Set ℕ) : EReal :=
  Filter.limsup
    (fun x : ℝ ↦ (((max (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x : ℝ) : EReal))
    Filter.atTop

/-- Definitional unfolding of `sxValue`. -/
theorem sxValue_def (A B : Set ℕ) :
    sxValue A B =
      Filter.limsup
        (fun x : ℝ ↦
          (((max (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x : ℝ) : EReal))
        Filter.atTop := rfl

/-- Symmetry of `sxValue` in the two sets `A` and `B`. -/
theorem sxValue_comm (A B : Set ℕ) : sxValue A B = sxValue B A := by
  simp only [sxValue_def, max_comm]

private lemma max_div_sqrt_eq (a b : ℕ) (x : ℝ) :
    (max (a : ℝ) (b : ℝ)) / Real.sqrt x =
      max ((a : ℝ) / Real.sqrt x) ((b : ℝ) / Real.sqrt x) := by
  by_cases hx : 0 < Real.sqrt x
  · rcases le_total (a : ℝ) (b : ℝ) with hab | hba
    · rw [max_eq_right hab, max_eq_right ((div_le_div_iff_of_pos_right hx).mpr hab)]
    · rw [max_eq_left hba, max_eq_left ((div_le_div_iff_of_pos_right hx).mpr hba)]
  · have hzero : Real.sqrt x = 0 := le_antisymm (not_lt.mp hx) (Real.sqrt_nonneg x)
    simp [hzero]

/-- Decomposition of `sxValue A B` as the maximum of the upper limits of `A(x) / √x` and
`B(x) / √x` in `EReal`. -/
theorem sxValue_eq_max_limsup (A B : Set ℕ) :
    sxValue A B =
      max
        (Filter.limsup (fun x : ℝ ↦ (((A.realCount x : ℝ) / Real.sqrt x : ℝ) : EReal))
          Filter.atTop)
        (Filter.limsup (fun x : ℝ ↦ (((B.realCount x : ℝ) / Real.sqrt x : ℝ) : EReal))
          Filter.atTop) := by
  rw [sxValue_def]
  have hfun :
      (fun x : ℝ ↦ (((max (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x : ℝ) : EReal)) =
        fun x : ℝ ↦
          max (((A.realCount x : ℝ) / Real.sqrt x : ℝ) : EReal)
            (((B.realCount x : ℝ) / Real.sqrt x : ℝ) : EReal) := by
    funext x
    rw [max_div_sqrt_eq (A.realCount x) (B.realCount x) x]
    exact EReal.coe_strictMono.monotone.map_max
  rw [hfun]
  exact limsup_max

/-- Divergence criterion: if `max(A(x), B(x)) / √x → ∞` as `x → ∞`, then `sxValue A B = ⊤`. -/
theorem sxValue_eq_top_of_tendsto_atTop {A B : Set ℕ}
    (h : Filter.Tendsto
      (fun x : ℝ ↦ (max (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x)
      Filter.atTop Filter.atTop) :
    sxValue A B = ⊤ := by
  rw [sxValue_def, ← top_le_iff, Filter.le_limsup_iff]
  intro y hy
  induction y using EReal.rec with
  | bot => exact Filter.Frequently.of_forall fun _ ↦ EReal.bot_lt_coe _
  | coe r =>
      have hev :
          ∀ᶠ x : ℝ in Filter.atTop,
            r + 1 ≤ (max (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x :=
        Filter.tendsto_atTop.mp h (r + 1)
      exact hev.frequently.mono fun x hx ↦ EReal.coe_lt_coe_iff.mpr (by linarith)
  | top => exact (lt_irrefl (⊤ : EReal) hy).elim

/-- Finite-value bridge: when `max(A(x), B(x)) / √x` is eventually bounded above as `x → ∞`,
`sxValue A B` equals the coercion to `EReal` of the real `Filter.limsup`. -/
theorem sxValue_eq_coe_limsup_of_isBoundedUnder {A B : Set ℕ}
    (hb : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun x : ℝ ↦ (max (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x)) :
    sxValue A B =
      ((Filter.limsup
        (fun x : ℝ ↦ (max (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x)
        Filter.atTop : ℝ) : EReal) := by
  let g : ℝ → ℝ := fun x ↦ (max (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x
  have hg_nonneg : ∀ x : ℝ, 0 ≤ g x := fun x ↦ by
    dsimp [g]
    exact div_nonneg (le_max_of_le_left (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop g :=
    Filter.IsCoboundedUnder.of_frequently_ge (Filter.Frequently.of_forall hg_nonneg)
  rw [sxValue_def]
  apply le_antisymm
  · rw [Filter.limsup_le_iff]
    intro y hy
    induction y using EReal.rec with
    | bot => exact (not_lt_of_ge (EReal.bot_lt_coe _).le hy).elim
    | coe r =>
        have hlt : Filter.limsup g Filter.atTop < r := EReal.coe_lt_coe_iff.mp hy
        exact (Filter.eventually_lt_of_limsup_lt hlt hb).mono fun x hx ↦
          EReal.coe_lt_coe_iff.mpr hx
    | top => exact Filter.Eventually.of_forall fun _ ↦ EReal.coe_lt_top _
  · rw [Filter.le_limsup_iff]
    intro y hy
    induction y using EReal.rec with
    | bot => exact Filter.Frequently.of_forall fun _ ↦ EReal.bot_lt_coe _
    | coe r =>
        have hlt : r < Filter.limsup g Filter.atTop := EReal.coe_lt_coe_iff.mp hy
        exact (Filter.frequently_lt_of_lt_limsup hcob hlt).mono fun x hx ↦
          EReal.coe_lt_coe_iff.mpr hx
    | top => exact (not_lt_of_ge (EReal.coe_lt_top _).le hy).elim

/-- Nonnegativity of `sxValue A B`. -/
theorem sxValue_nonneg (A B : Set ℕ) : 0 ≤ sxValue A B := by
  rw [sxValue_def]
  exact Filter.le_limsup_of_frequently_le
    (Filter.Frequently.of_forall fun _ ↦
      EReal.coe_nonneg.mpr
        (div_nonneg (le_max_of_le_left (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)))

end SXValue

/-! ### 2. Threshold constant `C₀` and numerical bounds -/

section ConstC0

/-- Threshold constant `C₀ = (-3 - √2 + √(3 + 12 * √2)) / 2 ≈ 0.027315`. -/
noncomputable def constC0 : ℝ :=
  (-3 - Real.sqrt 2 + Real.sqrt (3 + 12 * Real.sqrt 2)) / 2

/-- Definitional unfolding of `constC0`. -/
theorem constC0_def :
    constC0 = (-3 - Real.sqrt 2 + Real.sqrt (3 + 12 * Real.sqrt 2)) / 2 := rfl

private lemma sqrt_two_bounds : 1.414 < Real.sqrt 2 ∧ Real.sqrt 2 < 1.415 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

/-- Positivity of `constC0`. -/
theorem constC0_pos : 0 < constC0 := by
  rw [constC0_def]
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hrad_nn : 0 ≤ 3 + 12 * Real.sqrt 2 := by positivity
  have hs_sq : Real.sqrt (3 + 12 * Real.sqrt 2) ^ 2 = 3 + 12 * Real.sqrt 2 :=
    Real.sq_sqrt hrad_nn
  have hs_nn : 0 ≤ Real.sqrt (3 + 12 * Real.sqrt 2) := Real.sqrt_nonneg _
  have hs2_gt : 8 < 6 * Real.sqrt 2 := by nlinarith
  have hlt : 3 + Real.sqrt 2 < Real.sqrt (3 + 12 * Real.sqrt 2) := by nlinarith
  linarith

private lemma constC0_lt_one : constC0 < 1 := by
  rw [constC0_def]
  have hs2 := sqrt_two_bounds
  have hs_sq : Real.sqrt (3 + 12 * Real.sqrt 2) ^ 2 = 3 + 12 * Real.sqrt 2 :=
    Real.sq_sqrt (by positivity)
  have hs_nn : 0 ≤ Real.sqrt (3 + 12 * Real.sqrt 2) := Real.sqrt_nonneg _
  have hs_lt : Real.sqrt (3 + 12 * Real.sqrt 2) < 6 := by nlinarith
  linarith

/-- Quadratic identity satisfied by `constC0`:
`√2 * C₀^2 + (3 * √2 + 2) * C₀ + (2 * √2 - 3) = 0`. -/
theorem constC0_quad_eq :
    Real.sqrt 2 * constC0 ^ 2 + (3 * Real.sqrt 2 + 2) * constC0 + (2 * Real.sqrt 2 - 3) = 0 := by
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_sq : Real.sqrt (3 + 12 * Real.sqrt 2) ^ 2 = 3 + 12 * Real.sqrt 2 :=
    Real.sq_sqrt (by positivity)
  have hlin : 2 * constC0 + 3 + Real.sqrt 2 = Real.sqrt (3 + 12 * Real.sqrt 2) := by
    rw [constC0_def]; ring
  have hsq : (2 * constC0 + 3 + Real.sqrt 2) ^ 2 = 3 + 12 * Real.sqrt 2 := by
    rw [hlin, hs_sq]
  have hclear :
      4 * (Real.sqrt 2 * constC0 ^ 2 + (3 * Real.sqrt 2 + 2) * constC0 +
        (2 * Real.sqrt 2 - 3)) =
        Real.sqrt 2 * ((2 * constC0 + 3 + Real.sqrt 2) ^ 2 - (3 + 12 * Real.sqrt 2)) +
          (-4 * constC0 + 6 - Real.sqrt 2) * (Real.sqrt 2 ^ 2 - 2) := by
    ring
  rw [hsq, hs2_sq] at hclear
  linarith

/-- Equivalent root equation showing `√2` is a root of the quadratic at `δ = constC0`:
`2 * (1 + C₀)^2 - (3 - 2 * C₀) * √2 + 2 * (1 + C₀) = 0`. -/
theorem two_mul_one_add_constC0_sq_eq :
    2 * (1 + constC0) ^ 2 - (3 - 2 * constC0) * Real.sqrt 2 + 2 * (1 + constC0) = 0 := by
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := (lt_trans (by norm_num) sqrt_two_bounds.1).ne'
  have hmul :
      Real.sqrt 2 *
          (2 * (1 + constC0) ^ 2 - (3 - 2 * constC0) * Real.sqrt 2 + 2 * (1 + constC0)) = 0 := by
    calc
      Real.sqrt 2 *
          (2 * (1 + constC0) ^ 2 - (3 - 2 * constC0) * Real.sqrt 2 + 2 * (1 + constC0))
        = 2 * (Real.sqrt 2 * constC0 ^ 2 + (3 * Real.sqrt 2 + 2) * constC0 +
              (2 * Real.sqrt 2 - 3)) - (3 - 2 * constC0) * (Real.sqrt 2 ^ 2 - 2) := by ring
      _ = 0 := by rw [constC0_quad_eq, hs2_sq]; ring
  exact (mul_eq_zero.mp hmul).resolve_left hs2_ne

private lemma constC0_poly_eq :
    2 * (constC0 + 1) ^ 2 * (constC0 + 2) ^ 2 = (3 - 2 * constC0) ^ 2 := by
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrel : Real.sqrt 2 * (constC0 + 1) * (constC0 + 2) = 3 - 2 * constC0 := by
    linarith [constC0_quad_eq]
  calc
    2 * (constC0 + 1) ^ 2 * (constC0 + 2) ^ 2
      = (Real.sqrt 2 * (constC0 + 1) * (constC0 + 2)) ^ 2 +
          (2 - Real.sqrt 2 ^ 2) * (constC0 + 1) ^ 2 * (constC0 + 2) ^ 2 := by ring
    _ = (3 - 2 * constC0) ^ 2 := by rw [hrel, hs2_sq]; ring

private lemma lt_constC0_of_poly_lt {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hpoly : 2 * (x + 1) ^ 2 * (x + 2) ^ 2 < (3 - 2 * x) ^ 2) :
    x < constC0 := by
  by_contra hle
  have hcx : constC0 ≤ x := not_lt.mp hle
  have hc0 : 0 ≤ constC0 := constC0_pos.le
  have h1 : (constC0 + 1) ^ 2 ≤ (x + 1) ^ 2 := by nlinarith
  have h2 : (constC0 + 2) ^ 2 ≤ (x + 2) ^ 2 := by nlinarith
  have h3 : (3 - 2 * x) ^ 2 ≤ (3 - 2 * constC0) ^ 2 := by
    have h4 : 0 ≤ 3 - 2 * x := by linarith
    have h5 : 3 - 2 * x ≤ 3 - 2 * constC0 := by linarith
    nlinarith
  have hprod : 2 * (constC0 + 1) ^ 2 * (constC0 + 2) ^ 2 ≤ 2 * (x + 1) ^ 2 * (x + 2) ^ 2 := by
    nlinarith [sq_nonneg (constC0 + 1), sq_nonneg (x + 2)]
  linarith [constC0_poly_eq]

private lemma constC0_lt_of_lt_poly {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hpoly : (3 - 2 * x) ^ 2 < 2 * (x + 1) ^ 2 * (x + 2) ^ 2) :
    constC0 < x := by
  by_contra hle
  have hxc : x ≤ constC0 := not_lt.mp hle
  have hc1 : constC0 ≤ 1 := constC0_lt_one.le
  have h1 : (x + 1) ^ 2 ≤ (constC0 + 1) ^ 2 := by nlinarith
  have h2 : (x + 2) ^ 2 ≤ (constC0 + 2) ^ 2 := by nlinarith
  have h3 : (3 - 2 * constC0) ^ 2 ≤ (3 - 2 * x) ^ 2 := by
    have h4 : 0 ≤ 3 - 2 * constC0 := by linarith
    have h5 : 3 - 2 * constC0 ≤ 3 - 2 * x := by linarith
    nlinarith
  have hprod : 2 * (x + 1) ^ 2 * (x + 2) ^ 2 ≤ 2 * (constC0 + 1) ^ 2 * (constC0 + 2) ^ 2 := by
    nlinarith [sq_nonneg (x + 1), sq_nonneg (constC0 + 2)]
  linarith [constC0_poly_eq]

private lemma constC0_tight_bounds : 0.0273145 < constC0 ∧ constC0 < 0.027315 := by
  refine ⟨lt_constC0_of_poly_lt (by norm_num) (by norm_num) (by norm_num),
    constC0_lt_of_lt_poly (by norm_num) (by norm_num) (by norm_num)⟩

/-- Numerical bounds `0.027314 < constC0 < 0.027316`. -/
theorem constC0_bounds : 0.027314 < constC0 ∧ constC0 < 0.027316 := by
  obtain ⟨hlo, hhi⟩ := constC0_tight_bounds
  exact ⟨by linarith, by linarith⟩

/-- Numerical bounds `1.013565 < √(1 + constC0) < 1.013566`. -/
theorem sqrt_one_add_constC0_bounds :
    1.013565 < Real.sqrt (1 + constC0) ∧ Real.sqrt (1 + constC0) < 1.013566 := by
  obtain ⟨hlo, hhi⟩ := constC0_tight_bounds
  have hsq : Real.sqrt (1 + constC0) ^ 2 = 1 + constC0 :=
    Real.sq_sqrt (by linarith)
  have hnn : 0 ≤ Real.sqrt (1 + constC0) := Real.sqrt_nonneg _
  have h1 : (1.013565 : ℝ) ^ 2 < 1 + constC0 := by norm_num at *; linarith
  have h2 : 1 + constC0 < (1.013566 : ℝ) ^ 2 := by norm_num at *; linarith
  constructor <;> nlinarith

end ConstC0

/-! ### 3. Discriminant, quadratic roots, exponent function `f(δ)`, and dichotomy -/

section AnalyticHelpers

/-- Discriminant `(3 - 2δ)^2 - 8(1 + δ)^3` of the quadratic `(1+δ)^2 z^2 - (3-2δ)z + 2(1+δ)`. -/
noncomputable def discDelta (δ : ℝ) : ℝ :=
  (3 - 2 * δ) ^ 2 - 8 * (1 + δ) ^ 3

/-- Definitional unfolding of `discDelta`. -/
theorem discDelta_def (δ : ℝ) :
    discDelta δ = (3 - 2 * δ) ^ 2 - 8 * (1 + δ) ^ 3 := rfl

/-- Equivalent form `discDelta δ = (3 - 2δ)^2 - (2δ + 2)^3`. -/
theorem discDelta_eq (δ : ℝ) :
    discDelta δ = (3 - 2 * δ) ^ 2 - (2 * δ + 2) ^ 3 := by
  rw [discDelta_def]; ring

/-- `discDelta` is strictly decreasing on `[0, constC0]`. -/
theorem strictAntiOn_discDelta : StrictAntiOn discDelta (Set.Icc 0 constC0) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := ha.1
  have hb1 : b < 1 := lt_of_le_of_lt hb.2 constC0_lt_one
  have hlin : (3 - 2 * b) ^ 2 < (3 - 2 * a) ^ 2 := by
    have h1 : 0 ≤ 3 - 2 * b := by linarith
    have h2 : 3 - 2 * b < 3 - 2 * a := by linarith
    nlinarith
  have hcub : 8 * (1 + a) ^ 3 < 8 * (1 + b) ^ 3 := by
    have h1 : 0 ≤ 1 + a := by linarith
    have h2 : 1 + a < 1 + b := by linarith
    have hpow : (1 + a) ^ 3 < (1 + b) ^ 3 := pow_lt_pow_left₀ h2 h1 (by positivity)
    linarith
  rw [discDelta_def, discDelta_def]
  linarith

private lemma discDelta_constC0_identity :
    discDelta constC0 = (2 * (1 + constC0) ^ 2 * Real.sqrt 2 - (3 - 2 * constC0)) ^ 2 ∧
      0 < 2 * (1 + constC0) ^ 2 * Real.sqrt 2 - (3 - 2 * constC0) := by
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have heq :
      discDelta constC0 = (2 * (1 + constC0) ^ 2 * Real.sqrt 2 - (3 - 2 * constC0)) ^ 2 := by
    have hdiff :
        (2 * (1 + constC0) ^ 2 * Real.sqrt 2 - (3 - 2 * constC0)) ^ 2 - discDelta constC0 =
          4 * (1 + constC0) ^ 2 *
            (2 * (1 + constC0) ^ 2 - (3 - 2 * constC0) * Real.sqrt 2 + 2 * (1 + constC0)) +
            4 * (1 + constC0) ^ 4 * (Real.sqrt 2 ^ 2 - 2) := by
      rw [discDelta_def]; ring
    rw [two_mul_one_add_constC0_sq_eq, hs2_sq] at hdiff
    linarith
  have hpos : 0 < 2 * (1 + constC0) ^ 2 * Real.sqrt 2 - (3 - 2 * constC0) := by
    have hc := constC0_bounds
    have hs := sqrt_two_bounds
    have h1 : (1.027314 : ℝ) ^ 2 < (1 + constC0) ^ 2 := by nlinarith
    have h2 : 2 * (1.027314 : ℝ) ^ 2 * 1.414 < 2 * (1 + constC0) ^ 2 * Real.sqrt 2 := by
      nlinarith
    linarith
  exact ⟨heq, hpos⟩

/-- Positivity of `discDelta δ` on `[0, constC0]`. -/
theorem discDelta_pos_of_mem_Icc {δ : ℝ} (h0 : 0 ≤ δ) (hC : δ ≤ constC0) :
    0 < discDelta δ := by
  obtain ⟨heq, hpos⟩ := discDelta_constC0_identity
  have hC_pos : 0 < discDelta constC0 := by rw [heq]; exact sq_pos_of_pos hpos
  exact lt_of_lt_of_le hC_pos
    (strictAntiOn_discDelta.antitoneOn ⟨h0, hC⟩ ⟨constC0_pos.le, le_rfl⟩ hC)

/-- Exponent function `f(δ)` bounding `limsup log(min(A(x), B(x))) / log x` for `0 ≤ δ < C₀`. -/
noncomputable def fDelta (δ : ℝ) : ℝ :=
  Real.logb 2
    ((2 * δ + 2) ^ 2 / (3 - 2 * δ + Real.sqrt ((3 - 2 * δ) ^ 2 - (2 * δ + 2) ^ 3)))

/-- Definitional unfolding of `fDelta`. -/
theorem fDelta_def (δ : ℝ) :
    fDelta δ =
      Real.logb 2
        ((2 * δ + 2) ^ 2 / (3 - 2 * δ + Real.sqrt ((3 - 2 * δ) ^ 2 - (2 * δ + 2) ^ 3))) := rfl

/-- Smaller quadratic root `r₁(δ)` of `(1 + δ)^2 z^2 - (3 - 2δ) z + 2(1 + δ)`. -/
noncomputable def rootOne (δ : ℝ) : ℝ :=
  (3 - 2 * δ - Real.sqrt ((3 - 2 * δ) ^ 2 - 8 * (1 + δ) ^ 3)) / (2 * (1 + δ) ^ 2)

/-- Larger quadratic root `r₂(δ)` of `(1 + δ)^2 z^2 - (3 - 2δ) z + 2(1 + δ)`. -/
noncomputable def rootTwo (δ : ℝ) : ℝ :=
  (3 - 2 * δ + Real.sqrt ((3 - 2 * δ) ^ 2 - 8 * (1 + δ) ^ 3)) / (2 * (1 + δ) ^ 2)

/-- Definitional unfolding of `rootOne`. -/
theorem rootOne_def (δ : ℝ) :
    rootOne δ =
      (3 - 2 * δ - Real.sqrt ((3 - 2 * δ) ^ 2 - 8 * (1 + δ) ^ 3)) / (2 * (1 + δ) ^ 2) := rfl

/-- Definitional unfolding of `rootTwo`. -/
theorem rootTwo_def (δ : ℝ) :
    rootTwo δ =
      (3 - 2 * δ + Real.sqrt ((3 - 2 * δ) ^ 2 - 8 * (1 + δ) ^ 3)) / (2 * (1 + δ) ^ 2) := rfl

private lemma rootTwo_pos_of_mem_Icc {δ : ℝ} (h0 : 0 ≤ δ) (hC : δ ≤ constC0) :
    0 < rootTwo δ := by
  have hlt1 : δ < 1 := lt_of_le_of_lt hC constC0_lt_one
  have hnum : 0 < 3 - 2 * δ + Real.sqrt ((3 - 2 * δ) ^ 2 - 8 * (1 + δ) ^ 3) :=
    add_pos_of_pos_of_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hden : 0 < 2 * (1 + δ) ^ 2 := by positivity
  rw [rootTwo_def]
  exact div_pos hnum hden

/-- Strict separation `r₁(δ) < r₂(δ)` for `0 ≤ δ ≤ constC0`. -/
theorem rootOne_lt_rootTwo {δ : ℝ} (h0 : 0 ≤ δ) (hC : δ ≤ constC0) :
    rootOne δ < rootTwo δ := by
  have hdisc : 0 < (3 - 2 * δ) ^ 2 - 8 * (1 + δ) ^ 3 := by
    simpa only [← discDelta_def] using discDelta_pos_of_mem_Icc h0 hC
  have hsqrt : 0 < Real.sqrt ((3 - 2 * δ) ^ 2 - 8 * (1 + δ) ^ 3) := Real.sqrt_pos.mpr hdisc
  have hden : 0 < 2 * (1 + δ) ^ 2 := by positivity
  rw [rootOne_def, rootTwo_def]
  exact div_lt_div_of_pos_right (by linarith) hden

/-- Exact value `r₂(constC0) = √2`. -/
theorem rootTwo_constC0 : rootTwo constC0 = Real.sqrt 2 := by
  obtain ⟨heq, hpos⟩ := discDelta_constC0_identity
  have hsqrt :
      Real.sqrt ((3 - 2 * constC0) ^ 2 - 8 * (1 + constC0) ^ 3) =
        2 * (1 + constC0) ^ 2 * Real.sqrt 2 - (3 - 2 * constC0) := by
    rw [← discDelta_def, heq, Real.sqrt_sq hpos.le]
  have hden : 2 * (1 + constC0) ^ 2 ≠ 0 := by
    have : 0 < 1 + constC0 := by linarith [constC0_pos]
    positivity
  rw [rootTwo_def, hsqrt, div_eq_iff hden]
  ring

/-- `rootTwo` is strictly decreasing on `[0, constC0]`. -/
theorem strictAntiOn_rootTwo : StrictAntiOn rootTwo (Set.Icc 0 constC0) := by
  intro a ha b hb hab
  have ha1 : a < 1 := lt_of_le_of_lt ha.2 constC0_lt_one
  have hb1 : b < 1 := lt_of_le_of_lt hb.2 constC0_lt_one
  have hdisc_lt : discDelta b < discDelta a := strictAntiOn_discDelta ha hb hab
  have hsqrt_lt : Real.sqrt (discDelta b) < Real.sqrt (discDelta a) :=
    Real.sqrt_lt_sqrt (discDelta_pos_of_mem_Icc hb.1 hb.2).le hdisc_lt
  have hnum_lt : 3 - 2 * b + Real.sqrt (discDelta b) < 3 - 2 * a + Real.sqrt (discDelta a) := by
    linarith
  have hnum_pos : 0 < 3 - 2 * b + Real.sqrt (discDelta b) :=
    add_pos_of_pos_of_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hden_pos : 0 < 2 * (1 + a) ^ 2 := by
    have : 0 < 1 + a := by linarith [ha.1]
    positivity
  have hden_lt : 2 * (1 + a) ^ 2 < 2 * (1 + b) ^ 2 := by
    have : 0 ≤ 1 + a := by linarith [ha.1]
    nlinarith
  rw [rootTwo_def, rootTwo_def, ← discDelta_def a, ← discDelta_def b]
  exact div_lt_div₀ hnum_lt hden_lt.le (lt_trans hnum_pos hnum_lt).le hden_pos

/-- Strict lower bound `√2 < r₂(δ)` for `0 ≤ δ < constC0`. -/
theorem sqrt_two_lt_rootTwo {δ : ℝ} (h0 : 0 ≤ δ) (hC : δ < constC0) :
    Real.sqrt 2 < rootTwo δ := by
  rw [← rootTwo_constC0]
  exact strictAntiOn_rootTwo ⟨h0, hC.le⟩ ⟨constC0_pos.le, le_rfl⟩ hC

/-- `rootOne` is strictly increasing on `[0, constC0]`. -/
theorem strictMonoOn_rootOne : StrictMonoOn rootOne (Set.Icc 0 constC0) := by
  have hrep : ∀ δ, 0 ≤ δ → δ ≤ constC0 →
      rootOne δ = 4 * (1 + δ) / (3 - 2 * δ + Real.sqrt (discDelta δ)) := by
    intro δ h0 hC
    have hδ1 : δ < 1 := lt_of_le_of_lt hC constC0_lt_one
    have hden_pos : 0 < 3 - 2 * δ + Real.sqrt (discDelta δ) :=
      add_pos_of_pos_of_nonneg (by linarith) (Real.sqrt_nonneg _)
    have h1_pos : 0 < 1 + δ := by linarith
    have hsq : Real.sqrt (discDelta δ) ^ 2 = discDelta δ :=
      Real.sq_sqrt (discDelta_pos_of_mem_Icc h0 hC).le
    rw [rootOne_def, ← discDelta_def, eq_div_iff hden_pos.ne']
    have hnum :
        (3 - 2 * δ - Real.sqrt (discDelta δ)) * (3 - 2 * δ + Real.sqrt (discDelta δ)) =
          8 * (1 + δ) ^ 3 := by
      calc
        (3 - 2 * δ - Real.sqrt (discDelta δ)) * (3 - 2 * δ + Real.sqrt (discDelta δ))
          = (3 - 2 * δ) ^ 2 - Real.sqrt (discDelta δ) ^ 2 := by ring
        _ = (3 - 2 * δ) ^ 2 - discDelta δ := by rw [hsq]
        _ = 8 * (1 + δ) ^ 3 := by rw [discDelta_def]; ring
    field_simp [h1_pos.ne']
    nlinarith [hnum]
  intro a ha b hb hab
  rw [hrep a ha.1 ha.2, hrep b hb.1 hb.2]
  have hb1 : b < 1 := lt_of_le_of_lt hb.2 constC0_lt_one
  have hdisc_lt : discDelta b < discDelta a := strictAntiOn_discDelta ha hb hab
  have hsqrt_lt : Real.sqrt (discDelta b) < Real.sqrt (discDelta a) :=
    Real.sqrt_lt_sqrt (discDelta_pos_of_mem_Icc hb.1 hb.2).le hdisc_lt
  have hnum_lt : 4 * (1 + a) < 4 * (1 + b) := by linarith
  have hden_lt : 3 - 2 * b + Real.sqrt (discDelta b) < 3 - 2 * a + Real.sqrt (discDelta a) := by
    linarith
  have hnum_pos : 0 < 4 * (1 + a) := by linarith [ha.1]
  have hden_pos : 0 < 3 - 2 * b + Real.sqrt (discDelta b) :=
    add_pos_of_pos_of_nonneg (by linarith) (Real.sqrt_nonneg _)
  exact div_lt_div₀ hnum_lt hden_lt.le (lt_trans hnum_pos hnum_lt).le hden_pos

/-- Lower bound `1 ≤ r₁(δ)` for `0 ≤ δ ≤ constC0`. -/
theorem one_le_rootOne {δ : ℝ} (h0 : 0 ≤ δ) (hC : δ ≤ constC0) :
    1 ≤ rootOne δ := by
  have hzero : rootOne 0 = 1 := by
    rw [rootOne_def]
    norm_num
  rw [← hzero]
  exact strictMonoOn_rootOne.monotoneOn ⟨le_rfl, constC0_pos.le⟩ ⟨h0, hC⟩ h0

/-- Vieta product `r₁(δ) * r₂(δ) = 2 / (1 + δ)` for `0 ≤ δ ≤ constC0`. -/
theorem rootOne_mul_rootTwo {δ : ℝ} (h0 : 0 ≤ δ) (hC : δ ≤ constC0) :
    rootOne δ * rootTwo δ = 2 / (1 + δ) := by
  have hdisc : 0 ≤ discDelta δ := (discDelta_pos_of_mem_Icc h0 hC).le
  have hsq : Real.sqrt (discDelta δ) ^ 2 = discDelta δ := Real.sq_sqrt hdisc
  have h1 : 1 + δ ≠ 0 := by linarith
  have h4 : 4 * (1 + δ) ^ 4 ≠ 0 := by positivity
  rw [rootOne_def, rootTwo_def, ← discDelta_def]
  calc
    (3 - 2 * δ - Real.sqrt (discDelta δ)) / (2 * (1 + δ) ^ 2) *
        ((3 - 2 * δ + Real.sqrt (discDelta δ)) / (2 * (1 + δ) ^ 2))
      = ((3 - 2 * δ) ^ 2 - Real.sqrt (discDelta δ) ^ 2) / (4 * (1 + δ) ^ 4) := by
          rw [div_mul_div_comm]
          congr 1 <;> ring
    _ = ((3 - 2 * δ) ^ 2 - discDelta δ) / (4 * (1 + δ) ^ 4) := by rw [hsq]
    _ = 8 * (1 + δ) ^ 3 / (4 * (1 + δ) ^ 4) := by rw [discDelta_def]; ring
    _ = 2 / (1 + δ) := by rw [div_eq_div_iff h4 h1]; ring

/-- Relation `f(δ) = 1 - log₂(r₂(δ))` for `0 ≤ δ ≤ constC0`. -/
theorem fDelta_eq_one_sub_logb_rootTwo {δ : ℝ} (h0 : 0 ≤ δ) (hC : δ ≤ constC0) :
    fDelta δ = 1 - Real.logb 2 (rootTwo δ) := by
  have hδ1 : δ < 1 := lt_of_le_of_lt hC constC0_lt_one
  have hden_pos : 0 < 3 - 2 * δ + Real.sqrt (discDelta δ) :=
    add_pos_of_pos_of_nonneg (by linarith) (Real.sqrt_nonneg _)
  have h1 : 1 + δ ≠ 0 := by linarith
  have harg :
      (2 * δ + 2) ^ 2 / (3 - 2 * δ + Real.sqrt ((3 - 2 * δ) ^ 2 - (2 * δ + 2) ^ 3)) =
        2 / rootTwo δ := by
    rw [rootTwo_def, ← discDelta_def, ← discDelta_eq]
    field_simp [h1, hden_pos.ne']
    ring
  rw [fDelta_def, harg, Real.logb_div (by norm_num) (rootTwo_pos_of_mem_Icc h0 hC).ne',
    Real.logb_self_eq_one (by norm_num)]

/-- Exact boundary value `f(0) = 0`. -/
theorem fDelta_zero : fDelta 0 = 0 := by
  have hrt : rootTwo 0 = 2 := by rw [rootTwo_def]; norm_num
  rw [fDelta_eq_one_sub_logb_rootTwo le_rfl constC0_pos.le, hrt,
    Real.logb_self_eq_one (by norm_num), sub_self]

/-- Exact boundary value `f(constC0) = 1 / 2`. -/
theorem fDelta_constC0 : fDelta constC0 = 1 / 2 := by
  rw [fDelta_eq_one_sub_logb_rootTwo constC0_pos.le le_rfl, rootTwo_constC0,
    Real.sqrt_eq_rpow, Real.logb_rpow (by norm_num) (by norm_num)]
  norm_num

/-- `fDelta` is strictly increasing on `[0, constC0]`. -/
theorem strictMonoOn_fDelta : StrictMonoOn fDelta (Set.Icc 0 constC0) := by
  intro a ha b hb hab
  rw [fDelta_eq_one_sub_logb_rootTwo ha.1 ha.2, fDelta_eq_one_sub_logb_rootTwo hb.1 hb.2]
  have hrt_lt : rootTwo b < rootTwo a := strictAntiOn_rootTwo ha hb hab
  have hlog_lt : Real.logb 2 (rootTwo b) < Real.logb 2 (rootTwo a) :=
    Real.logb_lt_logb (by norm_num) (rootTwo_pos_of_mem_Icc hb.1 hb.2) hrt_lt
  linarith

/-- Nonnegativity `0 ≤ f(δ)` on `[0, constC0]`. -/
theorem fDelta_nonneg {δ : ℝ} (h0 : 0 ≤ δ) (hC : δ ≤ constC0) : 0 ≤ fDelta δ := by
  rw [← fDelta_zero]
  exact strictMonoOn_fDelta.monotoneOn ⟨le_rfl, constC0_pos.le⟩ ⟨h0, hC⟩ h0

/-- Strict upper bound `f(δ) < 1 / 2` for `0 ≤ δ < constC0`. -/
theorem fDelta_lt_half {δ : ℝ} (h0 : 0 ≤ δ) (hC : δ < constC0) : fDelta δ < 1 / 2 := by
  rw [← fDelta_constC0]
  exact strictMonoOn_fDelta ⟨h0, hC.le⟩ ⟨constC0_pos.le, le_rfl⟩ hC

/-- Comparison `log₂(r₁(δ)) ≤ f(δ)` for `0 ≤ δ ≤ constC0`. -/
theorem logb_rootOne_le_fDelta {δ : ℝ} (h0 : 0 ≤ δ) (hC : δ ≤ constC0) :
    Real.logb 2 (rootOne δ) ≤ fDelta δ := by
  have hr1_pos : 0 < rootOne δ := lt_of_lt_of_le zero_lt_one (one_le_rootOne h0 hC)
  have hr2_pos : 0 < rootTwo δ := rootTwo_pos_of_mem_Icc h0 hC
  have h1_pos : 0 < 1 + δ := by linarith
  have hprod : rootOne δ * rootTwo δ = 2 / (1 + δ) := rootOne_mul_rootTwo h0 hC
  have hle : 2 / (1 + δ) ≤ 2 := div_le_self (by norm_num) (by linarith)
  have hlog_le : Real.logb 2 (rootOne δ * rootTwo δ) ≤ 1 := by
    rw [hprod]
    calc
      Real.logb 2 (2 / (1 + δ)) ≤ Real.logb 2 2 :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hle
      _ = 1 := Real.logb_self_eq_one (by norm_num)
  rw [Real.logb_mul hr1_pos.ne' hr2_pos.ne'] at hlog_le
  rw [fDelta_eq_one_sub_logb_rootTwo h0 hC]
  linarith

/-- Perturbed-quadratic dichotomy helper: for `0 ≤ δ < constC0` and `η > 0`, there exist
`ε > 0` and separating thresholds `0 < r₁ < r₂` with `r₁ < r₁(δ) + η`, `r₂(δ) - η < r₂`, and
`1 < r₂` such that every `z > 0` satisfying
`((1 + δ)^2 + ε) z^2 - (3 - 2δ - ε) z + 2(1 + δ) ≥ 0` obeys `z ≤ r₁ ∨ r₂ ≤ z`. -/
theorem exists_perturbed_quad_dichotomy {δ η : ℝ} (h0 : 0 ≤ δ) (hC : δ < constC0) (hη : 0 < η) :
    ∃ ε > 0, ∃ r₁ r₂ : ℝ,
      r₁ < r₂ ∧ r₁ < rootOne δ + η ∧ rootTwo δ - η < r₂ ∧ 1 < r₂ ∧ 0 < r₁ ∧
        ∀ z : ℝ, 0 < z →
          0 ≤ ((1 + δ) ^ 2 + ε) * z ^ 2 - (3 - 2 * δ - ε) * z + 2 * (1 + δ) →
          z ≤ r₁ ∨ r₂ ≤ z := by
  have hr12 : rootOne δ < rootTwo δ := rootOne_lt_rootTwo h0 hC.le
  have hr1_ge : 1 ≤ rootOne δ := one_le_rootOne h0 hC.le
  let θ : ℝ := min (η / 2) ((rootTwo δ - rootOne δ) / 4)
  have hθ_pos : 0 < θ := lt_min (by linarith) (by linarith)
  have hθ_eta : θ ≤ η / 2 := min_le_left _ _
  have hθ_gap : θ ≤ (rootTwo δ - rootOne δ) / 4 := min_le_right _ _
  let r₁ : ℝ := rootOne δ + θ
  let r₂ : ℝ := rootTwo δ - θ
  have hr₁_lt_r₂ : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
  have hr₁_eta : r₁ < rootOne δ + η := by dsimp [r₁]; linarith
  have hr₂_eta : rootTwo δ - η < r₂ := by dsimp [r₂]; linarith
  have h0_lt_r₁ : 0 < r₁ := by dsimp [r₁]; linarith
  have h1_lt_r₂ : 1 < r₂ := by linarith
  have h1_pos : 0 < 1 + δ := by linarith
  have hden_pos : 0 < r₂ ^ 2 + r₂ := by positivity
  let ε : ℝ := (1 + δ) ^ 2 * θ ^ 2 / (r₂ ^ 2 + r₂)
  have hε_pos : 0 < ε := div_pos (mul_pos (sq_pos_of_pos h1_pos) (sq_pos_of_pos hθ_pos)) hden_pos
  refine ⟨ε, hε_pos, r₁, r₂, hr₁_lt_r₂, hr₁_eta, hr₂_eta, h1_lt_r₂, h0_lt_r₁, ?_⟩
  intro z hz_pos hquad
  by_contra hnot
  rw [not_or, not_le, not_le] at hnot
  obtain ⟨hr₁_z, hz_r₂⟩ := hnot
  have hsum : rootOne δ + rootTwo δ = (3 - 2 * δ) / (1 + δ) ^ 2 := by
    rw [rootOne_def, rootTwo_def]
    field_simp [h1_pos.ne']
    ring
  have hmul : rootOne δ * rootTwo δ = 2 / (1 + δ) := rootOne_mul_rootTwo h0 hC.le
  have hfact :
      (1 + δ) ^ 2 * z ^ 2 - (3 - 2 * δ) * z + 2 * (1 + δ) =
        -((1 + δ) ^ 2 * (z - rootOne δ) * (rootTwo δ - z)) := by
    have heq :
        (1 + δ) ^ 2 * ((z - rootOne δ) * (z - rootTwo δ)) =
          (1 + δ) ^ 2 * z ^ 2 - (1 + δ) ^ 2 * (rootOne δ + rootTwo δ) * z +
            (1 + δ) ^ 2 * (rootOne δ * rootTwo δ) := by ring
    rw [hsum, hmul] at heq
    have heq2 :
        (1 + δ) ^ 2 * ((z - rootOne δ) * (z - rootTwo δ)) =
          (1 + δ) ^ 2 * z ^ 2 - (3 - 2 * δ) * z + 2 * (1 + δ) := by
      rw [heq]
      field_simp [h1_pos.ne']
    linarith [heq2]
  have hleft : θ < z - rootOne δ := by dsimp [r₁] at hr₁_z; linarith
  have hright : θ < rootTwo δ - z := by dsimp [r₂] at hz_r₂; linarith
  have hprod_gt : θ ^ 2 < (z - rootOne δ) * (rootTwo δ - z) := by
    have hmul_θ : θ * θ < (z - rootOne δ) * (rootTwo δ - z) :=
      mul_lt_mul'' hleft hright hθ_pos.le hθ_pos.le
    linarith
  have hmain_lt :
      (1 + δ) ^ 2 * z ^ 2 - (3 - 2 * δ) * z + 2 * (1 + δ) < -((1 + δ) ^ 2 * θ ^ 2) := by
    rw [hfact]
    have hpos_sq : 0 < (1 + δ) ^ 2 := sq_pos_of_pos h1_pos
    nlinarith
  have hpert_lt : ε * (z ^ 2 + z) < (1 + δ) ^ 2 * θ ^ 2 := by
    have hz_poly : z ^ 2 + z < r₂ ^ 2 + r₂ := by nlinarith
    have heps_eq : ε * (r₂ ^ 2 + r₂) = (1 + δ) ^ 2 * θ ^ 2 := by
      dsimp [ε]; exact div_mul_cancel₀ _ hden_pos.ne'
    have hmul_lt : ε * (z ^ 2 + z) < ε * (r₂ ^ 2 + r₂) := mul_lt_mul_of_pos_left hz_poly hε_pos
    linarith
  have hdecomp :
      ((1 + δ) ^ 2 + ε) * z ^ 2 - (3 - 2 * δ - ε) * z + 2 * (1 + δ) =
        ((1 + δ) ^ 2 * z ^ 2 - (3 - 2 * δ) * z + 2 * (1 + δ)) + ε * (z ^ 2 + z) := by
    ring
  linarith

end AnalyticHelpers

end Papers.arxiv_2210_09680
