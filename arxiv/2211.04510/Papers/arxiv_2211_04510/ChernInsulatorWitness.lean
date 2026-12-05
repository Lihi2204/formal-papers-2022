module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruihua Fan, Pengfei Zhang, Yingfei Gu,
   "Generalized Real-space Chern Number Formula and Entanglement Hamiltonian", arXiv:2211.04510
   (v1), https://arxiv.org/abs/2211.04510, DOI: https://doi.org/10.21468/SciPostPhys.15.6.249.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04510.QwzDecay
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exact Real-Space Chern Number Witness for the QWZ Chern Insulator

Evaluates Kitaev's real-space Chern number $\nu(\text{qwzProjector}) = 1$ (Section 2.1, Eq. 2.4)
by applying `tknn_formula` to `qwzBlochProjector`, expressing the Berry curvature integrand
$\mathrm{tr}(\tilde{P}[\partial_x \tilde{P}, \partial_y \tilde{P}]) =
-\frac{i}{2} \hat{d} \cdot (\partial_x \hat{d} \times \partial_y \hat{d})$ as an exact exterior
derivative $d\omega$ away from the south-pole singularity $(0,0) \in [-\pi,\pi]^2$, collapsing
the punctured Brillouin-zone integral via Fubini's theorem and the Fundamental Theorem of
Calculus to the boundary of $[-\varepsilon, \varepsilon]^2$, and passing to the limit
$\varepsilon \to 0^+$ via Jordan's inequality and dominated convergence.

## Main declarations

- `qwzBerryCurv`, `qwzBerryCurv_def`: signed Berry curvature scalar
  $\hat{d} \cdot (\partial_x \hat{d} \times \partial_y \hat{d})$ and its defining identity.
- `qwzBerryTrace_eq`: pointwise Berry curvature trace identity on $\mathbb{R}^2$.
- `qwzProjector_chern_eq_one`: $\nu(\text{qwzProjector}) = 1$.
- `qwzProjector_chern_ne_zero`: $\nu(\text{qwzProjector}) \neq 0$.
-/

public section

noncomputable section

open Complex Filter Topology InnerProductSpace MeasureTheory
open scoped BigOperators Matrix ENNReal NNReal

namespace Papers.arxiv_2211_04510

/-! ### Pointwise Berry curvature trace identity -/

/-- Scalar Berry curvature $\hat{d} \cdot (\partial_x \hat{d} \times \partial_y \hat{d})$
of the two-band QWZ Bloch vector on $\mathbb{R}^2$. -/
def qwzBerryCurv (q : ℝ × ℝ) : ℝ :=
  (Real.cos q.1 * Real.cos q.2 - Real.cos q.1 - Real.cos q.2) / qwzNorm q ^ 3

theorem qwzBerryCurv_def (q : ℝ × ℝ) :
    qwzBerryCurv q =
      (Real.cos q.1 * Real.cos q.2 - Real.cos q.1 - Real.cos q.2) / qwzNorm q ^ 3 := by
  rw [qwzBerryCurv]

private lemma qwzNormSq_hasDerivAt_x (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ qwzNormSq (t, y)) (2 * Real.sin x * (1 - Real.cos y)) x := by
  simp_rw [qwzNormSq_eq]
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 - Real.cos t) (Real.sin x) x := by
    simpa using (Real.hasDerivAt_cos x).const_sub 1
  exact ((h1.const_mul 2).mul_const (1 - Real.cos y)).const_add 1

private lemma qwzNormSq_hasDerivAt_y (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ qwzNormSq (x, t)) (2 * Real.sin y * (1 - Real.cos x)) y := by
  simp_rw [qwzNormSq_eq, mul_assoc]
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 - Real.cos t) (Real.sin y) y := by
    simpa using (Real.hasDerivAt_cos y).const_sub 1
  exact (((h1.const_mul (1 - Real.cos x)).const_mul 2).const_add 1).congr_deriv (by ring)

private lemma qwzNorm_hasDerivAt_x (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ qwzNorm (t, y))
      (Real.sin x * (1 - Real.cos y) / qwzNorm (x, y)) x := by
  simp_rw [qwzNorm_def]
  have hpos : qwzNormSq (x, y) ≠ 0 := (lt_of_lt_of_le zero_lt_one (one_le_qwzNormSq _)).ne'
  have hd := (qwzNormSq_hasDerivAt_x x y).sqrt hpos
  refine hd.congr_deriv ?_
  rw [← qwzNorm_def]
  have hr : qwzNorm (x, y) ≠ 0 := qwzNorm_ne_zero (x, y)
  field_simp [hr]

private lemma qwzNorm_hasDerivAt_y (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ qwzNorm (x, t))
      (Real.sin y * (1 - Real.cos x) / qwzNorm (x, y)) y := by
  simp_rw [qwzNorm_def]
  have hpos : qwzNormSq (x, y) ≠ 0 := (lt_of_lt_of_le zero_lt_one (one_le_qwzNormSq _)).ne'
  have hd := (qwzNormSq_hasDerivAt_y x y).sqrt hpos
  refine hd.congr_deriv ?_
  rw [← qwzNorm_def]
  have hr : qwzNorm (x, y) ≠ 0 := qwzNorm_ne_zero (x, y)
  field_simp [hr]

private lemma partialX_mat_qwzTildeP (q : ℝ × ℝ) :
    let r := qwzNorm q
    let rx := Real.sin q.1 * (1 - Real.cos q.2) / r
    let nx₁ : ℂ := (((Real.cos q.1 * r - qwzD₁ q * rx) / r ^ 2 : ℝ) : ℂ)
    let nx₂ : ℂ := (((0 * r - qwzD₂ q * rx) / r ^ 2 : ℝ) : ℂ)
    let nx₃ : ℂ := (((Real.sin q.1 * r - qwzD₃ q * rx) / r ^ 2 : ℝ) : ℂ)
    partialX_mat qwzTildeP q =
      !![-nx₃ / 2, -(nx₁ - Complex.I * nx₂) / 2;
         -(nx₁ + Complex.I * nx₂) / 2, nx₃ / 2] := by
  rcases q with ⟨x, y⟩
  dsimp only
  set r := qwzNorm (x, y)
  set rx := Real.sin x * (1 - Real.cos y) / r
  have hr : ∀ t : ℝ, qwzNorm (t, y) ≠ 0 := fun t ↦ qwzNorm_ne_zero (t, y)
  have h1 : HasDerivAt (fun t : ℝ ↦ qwzD₁ (t, y) / qwzNorm (t, y))
      ((Real.cos x * r - qwzD₁ (x, y) * rx) / r ^ 2) x := by
    have hd1 : HasDerivAt (fun t : ℝ ↦ qwzD₁ (t, y)) (Real.cos x) x := by
      simp_rw [qwzD₁_def]; exact Real.hasDerivAt_sin x
    exact hd1.div (qwzNorm_hasDerivAt_x x y) (hr x)
  have h2 : HasDerivAt (fun t : ℝ ↦ qwzD₂ (t, y) / qwzNorm (t, y))
      ((0 * r - qwzD₂ (x, y) * rx) / r ^ 2) x := by
    have hd2 : HasDerivAt (fun t : ℝ ↦ qwzD₂ (t, y)) 0 x := by
      simp_rw [qwzD₂_def]; exact hasDerivAt_const x _
    exact hd2.div (qwzNorm_hasDerivAt_x x y) (hr x)
  have h3 : HasDerivAt (fun t : ℝ ↦ qwzD₃ (t, y) / qwzNorm (t, y))
      ((Real.sin x * r - qwzD₃ (x, y) * rx) / r ^ 2) x := by
    have hd3 : HasDerivAt (fun t : ℝ ↦ qwzD₃ (t, y)) (Real.sin x) x := by
      simp_rw [qwzD₃_def]
      simpa using ((Real.hasDerivAt_cos x).const_sub 1).sub_const (Real.cos y)
    exact hd3.div (qwzNorm_hasDerivAt_x x y) (hr x)
  have hc1 := h1.ofReal_comp
  have hc2 := h2.ofReal_comp
  have hc3 := h3.ofReal_comp
  rw [← Matrix.ext_iff]
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩ <;>
    simp only [partialX_mat_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  · simp_rw [qwzTildeP_00]
    rw [((hc3.const_sub (1 : ℂ)).div_const 2).deriv]
  · simp_rw [qwzTildeP_01]
    exact ((hc1.sub (hc2.const_mul Complex.I)).neg.div_const 2).deriv
  · simp_rw [qwzTildeP_10]
    exact ((hc1.add (hc2.const_mul Complex.I)).neg.div_const 2).deriv
  · simp_rw [qwzTildeP_11]
    rw [((hc3.const_add (1 : ℂ)).div_const 2).deriv]

private lemma partialY_mat_qwzTildeP (q : ℝ × ℝ) :
    let r := qwzNorm q
    let ry := Real.sin q.2 * (1 - Real.cos q.1) / r
    let ny₁ : ℂ := (((0 * r - qwzD₁ q * ry) / r ^ 2 : ℝ) : ℂ)
    let ny₂ : ℂ := (((Real.cos q.2 * r - qwzD₂ q * ry) / r ^ 2 : ℝ) : ℂ)
    let ny₃ : ℂ := (((Real.sin q.2 * r - qwzD₃ q * ry) / r ^ 2 : ℝ) : ℂ)
    partialY_mat qwzTildeP q =
      !![-ny₃ / 2, -(ny₁ - Complex.I * ny₂) / 2;
         -(ny₁ + Complex.I * ny₂) / 2, ny₃ / 2] := by
  rcases q with ⟨x, y⟩
  dsimp only
  set r := qwzNorm (x, y)
  set ry := Real.sin y * (1 - Real.cos x) / r
  have hr : ∀ t : ℝ, qwzNorm (x, t) ≠ 0 := fun t ↦ qwzNorm_ne_zero (x, t)
  have h1 : HasDerivAt (fun t : ℝ ↦ qwzD₁ (x, t) / qwzNorm (x, t))
      ((0 * r - qwzD₁ (x, y) * ry) / r ^ 2) y := by
    have hd1 : HasDerivAt (fun t : ℝ ↦ qwzD₁ (x, t)) 0 y := by
      simp_rw [qwzD₁_def]; exact hasDerivAt_const y _
    exact hd1.div (qwzNorm_hasDerivAt_y x y) (hr y)
  have h2 : HasDerivAt (fun t : ℝ ↦ qwzD₂ (x, t) / qwzNorm (x, t))
      ((Real.cos y * r - qwzD₂ (x, y) * ry) / r ^ 2) y := by
    have hd2 : HasDerivAt (fun t : ℝ ↦ qwzD₂ (x, t)) (Real.cos y) y := by
      simp_rw [qwzD₂_def]; exact Real.hasDerivAt_sin y
    exact hd2.div (qwzNorm_hasDerivAt_y x y) (hr y)
  have h3 : HasDerivAt (fun t : ℝ ↦ qwzD₃ (x, t) / qwzNorm (x, t))
      ((Real.sin y * r - qwzD₃ (x, y) * ry) / r ^ 2) y := by
    have hd3 : HasDerivAt (fun t : ℝ ↦ qwzD₃ (x, t)) (Real.sin y) y := by
      simp_rw [qwzD₃_def]
      simpa using (Real.hasDerivAt_cos y).const_sub (1 - Real.cos x)
    exact hd3.div (qwzNorm_hasDerivAt_y x y) (hr y)
  have hc1 := h1.ofReal_comp
  have hc2 := h2.ofReal_comp
  have hc3 := h3.ofReal_comp
  rw [← Matrix.ext_iff]
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩ <;>
    simp only [partialY_mat_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  · simp_rw [qwzTildeP_00]
    rw [((hc3.const_sub (1 : ℂ)).div_const 2).deriv]
  · simp_rw [qwzTildeP_01]
    exact ((hc1.sub (hc2.const_mul Complex.I)).neg.div_const 2).deriv
  · simp_rw [qwzTildeP_10]
    exact ((hc1.add (hc2.const_mul Complex.I)).neg.div_const 2).deriv
  · simp_rw [qwzTildeP_11]
    rw [((hc3.const_add (1 : ℂ)).div_const 2).deriv]

/-- Pointwise Berry curvature trace identity on $\mathbb{R}^2$:
$\mathrm{tr}(\tilde{P}[\partial_x \tilde{P}, \partial_y \tilde{P}])(q) =
-\frac{i}{2}\, \mathrm{qwzBerryCurv}(q)$. -/
theorem qwzBerryTrace_eq (q : ℝ × ℝ) :
    (qwzTildeP q *
      (partialX_mat qwzTildeP q * partialY_mat qwzTildeP q -
        partialY_mat qwzTildeP q * partialX_mat qwzTildeP q)).trace =
      -(Complex.I / 2) * (qwzBerryCurv q : ℂ) := by
  rw [partialX_mat_qwzTildeP q, partialY_mat_qwzTildeP q, qwzBerryCurv_def]
  have hr_ne : ((qwzNorm q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (qwzNorm_ne_zero q)
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    qwzTildeP_00, qwzTildeP_01, qwzTildeP_10, qwzTildeP_11, qwzD₁_def, qwzD₂_def, qwzD₃_def,
    Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_zero]
  field_simp [hr_ne]
  have hr2 : (qwzNorm q : ℂ) ^ 2 =
      1 + 2 * (1 - (Real.cos q.1 : ℂ)) * (1 - (Real.cos q.2 : ℂ)) := by
    exact_mod_cast (qwzNorm_sq q).trans (qwzNormSq_eq q)
  have hr4 : (qwzNorm q : ℂ) ^ 4 =
      (1 + 2 * (1 - (Real.cos q.1 : ℂ)) * (1 - (Real.cos q.2 : ℂ))) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hr2]
  have hsx : (Real.sin q.1 : ℂ) ^ 2 = 1 - (Real.cos q.1 : ℂ) ^ 2 := by
    exact_mod_cast Real.sin_sq q.1
  have hsy : (Real.sin q.2 : ℂ) ^ 2 = 1 - (Real.cos q.2 : ℂ) ^ 2 := by
    exact_mod_cast Real.sin_sq q.2
  ring_nf
  rw [hr4, hsx, hsy]
  ring

/-! ### Exact exterior derivative away from `(0, 0)` -/

private def qwzDenom (q : ℝ × ℝ) : ℝ := qwzNorm q * (qwzNorm q + qwzD₃ q)

private def qwzAlpha (q : ℝ × ℝ) : ℝ := -(Real.sin q.2 * Real.cos q.1) / qwzDenom q

private def qwzBeta (q : ℝ × ℝ) : ℝ := (Real.sin q.1 * Real.cos q.2) / qwzDenom q

private def qwzBetaDerivX (q : ℝ × ℝ) : ℝ :=
  let r := qwzNorm q
  let rx := Real.sin q.1 * (1 - Real.cos q.2) / r
  let denomX := rx * (r + qwzD₃ q) + r * (rx + Real.sin q.1)
  (Real.cos q.1 * Real.cos q.2 * qwzDenom q - Real.sin q.1 * Real.cos q.2 * denomX) /
    qwzDenom q ^ 2

private def qwzAlphaDerivY (q : ℝ × ℝ) : ℝ :=
  let r := qwzNorm q
  let ry := Real.sin q.2 * (1 - Real.cos q.1) / r
  let denomY := ry * (r + qwzD₃ q) + r * (ry + Real.sin q.2)
  (-(Real.cos q.2 * Real.cos q.1) * qwzDenom q -
    (-(Real.sin q.2 * Real.cos q.1)) * denomY) / qwzDenom q ^ 2

private lemma qwzNorm_add_d3_nonneg (q : ℝ × ℝ) : 0 ≤ qwzNorm q + qwzD₃ q := by
  have hsq : qwzD₃ q ^ 2 ≤ qwzNorm q ^ 2 := by
    rw [qwzNorm_sq, qwzNormSq_def]
    linarith [sq_nonneg (qwzD₁ q), sq_nonneg (qwzD₂ q)]
  have hle : |qwzD₃ q| ≤ qwzNorm q := by
    rw [← abs_of_pos (qwzNorm_pos q)]
    exact sq_le_sq.mp hsq
  linarith [neg_abs_le (qwzD₃ q)]

private lemma qwzNorm_add_d3_pos_of_box {q : ℝ × ℝ}
    (hx : q.1 ∈ Set.Icc (-Real.pi) Real.pi) (hy : q.2 ∈ Set.Icc (-Real.pi) Real.pi)
    (hne : q.1 ≠ 0 ∨ q.2 ≠ 0) : 0 < qwzNorm q + qwzD₃ q := by
  rcases q with ⟨x, y⟩
  dsimp only at hx hy hne ⊢
  have hpos_of_sin : ∀ {a : ℝ}, a ∈ Set.Icc (-Real.pi) Real.pi → a ≠ 0 →
      (a = -Real.pi ∨ a = Real.pi) ∨ Real.sin a ≠ 0 := fun {a} ha h0 ↦ by
    rcases eq_or_ne a (-Real.pi) with rfl | hnp
    · exact Or.inl (Or.inl rfl)
    · rcases eq_or_ne a Real.pi with rfl | hp
      · exact Or.inl (Or.inr rfl)
      · right
        rcases lt_or_gt_of_ne h0 with hlt | hgt
        · exact (Real.sin_neg_of_neg_of_neg_pi_lt hlt
            (lt_of_le_of_ne ha.1 hnp.symm)).ne
        · exact (Real.sin_pos_of_pos_of_lt_pi hgt
            (lt_of_le_of_ne ha.2 hp)).ne'
  have hfrom_d3_pos : ∀ p : ℝ × ℝ, 0 < qwzD₃ p → 0 < qwzNorm p + qwzD₃ p := fun p hd ↦
    add_pos (qwzNorm_pos p) hd
  have hfrom_d12 : ∀ p : ℝ × ℝ, qwzD₁ p ≠ 0 ∨ qwzD₂ p ≠ 0 → 0 < qwzNorm p + qwzD₃ p :=
    fun p hd ↦ by
      have hlt : qwzD₃ p ^ 2 < qwzNorm p ^ 2 := by
        rw [qwzNorm_sq, qwzNormSq_def]
        rcases hd with h1 | h2
        · linarith [sq_pos_iff.mpr h1, sq_nonneg (qwzD₂ p)]
        · linarith [sq_pos_iff.mpr h2, sq_nonneg (qwzD₁ p)]
      have habs : |qwzD₃ p| < qwzNorm p := by
        rw [← abs_of_pos (qwzNorm_pos p)]
        exact sq_lt_sq.mp hlt
      linarith [neg_abs_le (qwzD₃ p)]
  rcases hne with hx0 | hy0
  · rcases hpos_of_sin hx hx0 with (rfl | rfl) | hsx
    · refine hfrom_d3_pos _ ?_
      rw [qwzD₃_def, Real.cos_neg, Real.cos_pi]
      linarith [Real.cos_le_one y]
    · refine hfrom_d3_pos _ ?_
      rw [qwzD₃_def, Real.cos_pi]
      linarith [Real.cos_le_one y]
    · exact hfrom_d12 _ (Or.inl (by rwa [qwzD₁_def]))
  · rcases hpos_of_sin hy hy0 with (rfl | rfl) | hsy
    · refine hfrom_d3_pos _ ?_
      rw [qwzD₃_def, Real.cos_neg, Real.cos_pi]
      linarith [Real.cos_le_one x]
    · refine hfrom_d3_pos _ ?_
      rw [qwzD₃_def, Real.cos_pi]
      linarith [Real.cos_le_one x]
    · exact hfrom_d12 _ (Or.inr (by rwa [qwzD₂_def]))

private lemma qwzDenom_pos_of_pos {q : ℝ × ℝ} (h : 0 < qwzNorm q + qwzD₃ q) :
    0 < qwzDenom q :=
  mul_pos (qwzNorm_pos q) h

private lemma qwzBeta_hasDerivAt_x {x y : ℝ} (h : 0 < qwzNorm (x, y) + qwzD₃ (x, y)) :
    HasDerivAt (fun t : ℝ ↦ qwzBeta (t, y)) (qwzBetaDerivX (x, y)) x := by
  have hnum : HasDerivAt (fun t : ℝ ↦ Real.sin t * Real.cos y) (Real.cos x * Real.cos y) x :=
    (Real.hasDerivAt_sin x).mul_const _
  have hd3 : HasDerivAt (fun t : ℝ ↦ qwzD₃ (t, y)) (Real.sin x) x := by
    simp_rw [qwzD₃_def]
    simpa using ((Real.hasDerivAt_cos x).const_sub 1).sub_const (Real.cos y)
  have hden : HasDerivAt (fun t : ℝ ↦ qwzDenom (t, y))
      ((Real.sin x * (1 - Real.cos y) / qwzNorm (x, y)) * (qwzNorm (x, y) + qwzD₃ (x, y)) +
        qwzNorm (x, y) * (Real.sin x * (1 - Real.cos y) / qwzNorm (x, y) + Real.sin x)) x :=
    (qwzNorm_hasDerivAt_x x y).mul ((qwzNorm_hasDerivAt_x x y).add hd3)
  exact hnum.div hden (qwzDenom_pos_of_pos h).ne'

private lemma qwzAlpha_hasDerivAt_y {x y : ℝ} (h : 0 < qwzNorm (x, y) + qwzD₃ (x, y)) :
    HasDerivAt (fun t : ℝ ↦ qwzAlpha (x, t)) (qwzAlphaDerivY (x, y)) y := by
  have hnum : HasDerivAt (fun t : ℝ ↦ -(Real.sin t * Real.cos x))
      (-(Real.cos y * Real.cos x)) y :=
    ((Real.hasDerivAt_sin y).mul_const _).neg
  have hd3 : HasDerivAt (fun t : ℝ ↦ qwzD₃ (x, t)) (Real.sin y) y := by
    simp_rw [qwzD₃_def]
    simpa using (Real.hasDerivAt_cos y).const_sub (1 - Real.cos x)
  have hden : HasDerivAt (fun t : ℝ ↦ qwzDenom (x, t))
      ((Real.sin y * (1 - Real.cos x) / qwzNorm (x, y)) * (qwzNorm (x, y) + qwzD₃ (x, y)) +
        qwzNorm (x, y) * (Real.sin y * (1 - Real.cos x) / qwzNorm (x, y) + Real.sin y)) y :=
    (qwzNorm_hasDerivAt_y x y).mul ((qwzNorm_hasDerivAt_y x y).add hd3)
  exact hnum.div hden (qwzDenom_pos_of_pos h).ne'

private lemma qwzBerryCurv_eq_sub {q : ℝ × ℝ} (h : 0 < qwzNorm q + qwzD₃ q) :
    qwzBerryCurv q = qwzBetaDerivX q - qwzAlphaDerivY q := by
  rw [qwzBerryCurv_def, qwzBetaDerivX, qwzAlphaDerivY, qwzDenom, qwzD₃_def]
  set r := qwzNorm q
  have hr_ne : r ≠ 0 := qwzNorm_ne_zero q
  have hden_ne : r + (1 - Real.cos q.1 - Real.cos q.2) ≠ 0 := by
    simpa [qwzD₃_def] using h.ne'
  have hr2 : r ^ 2 = 1 + 2 * (1 - Real.cos q.1) * (1 - Real.cos q.2) := by
    rw [qwzNorm_sq, qwzNormSq_eq]
  have hr3 : r ^ 3 = r * r ^ 2 := by ring
  field_simp [hr_ne, hden_ne]
  ring_nf
  simp only [hr3, hr2, Real.sin_sq]
  ring

private lemma qwzBeta_continuousOn {s : Set (ℝ × ℝ)}
    (hs : ∀ q ∈ s, 0 < qwzNorm q + qwzD₃ q) : ContinuousOn qwzBeta s := by
  intro q hq
  have hc_norm : Continuous qwzNorm := (qwzNorm_contDiff (n := 0)).continuous
  have hc_d3 : Continuous qwzD₃ := (qwzD₃_contDiff (n := 0)).continuous
  refine (((Real.continuous_sin.comp continuous_fst).mul
    (Real.continuous_cos.comp continuous_snd)).continuousAt.div
    ((hc_norm.mul (hc_norm.add hc_d3)).continuousAt)
    (qwzDenom_pos_of_pos (hs q hq)).ne').continuousWithinAt

private lemma qwzAlpha_continuousOn {s : Set (ℝ × ℝ)}
    (hs : ∀ q ∈ s, 0 < qwzNorm q + qwzD₃ q) : ContinuousOn qwzAlpha s := by
  intro q hq
  have hc_norm : Continuous qwzNorm := (qwzNorm_contDiff (n := 0)).continuous
  have hc_d3 : Continuous qwzD₃ := (qwzD₃_contDiff (n := 0)).continuous
  refine ((((Real.continuous_sin.comp continuous_snd).mul
    (Real.continuous_cos.comp continuous_fst)).neg).continuousAt.div
    ((hc_norm.mul (hc_norm.add hc_d3)).continuousAt)
    (qwzDenom_pos_of_pos (hs q hq)).ne').continuousWithinAt

private lemma qwzBetaDerivX_continuousOn {s : Set (ℝ × ℝ)}
    (hs : ∀ q ∈ s, 0 < qwzNorm q + qwzD₃ q) : ContinuousOn qwzBetaDerivX s := by
  intro q hq
  have hc_norm : Continuous qwzNorm := (qwzNorm_contDiff (n := 0)).continuous
  have hc_d3 : Continuous qwzD₃ := (qwzD₃_contDiff (n := 0)).continuous
  have hden : Continuous qwzDenom := hc_norm.mul (hc_norm.add hc_d3)
  have hsin1 : Continuous (fun p : ℝ × ℝ ↦ Real.sin p.1) := Real.continuous_sin.comp continuous_fst
  have hcos1 : Continuous (fun p : ℝ × ℝ ↦ Real.cos p.1) := Real.continuous_cos.comp continuous_fst
  have hcos2 : Continuous (fun p : ℝ × ℝ ↦ Real.cos p.2) := Real.continuous_cos.comp continuous_snd
  have hrx : Continuous (fun p : ℝ × ℝ ↦ Real.sin p.1 * (1 - Real.cos p.2) / qwzNorm p) :=
    (hsin1.mul (continuous_const.sub hcos2)).div hc_norm qwzNorm_ne_zero
  have hnum : Continuous (fun p : ℝ × ℝ ↦
      Real.cos p.1 * Real.cos p.2 * qwzDenom p -
        Real.sin p.1 * Real.cos p.2 *
          (Real.sin p.1 * (1 - Real.cos p.2) / qwzNorm p * (qwzNorm p + qwzD₃ p) +
            qwzNorm p * (Real.sin p.1 * (1 - Real.cos p.2) / qwzNorm p + Real.sin p.1))) :=
    ((hcos1.mul hcos2).mul hden).sub
      ((hsin1.mul hcos2).mul ((hrx.mul (hc_norm.add hc_d3)).add (hc_norm.mul (hrx.add hsin1))))
  exact (hnum.continuousAt.div (hden.pow 2).continuousAt
    (pow_ne_zero 2 (qwzDenom_pos_of_pos (hs q hq)).ne')).continuousWithinAt

private lemma qwzAlphaDerivY_continuousOn {s : Set (ℝ × ℝ)}
    (hs : ∀ q ∈ s, 0 < qwzNorm q + qwzD₃ q) : ContinuousOn qwzAlphaDerivY s := by
  intro q hq
  have hc_norm : Continuous qwzNorm := (qwzNorm_contDiff (n := 0)).continuous
  have hc_d3 : Continuous qwzD₃ := (qwzD₃_contDiff (n := 0)).continuous
  have hden : Continuous qwzDenom := hc_norm.mul (hc_norm.add hc_d3)
  have hsin2 : Continuous (fun p : ℝ × ℝ ↦ Real.sin p.2) := Real.continuous_sin.comp continuous_snd
  have hcos1 : Continuous (fun p : ℝ × ℝ ↦ Real.cos p.1) := Real.continuous_cos.comp continuous_fst
  have hcos2 : Continuous (fun p : ℝ × ℝ ↦ Real.cos p.2) := Real.continuous_cos.comp continuous_snd
  have hry : Continuous (fun p : ℝ × ℝ ↦ Real.sin p.2 * (1 - Real.cos p.1) / qwzNorm p) :=
    (hsin2.mul (continuous_const.sub hcos1)).div hc_norm qwzNorm_ne_zero
  have hnum : Continuous (fun p : ℝ × ℝ ↦
      -(Real.cos p.2 * Real.cos p.1) * qwzDenom p -
        -(Real.sin p.2 * Real.cos p.1) *
          (Real.sin p.2 * (1 - Real.cos p.1) / qwzNorm p * (qwzNorm p + qwzD₃ p) +
            qwzNorm p * (Real.sin p.2 * (1 - Real.cos p.1) / qwzNorm p + Real.sin p.2))) :=
    (((hcos2.mul hcos1).neg).mul hden).sub
      (((hsin2.mul hcos1).neg).mul
        ((hry.mul (hc_norm.add hc_d3)).add (hc_norm.mul (hry.add hsin2))))
  exact (hnum.continuousAt.div (hden.pow 2).continuousAt
    (pow_ne_zero 2 (qwzDenom_pos_of_pos (hs q hq)).ne')).continuousWithinAt

/-! ### Rectangle splitting, FTC, and boundary reduction -/

private lemma qwzBerryCurv_continuous : Continuous qwzBerryCurv := by
  rw [show qwzBerryCurv = fun q ↦
      (Real.cos q.1 * Real.cos q.2 - Real.cos q.1 - Real.cos q.2) / qwzNorm q ^ 3 from
    funext qwzBerryCurv_def]
  have hcos1 : Continuous (fun q : ℝ × ℝ ↦ Real.cos q.1) := Real.continuous_cos.comp continuous_fst
  have hcos2 : Continuous (fun q : ℝ × ℝ ↦ Real.cos q.2) := Real.continuous_cos.comp continuous_snd
  exact (((hcos1.mul hcos2).sub hcos1).sub hcos2).div
    ((qwzNorm_contDiff (n := 0)).continuous.pow 3) (fun q ↦ pow_ne_zero 3 (qwzNorm_ne_zero q))

private lemma rect_integral_exact_form {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hpos : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, 0 < qwzNorm (x, y) + qwzD₃ (x, y)) :
    (∫ x in a..b, ∫ y in c..d, qwzBerryCurv (x, y)) =
      ((∫ y in c..d, qwzBeta (b, y)) - (∫ y in c..d, qwzBeta (a, y))) -
        ((∫ x in a..b, qwzAlpha (x, d)) - (∫ x in a..b, qwzAlpha (x, c))) := by
  have hs : ∀ q ∈ Set.Icc a b ×ˢ Set.Icc c d, 0 < qwzNorm q + qwzD₃ q :=
    fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ hpos x hx y hy
  have hbx_c : ContinuousOn qwzBetaDerivX (Set.Icc a b ×ˢ Set.Icc c d) :=
    qwzBetaDerivX_continuousOn hs
  have hay_c : ContinuousOn qwzAlphaDerivY (Set.Icc a b ×ˢ Set.Icc c d) :=
    qwzAlphaDerivY_continuousOn hs
  have hb_c : ContinuousOn qwzBeta (Set.Icc a b ×ˢ Set.Icc c d) := qwzBeta_continuousOn hs
  have ha_c : ContinuousOn qwzAlpha (Set.Icc a b ×ˢ Set.Icc c d) := qwzAlpha_continuousOn hs
  have hcongr_in : ∀ x ∈ Set.Icc a b,
      (∫ y in c..d, qwzBerryCurv (x, y)) =
        (∫ y in c..d, qwzBetaDerivX (x, y)) - (∫ y in c..d, qwzAlphaDerivY (x, y)) := by
    intro x hx
    have h1 : IntervalIntegrable (fun y ↦ qwzBetaDerivX (x, y)) volume c d :=
      (hbx_c.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦
        ⟨hx, hy⟩).intervalIntegrable_of_Icc hcd
    have h2 : IntervalIntegrable (fun y ↦ qwzAlphaDerivY (x, y)) volume c d :=
      (hay_c.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦
        ⟨hx, hy⟩).intervalIntegrable_of_Icc hcd
    rw [intervalIntegral.integral_congr fun y hy ↦
      qwzBerryCurv_eq_sub (hpos x hx y (Set.uIcc_of_le hcd ▸ hy))]
    exact intervalIntegral.integral_sub h1 h2
  have hint_bx : IntegrableOn (Function.uncurry fun x y ↦ qwzBetaDerivX (x, y))
      (Set.uIoc a b ×ˢ Set.uIoc c d) := by
    rw [Set.uIoc_of_le hab, Set.uIoc_of_le hcd]
    exact (hbx_c.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hint_ay : IntegrableOn (Function.uncurry fun x y ↦ qwzAlphaDerivY (x, y))
      (Set.uIoc a b ×ˢ Set.uIoc c d) := by
    rw [Set.uIoc_of_le hab, Set.uIoc_of_le hcd]
    exact (hay_c.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hcongr_out :
      (∫ x in a..b, ∫ y in c..d, qwzBerryCurv (x, y)) =
        (∫ x in a..b, ∫ y in c..d, qwzBetaDerivX (x, y)) -
          (∫ x in a..b, ∫ y in c..d, qwzAlphaDerivY (x, y)) := by
    have hbx_int : IntervalIntegrable (fun x ↦ ∫ y in c..d, qwzBetaDerivX (x, y)) volume a b := by
      have hprod := hint_bx
      rw [Set.uIoc_of_le hab, Set.uIoc_of_le hcd, IntegrableOn,
        MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict] at hprod
      have hint_left := hprod.integral_prod_left
      dsimp only [Function.uncurry] at hint_left
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      simpa only [IntegrableOn, intervalIntegral.integral_of_le hcd] using hint_left
    have hay_int : IntervalIntegrable (fun x ↦ ∫ y in c..d, qwzAlphaDerivY (x, y)) volume a b := by
      have hprod := hint_ay
      rw [Set.uIoc_of_le hab, Set.uIoc_of_le hcd, IntegrableOn,
        MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict] at hprod
      have hint_left := hprod.integral_prod_left
      dsimp only [Function.uncurry] at hint_left
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      simpa only [IntegrableOn, intervalIntegral.integral_of_le hcd] using hint_left
    rw [intervalIntegral.integral_congr fun x hx ↦ hcongr_in x (Set.uIcc_of_le hab ▸ hx)]
    exact intervalIntegral.integral_sub hbx_int hay_int
  have hswap :
      (∫ x in a..b, ∫ y in c..d, qwzBetaDerivX (x, y)) =
        ∫ y in c..d, ∫ x in a..b, qwzBetaDerivX (x, y) :=
    MeasureTheory.intervalIntegral_intervalIntegral_swap hint_bx
  have hftc_x : ∀ y ∈ Set.Icc c d,
      (∫ x in a..b, qwzBetaDerivX (x, y)) = qwzBeta (b, y) - qwzBeta (a, y) := fun y hy ↦ by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ qwzBeta_hasDerivAt_x (hpos x (Set.uIcc_of_le hab ▸ hx) y hy)) ?_
    exact (hbx_c.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx ↦
      ⟨hx, hy⟩).intervalIntegrable_of_Icc hab
  have hftc_y : ∀ x ∈ Set.Icc a b,
      (∫ y in c..d, qwzAlphaDerivY (x, y)) = qwzAlpha (x, d) - qwzAlpha (x, c) := fun x hx ↦ by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy ↦ qwzAlpha_hasDerivAt_y (hpos x hx y (Set.uIcc_of_le hcd ▸ hy))) ?_
    exact (hay_c.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦
      ⟨hx, hy⟩).intervalIntegrable_of_Icc hcd
  have hb_int_b : IntervalIntegrable (fun y ↦ qwzBeta (b, y)) volume c d :=
    (hb_c.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦
      ⟨⟨hab, le_rfl⟩, hy⟩).intervalIntegrable_of_Icc hcd
  have hb_int_a : IntervalIntegrable (fun y ↦ qwzBeta (a, y)) volume c d :=
    (hb_c.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦
      ⟨⟨le_rfl, hab⟩, hy⟩).intervalIntegrable_of_Icc hcd
  have ha_int_d : IntervalIntegrable (fun x ↦ qwzAlpha (x, d)) volume a b :=
    (ha_c.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx ↦
      ⟨hx, ⟨hcd, le_rfl⟩⟩).intervalIntegrable_of_Icc hab
  have ha_int_c : IntervalIntegrable (fun x ↦ qwzAlpha (x, c)) volume a b :=
    (ha_c.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx ↦
      ⟨hx, ⟨le_rfl, hcd⟩⟩).intervalIntegrable_of_Icc hab
  rw [hcongr_out, hswap,
    intervalIntegral.integral_congr (fun y hy ↦ hftc_x y (Set.uIcc_of_le hcd ▸ hy)),
    intervalIntegral.integral_sub hb_int_b hb_int_a,
    intervalIntegral.integral_congr (fun x hx ↦ hftc_y x (Set.uIcc_of_le hab ▸ hx)),
    intervalIntegral.integral_sub ha_int_d ha_int_c]

private lemma total_integral_split_eq {ε : ℝ} (hε0 : 0 < ε) (hεπ : ε ≤ Real.pi / 4) :
    (∫ qx in (-Real.pi)..Real.pi, ∫ qy in (-Real.pi)..Real.pi, qwzBerryCurv (qx, qy)) =
      (∫ qx in (-ε)..ε, ∫ qy in (-ε)..ε, qwzBerryCurv (qx, qy)) +
        ((∫ qy in (-ε)..ε, qwzBeta (-ε, qy)) - (∫ qy in (-ε)..ε, qwzBeta (ε, qy))) +
        ((∫ qx in (-ε)..ε, qwzAlpha (qx, ε)) - (∫ qx in (-ε)..ε, qwzAlpha (qx, -ε))) := by
  have hεp : ε ≤ Real.pi := by linarith [Real.pi_pos]
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hf_cont : Continuous (fun x : ℝ ↦ ∫ y in (-Real.pi)..Real.pi, qwzBerryCurv (x, y)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y ↦ qwzBerryCurv (x, y)) qwzBerryCurv_continuous (-Real.pi) Real.pi
  have hsplit_x :
      (∫ qx in (-Real.pi)..Real.pi, ∫ qy in (-Real.pi)..Real.pi, qwzBerryCurv (qx, qy)) =
        (∫ qx in (-Real.pi)..(-ε), ∫ qy in (-Real.pi)..Real.pi, qwzBerryCurv (qx, qy)) +
        (∫ qx in (-ε)..ε, ∫ qy in (-Real.pi)..Real.pi, qwzBerryCurv (qx, qy)) +
        (∫ qx in ε..Real.pi, ∫ qy in (-Real.pi)..Real.pi, qwzBerryCurv (qx, qy)) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) (-Real.pi) (-ε))
      (hf_cont.intervalIntegrable (μ := volume) (-ε) Real.pi)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) (-ε) ε)
      (hf_cont.intervalIntegrable (μ := volume) ε Real.pi)
    linarith
  have hsplit_y_mid :
      (∫ qx in (-ε)..ε, ∫ qy in (-Real.pi)..Real.pi, qwzBerryCurv (qx, qy)) =
        (∫ qx in (-ε)..ε, ∫ qy in (-Real.pi)..(-ε), qwzBerryCurv (qx, qy)) +
        (∫ qx in (-ε)..ε, ∫ qy in (-ε)..ε, qwzBerryCurv (qx, qy)) +
        (∫ qx in (-ε)..ε, ∫ qy in ε..Real.pi, qwzBerryCurv (qx, qy)) := by
    have hc1 : Continuous fun x : ℝ ↦ ∫ y in (-Real.pi)..(-ε), qwzBerryCurv (x, y) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun x y ↦ qwzBerryCurv (x, y)) qwzBerryCurv_continuous (-Real.pi) (-ε)
    have hc2 : Continuous fun x : ℝ ↦ ∫ y in (-ε)..ε, qwzBerryCurv (x, y) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun x y ↦ qwzBerryCurv (x, y)) qwzBerryCurv_continuous (-ε) ε
    have hc3 : Continuous fun x : ℝ ↦ ∫ y in ε..Real.pi, qwzBerryCurv (x, y) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun x y ↦ qwzBerryCurv (x, y)) qwzBerryCurv_continuous ε Real.pi
    have hpt : ∀ x : ℝ,
        (∫ y in (-Real.pi)..Real.pi, qwzBerryCurv (x, y)) =
          (∫ y in (-Real.pi)..(-ε), qwzBerryCurv (x, y)) +
            (∫ y in (-ε)..ε, qwzBerryCurv (x, y)) +
            (∫ y in ε..Real.pi, qwzBerryCurv (x, y)) := fun x ↦ by
      have hK : Continuous fun y : ℝ ↦ qwzBerryCurv (x, y) :=
        qwzBerryCurv_continuous.comp (continuous_const.prodMk continuous_id)
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hK.intervalIntegrable (μ := volume) (-Real.pi) (-ε))
        (hK.intervalIntegrable (μ := volume) (-ε) Real.pi)
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hK.intervalIntegrable (μ := volume) (-ε) ε)
        (hK.intervalIntegrable (μ := volume) ε Real.pi)
      rw [← h1, ← h2]
      ring
    have hadd1 := intervalIntegral.integral_add
      ((hc1.add hc2).intervalIntegrable (μ := volume) (-ε) ε)
      (hc3.intervalIntegrable (μ := volume) (-ε) ε)
    have hadd2 := intervalIntegral.integral_add
      (hc1.intervalIntegrable (μ := volume) (-ε) ε)
      (hc2.intervalIntegrable (μ := volume) (-ε) ε)
    dsimp only [Pi.add_apply] at hadd1 hadd2
    rw [intervalIntegral.integral_congr fun x _ ↦ hpt x, hadd1, hadd2]
  have hL :
      (∫ qx in (-Real.pi)..(-ε), ∫ qy in (-Real.pi)..Real.pi, qwzBerryCurv (qx, qy)) =
        ∫ qy in (-Real.pi)..Real.pi, qwzBeta (-ε, qy) := by
    have hform := rect_integral_exact_form (by linarith : -Real.pi ≤ -ε) hpi_le
      fun x hx y hy ↦ qwzNorm_add_d3_pos_of_box ⟨hx.1, by linarith [hx.2]⟩ hy
        (Or.inl (by linarith [hx.2]))
    have hzero_l : (∫ y in (-Real.pi)..Real.pi, qwzBeta (-Real.pi, y)) = 0 := by
      simp [qwzBeta]
    have hzero_t : (∫ x in (-Real.pi)..(-ε), qwzAlpha (x, Real.pi)) = 0 := by
      simp [qwzAlpha]
    have hzero_b : (∫ x in (-Real.pi)..(-ε), qwzAlpha (x, -Real.pi)) = 0 := by
      simp [qwzAlpha]
    linarith
  have hR :
      (∫ qx in ε..Real.pi, ∫ qy in (-Real.pi)..Real.pi, qwzBerryCurv (qx, qy)) =
        -∫ qy in (-Real.pi)..Real.pi, qwzBeta (ε, qy) := by
    have hform := rect_integral_exact_form hεp hpi_le
      fun x hx y hy ↦ qwzNorm_add_d3_pos_of_box ⟨by linarith [hx.1], hx.2⟩ hy
        (Or.inl (by linarith [hx.1]))
    have hzero_r : (∫ y in (-Real.pi)..Real.pi, qwzBeta (Real.pi, y)) = 0 := by
      simp [qwzBeta]
    have hzero_t : (∫ x in ε..Real.pi, qwzAlpha (x, Real.pi)) = 0 := by
      simp [qwzAlpha]
    have hzero_b : (∫ x in ε..Real.pi, qwzAlpha (x, -Real.pi)) = 0 := by
      simp [qwzAlpha]
    linarith
  have hB :
      (∫ qx in (-ε)..ε, ∫ qy in (-Real.pi)..(-ε), qwzBerryCurv (qx, qy)) =
        ((∫ y in (-Real.pi)..(-ε), qwzBeta (ε, y)) -
          (∫ y in (-Real.pi)..(-ε), qwzBeta (-ε, y))) -
          ∫ x in (-ε)..ε, qwzAlpha (x, -ε) := by
    have hform := rect_integral_exact_form (by linarith : -ε ≤ ε) (by linarith : -Real.pi ≤ -ε)
      fun x hx y hy ↦ qwzNorm_add_d3_pos_of_box ⟨by linarith [hx.1], by linarith [hx.2]⟩
        ⟨hy.1, by linarith [hy.2]⟩ (Or.inr (by linarith [hy.2]))
    have hzero_b : (∫ x in (-ε)..ε, qwzAlpha (x, -Real.pi)) = 0 := by
      simp [qwzAlpha]
    linarith
  have hT :
      (∫ qx in (-ε)..ε, ∫ qy in ε..Real.pi, qwzBerryCurv (qx, qy)) =
        ((∫ y in ε..Real.pi, qwzBeta (ε, y)) -
          (∫ y in ε..Real.pi, qwzBeta (-ε, y))) +
          ∫ x in (-ε)..ε, qwzAlpha (x, ε) := by
    have hform := rect_integral_exact_form (by linarith : -ε ≤ ε) hεp
      fun x hx y hy ↦ qwzNorm_add_d3_pos_of_box ⟨by linarith [hx.1], by linarith [hx.2]⟩
        ⟨by linarith [hy.1], hy.2⟩ (Or.inr (by linarith [hy.1]))
    have hzero_t : (∫ x in (-ε)..ε, qwzAlpha (x, Real.pi)) = 0 := by
      simp [qwzAlpha]
    linarith
  have hsplit_beta : ∀ x₀ : ℝ, x₀ ≠ 0 → |x₀| ≤ Real.pi →
      (∫ y in (-Real.pi)..Real.pi, qwzBeta (x₀, y)) =
        (∫ y in (-Real.pi)..(-ε), qwzBeta (x₀, y)) +
          (∫ y in (-ε)..ε, qwzBeta (x₀, y)) +
          (∫ y in ε..Real.pi, qwzBeta (x₀, y)) := fun x₀ hx0 hxp ↦ by
    have hpos : ∀ y ∈ Set.univ, 0 < qwzNorm (x₀, y) + qwzD₃ (x₀, y) := fun y _ ↦ by
      rcases eq_or_ne x₀ (-Real.pi) with rfl | hnp
      · refine add_pos (qwzNorm_pos _) ?_
        rw [qwzD₃_def, Real.cos_neg, Real.cos_pi]; linarith [Real.cos_le_one y]
      · rcases eq_or_ne x₀ Real.pi with rfl | hp
        · refine add_pos (qwzNorm_pos _) ?_
          rw [qwzD₃_def, Real.cos_pi]; linarith [Real.cos_le_one y]
        · have hsx : qwzD₁ (x₀, y) ≠ 0 := by
            rw [qwzD₁_def]
            rcases lt_or_gt_of_ne hx0 with hlt | hgt
            · exact (Real.sin_neg_of_neg_of_neg_pi_lt hlt
                (lt_of_le_of_ne (abs_le.mp hxp).1 hnp.symm)).ne
            · exact (Real.sin_pos_of_pos_of_lt_pi hgt
                (lt_of_le_of_ne (abs_le.mp hxp).2 hp)).ne'
          have hlt : qwzD₃ (x₀, y) ^ 2 < qwzNorm (x₀, y) ^ 2 := by
            rw [qwzNorm_sq, qwzNormSq_def]
            linarith [sq_pos_iff.mpr hsx, sq_nonneg (qwzD₂ (x₀, y))]
          have habs : |qwzD₃ (x₀, y)| < qwzNorm (x₀, y) := by
            rw [← abs_of_pos (qwzNorm_pos (x₀, y))]
            exact sq_lt_sq.mp hlt
          linarith [neg_abs_le (qwzD₃ (x₀, y))]
    have hbc : Continuous fun y : ℝ ↦ qwzBeta (x₀, y) :=
      (qwzBeta_continuousOn (s := {x₀} ×ˢ Set.univ) fun q hq ↦ by
        rcases hq with ⟨rfl, _⟩; exact hpos q.2 trivial).comp_continuous
        (continuous_const.prodMk continuous_id) fun y ↦ ⟨rfl, trivial⟩
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hbc.intervalIntegrable (μ := volume) (-Real.pi) (-ε))
      (hbc.intervalIntegrable (μ := volume) (-ε) Real.pi)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hbc.intervalIntegrable (μ := volume) (-ε) ε)
      (hbc.intervalIntegrable (μ := volume) ε Real.pi)
    rw [← h1, ← h2]
    ring
  linarith [hsplit_x, hsplit_y_mid, hL, hR, hB, hT,
    hsplit_beta (-ε) (neg_ne_zero.mpr hε0.ne') (by rw [abs_neg, abs_of_pos hε0]; exact hεp),
    hsplit_beta ε hε0.ne' (by rw [abs_of_pos hε0]; exact hεp)]

/-! ### Rescaling, dominated convergence, and Chern number evaluation -/

private def edgeIntegrand (ε u : ℝ) : ℝ :=
  (ε * Real.sin ε * Real.cos (ε * u)) / qwzDenom (ε * u, ε)

private lemma qwzNorm_symm_neg_x (x y : ℝ) : qwzNorm (-x, y) = qwzNorm (x, y) := by
  simp [qwzNorm_def, qwzNormSq_eq, Real.cos_neg]

private lemma qwzNorm_symm_neg_y (x y : ℝ) : qwzNorm (x, -y) = qwzNorm (x, y) := by
  simp [qwzNorm_def, qwzNormSq_eq, Real.cos_neg]

private lemma qwzNorm_symm_swap (x y : ℝ) : qwzNorm (y, x) = qwzNorm (x, y) := by
  simp only [qwzNorm_def, qwzNormSq_eq]; ring_nf

private lemma qwzDenom_symm_neg_x (x y : ℝ) : qwzDenom (-x, y) = qwzDenom (x, y) := by
  simp [qwzDenom, qwzNorm_symm_neg_x, qwzD₃_def, Real.cos_neg]

private lemma qwzDenom_symm_neg_y (x y : ℝ) : qwzDenom (x, -y) = qwzDenom (x, y) := by
  simp [qwzDenom, qwzNorm_symm_neg_y, qwzD₃_def, Real.cos_neg]

private lemma qwzDenom_symm_swap (x y : ℝ) : qwzDenom (y, x) = qwzDenom (x, y) := by
  simp only [qwzDenom, qwzNorm_symm_swap, qwzD₃_def]; ring_nf

private lemma boundary_sum_eq_four_edge {ε : ℝ} (hε : ε ≠ 0) :
    ((∫ qy in (-ε)..ε, qwzBeta (-ε, qy)) - (∫ qy in (-ε)..ε, qwzBeta (ε, qy))) +
      ((∫ qx in (-ε)..ε, qwzAlpha (qx, ε)) - (∫ qx in (-ε)..ε, qwzAlpha (qx, -ε))) =
      -4 * ∫ u in (-1 : ℝ)..1, edgeIntegrand ε u := by
  have hresc : ∀ f : ℝ → ℝ, (∫ t in (-ε)..ε, f t) = ∫ u in (-1 : ℝ)..1, ε * f (ε * u) := by
    intro f
    have hcomp := intervalIntegral.integral_comp_mul_left f hε (a := (-1 : ℝ)) (b := 1)
    simp only [mul_neg, mul_one, smul_eq_mul] at hcomp
    rw [intervalIntegral.integral_const_mul, hcomp, ← mul_assoc, mul_inv_cancel₀ hε, one_mul]
  have hβ_neg : (∫ qy in (-ε)..ε, qwzBeta (-ε, qy)) =
      -∫ u in (-1 : ℝ)..1, edgeIntegrand ε u := by
    rw [hresc, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [qwzBeta, edgeIntegrand, qwzDenom_symm_neg_x, qwzDenom_symm_swap, Real.sin_neg]
    ring
  have hβ_pos : (∫ qy in (-ε)..ε, qwzBeta (ε, qy)) =
      ∫ u in (-1 : ℝ)..1, edgeIntegrand ε u := by
    rw [hresc]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [qwzBeta, edgeIntegrand, qwzDenom_symm_swap]
    ring
  have hα_pos : (∫ qx in (-ε)..ε, qwzAlpha (qx, ε)) =
      -∫ u in (-1 : ℝ)..1, edgeIntegrand ε u := by
    rw [hresc, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [qwzAlpha, edgeIntegrand]
    ring
  have hα_neg : (∫ qx in (-ε)..ε, qwzAlpha (qx, -ε)) =
      ∫ u in (-1 : ℝ)..1, edgeIntegrand ε u := by
    rw [hresc]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [qwzAlpha, edgeIntegrand, qwzDenom_symm_neg_y, Real.sin_neg]
    ring
  rw [hβ_neg, hβ_pos, hα_pos, hα_neg]
  ring

private lemma cos_ge_half_near_zero {t : ℝ} (ht : |t| ≤ Real.pi / 4) :
    (1 / 2 : ℝ) ≤ Real.cos t := by
  have h0 : |t| ∈ Set.Icc 0 Real.pi := ⟨abs_nonneg t, by linarith [Real.pi_pos]⟩
  have hpi3 : Real.pi / 3 ∈ Set.Icc 0 Real.pi := by constructor <;> linarith [Real.pi_pos]
  have hle : |t| ≤ Real.pi / 3 := ht.trans (by linarith [Real.pi_pos])
  rw [← Real.cos_abs]
  simpa [Real.cos_pi_div_three] using Real.strictAntiOn_cos.antitoneOn h0 hpi3 hle

private lemma qwzD₃_nonpos_near_zero {x y : ℝ} (hx : |x| ≤ Real.pi / 4)
    (hy : |y| ≤ Real.pi / 4) : qwzD₃ (x, y) ≤ 0 := by
  rw [qwzD₃_def]
  linarith [cos_ge_half_near_zero hx, cos_ge_half_near_zero hy]

private lemma qwzNorm_le_two_near_zero {x y : ℝ} (hx : |x| ≤ Real.pi / 4)
    (hy : |y| ≤ Real.pi / 4) : qwzNorm (x, y) ≤ 2 := by
  rw [qwzNorm_def]
  refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
  rw [qwzNormSq_eq]
  have h1 : 0 ≤ 1 - Real.cos x := sub_nonneg.mpr (Real.cos_le_one x)
  have h2 : 0 ≤ 1 - Real.cos y := sub_nonneg.mpr (Real.cos_le_one y)
  have h1' : 1 - Real.cos x ≤ 1 / 2 := by linarith [cos_ge_half_near_zero hx]
  have h2' : 1 - Real.cos y ≤ 1 / 2 := by linarith [cos_ge_half_near_zero hy]
  nlinarith

private lemma edgeIntegrand_bound {ε u : ℝ} (hε0 : 0 < ε) (hεπ : ε ≤ Real.pi / 4)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    ‖edgeIntegrand ε u‖ ≤ 3 * Real.pi ^ 2 / 4 := by
  have hεu_abs : |ε * u| ≤ Real.pi / 4 := by
    rw [abs_mul, abs_of_pos hε0]
    have hab : |u| ≤ 1 := abs_le.mpr hu
    nlinarith
  have hε_abs : |ε| ≤ Real.pi / 4 := by rwa [abs_of_pos hε0]
  have hd3_nonpos := qwzD₃_nonpos_near_zero hεu_abs hε_abs
  have hr1 : 1 ≤ qwzNorm (ε * u, ε) := one_le_qwzNorm _
  have hr2 : qwzNorm (ε * u, ε) ≤ 2 := qwzNorm_le_two_near_zero hεu_abs hε_abs
  have hdiff_ge1 : 1 ≤ qwzNorm (ε * u, ε) - qwzD₃ (ε * u, ε) := by linarith
  have hdiff_le3 : qwzNorm (ε * u, ε) - qwzD₃ (ε * u, ε) ≤ 3 := by
    have hd3_ge : -1 ≤ qwzD₃ (ε * u, ε) := by
      rw [qwzD₃_def]; linarith [Real.cos_le_one (ε * u), Real.cos_le_one ε]
    linarith
  have hsin_eps_pos : (2 / Real.pi) * ε ≤ Real.sin ε :=
    Real.mul_le_sin hε0.le (by linarith [Real.pi_pos])
  have hsin_eps_pos' : 0 < Real.sin ε :=
    lt_of_lt_of_le (mul_pos (div_pos zero_lt_two Real.pi_pos) hε0) hsin_eps_pos
  have hsum_sq_pos : 0 < Real.sin (ε * u) ^ 2 + Real.sin ε ^ 2 := by positivity
  have hdenom_eq :
      qwzDenom (ε * u, ε) =
        qwzNorm (ε * u, ε) * (Real.sin (ε * u) ^ 2 + Real.sin ε ^ 2) /
          (qwzNorm (ε * u, ε) - qwzD₃ (ε * u, ε)) := by
    rw [qwzDenom]
    have hdiff_ne : qwzNorm (ε * u, ε) - qwzD₃ (ε * u, ε) ≠ 0 := by linarith
    have hid : qwzNorm (ε * u, ε) ^ 2 - qwzD₃ (ε * u, ε) ^ 2 =
        Real.sin (ε * u) ^ 2 + Real.sin ε ^ 2 := by
      rw [qwzNorm_sq, qwzNormSq_def, qwzD₁_def, qwzD₂_def]; ring
    field_simp [hdiff_ne]
    linear_combination hid
  have hdenom_pos : 0 < qwzDenom (ε * u, ε) := by
    rw [hdenom_eq]
    exact div_pos (mul_pos (qwzNorm_pos _) hsum_sq_pos) (by linarith)
  have hsin_le : Real.sin ε ≤ ε := Real.sin_le hε0.le
  rw [Real.norm_eq_abs, edgeIntegrand, abs_div, abs_of_pos hdenom_pos, hdenom_eq,
    div_div_eq_mul_div]
  have hnum_le :
      |ε * Real.sin ε * Real.cos (ε * u)| * (qwzNorm (ε * u, ε) - qwzD₃ (ε * u, ε)) ≤
        3 * ε ^ 2 := by
    have hcos_le : |Real.cos (ε * u)| ≤ 1 := Real.abs_cos_le_one _
    have h1 : |ε * Real.sin ε * Real.cos (ε * u)| ≤ ε ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos hε0, abs_of_pos hsin_eps_pos']
      calc ε * Real.sin ε * |Real.cos (ε * u)|
          ≤ ε * ε * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hsin_le hε0.le) hcos_le
              (abs_nonneg _) (by positivity)
        _ = ε ^ 2 := by ring
    exact (mul_le_mul h1 hdiff_le3 (by positivity) (by positivity)).trans_eq (by ring)
  have hden_ge :
      4 / Real.pi ^ 2 * ε ^ 2 ≤ qwzNorm (ε * u, ε) * (Real.sin (ε * u) ^ 2 + Real.sin ε ^ 2) := by
    have hsq1 : (2 / Real.pi * ε) ^ 2 ≤ Real.sin ε ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsin_eps_pos 2
    have hsq2 : 4 / Real.pi ^ 2 * ε ^ 2 ≤ Real.sin (ε * u) ^ 2 + Real.sin ε ^ 2 := by
      calc 4 / Real.pi ^ 2 * ε ^ 2 = (2 / Real.pi * ε) ^ 2 := by ring
        _ ≤ Real.sin ε ^ 2 := hsq1
        _ ≤ Real.sin (ε * u) ^ 2 + Real.sin ε ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
    calc 4 / Real.pi ^ 2 * ε ^ 2
        = 1 * (4 / Real.pi ^ 2 * ε ^ 2) := (one_mul _).symm
      _ ≤ qwzNorm (ε * u, ε) * (Real.sin (ε * u) ^ 2 + Real.sin ε ^ 2) :=
          mul_le_mul hr1 hsq2 (by positivity) (by linarith)
  refine (div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge).trans_eq ?_
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hε_ne : ε ≠ 0 := hε0.ne'
  field_simp [hpi_ne, hε_ne]

private lemma tendsto_edgeIntegrand (u : ℝ) :
    Tendsto (fun n : ℕ ↦ edgeIntegrand (Real.pi / (n + 4 : ℝ)) u)
      atTop (𝓝 (2 / (1 + u ^ 2))) := by
  let ε : ℕ → ℝ := fun n ↦ Real.pi / (n + 4 : ℝ)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ div_pos Real.pi_pos (by positivity)
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hε_ne_lim : Tendsto ε atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_lim
      (Filter.Eventually.of_forall fun n ↦ (hε_pos n).ne')
  have hsin_div : Tendsto (fun t : ℝ ↦ Real.sin t / t) (𝓝[≠] 0) (𝓝 1) := by
    simpa [slope_def_field, div_eq_inv_mul] using (Real.hasDerivAt_sin 0).tendsto_slope_zero
  have hs1 : Tendsto (fun n : ℕ ↦ Real.sin (ε n) / ε n) atTop (𝓝 1) :=
    hsin_div.comp hε_ne_lim
  have hxu : Tendsto (fun n : ℕ ↦ ε n * u) atTop (𝓝 0) := by
    simpa using hε_lim.mul_const u
  have hsu : Tendsto (fun n : ℕ ↦ Real.sin (ε n * u) / ε n) atTop (𝓝 u) := by
    by_cases hu0 : u = 0
    · subst hu0; simp
    · have hεu_lim : Tendsto (fun n : ℕ ↦ ε n * u) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxu
          (Filter.Eventually.of_forall fun n ↦ mul_ne_zero (hε_pos n).ne' hu0)
      have heq : (fun n : ℕ ↦ Real.sin (ε n * u) / ε n) =
          fun n : ℕ ↦ u * (Real.sin (ε n * u) / (ε n * u)) := funext fun n ↦ by
        have := (hε_pos n).ne'
        field_simp [hu0]
      rw [heq]
      simpa using tendsto_const_nhds.mul (hsin_div.comp hεu_lim)
  have hcos_u : Tendsto (fun n : ℕ ↦ Real.cos (ε n * u)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_cos.tendsto 0).comp hxu
  have hpt : Tendsto (fun n : ℕ ↦ (ε n * u, ε n)) atTop (𝓝 (0, 0)) := hxu.prodMk_nhds hε_lim
  have hr_lim : Tendsto (fun n : ℕ ↦ qwzNorm (ε n * u, ε n)) atTop (𝓝 1) := by
    have h0 : qwzNorm (0, 0) = 1 := by simp [qwzNorm_def, qwzNormSq_eq]
    simpa [Function.comp_def, h0] using
      ((qwzNorm_contDiff (n := 0)).continuous.tendsto (0, 0)).comp hpt
  have hd3_lim : Tendsto (fun n : ℕ ↦ qwzD₃ (ε n * u, ε n)) atTop (𝓝 (-1)) := by
    have h0 : qwzD₃ (0, 0) = -1 := by norm_num [qwzD₃_def]
    simpa [Function.comp_def, h0] using
      ((qwzD₃_contDiff (n := 0)).continuous.tendsto (0, 0)).comp hpt
  have hrew_gen : ∀ e : ℝ, 0 < e → e ≤ Real.pi / 4 →
      edgeIntegrand e u =
        ((Real.sin e / e) * Real.cos (e * u) *
          (qwzNorm (e * u, e) - qwzD₃ (e * u, e))) /
        (qwzNorm (e * u, e) *
          ((Real.sin (e * u) / e) ^ 2 + (Real.sin e / e) ^ 2)) := fun e he0 heπ ↦ by
    rw [edgeIntegrand, qwzDenom]
    have hid : qwzNorm (e * u, e) ^ 2 - qwzD₃ (e * u, e) ^ 2 =
        Real.sin (e * u) ^ 2 + Real.sin e ^ 2 := by
      rw [qwzNorm_sq, qwzNormSq_def, qwzD₁_def, qwzD₂_def]; ring
    have hmul : (qwzNorm (e * u, e) - qwzD₃ (e * u, e)) *
        (qwzNorm (e * u, e) + qwzD₃ (e * u, e)) =
        qwzNorm (e * u, e) ^ 2 - qwzD₃ (e * u, e) ^ 2 := by ring
    have hsin_pos : 0 < Real.sin e :=
      lt_of_lt_of_le (mul_pos (div_pos zero_lt_two Real.pi_pos) he0)
        (Real.mul_le_sin he0.le (by linarith [Real.pi_pos, heπ]))
    have hss_ne : Real.sin (e * u) ^ 2 + Real.sin e ^ 2 ≠ 0 := by positivity
    have hdiff_ne : qwzNorm (e * u, e) - qwzD₃ (e * u, e) ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at hmul
      exact hss_ne (hid ▸ hmul.symm)
    have hadd_ne : qwzNorm (e * u, e) + qwzD₃ (e * u, e) ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hmul
      exact hss_ne (hid ▸ hmul.symm)
    have hr_ne := qwzNorm_ne_zero (e * u, e)
    have he_ne := he0.ne'
    have hsq_diff_ne : qwzNorm (e * u, e) ^ 2 - qwzD₃ (e * u, e) ^ 2 ≠ 0 := by
      rw [← hmul]
      exact mul_ne_zero hdiff_ne hadd_ne
    calc (e * Real.sin e * Real.cos (e * u)) /
          (qwzNorm (e * u, e) * (qwzNorm (e * u, e) + qwzD₃ (e * u, e)))
        = (e * Real.sin e * Real.cos (e * u) *
            (qwzNorm (e * u, e) - qwzD₃ (e * u, e))) /
          (qwzNorm (e * u, e) * (qwzNorm (e * u, e) ^ 2 - qwzD₃ (e * u, e) ^ 2)) := by
            field_simp [hr_ne, hdiff_ne, hadd_ne, hsq_diff_ne]; ring
      _ = ((Real.sin e / e) * Real.cos (e * u) *
            (qwzNorm (e * u, e) - qwzD₃ (e * u, e))) /
          (qwzNorm (e * u, e) *
            ((Real.sin (e * u) / e) ^ 2 + (Real.sin e / e) ^ 2)) := by
            rw [hid]; field_simp [hr_ne, he_ne, hss_ne]
  have hrew_n : ∀ n : ℕ,
      edgeIntegrand (ε n) u =
        ((Real.sin (ε n) / ε n) * Real.cos (ε n * u) *
          (qwzNorm (ε n * u, ε n) - qwzD₃ (ε n * u, ε n))) /
        (qwzNorm (ε n * u, ε n) *
          ((Real.sin (ε n * u) / ε n) ^ 2 + (Real.sin (ε n) / ε n) ^ 2)) := fun n ↦
    hrew_gen (ε n) (hε_pos n)
      (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith))
  have hlim : Tendsto (fun n : ℕ ↦
      ((Real.sin (ε n) / ε n) * Real.cos (ε n * u) *
        (qwzNorm (ε n * u, ε n) - qwzD₃ (ε n * u, ε n))) /
      (qwzNorm (ε n * u, ε n) *
        ((Real.sin (ε n * u) / ε n) ^ 2 + (Real.sin (ε n) / ε n) ^ 2)))
      atTop (𝓝 (2 / (1 + u ^ 2))) := by
    have hlim' := ((hs1.mul hcos_u).mul (hr_lim.sub hd3_lim)).div
      (hr_lim.mul ((hsu.pow 2).add (hs1.pow 2))) (by positivity)
    rw [show (1 * 1 * (1 - (-1 : ℝ)) / (1 * (u ^ 2 + 1 ^ 2))) = 2 / (1 + u ^ 2) by ring] at hlim'
    exact hlim'
  exact hlim.congr fun n ↦ (hrew_n n).symm

private lemma integral_two_div_one_add_sq :
    (∫ u in (-1 : ℝ)..1, 2 / (1 + u ^ 2)) = Real.pi := by
  have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ 2 * Real.arctan t) (2 / (1 + x ^ 2)) x := fun x _ ↦
    ((Real.hasDerivAt_arctan x).const_mul (2 : ℝ)).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun x : ℝ ↦ 2 / (1 + x ^ 2)) volume (-1) 1 :=
    (continuous_const.div (continuous_const.add (continuous_id.pow 2))
      fun x ↦ ne_of_gt (by dsimp; positivity)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    Real.arctan_one, Real.arctan_neg, Real.arctan_one]
  ring

private lemma total_berry_integral_eq :
    (∫ qx in (-Real.pi)..Real.pi, ∫ qy in (-Real.pi)..Real.pi, qwzBerryCurv (qx, qy)) =
      -(4 * Real.pi) := by
  let ε : ℕ → ℝ := fun n ↦ Real.pi / (n + 4 : ℝ)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ div_pos Real.pi_pos (by positivity)
  have hε_le : ∀ n : ℕ, ε n ≤ Real.pi / 4 := fun n ↦
    div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hsplit_n : ∀ n : ℕ,
      (∫ qx in (-Real.pi)..Real.pi, ∫ qy in (-Real.pi)..Real.pi, qwzBerryCurv (qx, qy)) =
        (∫ qx in (-ε n)..(ε n), ∫ qy in (-ε n)..(ε n), qwzBerryCurv (qx, qy)) -
          4 * ∫ u in (-1 : ℝ)..1, edgeIntegrand (ε n) u := fun n ↦ by
    rw [total_integral_split_eq (hε_pos n) (hε_le n), add_assoc,
      boundary_sum_eq_four_edge (hε_pos n).ne']
    ring
  have hmid_lim :
      Tendsto (fun n : ℕ ↦
        ∫ qx in (-ε n)..(ε n), ∫ qy in (-ε n)..(ε n), qwzBerryCurv (qx, qy))
        atTop (𝓝 0) := by
    have hK_bd : ∀ q : ℝ × ℝ, ‖qwzBerryCurv q‖ ≤ 3 := fun q ↦ by
      rw [Real.norm_eq_abs, qwzBerryCurv_def, abs_div,
        abs_of_pos (pow_pos (qwzNorm_pos q) 3)]
      have hnum : |Real.cos q.1 * Real.cos q.2 - Real.cos q.1 - Real.cos q.2| ≤ 3 := by
        have h1 : |Real.cos q.1 * Real.cos q.2| ≤ 1 := by
          calc |Real.cos q.1 * Real.cos q.2|
              = |Real.cos q.1| * |Real.cos q.2| := abs_mul _ _
            _ ≤ 1 * 1 := mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
                (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        have h2 := Real.abs_cos_le_one q.1
        have h3 := Real.abs_cos_le_one q.2
        linarith [abs_sub (Real.cos q.1 * Real.cos q.2 - Real.cos q.1) (Real.cos q.2),
          abs_sub (Real.cos q.1 * Real.cos q.2) (Real.cos q.1)]
      have hden : (1 : ℝ) ≤ qwzNorm q ^ 3 := one_le_pow₀ (one_le_qwzNorm q)
      exact div_le_of_le_mul₀ (by positivity) (by positivity) (by nlinarith)
    have hnorm_bd : ∀ n : ℕ,
        ‖∫ qx in (-ε n)..(ε n), ∫ qy in (-ε n)..(ε n), qwzBerryCurv (qx, qy)‖ ≤
          12 * (ε n) ^ 2 := fun n ↦ by
      have hle : -ε n ≤ ε n := by linarith [hε_pos n]
      refine (intervalIntegral.norm_integral_le_integral_norm hle).trans ?_
      have hinner : ∀ x : ℝ,
          ‖∫ qy in (-ε n)..(ε n), qwzBerryCurv (x, qy)‖ ≤ 6 * ε n := fun x ↦ by
        refine (intervalIntegral.norm_integral_le_integral_norm hle).trans ?_
        refine (intervalIntegral.integral_mono_on hle
          ((qwzBerryCurv_continuous.norm.comp
            (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
          intervalIntegrable_const fun y _ ↦ hK_bd (x, y)).trans_eq ?_
        simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
      have hc : Continuous fun x : ℝ ↦ ‖∫ qy in (-ε n)..(ε n), qwzBerryCurv (x, qy)‖ :=
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun x y ↦ qwzBerryCurv (x, y)) qwzBerryCurv_continuous (-ε n) (ε n)).norm
      refine (intervalIntegral.integral_mono_on hle (hc.intervalIntegrable _ _)
        intervalIntegrable_const fun x _ ↦ hinner x).trans_eq ?_
      simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
    have h12 : Tendsto (fun n : ℕ ↦ 12 * (ε n) ^ 2) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (hε_lim.pow 2)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_bd h12)
  have hedge_lim :
      Tendsto (fun n : ℕ ↦ ∫ u in (-1 : ℝ)..1, edgeIntegrand (ε n) u)
        atTop (𝓝 Real.pi) := by
    rw [← integral_two_div_one_add_sq]
    have h_ae : ∀ n : ℕ, ∀ᵐ u ∂(volume.restrict (Set.Ioc (-1 : ℝ) 1)),
        ‖edgeIntegrand (ε n) u‖ ≤ 3 * Real.pi ^ 2 / 4 := fun n ↦
      (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦
        edgeIntegrand_bound (hε_pos n) (hε_le n) ⟨hu.1.le, hu.2⟩
    have h_meas : ∀ n : ℕ, AEStronglyMeasurable (edgeIntegrand (ε n))
        (volume.restrict (Set.Ioc (-1 : ℝ) 1)) := fun n ↦ by
      have hc : ContinuousOn (edgeIntegrand (ε n)) (Set.Icc (-1 : ℝ) 1) := by
        intro u hu
        have hεu_abs : |ε n * u| ≤ Real.pi / 4 := by
          rw [abs_mul, abs_of_pos (hε_pos n)]
          have : |u| ≤ 1 := abs_le.mpr hu
          calc ε n * |u| ≤ ε n * 1 := mul_le_mul_of_nonneg_left this (hε_pos n).le
            _ ≤ Real.pi / 4 := by linarith [hε_le n]
        have hden_pos : 0 < qwzDenom (ε n * u, ε n) := by
          refine qwzDenom_pos_of_pos (qwzNorm_add_d3_pos_of_box ?_ ?_ (Or.inr (hε_pos n).ne'))
          · exact ⟨by linarith [(abs_le.mp hεu_abs).1, Real.pi_pos],
              by linarith [(abs_le.mp hεu_abs).2, Real.pi_pos]⟩
          · exact ⟨by linarith [hε_pos n, Real.pi_pos], by linarith [hε_le n, Real.pi_pos]⟩
        have hnum : Continuous fun t : ℝ ↦ ε n * Real.sin (ε n) * Real.cos (ε n * t) :=
          continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
        have hden : Continuous fun t : ℝ ↦ qwzDenom (ε n * t, ε n) :=
          ((qwzNorm_contDiff (n := 0)).continuous.mul
            ((qwzNorm_contDiff (n := 0)).continuous.add
              (qwzD₃_contDiff (n := 0)).continuous)).comp
            ((continuous_const.mul continuous_id).prodMk continuous_const)
        change ContinuousWithinAt (fun t : ℝ ↦
            (ε n * Real.sin (ε n) * Real.cos (ε n * t)) / qwzDenom (ε n * t, ε n))
            (Set.Icc (-1 : ℝ) 1) u
        exact (hnum.continuousAt.div hden.continuousAt hden_pos.ne').continuousWithinAt
      exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun _ ↦ 3 * Real.pi ^ 2 / 4) h_meas (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      h_ae ((ae_restrict_mem measurableSet_Ioc).mono fun u _ ↦ tendsto_edgeIntegrand u)
  have htot_lim :
      Tendsto (fun n : ℕ ↦
        (∫ qx in (-ε n)..(ε n), ∫ qy in (-ε n)..(ε n), qwzBerryCurv (qx, qy)) -
          4 * ∫ u in (-1 : ℝ)..1, edgeIntegrand (ε n) u)
        atTop (𝓝 (-(4 * Real.pi))) := by
    simpa using hmid_lim.sub (tendsto_const_nhds.mul hedge_lim)
  have hconst : Tendsto (fun _ : ℕ ↦
      ∫ qx in (-Real.pi)..Real.pi, ∫ qy in (-Real.pi)..Real.pi, qwzBerryCurv (qx, qy))
      atTop (𝓝 (-(4 * Real.pi))) :=
    htot_lim.congr fun n ↦ (hsplit_n n).symm
  exact tendsto_nhds_unique tendsto_const_nhds hconst

/-- Exact real-space Chern number of the two-band QWZ Chern insulator:
$\nu(\text{qwzProjector}) = 1$. -/
theorem qwzProjector_chern_eq_one :
    realSpaceChern qwzProjector standardKitaevPartition = 1 := by
  rw [qwzProjector_def, tknn_formula qwzBlochProjector]
  simp only [qwzBlochProjector_tildeP]
  simp_rw [qwzBerryTrace_eq, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  rw [total_berry_integral_eq]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  push_cast
  field_simp [hpi, Complex.I_ne_zero]
  ring

/-- Non-triviality witness: the QWZ Chern insulator has non-zero real-space Chern number. -/
theorem qwzProjector_chern_ne_zero :
    realSpaceChern qwzProjector standardKitaevPartition ≠ 0 := by
  rw [qwzProjector_chern_eq_one]
  exact one_ne_zero

end Papers.arxiv_2211_04510
