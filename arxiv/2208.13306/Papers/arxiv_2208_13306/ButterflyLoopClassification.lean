module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longmei Shu, Feng Fu, "Eco-Evolutionary
   Dynamics of Bimatrix Games", arXiv:2208.13306, https://arxiv.org/abs/2208.13306v2, DOI:
   https://doi.org/10.1098/rspa.2022.0567. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_13306.MixedConfigurationTrapping

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Mixed-Configuration Figure-8 Butterfly Loops and Global Linear Classification

Construction of the figure-8 ("butterfly") periodic switched linear saddle loop traversing the
non-convex mixed trapping region `mixedRedBridgeOpen → mixedGreenLeftOpen → mixedRedBridgeOpen →
mixedGreenRightOpen` (`main.tex:817`, Fig. 11 `\label{mixed}`), full symmetry reduction across all
mixed quadrant and slope-order cases, and the exhaustive nine-case classification theorem for
distinct planar saddles (`main.tex:806, 820-902`, Fig. 12 `\label{list}`), proved under standard
Lean axioms.

## Main declarations

* `exists_figureEight_loop_canonMixed`
* `exists_figureEight_loop_of_isMixedConfig`
* `exists_linearTrapping_of_ne`

## Source correspondence

* `main.tex` (`arXiv:2208.13306v2`, Section 6, lines 799–902:
  `\label{extra}`, Fig. 11 `\label{mixed}`, Fig. 12 `\label{list}`).

## Formalization Notes

* None in this module.
-/

public section

namespace Papers.arxiv_2208_13306

open Filter Matrix Metric Set Topology

/-! ### 1. Saddle Coordinate Change and Hyperbolic Convexity Helpers -/

private noncomputable def fromSaddleCoords (E : ℝ × ℝ) (m s u : ℝ) : ℝ × ℝ :=
  (E.1 + (u - s) / (2 * m), E.2 + (s + u) / 2)

private lemma saddleS_fromSaddleCoords {E : ℝ × ℝ} {m : ℝ} (hm : m ≠ 0) (s u : ℝ) :
    saddleS E m (fromSaddleCoords E m s u) = s := by
  simp only [fromSaddleCoords, saddleS_apply, add_sub_cancel_left]
  field_simp [hm]; ring

private lemma saddleU_fromSaddleCoords {E : ℝ × ℝ} {m : ℝ} (hm : m ≠ 0) (s u : ℝ) :
    saddleU E m (fromSaddleCoords E m s u) = u := by
  simp only [fromSaddleCoords, saddleU_apply, add_sub_cancel_left]
  field_simp [hm]; ring

private lemma saddleS_cross_fromSaddleCoords {E₁ E₂ : ℝ × ℝ} {m₁ m₂ : ℝ} (hm₁ : m₁ ≠ 0)
    (s₁ u₁ : ℝ) :
    saddleS E₂ m₂ (fromSaddleCoords E₁ m₁ s₁ u₁) =
      (m₂ * (E₂.1 - E₁.1) - (E₂.2 - E₁.2)) +
        ((m₁ + m₂) / (2 * m₁)) * s₁ + ((m₁ - m₂) / (2 * m₁)) * u₁ := by
  simp only [fromSaddleCoords, saddleS_apply]; field_simp [hm₁]; ring

private lemma saddleU_cross_fromSaddleCoords {E₁ E₂ : ℝ × ℝ} {m₁ m₂ : ℝ} (hm₁ : m₁ ≠ 0)
    (s₁ u₁ : ℝ) :
    saddleU E₂ m₂ (fromSaddleCoords E₁ m₁ s₁ u₁) =
      -((E₂.2 - E₁.2) + m₂ * (E₂.1 - E₁.1)) +
        ((m₁ - m₂) / (2 * m₁)) * s₁ + ((m₁ + m₂) / (2 * m₁)) * u₁ := by
  simp only [fromSaddleCoords, saddleU_apply]; field_simp [hm₁]; ring

private lemma saddleS_back_fromSaddleCoords {E₁ E₂ : ℝ × ℝ} {m₁ m₂ : ℝ} (hm₂ : m₂ ≠ 0)
    (s₂ v : ℝ) :
    saddleS E₁ m₁ (fromSaddleCoords E₂ m₂ s₂ (-v)) =
      ((E₂.2 - E₁.2) - m₁ * (E₂.1 - E₁.1)) +
        ((m₁ + m₂) / (2 * m₂)) * s₂ + ((m₁ - m₂) / (2 * m₂)) * v := by
  simp only [fromSaddleCoords, saddleS_apply]; field_simp [hm₂]; ring

private lemma saddleU_back_fromSaddleCoords {E₁ E₂ : ℝ × ℝ} {m₁ m₂ : ℝ} (hm₂ : m₂ ≠ 0)
    (s₂ v : ℝ) :
    saddleU E₁ m₁ (fromSaddleCoords E₂ m₂ s₂ (-v)) =
      ((E₂.2 - E₁.2) + m₁ * (E₂.1 - E₁.1)) -
        ((m₁ - m₂) / (2 * m₂)) * s₂ - ((m₁ + m₂) / (2 * m₂)) * v := by
  simp only [fromSaddleCoords, saddleU_apply]; field_simp [hm₂]; ring

private lemma inv_convex_le {a b x p q : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) (hq : 0 ≤ q) :
    p * x + q / x ≤ max (p * a + q / a) (p * b + q / b) := by
  rcases eq_or_lt_of_le (hax.trans hxb) with rfl | hab
  · obtain rfl : x = a := le_antisymm hxb hax
    exact le_max_left _ _
  · have hx : 0 < x := lt_of_lt_of_le ha hax
    have hb : 0 < b := lt_trans ha hab
    have hinv : (b - a) / x ≤ (b - x) / a + (x - a) / b := by
      rw [div_le_iff₀ hx, add_mul, div_mul_eq_mul_div, div_mul_eq_mul_div]
      have hnn : 0 ≤ (x - a) * (b - x) * (b - a) / (a * b) := by positivity
      have heq : (b - x) * x / a + (x - a) * x / b - (b - a) =
          (x - a) * (b - x) * (b - a) / (a * b) := by
        field_simp [ha.ne', hb.ne']; ring
      linarith
    have hlin : (b - a) * x = (b - x) * a + (x - a) * b := by ring
    have hcomb : (b - a) * (p * x + q / x) ≤
        (b - a) * max (p * a + q / a) (p * b + q / b) := by
      calc (b - a) * (p * x + q / x)
          = p * ((b - a) * x) + q * ((b - a) / x) := by ring
        _ ≤ p * ((b - x) * a + (x - a) * b) + q * ((b - x) / a + (x - a) / b) := by
            rw [hlin]; gcongr
        _ = (b - x) * (p * a + q / a) + (x - a) * (p * b + q / b) := by ring
        _ ≤ (b - x) * max (p * a + q / a) (p * b + q / b) +
            (x - a) * max (p * a + q / a) (p * b + q / b) := by
            gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
        _ = (b - a) * max (p * a + q / a) (p * b + q / b) := by ring
    exact le_of_mul_le_mul_left hcomb (sub_pos.mpr hab)

private lemma inv_concave_ge {a b x K p q : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b)
    (hq : 0 ≤ q) :
    min (K - p * a - q / a) (K - p * b - q / b) ≤ K - p * x - q / x := by
  have h := inv_convex_le (p := p) ha hax hxb hq
  rcases le_max_iff.mp h with h1 | h2
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

/-! ### 2. Canonical Figure-8 Parameter Selection and Arc Construction -/

private noncomputable def crossS (m₁ m₂ dx dy c u : ℝ) : ℝ :=
  (m₂ * dx - dy) + ((m₁ + m₂) / (2 * m₁)) * (c / u) + ((m₁ - m₂) / (2 * m₁)) * u

private noncomputable def crossU (m₁ m₂ dx dy c u : ℝ) : ℝ :=
  -(dy + m₂ * dx) + ((m₁ - m₂) / (2 * m₁)) * (c / u) + ((m₁ + m₂) / (2 * m₁)) * u

private lemma canonMixed_c1_params {m₁ m₂ dx dy : ℝ} (hm₂ : 0 < m₂) (hm₁₂ : m₂ < m₁)
    (hlo : m₂ * dx < dy) (hhi : dy < m₁ * dx) :
    ∃ c₁ u_sM uE uM uC s₂_lo vR : ℝ,
      0 < c₁ ∧ 0 < u_sM ∧ u_sM < uE ∧ uE < uM ∧ uM < uC ∧ 0 < s₂_lo ∧ 0 < vR ∧
      0 < crossS m₁ m₂ dx dy c₁ u_sM ∧ crossU m₁ m₂ dx dy c₁ u_sM < -vR ∧
      crossS m₁ m₂ dx dy c₁ uE < 0 ∧ crossU m₁ m₂ dx dy c₁ uE < -vR ∧
      (∀ u, uM ≤ u → s₂_lo < crossS m₁ m₂ dx dy c₁ u) ∧
      crossU m₁ m₂ dx dy c₁ uM < 0 ∧ 0 < crossU m₁ m₂ dx dy c₁ uC ∧
      (dy - m₁ * dx) + ((m₁ - m₂) / (2 * m₂)) * vR = -((m₁ * dx - dy) / 2) := by
  have hm₁ : 0 < m₁ := lt_trans hm₂ hm₁₂
  have hm_sub : 0 < m₁ - m₂ := sub_pos.mpr hm₁₂
  have hm_add : 0 < m₁ + m₂ := add_pos hm₁ hm₂
  have hdx : 0 < dx := by nlinarith
  have hdy : 0 < dy := by nlinarith
  have hlo_pos : 0 < dy - m₂ * dx := sub_pos.mpr hlo
  have hhi_pos : 0 < m₁ * dx - dy := sub_pos.mpr hhi
  let a₁ := (m₁ + m₂) / (2 * m₁); let b₁ := (m₁ - m₂) / (2 * m₁)
  have ha₁ : 0 < a₁ := by positivity
  have hb₁ : 0 < b₁ := by positivity
  let sB := 2 * m₁ * (dy - m₂ * dx) / (m₁ + m₂)
  let sD := 2 * m₁ * (dy + m₂ * dx) / (m₁ - m₂)
  have hsB_lt_sD : sB < sD := by
    dsimp only [sB, sD]; rw [div_lt_div_iff₀ hm_add hm_sub, ← sub_pos]
    rw [show 2 * m₁ * (dy + m₂ * dx) * (m₁ + m₂) - 2 * m₁ * (dy - m₂ * dx) * (m₁ - m₂) =
        4 * m₁ * m₂ * (dy + m₁ * dx) by ring]
    positivity
  let sM := (sB + sD) / 2
  have hsB : 0 < sB := by positivity
  have hsM : 0 < sM := by dsimp only [sM]; linarith
  let uA := 2 * m₁ * (dy - m₂ * dx) / (m₁ - m₂)
  let uC := 2 * m₁ * (dy + m₂ * dx) / (m₁ + m₂)
  have huA_lt_uC : uA < uC := by
    dsimp only [uA, uC]; rw [div_lt_div_iff₀ hm_sub hm_add, ← sub_pos]
    rw [show 2 * m₁ * (dy + m₂ * dx) * (m₁ - m₂) - 2 * m₁ * (dy - m₂ * dx) * (m₁ + m₂) =
        4 * m₁ * m₂ * (m₁ * dx - dy) by ring]
    positivity
  have huA : 0 < uA := by positivity
  have huC : 0 < uC := by positivity
  let uE := uA / 2; let uM := (uA + uC) / 2
  have huE : 0 < uE := by dsimp only [uE]; linarith
  have huM : 0 < uM := by dsimp only [uM]; linarith
  let vA := 2 * m₂ * (m₁ * dx - dy) / (m₁ - m₂)
  let vB := 2 * m₂ * (dy + m₁ * dx) / (m₁ + m₂)
  have hvA_lt_vB : vA < vB := by
    dsimp only [vA, vB]; rw [div_lt_div_iff₀ hm_sub hm_add, ← sub_pos]
    rw [show 2 * m₂ * (dy + m₁ * dx) * (m₁ - m₂) - 2 * m₂ * (m₁ * dx - dy) * (m₁ + m₂) =
        4 * m₁ * m₂ * (dy - m₂ * dx) by ring]
    positivity
  let vR := vA / 2
  have hvR : 0 < vR := by dsimp only [vR, vA]; positivity
  let B₁ := uE * sM
  let B₂ := (vB - vA) / 2 * sM / a₁
  let B₃ := (dy + m₂ * dx) / 2 * uE / b₁
  let B₄ := (dy - m₂ * dx) / 2 * uE / a₁
  let B₅ := a₁ * ((uC - uA) / 2) * uM / b₁
  have hB₁ : 0 < B₁ := mul_pos huE hsM
  have hB₂ : 0 < B₂ := div_pos (mul_pos (by linarith) hsM) ha₁
  have hB₃ : 0 < B₃ := div_pos (mul_pos (by positivity) huE) hb₁
  have hB₄ : 0 < B₄ := div_pos (mul_pos (by positivity) huE) ha₁
  have hB₅ : 0 < B₅ := div_pos (mul_pos (mul_pos ha₁ (by linarith)) huM) hb₁
  let c₁ := min B₁ (min B₂ (min B₃ (min B₄ B₅))) / 2
  have hc₁ : 0 < c₁ := by positivity
  have hc₁_B₁ : c₁ < B₁ := (half_lt_self (by positivity)).trans_le (min_le_left _ _)
  have hc₁_B₂ : c₁ < B₂ :=
    (half_lt_self (by positivity)).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hc₁_B₃ : c₁ < B₃ := (half_lt_self (by positivity)).trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hc₁_B₄ : c₁ < B₄ := (half_lt_self (by positivity)).trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _))))
  have hc₁_B₅ : c₁ < B₅ := (half_lt_self (by positivity)).trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _))))
  refine ⟨c₁, c₁ / sM, uE, uM, uC, b₁ * ((uC - uA) / 2), vR, hc₁, div_pos hc₁ hsM,
    (div_lt_iff₀ hsM).mpr hc₁_B₁, by dsimp only [uE, uM]; linarith, by dsimp only [uM]; linarith,
    mul_pos hb₁ (by linarith), hvR, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [crossS]
    have hsM_val : c₁ / (c₁ / sM) = sM := by field_simp [hc₁.ne', hsM.ne']
    have hid : m₂ * dx - dy + a₁ * sB = 0 := by
      dsimp only [a₁, sB]; field_simp [hm₁.ne', hm_add.ne']; ring
    rw [hsM_val, show m₂ * dx - dy + (m₁ + m₂) / (2 * m₁) * sM + (m₁ - m₂) / (2 * m₁) * (c₁ / sM)
        = (m₂ * dx - dy + a₁ * sB) + a₁ * ((sD - sB) / 2) + b₁ * (c₁ / sM) by
      dsimp only [a₁, b₁, sM]; ring, hid]
    linarith [mul_pos ha₁ (by linarith : 0 < (sD - sB) / 2), mul_pos hb₁ (div_pos hc₁ hsM)]
  · dsimp only [crossU]
    have hsM_val : c₁ / (c₁ / sM) = sM := by field_simp [hc₁.ne', hsM.ne']
    have hid : -(dy + m₂ * dx) + b₁ * sM = -vB / 2 := by
      dsimp only [b₁, sM, sB, sD, vB]; field_simp [hm₁.ne', hm_sub.ne', hm_add.ne']; ring
    have ha₁u : a₁ * (c₁ / sM) < (vB - vA) / 2 := by
      rw [show a₁ * (c₁ / sM) = a₁ * c₁ / sM by ring, div_lt_iff₀ hsM]
      calc a₁ * c₁ < a₁ * B₂ := mul_lt_mul_of_pos_left hc₁_B₂ ha₁
        _ = (vB - vA) / 2 * sM := by dsimp only [B₂]; field_simp [ha₁.ne']
    rw [hsM_val]; change -(dy + m₂ * dx) + b₁ * sM + a₁ * (c₁ / sM) < -vR
    have hvR_eq : vR = vA / 2 := rfl; linarith
  · dsimp only [crossS]
    have hid : m₂ * dx - dy + b₁ * uE = -(dy - m₂ * dx) / 2 := by
      dsimp only [b₁, uE, uA]; field_simp [hm₁.ne', hm_sub.ne']; ring
    have ha₁c : a₁ * (c₁ / uE) < (dy - m₂ * dx) / 2 := by
      rw [show a₁ * (c₁ / uE) = a₁ * c₁ / uE by ring, div_lt_iff₀ huE]
      calc a₁ * c₁ < a₁ * B₄ := mul_lt_mul_of_pos_left hc₁_B₄ ha₁
        _ = (dy - m₂ * dx) / 2 * uE := by dsimp only [B₄]; field_simp [ha₁.ne']
    change m₂ * dx - dy + a₁ * (c₁ / uE) + b₁ * uE < 0; linarith
  · dsimp only [crossU]
    have hid : -(dy + m₂ * dx) + a₁ * uE = -(dy + m₂ * dx) / 2 - vR := by
      dsimp only [a₁, uE, uA, vR, vA]; field_simp [hm₁.ne', hm_sub.ne']; ring
    have hb₁c : b₁ * (c₁ / uE) < (dy + m₂ * dx) / 2 := by
      rw [show b₁ * (c₁ / uE) = b₁ * c₁ / uE by ring, div_lt_iff₀ huE]
      calc b₁ * c₁ < b₁ * B₃ := mul_lt_mul_of_pos_left hc₁_B₃ hb₁
        _ = (dy + m₂ * dx) / 2 * uE := by dsimp only [B₃]; field_simp [hb₁.ne']
    change -(dy + m₂ * dx) + b₁ * (c₁ / uE) + a₁ * uE < -vR; linarith
  · intro u hu; dsimp only [crossS]
    have hu_pos : 0 < u := lt_of_lt_of_le huM hu
    have hid : m₂ * dx - dy + b₁ * uA = 0 := by
      dsimp only [b₁, uA]; field_simp [hm₁.ne', hm_sub.ne']; ring
    have ha₁u : 0 < a₁ * (c₁ / u) := mul_pos ha₁ (div_pos hc₁ hu_pos)
    have hbu : b₁ * ((uC - uA) / 2) ≤ b₁ * (u - uA) :=
      mul_le_mul_of_nonneg_left (by dsimp only [uM] at hu; linarith) hb₁.le
    change _ < m₂ * dx - dy + a₁ * (c₁ / u) + b₁ * u; linarith
  · dsimp only [crossU]
    have hid : -(dy + m₂ * dx) + a₁ * uM = -a₁ * ((uC - uA) / 2) := by
      dsimp only [a₁, uM, uA, uC]; field_simp [hm₁.ne', hm_sub.ne', hm_add.ne']; ring
    have hb₁c : b₁ * (c₁ / uM) < a₁ * ((uC - uA) / 2) := by
      rw [show b₁ * (c₁ / uM) = b₁ * c₁ / uM by ring, div_lt_iff₀ huM]
      calc b₁ * c₁ < b₁ * B₅ := mul_lt_mul_of_pos_left hc₁_B₅ hb₁
        _ = a₁ * ((uC - uA) / 2) * uM := by dsimp only [B₅]; field_simp [hb₁.ne']
    change -(dy + m₂ * dx) + b₁ * (c₁ / uM) + a₁ * uM < 0; linarith
  · dsimp only [crossU]
    have hid : -(dy + m₂ * dx) + a₁ * uC = 0 := by
      dsimp only [a₁, uC]; field_simp [hm₁.ne', hm_add.ne']; ring
    have hb₁c : 0 < b₁ * (c₁ / uC) := mul_pos hb₁ (div_pos hc₁ huC)
    change 0 < -(dy + m₂ * dx) + b₁ * (c₁ / uC) + a₁ * uC; linarith
  · dsimp only [vR, vA]; field_simp [hm₂.ne', hm_sub.ne']; ring

private lemma canonMixed_c2_params {m₁ m₂ dx dy c₁ u_sM uE uM uC s₂_lo vR : ℝ}
    (hm₂ : 0 < m₂) (hm₁₂ : m₂ < m₁) (hhi : dy < m₁ * dx)
    (_hc₁ : 0 < c₁) (hu_sM : 0 < u_sM) (h1 : u_sM < uE) (h2 : uE < uM) (h3 : uM < uC)
    (hs₂_lo : 0 < s₂_lo) (hvR : 0 < vR)
    (hsM : 0 < crossS m₁ m₂ dx dy c₁ u_sM) (huM_sM : crossU m₁ m₂ dx dy c₁ u_sM < -vR)
    (hsE : crossS m₁ m₂ dx dy c₁ uE < 0) (huE : crossU m₁ m₂ dx dy c₁ uE < -vR)
    (hlo_s2 : ∀ u, uM ≤ u → s₂_lo < crossS m₁ m₂ dx dy c₁ u)
    (huM : crossU m₁ m₂ dx dy c₁ uM < 0) (hcU : 0 < crossU m₁ m₂ dx dy c₁ uC) :
    ∃ c₂ u₀ u₁ : ℝ,
      0 < c₂ ∧ u_sM < u₀ ∧ u₀ < uE ∧ uM < u₁ ∧ u₁ < uC ∧
      -crossS m₁ m₂ dx dy c₁ u₀ * crossU m₁ m₂ dx dy c₁ u₀ = c₂ ∧
      -crossS m₁ m₂ dx dy c₁ u₁ * crossU m₁ m₂ dx dy c₁ u₁ = c₂ ∧
      c₂ < s₂_lo * vR ∧ ((m₁ + m₂) / (2 * m₂)) * (c₂ / vR) < (m₁ * dx - dy) / 2 := by
  have hm₁ : 0 < m₁ := lt_trans hm₂ hm₁₂
  let a₂ := (m₁ + m₂) / (2 * m₂)
  have ha₂ : 0 < a₂ := by positivity
  have hhi_pos : 0 < m₁ * dx - dy := sub_pos.mpr hhi
  let H : ℝ → ℝ := fun u ↦ -crossS m₁ m₂ dx dy c₁ u * crossU m₁ m₂ dx dy c₁ u
  have hsM_u := hlo_s2 uM le_rfl
  have hsC_u := hlo_s2 uC h3.le
  have hKL : 0 < H u_sM := by
    dsimp only [H]; rw [neg_mul]; exact neg_pos.mpr (mul_neg_of_pos_of_neg hsM (by linarith))
  have hKR : 0 < H uM := by
    dsimp only [H]; rw [neg_mul]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (lt_trans hs₂_lo hsM_u) huM)
  let B₆ := s₂_lo * vR
  let B₇ := (m₁ * dx - dy) / 2 * vR / a₂
  have hB₆ : 0 < B₆ := mul_pos hs₂_lo hvR
  have hB₇ : 0 < B₇ := div_pos (mul_pos (by linarith) hvR) ha₂
  let c₂ := min (min (H u_sM) (H uM)) (min B₆ B₇) / 2
  have hc₂ : 0 < c₂ := by positivity
  have hc₂_KL : c₂ < H u_sM :=
    (half_lt_self (by positivity)).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hc₂_KR : c₂ < H uM :=
    (half_lt_self (by positivity)).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hc₂_B₆ : c₂ < B₆ :=
    (half_lt_self (by positivity)).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hc₂_B₇ : c₂ < B₇ :=
    (half_lt_self (by positivity)).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hHE : H uE < c₂ := by
    have hneg : H uE < 0 := by
      dsimp only [H]; rw [neg_mul, neg_lt_zero]
      exact mul_pos_of_neg_of_neg hsE (by linarith)
    linarith
  have hHC : H uC < c₂ := by
    have hneg : H uC < 0 := by
      dsimp only [H]; rw [neg_mul, neg_lt_zero]
      exact mul_pos (lt_trans hs₂_lo hsC_u) hcU
    linarith
  have hcont : ∀ {a b : ℝ}, 0 < a → ContinuousOn H (Icc a b) := fun {a b} ha ↦ by
    have hdiv : ContinuousOn (fun u : ℝ ↦ c₁ / u) (Icc a b) :=
      continuousOn_const.div continuousOn_id fun u hu ↦ (lt_of_lt_of_le ha hu.1).ne'
    exact (((continuousOn_const.add (continuousOn_const.mul hdiv)).add
      (continuousOn_const.mul continuousOn_id)).neg).mul
      ((continuousOn_const.add (continuousOn_const.mul hdiv)).add
        (continuousOn_const.mul continuousOn_id))
  obtain ⟨u₀, hu₀_mem, hu₀_eq⟩ := intermediate_value_Icc' h1.le (hcont hu_sM)
    ⟨hHE.le, hc₂_KL.le⟩
  obtain ⟨u₁, hu₁_mem, hu₁_eq⟩ := intermediate_value_Icc' h3.le
    (hcont (by linarith : 0 < uM)) ⟨hHC.le, hc₂_KR.le⟩
  refine ⟨c₂, u₀, u₁, hc₂,
    lt_of_le_of_ne hu₀_mem.1 (fun h ↦ hc₂_KL.ne' (h ▸ hu₀_eq)),
    lt_of_le_of_ne hu₀_mem.2 (fun h ↦ hHE.ne (h ▸ hu₀_eq)),
    lt_of_le_of_ne hu₁_mem.1 (fun h ↦ hc₂_KR.ne' (h ▸ hu₁_eq)),
    lt_of_le_of_ne hu₁_mem.2 (fun h ↦ hHC.ne (h ▸ hu₁_eq)),
    hu₀_eq, hu₁_eq, hc₂_B₆, ?_⟩
  rw [show a₂ * (c₂ / vR) = a₂ * c₂ / vR by ring, div_lt_iff₀ hvR]
  calc a₂ * c₂ < a₂ * B₇ := mul_lt_mul_of_pos_left hc₂_B₇ ha₂
    _ = (m₁ * dx - dy) / 2 * vR := by dsimp only [B₇]; field_simp [ha₂.ne']

private lemma canonMixed_arc_witnesses {E₁ E₂ : ℝ × ℝ} {m₁ m₂ : ℝ} (hm₂ : 0 < m₂) (hm₁₂ : m₂ < m₁)
    (hlo : m₂ * (E₂.1 - E₁.1) < E₂.2 - E₁.2) (hhi : E₂.2 - E₁.2 < m₁ * (E₂.1 - E₁.1)) :
    ∃ c₁ c₂ u₀ u₁ uE v₁ v₀ vR : ℝ,
      0 < c₁ ∧ 0 < c₂ ∧ 0 < u₀ ∧ u₀ < uE ∧ uE < u₁ ∧ 0 < v₁ ∧ v₁ < vR ∧ vR < v₀ ∧
      let zA₁ : ℝ → ℝ × ℝ := fun u ↦ fromSaddleCoords E₁ m₁ (c₁ / u) u
      let zA₂ : ℝ → ℝ × ℝ := fun v ↦ fromSaddleCoords E₂ m₂ (c₂ / v) (-v)
      zA₂ v₁ = zA₁ u₁ ∧ zA₂ v₀ = zA₁ u₀ ∧
      zA₁ u₀ ∈ mixedRedBridgeOpen E₁ m₁ E₂ m₂ ∧
      zA₁ uE ∈ mixedGreenLeftOpen E₁ m₁ E₂ m₂ ∧
      zA₁ u₁ ∈ mixedRedBridgeOpen E₁ m₁ E₂ m₂ ∧
      zA₂ vR ∈ mixedGreenRightOpen E₁ m₁ E₂ m₂ ∧
      (∀ u ∈ Icc u₀ u₁, zA₁ u ∈ mixedCombinedOpen E₁ m₁ E₂ m₂) ∧
      (∀ v ∈ Icc v₁ v₀, zA₂ v ∈ mixedCombinedOpen E₁ m₁ E₂ m₂) := by
  have hm₁ : 0 < m₁ := lt_trans hm₂ hm₁₂
  let dx := E₂.1 - E₁.1; let dy := E₂.2 - E₁.2
  obtain ⟨c₁, u_sM, uE, uM, uC, s₂_lo, vR, hc₁, hu_sM, hu_sM_lt_uE, huE_lt_uM, huM_lt_uC,
    hs₂_lo, hvR, hs₂_sM, hu₂_sM, hs₂_uE, hu₂_uE, hs₂_ge_lo, hu₂_uM, hu₂_uC, hback_hid⟩ :=
    canonMixed_c1_params hm₂ hm₁₂ hlo hhi
  obtain ⟨c₂, u₀, u₁, hc₂, hu₀_gt, hu₀_lt_uE, hu₁_gt, hu₁_lt_uC, hu₀_eq, hu₁_eq,
    hc₂_B₆, hc₂_B₇⟩ :=
    canonMixed_c2_params hm₂ hm₁₂ hhi hc₁ hu_sM hu_sM_lt_uE huE_lt_uM huM_lt_uC hs₂_lo hvR
      hs₂_sM hu₂_sM hs₂_uE hu₂_uE hs₂_ge_lo hu₂_uM hu₂_uC
  let zA₁ : ℝ → ℝ × ℝ := fun u ↦ fromSaddleCoords E₁ m₁ (c₁ / u) u
  have hz_s₂ : ∀ u, saddleS E₂ m₂ (zA₁ u) = crossS m₁ m₂ dx dy c₁ u := fun u ↦ by
    simpa [zA₁, crossS, dx, dy] using saddleS_cross_fromSaddleCoords hm₁.ne' (c₁ / u) u
  have hz_u₂ : ∀ u, saddleU E₂ m₂ (zA₁ u) = crossU m₁ m₂ dx dy c₁ u := fun u ↦ by
    simpa [zA₁, crossU, dx, dy] using saddleU_cross_fromSaddleCoords hm₁.ne' (c₁ / u) u
  have huE_pos : 0 < uE := lt_trans hu_sM hu_sM_lt_uE
  have hu₀_pos : 0 < u₀ := lt_trans hu_sM hu₀_gt
  have hu₁_pos : 0 < u₁ := by linarith
  have hu₂_u₀ : saddleU E₂ m₂ (zA₁ u₀) < -vR := by
    have hq : 0 ≤ ((m₁ - m₂) / (2 * m₁)) * c₁ :=
      mul_nonneg (div_nonneg (sub_pos.mpr hm₁₂).le (by positivity)) hc₁.le
    have hcv := inv_convex_le (p := (m₁ + m₂) / (2 * m₁))
      (q := ((m₁ - m₂) / (2 * m₁)) * c₁) hu_sM hu₀_gt.le hu₀_lt_uE.le hq
    have hmax := max_lt hu₂_sM hu₂_uE
    have heq : ∀ u, crossU m₁ m₂ dx dy c₁ u = -(dy + m₂ * dx) +
        ((m₁ + m₂) / (2 * m₁) * u + (m₁ - m₂) / (2 * m₁) * c₁ / u) := fun u ↦ by
      dsimp only [crossU]; ring
    rw [hz_u₂ u₀, heq u₀]; rw [heq u_sM, heq uE] at hmax
    rcases le_max_iff.mp hcv with h | h <;>
      [linarith [(le_max_left _ _).trans_lt hmax]; linarith [(le_max_right _ _).trans_lt hmax]]
  have hu₂_z₀_neg : saddleU E₂ m₂ (zA₁ u₀) < 0 := by linarith
  have hprod₀_raw : saddleS E₂ m₂ (zA₁ u₀) * (-saddleU E₂ m₂ (zA₁ u₀)) = c₂ := by
    rw [hz_s₂ u₀, hz_u₂ u₀]; dsimp only [dx, dy]
    calc crossS m₁ m₂ (E₂.1 - E₁.1) (E₂.2 - E₁.2) c₁ u₀ *
          (-crossU m₁ m₂ (E₂.1 - E₁.1) (E₂.2 - E₁.2) c₁ u₀)
        = -crossS m₁ m₂ (E₂.1 - E₁.1) (E₂.2 - E₁.2) c₁ u₀ *
            crossU m₁ m₂ (E₂.1 - E₁.1) (E₂.2 - E₁.2) c₁ u₀ := by ring
      _ = c₂ := hu₀_eq
  have hs₂_z₀ : 0 < saddleS E₂ m₂ (zA₁ u₀) :=
    pos_of_mul_pos_left (hprod₀_raw.symm ▸ hc₂) (neg_nonneg.mpr hu₂_z₀_neg.le)
  have hz₀_red : zA₁ u₀ ∈ mixedRedBridgeOpen E₁ m₁ E₂ m₂ :=
    mem_mixedRedBridgeOpen_iff.mpr
      ⟨by rw [saddleU_fromSaddleCoords hm₁.ne']; exact hu₀_pos,
       by rw [saddleS_fromSaddleCoords hm₁.ne']; exact div_pos hc₁ hu₀_pos, hs₂_z₀, hu₂_z₀_neg⟩
  have hs₂_z₁_gt : s₂_lo < saddleS E₂ m₂ (zA₁ u₁) := by
    rw [hz_s₂ u₁]; exact hs₂_ge_lo u₁ hu₁_gt.le
  have hs₂_z₁ : 0 < saddleS E₂ m₂ (zA₁ u₁) := lt_trans hs₂_lo hs₂_z₁_gt
  have hprod₁_raw : saddleS E₂ m₂ (zA₁ u₁) * (-saddleU E₂ m₂ (zA₁ u₁)) = c₂ := by
    rw [hz_s₂ u₁, hz_u₂ u₁]; dsimp only [dx, dy]
    calc crossS m₁ m₂ (E₂.1 - E₁.1) (E₂.2 - E₁.2) c₁ u₁ *
          (-crossU m₁ m₂ (E₂.1 - E₁.1) (E₂.2 - E₁.2) c₁ u₁)
        = -crossS m₁ m₂ (E₂.1 - E₁.1) (E₂.2 - E₁.2) c₁ u₁ *
            crossU m₁ m₂ (E₂.1 - E₁.1) (E₂.2 - E₁.2) c₁ u₁ := by ring
      _ = c₂ := hu₁_eq
  have hu₂_z₁ : saddleU E₂ m₂ (zA₁ u₁) < 0 :=
    neg_pos.mp (pos_of_mul_pos_right (hprod₁_raw.symm ▸ hc₂) hs₂_z₁.le)
  have hz₁_red : zA₁ u₁ ∈ mixedRedBridgeOpen E₁ m₁ E₂ m₂ :=
    mem_mixedRedBridgeOpen_iff.mpr
      ⟨by rw [saddleU_fromSaddleCoords hm₁.ne']; exact hu₁_pos,
       by rw [saddleS_fromSaddleCoords hm₁.ne']; exact div_pos hc₁ hu₁_pos, hs₂_z₁, hu₂_z₁⟩
  have hzE_green : zA₁ uE ∈ mixedGreenLeftOpen E₁ m₁ E₂ m₂ :=
    mem_mixedGreenLeftOpen_iff.mpr
      ⟨by rw [saddleU_fromSaddleCoords hm₁.ne']; exact huE_pos,
       by rw [saddleS_fromSaddleCoords hm₁.ne']; exact div_pos hc₁ huE_pos,
       by rw [hz_s₂ uE]; exact hs₂_uE⟩
  have harc₁_comb : ∀ u ∈ Icc u₀ u₁, zA₁ u ∈ mixedCombinedOpen E₁ m₁ E₂ m₂ := fun u hu ↦ by
    have hu_pos : 0 < u := lt_of_lt_of_le hu₀_pos hu.1
    have hq : 0 ≤ ((m₁ - m₂) / (2 * m₁)) * c₁ :=
      mul_nonneg (div_nonneg (sub_pos.mpr hm₁₂).le (by positivity)) hc₁.le
    have hcv := inv_convex_le (p := (m₁ + m₂) / (2 * m₁))
      (q := ((m₁ - m₂) / (2 * m₁)) * c₁) hu₀_pos hu.1 hu.2 hq
    have hmax := max_lt hu₂_z₀_neg hu₂_z₁
    have heq : ∀ w, saddleU E₂ m₂ (zA₁ w) = -(dy + m₂ * dx) +
        ((m₁ + m₂) / (2 * m₁) * w + (m₁ - m₂) / (2 * m₁) * c₁ / w) := fun w ↦ by
      rw [hz_u₂ w]; dsimp only [crossU]; ring
    rw [heq u₀, heq u₁] at hmax
    have hu₂_neg : saddleU E₂ m₂ (zA₁ u) < 0 := by
      rw [heq u]; rcases le_max_iff.mp hcv with h | h <;>
        [linarith [(le_max_left _ _).trans_lt hmax]; linarith [(le_max_right _ _).trans_lt hmax]]
    exact mem_mixedCombinedOpen_iff.mpr
      ⟨by rw [saddleU_fromSaddleCoords hm₁.ne']; exact hu_pos, hu₂_neg,
       Or.inl (by rw [saddleS_fromSaddleCoords hm₁.ne']; exact div_pos hc₁ hu_pos)⟩
  let v₁ := -saddleU E₂ m₂ (zA₁ u₁); let v₀ := -saddleU E₂ m₂ (zA₁ u₀)
  have hv₁ : 0 < v₁ := neg_pos.mpr hu₂_z₁
  have hv₀_gt : vR < v₀ := by dsimp only [v₀]; linarith
  have hv₁_lt : v₁ < vR := by
    have hmul : s₂_lo * v₁ < s₂_lo * vR := calc
      s₂_lo * v₁ ≤ saddleS E₂ m₂ (zA₁ u₁) * v₁ := mul_le_mul_of_nonneg_right hs₂_z₁_gt.le hv₁.le
      _ = c₂ := hprod₁_raw
      _ < s₂_lo * vR := hc₂_B₆
    exact lt_of_mul_lt_mul_left hmul hs₂_lo.le
  have hv₀_pos : 0 < v₀ := lt_trans hvR hv₀_gt
  let zA₂ : ℝ → ℝ × ℝ := fun v ↦ fromSaddleCoords E₂ m₂ (c₂ / v) (-v)
  have hzA₂_v₁ : zA₂ v₁ = zA₁ u₁ := ext_of_saddleS_saddleU hm₂.ne'
    (by rw [saddleS_fromSaddleCoords hm₂.ne']; exact (div_eq_iff hv₁.ne').mpr hprod₁_raw.symm)
    (by rw [saddleU_fromSaddleCoords hm₂.ne']; dsimp only [v₁]; ring)
  have hzA₂_v₀ : zA₂ v₀ = zA₁ u₀ := ext_of_saddleS_saddleU hm₂.ne'
    (by rw [saddleS_fromSaddleCoords hm₂.ne']; exact (div_eq_iff hv₀_pos.ne').mpr hprod₀_raw.symm)
    (by rw [saddleU_fromSaddleCoords hm₂.ne']; dsimp only [v₀]; ring)
  have hz_u₁_back : ∀ v, saddleU E₁ m₁ (zA₂ v) =
      (dy + m₁ * dx) - ((m₁ + m₂) / (2 * m₂)) * v -
        ((m₁ - m₂) / (2 * m₂)) * c₂ / v := fun v ↦ by
    dsimp only [zA₂, dx, dy]
    rw [saddleU_back_fromSaddleCoords (E₁ := E₁) (E₂ := E₂) (m₁ := m₁) hm₂.ne' (c₂ / v) v]
    ring
  have hzR_green : zA₂ vR ∈ mixedGreenRightOpen E₁ m₁ E₂ m₂ := by
    have hs₁ : saddleS E₁ m₁ (zA₂ vR) < 0 := by
      have h := saddleS_back_fromSaddleCoords (E₁ := E₁) (E₂ := E₂) (m₁ := m₁) hm₂.ne'
        (c₂ / vR) vR
      dsimp only [zA₂, dx, dy] at h ⊢; linarith [hback_hid, hc₂_B₇]
    exact mem_mixedGreenRightOpen_iff.mpr
      ⟨hs₁, by rw [saddleS_fromSaddleCoords hm₂.ne']; exact div_pos hc₂ hvR,
       by rw [saddleU_fromSaddleCoords hm₂.ne']; exact neg_lt_zero.mpr hvR⟩
  have harc₂_comb : ∀ v ∈ Icc v₁ v₀, zA₂ v ∈ mixedCombinedOpen E₁ m₁ E₂ m₂ := fun v hv ↦ by
    have hv_pos : 0 < v := lt_of_lt_of_le hv₁ hv.1
    have hq : 0 ≤ ((m₁ - m₂) / (2 * m₂)) * c₂ :=
      mul_nonneg (div_nonneg (sub_pos.mpr hm₁₂).le (by positivity)) hc₂.le
    have hcv := inv_concave_ge (K := dy + m₁ * dx) (p := (m₁ + m₂) / (2 * m₂))
      (q := ((m₁ - m₂) / (2 * m₂)) * c₂) hv₁ hv.1 hv.2 hq
    have hmin := lt_min
      (mem_mixedRedBridgeOpen_iff.mp hz₁_red).1 (mem_mixedRedBridgeOpen_iff.mp hz₀_red).1
    rw [← hzA₂_v₁, ← hzA₂_v₀, hz_u₁_back v₁, hz_u₁_back v₀] at hmin
    have hu₁_pos : 0 < saddleU E₁ m₁ (zA₂ v) := by rw [hz_u₁_back v]; exact lt_of_lt_of_le hmin hcv
    exact mem_mixedCombinedOpen_iff.mpr
      ⟨hu₁_pos, by rw [saddleU_fromSaddleCoords hm₂.ne']; exact neg_lt_zero.mpr hv_pos,
       Or.inr (by rw [saddleS_fromSaddleCoords hm₂.ne']; exact div_pos hc₂ hv_pos)⟩
  exact ⟨c₁, c₂, u₀, u₁, uE, v₁, v₀, vR, hc₁, hc₂, hu₀_pos, hu₀_lt_uE, by linarith, hv₁,
    hv₁_lt, hv₀_gt, hzA₂_v₁, hzA₂_v₀, hz₀_red, hzE_green, hz₁_red, hzR_green,
    harc₁_comb, harc₂_comb⟩

/-! ### 3. Canonical Figure-8 Butterfly Loop in `mixedCombinedOpen` -/

/-- **Canonical Figure-8 Butterfly Loop Theorem (Fig. 11 `\label{mixed}`)**: in the canonical
upper-left mixed configuration, there exists a periodic switched linear saddle loop contained
strictly inside `mixedCombinedOpen` that starts in `mixedRedBridgeOpen`, enters
`mixedGreenLeftOpen`, returns to `mixedRedBridgeOpen`, and enters `mixedGreenRightOpen` before
closing over one period `τ₁ + τ₂`. -/
theorem exists_figureEight_loop_canonMixed
    {E₁ : ℝ × ℝ} {α₁ β₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    (hm₁₂ : eigSlope α₂ β₂ < eigSlope α₁ β₁)
    (hlo : eigSlope α₂ β₂ * (E₂.1 - E₁.1) < E₂.2 - E₁.2)
    (hhi : E₂.2 - E₁.2 < eigSlope α₁ β₁ * (E₂.1 - E₁.1)) :
    ∃ τ₁ τ₂ γ, IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂
      (mixedCombinedOpen E₁ (eigSlope α₁ β₁) E₂ (eigSlope α₂ β₂)) τ₁ τ₂ γ ∧
      ∃ t₁ t₂ t₃ t₄, t₁ < t₂ ∧ t₂ < t₃ ∧ t₃ < t₄ ∧ t₄ < t₁ + (τ₁ + τ₂) ∧
        γ t₁ ∈ mixedRedBridgeOpen E₁ (eigSlope α₁ β₁) E₂ (eigSlope α₂ β₂) ∧
        γ t₂ ∈ mixedGreenLeftOpen E₁ (eigSlope α₁ β₁) E₂ (eigSlope α₂ β₂) ∧
        γ t₃ ∈ mixedRedBridgeOpen E₁ (eigSlope α₁ β₁) E₂ (eigSlope α₂ β₂) ∧
        γ t₄ ∈ mixedGreenRightOpen E₁ (eigSlope α₁ β₁) E₂ (eigSlope α₂ β₂) := by
  let m₁ := eigSlope α₁ β₁; let m₂ := eigSlope α₂ β₂
  have hm₁ : 0 < m₁ := eigSlope_pos hα₁ hβ₁; have hm₂ : 0 < m₂ := eigSlope_pos hα₂ hβ₂
  let r₁ := Real.sqrt (α₁ * β₁); let r₂ := Real.sqrt (α₂ * β₂)
  have hr₁ : 0 < r₁ := Real.sqrt_pos.mpr (mul_pos hα₁ hβ₁)
  have hr₂ : 0 < r₂ := Real.sqrt_pos.mpr (mul_pos hα₂ hβ₂)
  obtain ⟨c₁, c₂, u₀, u₁, uE, v₁, v₀, vR, _, _, hu₀_pos, hu₀_lt_uE, huE_lt_u₁, hv₁,
    hv₁_lt, hvR_lt, hzA₂_v₁, hzA₂_v₀, hz₀_red, hzE_green, hz₁_red, hzR_green,
    harc₁_comb, harc₂_comb⟩ := canonMixed_arc_witnesses hm₂ hm₁₂ hlo hhi
  dsimp only at hzA₂_v₁ hzA₂_v₀
  let zA₁ : ℝ → ℝ × ℝ := fun u ↦ fromSaddleCoords E₁ m₁ (c₁ / u) u
  let zA₂ : ℝ → ℝ × ℝ := fun v ↦ fromSaddleCoords E₂ m₂ (c₂ / v) (-v)
  let z₀ := zA₁ u₀; let z₁ := zA₁ u₁
  have huE_pos : 0 < uE := lt_trans hu₀_pos hu₀_lt_uE
  have hu₁_pos : 0 < u₁ := lt_trans huE_pos huE_lt_u₁
  have hvR_pos : 0 < vR := lt_trans hv₁ hv₁_lt
  have hv₀_pos : 0 < v₀ := lt_trans hvR_pos hvR_lt
  let τ₁ := Real.log (u₁ / u₀) / r₁; let τ₂ := Real.log (v₀ / v₁) / r₂
  have hτ₁ : 0 < τ₁ := div_pos (Real.log_pos ((one_lt_div hu₀_pos).mpr (by linarith))) hr₁
  have hτ₂ : 0 < τ₂ := div_pos (Real.log_pos ((one_lt_div hv₁).mpr (by linarith))) hr₂
  have hflow₁ : ∀ {t}, linearSaddleFlow E₁ α₁ β₁ t z₀ = zA₁ (Real.exp (r₁ * t) * u₀) :=
    fun {t} ↦ ext_of_saddleS_saddleU hm₁.ne'
      (by dsimp only [z₀, zA₁, m₁, r₁]
          rw [saddleS_linearSaddleFlow hα₁ hβ₁, saddleS_fromSaddleCoords hm₁.ne',
            saddleS_fromSaddleCoords hm₁.ne', neg_mul, Real.exp_neg]
          field_simp [hu₀_pos.ne'])
      (by dsimp only [z₀, zA₁, m₁, r₁]
          rw [saddleU_linearSaddleFlow hα₁ hβ₁, saddleU_fromSaddleCoords hm₁.ne',
            saddleU_fromSaddleCoords hm₁.ne'])
  have hflow₁_end : linearSaddleFlow E₁ α₁ β₁ τ₁ z₀ = z₁ := by
    rw [hflow₁, show Real.exp (r₁ * τ₁) * u₀ = u₁ by
      dsimp only [τ₁]; rw [mul_div_cancel₀ _ hr₁.ne', Real.exp_log (div_pos hu₁_pos hu₀_pos)]
      exact div_mul_cancel₀ _ hu₀_pos.ne']
  have harc₁_mem : ∀ t ∈ Icc 0 τ₁,
      linearSaddleFlow E₁ α₁ β₁ t z₀ ∈ mixedCombinedOpen E₁ m₁ E₂ m₂ := fun t ht ↦ by
    rw [hflow₁]
    refine harc₁_comb _
      ⟨le_mul_of_one_le_left hu₀_pos.le (Real.one_le_exp (mul_nonneg hr₁.le ht.1)),
       (le_div_iff₀ hu₀_pos).mp ?_⟩
    calc Real.exp (r₁ * t) ≤ Real.exp (r₁ * τ₁) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hr₁.le)
      _ = u₁ / u₀ := by
        dsimp only [τ₁]; rw [mul_div_cancel₀ _ hr₁.ne', Real.exp_log (div_pos hu₁_pos hu₀_pos)]
  have hflow₂ : ∀ {t}, linearSaddleFlow E₂ α₂ β₂ t z₁ = zA₂ (Real.exp (r₂ * t) * v₁) :=
    fun {t} ↦ ext_of_saddleS_saddleU hm₂.ne'
      (by have hs1 : saddleS E₂ (eigSlope α₂ β₂) z₁ = c₂ / v₁ := by
            dsimp only [z₁, zA₁, m₁]; rw [← hzA₂_v₁, saddleS_fromSaddleCoords hm₂.ne']
          dsimp only [zA₂, m₂, r₂]
          rw [saddleS_linearSaddleFlow hα₂ hβ₂, hs1, saddleS_fromSaddleCoords hm₂.ne',
            neg_mul, Real.exp_neg]
          field_simp [hv₁.ne'])
      (by have hu1 : saddleU E₂ (eigSlope α₂ β₂) z₁ = -v₁ := by
            dsimp only [z₁, zA₁, m₁]; rw [← hzA₂_v₁, saddleU_fromSaddleCoords hm₂.ne']
          dsimp only [zA₂, m₂, r₂]
          rw [saddleU_linearSaddleFlow hα₂ hβ₂, hu1, saddleU_fromSaddleCoords hm₂.ne']; ring)
  have hfix : linearSaddleFlow E₂ α₂ β₂ τ₂ (linearSaddleFlow E₁ α₁ β₁ τ₁ z₀) = z₀ := by
    rw [hflow₁_end, hflow₂, show Real.exp (r₂ * τ₂) * v₁ = v₀ by
      dsimp only [τ₂]; rw [mul_div_cancel₀ _ hr₂.ne', Real.exp_log (div_pos hv₀_pos hv₁)]
      exact div_mul_cancel₀ _ hv₁.ne']
    dsimp only [zA₂, z₀, zA₁, m₁, m₂]; exact hzA₂_v₀
  have harc₂_mem : ∀ t ∈ Icc 0 τ₂,
      linearSaddleFlow E₂ α₂ β₂ t (linearSaddleFlow E₁ α₁ β₁ τ₁ z₀) ∈
        mixedCombinedOpen E₁ m₁ E₂ m₂ := fun t ht ↦ by
    rw [hflow₁_end, hflow₂]
    refine harc₂_comb _ ⟨le_mul_of_one_le_left hv₁.le (Real.one_le_exp (mul_nonneg hr₂.le ht.1)),
      (le_div_iff₀ hv₁).mp ?_⟩
    calc Real.exp (r₂ * t) ≤ Real.exp (r₂ * τ₂) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hr₂.le)
      _ = v₀ / v₁ := by
        dsimp only [τ₂]; rw [mul_div_cancel₀ _ hr₂.ne', Real.exp_log (div_pos hv₀_pos hv₁)]
  have hne : z₀ ≠ E₁ := fun heq ↦ by
    have h0 := saddleU_fromSaddleCoords hm₁.ne' (E := E₁) (c₁ / u₀) u₀
    change saddleU E₁ m₁ z₀ = u₀ at h0; rw [heq, saddleU_self] at h0; linarith
  let γ := switchedLoopCurve E₁ α₁ β₁ E₂ α₂ β₂ τ₁ τ₂ z₀
  refine ⟨τ₁, τ₂, γ, isPeriodicSwitchedLinearLoop_switchedLoopCurve hα₁ hβ₁ hα₂ hβ₂ hτ₁ hτ₂ hne
    hfix harc₁_mem harc₂_mem, ?_⟩
  let tL := Real.log (uE / u₀) / r₁
  let tR := τ₁ + Real.log (vR / v₁) / r₂
  have htL_pos : 0 < tL := div_pos (Real.log_pos ((one_lt_div hu₀_pos).mpr hu₀_lt_uE)) hr₁
  have htL_lt : tL < τ₁ := by
    dsimp only [tL, τ₁]
    exact div_lt_div_of_pos_right (Real.log_lt_log (div_pos huE_pos hu₀_pos)
      (div_lt_div_of_pos_right huE_lt_u₁ hu₀_pos)) hr₁
  have htR_gt : τ₁ < tR := by
    dsimp only [tR]
    exact lt_add_of_pos_right τ₁ (div_pos (Real.log_pos ((one_lt_div hv₁).mpr hv₁_lt)) hr₂)
  have htR_lt : tR < τ₁ + τ₂ := by
    dsimp only [tR, τ₂]
    exact add_lt_add_right (div_lt_div_of_pos_right (Real.log_lt_log (div_pos hvR_pos hv₁)
      (div_lt_div_of_pos_right hvR_lt hv₁)) hr₂) τ₁
  refine ⟨0, tL, τ₁, tR, htL_pos, htL_lt, htR_gt, by linarith, ?_, ?_, ?_, ?_⟩
  · rw [show γ 0 = z₀ by
        dsimp only [γ]; rw [switchedLoopCurve_of_mem_first hτ₁ hτ₂ z₀ ⟨le_rfl, hτ₁.le⟩]
        exact linearSaddleFlow_zero E₁ α₁ β₁ z₀]
    dsimp only [z₀, zA₁, m₁, m₂] at hz₀_red ⊢; exact hz₀_red
  · rw [show γ tL = zA₁ uE by
      rw [show γ tL = linearSaddleFlow E₁ α₁ β₁ tL z₀ from
        switchedLoopCurve_of_mem_first hτ₁ hτ₂ z₀ ⟨htL_pos.le, htL_lt.le⟩, hflow₁]
      have heq : Real.exp (r₁ * tL) * u₀ = uE := by
        dsimp only [tL]; rw [mul_div_cancel₀ _ hr₁.ne', Real.exp_log (div_pos huE_pos hu₀_pos)]
        exact div_mul_cancel₀ _ hu₀_pos.ne'
      rw [heq]]
    dsimp only [zA₁, m₁, m₂] at hzE_green ⊢; exact hzE_green
  · rw [show γ τ₁ = z₁ by
        dsimp only [γ]
        rw [switchedLoopCurve_of_mem_first hτ₁ hτ₂ z₀ ⟨hτ₁.le, le_rfl⟩, hflow₁_end]]
    dsimp only [z₁, zA₁, m₁, m₂] at hz₁_red ⊢; exact hz₁_red
  · rw [show γ tR = zA₂ vR by
      rw [show γ tR = linearSaddleFlow E₂ α₂ β₂ (tR - τ₁) (linearSaddleFlow E₁ α₁ β₁ τ₁ z₀) from
        switchedLoopCurve_of_mem_second hτ₁ hτ₂ hfix ⟨htR_gt.le, htR_lt.le⟩,
        hflow₁_end, hflow₂]
      have heq : Real.exp (r₂ * (tR - τ₁)) * v₁ = vR := by
        rw [show tR - τ₁ = Real.log (vR / v₁) / r₂ by dsimp only [tR]; ring,
          mul_div_cancel₀ _ hr₂.ne', Real.exp_log (div_pos hvR_pos hv₁)]
        exact div_mul_cancel₀ _ hv₁.ne'
      rw [heq]]
    dsimp only [zA₂, m₁, m₂] at hzR_green ⊢; exact hzR_green

/-! ### 4. Full Mixed Symmetry Reduction and Global Linear Classification -/

private lemma homeo_preimage_props {R₁ R₂ R₃ R : Set (ℝ × ℝ)} {E₁ E₂ : ℝ × ℝ}
    (e : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) (hc : Continuous e) (hci : Continuous e.symm)
    (hRo : IsOpen R) (hRnc : ¬ Convex ℝ R) (hRcomp : IsCompact (closure R))
    (hE₁ : e E₁ ∈ frontier R) (hE₂ : e E₂ ∈ frontier R)
    (h1o : IsOpen R₁) (h2o : IsOpen R₂) (h3o : IsOpen R₃)
    (h1s : R₁ ⊆ R) (h2s : R₂ ⊆ R) (h3s : R₃ ⊆ R)
    (hd12 : Disjoint R₁ R₂) (hd32 : Disjoint R₃ R₂) (hd13 : Disjoint R₁ R₃)
    (hcl : closure R₁ ∪ closure R₂ ∪ closure R₃ = closure R) :
    let T : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := ⟨e.toEquiv, hc, hci⟩
    IsOpen (T ⁻¹' R) ∧ ¬ Convex ℝ (T ⁻¹' R) ∧ IsCompact (closure (T ⁻¹' R)) ∧
      E₁ ∈ frontier (T ⁻¹' R) ∧ E₂ ∈ frontier (T ⁻¹' R) ∧
      IsOpen (T ⁻¹' R₁) ∧ IsOpen (T ⁻¹' R₂) ∧ IsOpen (T ⁻¹' R₃) ∧
      T ⁻¹' R₁ ⊆ T ⁻¹' R ∧ T ⁻¹' R₂ ⊆ T ⁻¹' R ∧ T ⁻¹' R₃ ⊆ T ⁻¹' R ∧
      Disjoint (T ⁻¹' R₁) (T ⁻¹' R₂) ∧ Disjoint (T ⁻¹' R₃) (T ⁻¹' R₂) ∧
      Disjoint (T ⁻¹' R₁) (T ⁻¹' R₃) ∧
      closure (T ⁻¹' R₁) ∪ closure (T ⁻¹' R₂) ∪ closure (T ⁻¹' R₃) = closure (T ⁻¹' R) := by
  intro T
  have hnc' : ¬ Convex ℝ (T ⁻¹' R) := fun hconv ↦ hRnc <| by
    have him : (e : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) '' (T ⁻¹' R) = R := by
      ext z; constructor
      · rintro ⟨w, hw, rfl⟩; exact hw
      · intro hz; exact ⟨e.symm z, by simpa [T] using hz, by simp⟩
    rw [← him]; exact hconv.linear_image (e : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)
  have hcomp' : IsCompact (closure (T ⁻¹' R)) := by
    rw [← T.preimage_closure R]
    have him : T.symm '' closure R = T ⁻¹' closure R := by
      ext z; constructor
      · rintro ⟨w, hw, rfl⟩; simpa using hw
      · intro hz; exact ⟨T z, hz, T.symm_apply_apply z⟩
    rw [← him]; exact hRcomp.image T.symm.continuous
  refine ⟨hRo.preimage T.continuous, hnc', hcomp',
    (T.preimage_frontier R).symm ▸ hE₁, (T.preimage_frontier R).symm ▸ hE₂,
    h1o.preimage T.continuous, h2o.preimage T.continuous, h3o.preimage T.continuous,
    preimage_mono h1s, preimage_mono h2s, preimage_mono h3s,
    hd12.preimage T, hd32.preimage T, hd13.preimage T, ?_⟩
  rw [← T.preimage_closure, ← T.preimage_closure, ← T.preimage_closure, ← T.preimage_closure,
    ← preimage_union, ← preimage_union, hcl]

private lemma loop_neg {E₁ : ℝ × ℝ} {α₁ β₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ : ℝ}
    {R : Set (ℝ × ℝ)} {τ₁ τ₂ : ℝ} {γ : ℝ → ℝ × ℝ}
    (h : IsPeriodicSwitchedLinearLoop (-E₁) α₁ β₁ (-E₂) α₂ β₂ R τ₁ τ₂ γ) :
    IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂ (Neg.neg ⁻¹' R) τ₁ τ₂ (fun t ↦ -γ t) := by
  obtain ⟨hτ₁, hτ₂, hcont, hper, ⟨t₁, t₂, hne⟩, hR, hode⟩ := isPeriodicSwitchedLinearLoop_iff.mp h
  refine isPeriodicSwitchedLinearLoop_iff.mpr ⟨hτ₁, hτ₂, hcont.neg, fun t ↦ by simp [hper t],
    ⟨t₁, t₂, fun heq ↦ hne (neg_inj.mp heq)⟩,
    fun t ↦ by simpa [mem_preimage] using hR t, fun k ↦ ⟨?_, ?_⟩⟩
  · intro t ht
    exact ((hode k).1 t ht).neg.congr_deriv (Prod.ext (by simp; ring) (by simp; ring))
  · intro t ht
    exact ((hode k).2 t ht).neg.congr_deriv (Prod.ext (by simp; ring) (by simp; ring))

private lemma canonMixed_full {E₁ : ℝ × ℝ} {α₁ β₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    (hm₁₂ : eigSlope α₂ β₂ < eigSlope α₁ β₁)
    (hlo : eigSlope α₂ β₂ * (E₂.1 - E₁.1) < E₂.2 - E₁.2)
    (hhi : E₂.2 - E₁.2 < eigSlope α₁ β₁ * (E₂.1 - E₁.1)) :
    ∃ R G₁ B G₂ : Set (ℝ × ℝ),
      IsOpen R ∧ ¬ Convex ℝ R ∧ IsCompact (closure R) ∧ E₁ ∈ frontier R ∧ E₂ ∈ frontier R ∧
      IsOpen G₁ ∧ IsOpen B ∧ IsOpen G₂ ∧ G₁ ⊆ R ∧ B ⊆ R ∧ G₂ ⊆ R ∧
      Disjoint G₁ B ∧ Disjoint G₂ B ∧ Disjoint G₁ G₂ ∧
      closure G₁ ∪ closure B ∪ closure G₂ = closure R ∧
      (∃ τ₁ τ₂ γ, IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂ G₁ τ₁ τ₂ γ) ∧
      (∃ τ₁ τ₂ γ, IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂ B τ₁ τ₂ γ) ∧
      (∃ τ₁ τ₂ γ, IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂ G₂ τ₁ τ₂ γ) ∧
      (∃ τ₁ τ₂ γ, IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂ R τ₁ τ₂ γ ∧
        ∃ t₁ t₂ t₃ t₄, t₁ < t₂ ∧ t₂ < t₃ ∧ t₃ < t₄ ∧ t₄ < t₁ + (τ₁ + τ₂) ∧
          γ t₁ ∈ B ∧ γ t₂ ∈ G₁ ∧ γ t₃ ∈ B ∧ γ t₄ ∈ G₂) := by
  let m₁ := eigSlope α₁ β₁; let m₂ := eigSlope α₂ β₂
  have hm₂ : 0 < m₂ := eigSlope_pos hα₂ hβ₂
  have hg := mixedCombined_geometry (E₁ := E₁) (E₂ := E₂) hm₂ hm₁₂ hlo hhi
  have hcl_sub := closure_mixedSubregions (E₁ := E₁) (E₂ := E₂) hm₂ hm₁₂ hlo hhi
  have hdisj := mixedOpen_pairwise_disjoint E₁ m₁ E₂ m₂
  refine ⟨mixedCombinedOpen E₁ m₁ E₂ m₂, mixedGreenLeftOpen E₁ m₁ E₂ m₂,
    mixedRedBridgeOpen E₁ m₁ E₂ m₂, mixedGreenRightOpen E₁ m₁ E₂ m₂,
    isOpen_mixedCombinedOpen _ _ _ _, not_convex_mixedCombinedOpen hm₂ hm₁₂ hlo hhi,
    hg.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.2,
    isOpen_mixedGreenLeftOpen _ _ _ _, isOpen_mixedRedBridgeOpen _ _ _ _,
    isOpen_mixedGreenRightOpen _ _ _ _,
    mixedGreenLeftOpen_subset_combined _ _ _ _ hm₂ hm₁₂ hhi,
    mixedRedBridgeOpen_subset_combined _ _ _ _,
    mixedGreenRightOpen_subset_combined _ _ _ _ hm₂ hm₁₂ hlo,
    hdisj.1, hdisj.2.1, hdisj.2.2, ?_,
    exists_isPeriodicSwitchedLinearLoop_mixedGreenLeftOpen hα₁ hβ₁ hα₂ hβ₂ hm₁₂ hlo hhi,
    exists_isPeriodicSwitchedLinearLoop_mixedRedBridgeOpen hα₁ hβ₁ hα₂ hβ₂ hm₁₂ hlo hhi,
    exists_isPeriodicSwitchedLinearLoop_mixedGreenRightOpen hα₁ hβ₁ hα₂ hβ₂ hm₁₂ hlo hhi,
    exists_figureEight_loop_canonMixed hα₁ hβ₁ hα₂ hβ₂ hm₁₂ hlo hhi⟩
  rw [hcl_sub.1, hcl_sub.2.2, hcl_sub.2.1, hg.2.2.2.2.2.2.1, mixedRegions_union_eq hm₂ hm₁₂ hlo hhi]

private lemma mixed_of_m₂_lt_m₁_xlt {E₁ : ℝ × ℝ} {α₁ β₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    (hm₁₂ : eigSlope α₂ β₂ < eigSlope α₁ β₁)
    (hx : E₁.1 < E₂.1) (hmix : IsMixedConfig E₁ (eigSlope α₁ β₁) E₂ (eigSlope α₂ β₂)) :
    ∃ R G₁ B G₂ : Set (ℝ × ℝ),
      IsOpen R ∧ ¬ Convex ℝ R ∧ IsCompact (closure R) ∧ E₁ ∈ frontier R ∧ E₂ ∈ frontier R ∧
      IsOpen G₁ ∧ IsOpen B ∧ IsOpen G₂ ∧ G₁ ⊆ R ∧ B ⊆ R ∧ G₂ ⊆ R ∧
      Disjoint G₁ B ∧ Disjoint G₂ B ∧ Disjoint G₁ G₂ ∧
      closure G₁ ∪ closure B ∪ closure G₂ = closure R ∧
      (∃ τ₁ τ₂ γ, IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂ G₁ τ₁ τ₂ γ) ∧
      (∃ τ₁ τ₂ γ, IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂ B τ₁ τ₂ γ) ∧
      (∃ τ₁ τ₂ γ, IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂ G₂ τ₁ τ₂ γ) ∧
      (∃ τ₁ τ₂ γ, IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂ R τ₁ τ₂ γ ∧
        ∃ t₁ t₂ t₃ t₄, t₁ < t₂ ∧ t₂ < t₃ ∧ t₃ < t₄ ∧ t₄ < t₁ + (τ₁ + τ₂) ∧
          γ t₁ ∈ B ∧ γ t₂ ∈ G₁ ∧ γ t₃ ∈ B ∧ γ t₄ ∈ G₂) := by
  let m₁ := eigSlope α₁ β₁; let m₂ := eigSlope α₂ β₂
  rw [isMixedConfig_iff, min_eq_right hm₁₂.le, max_eq_left hm₁₂.le, abs_sub_comm E₁.1 E₂.1,
    abs_of_pos (sub_pos.mpr hx)] at hmix
  rcases lt_trichotomy E₁.2 E₂.2 with hy | heq | hy
  · have hpos := sub_pos.mpr hy
    rw [abs_sub_comm E₁.2 E₂.2, abs_of_pos hpos] at hmix
    exact canonMixed_full hα₁ hβ₁ hα₂ hβ₂ hm₁₂ hmix.1 hmix.2
  · rw [heq, sub_self, abs_zero] at hmix
    exact (not_lt_of_ge (mul_nonneg (eigSlope_pos hα₂ hβ₂).le (sub_pos.mpr hx).le) hmix.1).elim
  · have hpos := sub_pos.mpr hy
    rw [abs_of_pos hpos] at hmix
    have hlo' : m₂ * ((flipY E₂).1 - (flipY E₁).1) < (flipY E₂).2 - (flipY E₁).2 := by
      simp only [flipY_apply]; linarith [hmix.1]
    have hhi' : (flipY E₂).2 - (flipY E₁).2 < m₁ * ((flipY E₂).1 - (flipY E₁).1) := by
      simp only [flipY_apply]; linarith [hmix.2]
    obtain ⟨R, G₁, B, G₂, hRo, hRnc, hRcomp, hE₁, hE₂, h1o, h2o, h3o, h1s, h2s, h3s,
      hd12, hd32, hd13, hcl, ⟨τa, τb, γ₁, hγ₁⟩, ⟨τc, τd, γ₂, hγ₂⟩, ⟨τe, τf, γ₃, hγ₃⟩,
      ⟨τ₁, τ₂, γ, hγ, t₁, t₂, t₃, t₄, h12, h23, h34, h41, ht1, ht2, ht3, ht4⟩⟩ :=
      canonMixed_full hα₁ hβ₁ hα₂ hβ₂ hm₁₂ hlo' hhi'
    let eFlip : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
      { toFun := flipY
        invFun := flipY
        left_inv := flipY_flipY
        right_inv := flipY_flipY
        map_add' := fun x y ↦ by ext <;> simp [flipY_apply]; ring
        map_smul' := fun r x ↦ by ext <;> simp [flipY_apply, mul_neg] }
    have hc : Continuous (eFlip : ℝ × ℝ → ℝ × ℝ) := by
      rw [show (eFlip : ℝ × ℝ → ℝ × ℝ) = fun z : ℝ × ℝ ↦ (z.1, -z.2) from
        funext fun z ↦ by simp [eFlip, flipY_apply]]
      exact continuous_fst.prodMk continuous_snd.neg
    have hp := homeo_preimage_props (R₁ := G₁) (R₂ := B) (R₃ := G₂) (R := R) (E₁ := E₁) (E₂ := E₂)
      eFlip hc hc hRo hRnc hRcomp hE₁ hE₂ h1o h2o h3o h1s h2s h3s hd12 hd32 hd13 hcl
    have hγ' := isPeriodicSwitchedLinearLoop_flipTimeRev hγ
    have hper' := (isPeriodicSwitchedLinearLoop_iff.mp hγ').2.2.2.1
    refine ⟨flipY ⁻¹' R, flipY ⁻¹' G₁, flipY ⁻¹' B, flipY ⁻¹' G₂,
      hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
      hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      ⟨τa, τb, _, by simpa only [flipY_flipY] using isPeriodicSwitchedLinearLoop_flipTimeRev hγ₁⟩,
      ⟨τc, τd, _, by simpa only [flipY_flipY] using isPeriodicSwitchedLinearLoop_flipTimeRev hγ₂⟩,
      ⟨τe, τf, _, by simpa only [flipY_flipY] using isPeriodicSwitchedLinearLoop_flipTimeRev hγ₃⟩,
      ⟨τ₁, τ₂, flipTimeRev τ₁ γ, by simpa only [flipY_flipY] using hγ',
        τ₁ - t₃, τ₁ - t₂, τ₁ - t₁, τ₁ - t₄ + (τ₁ + τ₂),
        by linarith, by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_⟩⟩
    · simpa only [mem_preimage, flipTimeRev_apply, flipY_flipY, sub_sub_cancel] using ht3
    · simpa only [mem_preimage, flipTimeRev_apply, flipY_flipY, sub_sub_cancel] using ht2
    · simpa only [mem_preimage, flipTimeRev_apply, flipY_flipY, sub_sub_cancel] using ht1
    · rw [hper' (τ₁ - t₄)]
      simpa only [mem_preimage, flipTimeRev_apply, flipY_flipY, sub_sub_cancel] using ht4

private lemma mixed_of_m₂_lt_m₁ {E₁ : ℝ × ℝ} {α₁ β₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    (hm₁₂ : eigSlope α₂ β₂ < eigSlope α₁ β₁)
    (hmix : IsMixedConfig E₁ (eigSlope α₁ β₁) E₂ (eigSlope α₂ β₂)) :
    ∃ R G₁ B G₂ : Set (ℝ × ℝ),
      IsOpen R ∧ ¬ Convex ℝ R ∧ IsCompact (closure R) ∧ E₁ ∈ frontier R ∧ E₂ ∈ frontier R ∧
      IsOpen G₁ ∧ IsOpen B ∧ IsOpen G₂ ∧ G₁ ⊆ R ∧ B ⊆ R ∧ G₂ ⊆ R ∧
      Disjoint G₁ B ∧ Disjoint G₂ B ∧ Disjoint G₁ G₂ ∧
      closure G₁ ∪ closure B ∪ closure G₂ = closure R ∧
      (∃ τ₁ τ₂ γ, IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂ G₁ τ₁ τ₂ γ) ∧
      (∃ τ₁ τ₂ γ, IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂ B τ₁ τ₂ γ) ∧
      (∃ τ₁ τ₂ γ, IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂ G₂ τ₁ τ₂ γ) ∧
      (∃ τ₁ τ₂ γ, IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂ R τ₁ τ₂ γ ∧
        ∃ t₁ t₂ t₃ t₄, t₁ < t₂ ∧ t₂ < t₃ ∧ t₃ < t₄ ∧ t₄ < t₁ + (τ₁ + τ₂) ∧
          γ t₁ ∈ B ∧ γ t₂ ∈ G₁ ∧ γ t₃ ∈ B ∧ γ t₄ ∈ G₂) := by
  have hxne : E₁.1 ≠ E₂.1 := fun heq ↦ by
    have hm := hmix
    rw [isMixedConfig_iff, heq, sub_self, abs_zero, mul_zero, mul_zero] at hm
    exact lt_irrefl (0 : ℝ) (lt_trans hm.1 hm.2)
  rcases lt_or_gt_of_ne hxne with hx | hx
  · exact mixed_of_m₂_lt_m₁_xlt hα₁ hβ₁ hα₂ hβ₂ hm₁₂ hx hmix
  · have hmix' : IsMixedConfig (-E₁) (eigSlope α₁ β₁) (-E₂) (eigSlope α₂ β₂) := by
      simpa only [isMixedConfig_iff, Prod.fst_neg, Prod.snd_neg, neg_sub_neg, abs_sub_comm]
        using hmix
    obtain ⟨R, G₁, B, G₂, hRo, hRnc, hRcomp, hE₁, hE₂, h1o, h2o, h3o, h1s, h2s, h3s,
      hd12, hd32, hd13, hcl, ⟨τa, τb, γ₁, hγ₁⟩, ⟨τc, τd, γ₂, hγ₂⟩, ⟨τe, τf, γ₃, hγ₃⟩,
      ⟨τ₁, τ₂, γ, hγ, t₁, t₂, t₃, t₄, h12, h23, h34, h41, ht1, ht2, ht3, ht4⟩⟩ :=
      mixed_of_m₂_lt_m₁_xlt hα₁ hβ₁ hα₂ hβ₂ hm₁₂ (neg_lt_neg hx) hmix'
    let eNeg : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
      { toFun := Neg.neg
        invFun := Neg.neg
        left_inv := neg_neg
        right_inv := neg_neg
        map_add' := neg_add
        map_smul' := fun r x ↦ by simp only [RingHom.id_apply, smul_neg] }
    have hc : Continuous (eNeg : ℝ × ℝ → ℝ × ℝ) := continuous_neg
    have hp := homeo_preimage_props (R₁ := G₁) (R₂ := B) (R₃ := G₂) (R := R) (E₁ := E₁) (E₂ := E₂)
      eNeg hc hc hRo hRnc hRcomp hE₁ hE₂ h1o h2o h3o h1s h2s h3s hd12 hd32 hd13 hcl
    refine ⟨Neg.neg ⁻¹' R, Neg.neg ⁻¹' G₁, Neg.neg ⁻¹' B, Neg.neg ⁻¹' G₂,
      hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
      hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      ⟨τa, τb, _, loop_neg hγ₁⟩, ⟨τc, τd, _, loop_neg hγ₂⟩, ⟨τe, τf, _, loop_neg hγ₃⟩,
      ⟨τ₁, τ₂, _, loop_neg hγ, t₁, t₂, t₃, t₄, h12, h23, h34, h41,
        by simpa using ht1, by simpa using ht2, by simpa using ht3, by simpa using ht4⟩⟩

/-- **General Mixed-Configuration Figure-8 Butterfly Theorem (`\eqref{extra}`, Fig. 11)**: for
any pair of planar saddles `(E₁, α₁, β₁)` and `(E₂, α₂, β₂)` in `IsMixedConfig`, there exist a
bounded non-convex open region `R` (`E₁, E₂ ∈ frontier R`) and three pairwise-disjoint open
subregions `G₁, B, G₂ ⊆ R` (`closure G₁ ∪ closure B ∪ closure G₂ = closure R`) each supporting its
own periodic switched loop, together with a global figure-8 periodic loop inside `R` alternating
`B → G₁ → B → G₂` over one period. -/
theorem exists_figureEight_loop_of_isMixedConfig
    {E₁ : ℝ × ℝ} {α₁ β₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    (hmix : IsMixedConfig E₁ (eigSlope α₁ β₁) E₂ (eigSlope α₂ β₂)) :
    ∃ R G₁ B G₂ : Set (ℝ × ℝ),
      IsOpen R ∧ ¬ Convex ℝ R ∧ IsCompact (closure R) ∧ E₁ ∈ frontier R ∧ E₂ ∈ frontier R ∧
      IsOpen G₁ ∧ IsOpen B ∧ IsOpen G₂ ∧ G₁ ⊆ R ∧ B ⊆ R ∧ G₂ ⊆ R ∧
      Disjoint G₁ B ∧ Disjoint G₂ B ∧ Disjoint G₁ G₂ ∧
      closure G₁ ∪ closure B ∪ closure G₂ = closure R ∧
      (∃ τ₁ τ₂ γ, IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂ G₁ τ₁ τ₂ γ) ∧
      (∃ τ₁ τ₂ γ, IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂ B τ₁ τ₂ γ) ∧
      (∃ τ₁ τ₂ γ, IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂ G₂ τ₁ τ₂ γ) ∧
      (∃ τ₁ τ₂ γ, IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂ R τ₁ τ₂ γ ∧
        ∃ t₁ t₂ t₃ t₄, t₁ < t₂ ∧ t₂ < t₃ ∧ t₃ < t₄ ∧ t₄ < t₁ + (τ₁ + τ₂) ∧
          γ t₁ ∈ B ∧ γ t₂ ∈ G₁ ∧ γ t₃ ∈ B ∧ γ t₄ ∈ G₂) := by
  have hmne : eigSlope α₁ β₁ ≠ eigSlope α₂ β₂ := fun heq ↦ by
    have hm := hmix
    rw [isMixedConfig_iff, heq, min_self, max_self] at hm
    exact not_lt_of_ge hm.1.le hm.2
  rcases lt_or_gt_of_ne hmne with hm | hm
  · obtain ⟨R, G₁, B, G₂, hRo, hRnc, hRcomp, hE₂, hE₁, h1o, h2o, h3o, h1s, h2s, h3s,
      hd12, hd32, hd13, hcl, ⟨τa, τb, γ₁, hγ₁⟩, ⟨τc, τd, γ₂, hγ₂⟩, ⟨τe, τf, γ₃, hγ₃⟩,
      ⟨τ₂, τ₁, γ, hγ, t₁, t₂, t₃, t₄, h12, h23, h34, h41, ht1, ht2, ht3, ht4⟩⟩ :=
      mixed_of_m₂_lt_m₁ hα₂ hβ₂ hα₁ hβ₁ hm hmix.symm
    refine ⟨R, G₁, B, G₂, hRo, hRnc, hRcomp, hE₁, hE₂, h1o, h2o, h3o, h1s, h2s, h3s,
      hd12, hd32, hd13, hcl, ⟨τb, τa, _, hγ₁.symm⟩, ⟨τd, τc, _, hγ₂.symm⟩, ⟨τf, τe, _, hγ₃.symm⟩,
      ⟨τ₁, τ₂, _, hγ.symm, t₁ - τ₂, t₂ - τ₂, t₃ - τ₂, t₄ - τ₂,
        by linarith, by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_⟩⟩
    · simpa only [sub_add_cancel] using ht1
    · simpa only [sub_add_cancel] using ht2
    · simpa only [sub_add_cancel] using ht3
    · simpa only [sub_add_cancel] using ht4
  · exact mixed_of_m₂_lt_m₁ hα₁ hβ₁ hα₂ hβ₂ hm hmix

/-- **Master Nine-Case Linear Trapping Classification (Fig. 12 `\label{list}`)**: for any two
distinct planar saddles `E₁ ≠ E₂` with `0 < αᵢ, βᵢ`, there exists a trapping region `R` and a
periodic switched linear saddle loop strictly inside `R`, falling into the unique regime among
left-right convex quadrilateral, up-down convex quadrilateral, shared-manifold (parallel segment,
parallel strip, or unparallel triangle), or non-convex mixed butterfly configuration. -/
theorem exists_linearTrapping_of_ne
    {E₁ : ℝ × ℝ} {α₁ β₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) (hE : E₁ ≠ E₂) :
    ∃ R : Set (ℝ × ℝ),
      ((IsLeftRightConfig E₁ (eigSlope α₁ β₁) E₂ (eigSlope α₂ β₂) ∧
          Convex ℝ R ∧ IsOpen R ∧ IsCompact (closure R) ∧ E₁ ∈ frontier R ∧ E₂ ∈ frontier R) ∨
       (IsUpDownConfig E₁ (eigSlope α₁ β₁) E₂ (eigSlope α₂ β₂) ∧
          Convex ℝ R ∧ IsOpen R ∧ IsCompact (closure R) ∧ E₁ ∈ frontier R ∧ E₂ ∈ frontier R) ∨
       (IsSharedManifoldConfig E₁ (eigSlope α₁ β₁) E₂ (eigSlope α₂ β₂) ∧ Convex ℝ R ∧
          ((R = openSegment ℝ E₁ E₂ ∧ interior (closure R) = ∅ ∧ IsCompact (closure R)) ∨
           (IsOpen R ∧ ¬ Bornology.IsBounded R ∧ E₁ ∈ frontier R ∧ E₂ ∈ frontier R) ∨
           (IsOpen R ∧ IsCompact (closure R) ∧ E₁ ∈ frontier R ∧ E₂ ∈ frontier R))) ∨
       (IsMixedConfig E₁ (eigSlope α₁ β₁) E₂ (eigSlope α₂ β₂) ∧
          IsOpen R ∧ ¬ Convex ℝ R ∧ IsCompact (closure R) ∧ E₁ ∈ frontier R ∧ E₂ ∈ frontier R)) ∧
      ∃ τ₁ τ₂ γ, IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂ R τ₁ τ₂ γ := by
  let m₁ := eigSlope α₁ β₁; let m₂ := eigSlope α₂ β₂
  have hm₁ : 0 < m₁ := eigSlope_pos hα₁ hβ₁; have hm₂ : 0 < m₂ := eigSlope_pos hα₂ hβ₂
  rcases (saddleConfig_exhaustive_partition (m₁ := m₁) (m₂ := m₂) hE).1 with
      hlr | hud | hsm | hmix
  · obtain ⟨⟨w, hw⟩, h1, h2⟩ := lrTrapQuad_geometry hm₁ hm₂ hlr
    have hcl : closure (lrTrapQuadOpen E₁ m₁ E₂ m₂) = lrTrapQuad E₁ m₁ E₂ m₂ := by
      rw [← interior_lrTrapQuad,
        (convex_lrTrapQuad E₁ m₁ E₂ m₂).closure_interior_eq_closure_of_nonempty_interior
          (by rw [interior_lrTrapQuad]; exact ⟨w, hw⟩),
        (isCompact_lrTrapQuad hm₁ hm₂).isClosed.closure_eq]
    have hfr : frontier (lrTrapQuadOpen E₁ m₁ E₂ m₂) = frontier (lrTrapQuad E₁ m₁ E₂ m₂) := by
      rw [frontier, frontier, hcl, (isCompact_lrTrapQuad hm₁ hm₂).isClosed.closure_eq,
        (isOpen_lrTrapQuadOpen _ _ _ _).interior_eq, interior_lrTrapQuad]
    exact ⟨lrTrapQuadOpen E₁ m₁ E₂ m₂, Or.inl ⟨hlr,
      by rw [← interior_lrTrapQuad]; exact (convex_lrTrapQuad _ _ _ _).interior,
      isOpen_lrTrapQuadOpen _ _ _ _, hcl ▸ isCompact_lrTrapQuad hm₁ hm₂, hfr ▸ h1, hfr ▸ h2⟩,
      exists_isPeriodicSwitchedLinearLoop_lrTrapQuadOpen hα₁ hβ₁ hα₂ hβ₂ hlr⟩
  · obtain ⟨⟨w, hw⟩, h1, h2⟩ := udTrapQuad_geometry hm₁ hm₂ hud
    have hcl : closure (udTrapQuadOpen E₁ m₁ E₂ m₂) = udTrapQuad E₁ m₁ E₂ m₂ := by
      rw [← interior_udTrapQuad,
        (convex_udTrapQuad E₁ m₁ E₂ m₂).closure_interior_eq_closure_of_nonempty_interior
          (by rw [interior_udTrapQuad]; exact ⟨w, hw⟩),
        (isCompact_udTrapQuad hm₁ hm₂).isClosed.closure_eq]
    have hfr : frontier (udTrapQuadOpen E₁ m₁ E₂ m₂) = frontier (udTrapQuad E₁ m₁ E₂ m₂) := by
      rw [frontier, frontier, hcl, (isCompact_udTrapQuad hm₁ hm₂).isClosed.closure_eq,
        (isOpen_udTrapQuadOpen _ _ _ _).interior_eq, interior_udTrapQuad]
    exact ⟨udTrapQuadOpen E₁ m₁ E₂ m₂, Or.inr (Or.inl ⟨hud,
      by rw [← interior_udTrapQuad]; exact (convex_udTrapQuad _ _ _ _).interior,
      isOpen_udTrapQuadOpen _ _ _ _, hcl ▸ isCompact_udTrapQuad hm₁ hm₂, hfr ▸ h1, hfr ▸ h2⟩),
      exists_isPeriodicSwitchedLinearLoop_udTrapQuadOpen hα₁ hβ₁ hα₂ hβ₂ hud⟩
  · obtain ⟨R, hconv, hgeom, hloop⟩ :=
      exists_isPeriodicSwitchedLinearLoop_of_isSharedManifoldConfig hα₁ hβ₁ hα₂ hβ₂ hsm
    exact ⟨R, Or.inr (Or.inr (Or.inl ⟨hsm, hconv, hgeom⟩)), hloop⟩
  · obtain ⟨R, _, _, _, hRo, hRnc, hRcomp, h1, h2,
      _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨τ₁, τ₂, γ, hloop, _⟩⟩ :=
      exists_figureEight_loop_of_isMixedConfig hα₁ hβ₁ hα₂ hβ₂ hmix
    exact ⟨R, Or.inr (Or.inr (Or.inr ⟨hmix, hRo, hRnc, hRcomp, h1, h2⟩)), τ₁, τ₂, γ, hloop⟩

end Papers.arxiv_2208_13306
