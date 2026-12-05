module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abeer M. Albalahi, Igor Z. Milovanovic,
   Zahid Raza, Akbar Ali, Amjad E. Hamza, "On the Vertex-Degree-Function Indices of Connected
   (n,m)-Graphs of Maximum Degree at Most Four", arXiv:2207.00353,
   https://arxiv.org/abs/2207.00353. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00353.MainBounds

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Randić, Exdeg, and Lodeg Bounds for Chemical $(n, m)$-Graphs (`arXiv:2207.00353`)

Sharp upper and lower bounds (and equality characterizations) for connected finite simple graphs
of order `5 ≤ n`, size `m`, and maximum degree at most `4`, specialized to:
- the general zeroth-order Randić index ${}^0\!R_\alpha(G)$,
- the variable sum exdeg index $SEI_a(G)$, and
- the variable sum lodeg index $SLI_a(G)$.

## Main declarations

- `Papers.arxiv_2207_00353.randicChemicalBound`,
  `Papers.arxiv_2207_00353.randicChemicalBound_def`,
  `Papers.arxiv_2207_00353.chemicalBound_randic_eq`,
  `Papers.arxiv_2207_00353.xi_ineq_randic_neg`,
  `Papers.arxiv_2207_00353.xi_ineq_randic_pos`,
  `Papers.arxiv_2207_00353.genZerothOrderRandicIndex_le_randicChemicalBound`,
  `Papers.arxiv_2207_00353.randicChemicalBound_le_genZerothOrderRandicIndex`.
- `Papers.arxiv_2207_00353.exdegChemicalBound`,
  `Papers.arxiv_2207_00353.exdegChemicalBound_def`,
  `Papers.arxiv_2207_00353.chemicalBound_exdeg_eq`,
  `Papers.arxiv_2207_00353.xi_ineq_exdeg_neg`,
  `Papers.arxiv_2207_00353.xi_ineq_exdeg_pos`,
  `Papers.arxiv_2207_00353.variableSumExdegIndex_le_exdegChemicalBound`,
  `Papers.arxiv_2207_00353.exdegChemicalBound_le_variableSumExdegIndex`.
- `Papers.arxiv_2207_00353.lodegThreshold`,
  `Papers.arxiv_2207_00353.lodegThreshold_def`,
  `Papers.arxiv_2207_00353.lodegThreshold_pos`,
  `Papers.arxiv_2207_00353.lodegThreshold_lt_one`,
  `Papers.arxiv_2207_00353.lodegChemicalBound`,
  `Papers.arxiv_2207_00353.lodegChemicalBound_def`,
  `Papers.arxiv_2207_00353.chemicalBound_lodeg_eq`,
  `Papers.arxiv_2207_00353.xi_ineq_lodeg`,
  `Papers.arxiv_2207_00353.variableSumLodegIndex_le_lodegChemicalBound`.

## Source correspondence

- `main.tex` (Section 2):
  - Eq. `\eqref{frdo}` and its reversed form: `xi_ineq_randic_neg`, `xi_ineq_randic_pos`.
  - Corollary `\label{thm-main-cor-01}`: `randicChemicalBound`,
    `genZerothOrderRandicIndex_le_randicChemicalBound`,
    `randicChemicalBound_le_genZerothOrderRandicIndex`.
  - Eq. `\eqref{frdo01}` and its reversed form: `xi_ineq_exdeg_neg`, `xi_ineq_exdeg_pos`.
  - Corollary `\label{thm-main-cor-02}`: `exdegChemicalBound`,
    `variableSumExdegIndex_le_exdegChemicalBound`,
    `exdegChemicalBound_le_variableSumExdegIndex`.
  - Lodeg threshold and elimination inequalities (`main.tex:355-365`): `lodegThreshold`,
    `lodegThreshold_pos`, `lodegThreshold_lt_one`, `xi_ineq_lodeg`.
  - Corollary `\label{thm-main-cor-03}`: `lodegThreshold`, `lodegChemicalBound`,
    `variableSumLodegIndex_le_lodegChemicalBound`.

## Formalization Notes

- As for the general bound in `Papers.arxiv_2207_00353.IsExtremalChemicalDegreeSet`,
  the published equality characterizations of `\label{thm-main-cor-01}`, and
  `\label{thm-main-cor-03}` omit the `1 ∉ degreeSet` boundary
  degree sets `{4}` (when `2m - n ≡ 0 (mod 3)` and `2m = 4n`) and `{2, 4}` (when
  `2m - n ≡ 1 (mod 3)` and `2m = 4n - 2`). `IsExtremalChemicalDegreeSet` includes both boundary
  degree sets alongside `{1, 4}` and `{1, 2, 4}`.
-/

public section

namespace Papers.arxiv_2207_00353

open SimpleGraph
open scoped Finset

section RandicBound

/-- The chemical `(n, m)`-graph bound expression for the general zeroth-order Randić index
${}^0\!R_\alpha(G)$. -/
noncomputable def randicChemicalBound (n m : ℕ) (α : ℝ) : ℝ :=
  let r : ℤ := (2 * (m : ℤ) - (n : ℤ)) % 3
  (4 - (4 : ℝ) ^ α) / 3 * (n : ℝ) + 2 * ((4 : ℝ) ^ α - 1) / 3 * (m : ℝ) +
    if r = 1 then -(((2 : ℝ) ^ α - 2) * ((2 : ℝ) ^ α - 1)) / 3
    else if r = 2 then ((3 : ℝ) ^ (α + 1) - (2 : ℝ) ^ (2 * α + 1) - 1) / 3
    else 0

/-- Definitional unfolding of `randicChemicalBound`. -/
theorem randicChemicalBound_def (n m : ℕ) (α : ℝ) :
    randicChemicalBound n m α =
      (4 - (4 : ℝ) ^ α) / 3 * (n : ℝ) + 2 * ((4 : ℝ) ^ α - 1) / 3 * (m : ℝ) +
        if (2 * (m : ℤ) - (n : ℤ)) % 3 = 1 then
          -(((2 : ℝ) ^ α - 2) * ((2 : ℝ) ^ α - 1)) / 3
        else if (2 * (m : ℤ) - (n : ℤ)) % 3 = 2 then
          ((3 : ℝ) ^ (α + 1) - (2 : ℝ) ^ (2 * α + 1) - 1) / 3
        else 0 := by rfl

@[simp]
theorem randicChemicalBound_of_mod_one {n m : ℕ} (hr : (2 * (m : ℤ) - (n : ℤ)) % 3 = 1)
    (α : ℝ) :
    randicChemicalBound n m α =
      (4 - (4 : ℝ) ^ α) / 3 * (n : ℝ) + 2 * ((4 : ℝ) ^ α - 1) / 3 * (m : ℝ) +
        -(((2 : ℝ) ^ α - 2) * ((2 : ℝ) ^ α - 1)) / 3 := by
  simp [randicChemicalBound_def, hr]

@[simp]
theorem randicChemicalBound_of_mod_two {n m : ℕ} (hr : (2 * (m : ℤ) - (n : ℤ)) % 3 = 2)
    (α : ℝ) :
    randicChemicalBound n m α =
      (4 - (4 : ℝ) ^ α) / 3 * (n : ℝ) + 2 * ((4 : ℝ) ^ α - 1) / 3 * (m : ℝ) +
        ((3 : ℝ) ^ (α + 1) - (2 : ℝ) ^ (2 * α + 1) - 1) / 3 := by
  simp [randicChemicalBound_def, hr]

@[simp]
theorem randicChemicalBound_of_mod_zero {n m : ℕ} (hr : (2 * (m : ℤ) - (n : ℤ)) % 3 = 0)
    (α : ℝ) :
    randicChemicalBound n m α =
      (4 - (4 : ℝ) ^ α) / 3 * (n : ℝ) + 2 * ((4 : ℝ) ^ α - 1) / 3 * (m : ℝ) := by
  simp [randicChemicalBound_def, hr]

private lemma rpow_four_eq_two_mul (α : ℝ) :
    (4 : ℝ) ^ α = (2 : ℝ) ^ α * (2 : ℝ) ^ α := by
  rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]

private lemma xiOne_rpow (α : ℝ) :
    xiOne (fun d : ℕ ↦ (d : ℝ) ^ α) = -(((2 : ℝ) ^ α - 2) * ((2 : ℝ) ^ α - 1)) / 3 := by
  rw [xiOne_def]
  have h4 := rpow_four_eq_two_mul α
  norm_num
  rw [h4]
  ring

private lemma xiTwo_rpow (α : ℝ) :
    xiTwo (fun d : ℕ ↦ (d : ℝ) ^ α) =
      ((3 : ℝ) ^ (α + 1) - (2 : ℝ) ^ (2 * α + 1) - 1) / 3 := by
  rw [xiTwo_def]
  have h4 := rpow_four_eq_two_mul α
  have h3p : (3 : ℝ) ^ (α + 1) = (3 : ℝ) ^ α * 3 := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
  have h2p : (2 : ℝ) ^ (2 * α + 1) = (2 : ℝ) ^ α * (2 : ℝ) ^ α * 2 := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one,
      show 2 * α = α + α by ring, Real.rpow_add (by norm_num)]
  norm_num
  rw [h4, h3p, h2p]
  ring

/-- Bridge between `chemicalBound` for `d ↦ d ^ α` and `randicChemicalBound`. -/
theorem chemicalBound_randic_eq (n m : ℕ) (α : ℝ) :
    chemicalBound n m (fun d ↦ (d : ℝ) ^ α) = randicChemicalBound n m α := by
  rw [chemicalBound_def, randicChemicalBound_def, xiOne_rpow, xiTwo_rpow]
  norm_num

private lemma two_lt_rpow_add_rpow {c₁ c₂ α : ℝ} (hc1 : 0 < c₁) (hc2 : 0 < c₂)
    (hne : c₁ ≠ 1) (hsum : c₁ + c₂ = 2) (hα : 1 < α ∨ α < 0) :
    2 < c₁ ^ α + c₂ ^ α := by
  let s : ℝ := c₁ - 1
  have hs1 : -1 ≤ s := by linarith
  have hs2 : -1 ≤ -s := by linarith
  have hsnz : s ≠ 0 := sub_ne_zero.mpr hne
  have hc1_eq : c₁ = 1 + s := by dsimp [s]; ring
  have hc2_eq : c₂ = 1 + (-s) := by dsimp [s]; linarith
  rcases hα with hα | hα
  · have h1 := one_add_mul_self_lt_rpow_one_add hs1 hsnz hα
    have h2 := one_add_mul_self_lt_rpow_one_add hs2 (neg_ne_zero.mpr hsnz) hα
    rw [← hc1_eq] at h1
    rw [← hc2_eq] at h2
    linarith
  · have hprod_pos : 0 < c₁ * c₂ := mul_pos hc1 hc2
    have hprod_lt : c₁ * c₂ < 1 := by
      have hsq : 0 < (c₁ - 1) ^ 2 := sq_pos_of_ne_zero hsnz
      nlinarith
    have hlt1 : 1 < (c₁ * c₂) ^ (α / 2) :=
      Real.one_lt_rpow_of_pos_of_lt_one_of_neg hprod_pos hprod_lt (by linarith)
    have hmul : c₁ ^ (α / 2) * c₂ ^ (α / 2) = (c₁ * c₂) ^ (α / 2) :=
      (Real.mul_rpow hc1.le hc2.le).symm
    have hsq1 : (c₁ ^ (α / 2)) ^ 2 = c₁ ^ α := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc1.le]
      ring_nf
    have hsq2 : (c₂ ^ (α / 2)) ^ 2 = c₂ ^ α := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc2.le]
      ring_nf
    have hamgm : 2 * (c₁ ^ (α / 2) * c₂ ^ (α / 2)) ≤ c₁ ^ α + c₂ ^ α := by
      nlinarith [sq_nonneg (c₁ ^ (α / 2) - c₂ ^ (α / 2))]
    linarith

private lemma rpow_add_rpow_lt_two {c₁ c₂ α : ℝ} (hc1 : 0 < c₁) (hc2 : 0 < c₂)
    (hne : c₁ ≠ 1) (hsum : c₁ + c₂ = 2) (hα0 : 0 < α) (hα1 : α < 1) :
    c₁ ^ α + c₂ ^ α < 2 := by
  let s : ℝ := c₁ - 1
  have hs1 : -1 ≤ s := by linarith
  have hs2 : -1 ≤ -s := by linarith
  have hsnz : s ≠ 0 := sub_ne_zero.mpr hne
  have hc1_eq : c₁ = 1 + s := by dsimp [s]; ring
  have hc2_eq : c₂ = 1 + (-s) := by dsimp [s]; linarith
  have h1 := rpow_one_add_lt_one_add_mul_self hs1 hsnz hα0 hα1
  have h2 := rpow_one_add_lt_one_add_mul_self hs2 (neg_ne_zero.mpr hsnz) hα0 hα1
  rw [← hc1_eq] at h1
  rw [← hc2_eq] at h2
  linarith

/-- Elimination-coefficient inequalities for the general zeroth-order Randić weight `d ↦ d ^ α`:
whenever `1 < α` or `α < 0`, both `ξ₁ < 0` and `ξ₂ < 0` hold together with
`2 * ξ₂ < ξ₁ < ξ₂ / 2`. -/
theorem xi_ineq_randic_neg {α : ℝ} (hα : 1 < α ∨ α < 0) :
    xiOne (fun d : ℕ ↦ (d : ℝ) ^ α) < 0 ∧ xiTwo (fun d : ℕ ↦ (d : ℝ) ^ α) < 0 ∧
      2 * xiTwo (fun d : ℕ ↦ (d : ℝ) ^ α) < xiOne (fun d : ℕ ↦ (d : ℝ) ^ α) ∧
      xiOne (fun d : ℕ ↦ (d : ℝ) ^ α) < xiTwo (fun d : ℕ ↦ (d : ℝ) ^ α) / 2 := by
  have h234 : (2 : ℝ) * (3 : ℝ) ^ α < (2 : ℝ) ^ α + (4 : ℝ) ^ α := by
    have hlt := two_lt_rpow_add_rpow (c₁ := 2 / 3) (c₂ := 4 / 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hα
    rw [Real.div_rpow (by norm_num) (by norm_num),
      Real.div_rpow (by norm_num) (by norm_num), ← add_div,
      lt_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) α)] at hlt
    exact hlt
  have h123 : (2 : ℝ) * (2 : ℝ) ^ α < 1 + (3 : ℝ) ^ α := by
    have hlt := two_lt_rpow_add_rpow (c₁ := 1 / 2) (c₂ := 3 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hα
    rw [Real.div_rpow (by norm_num) (by norm_num),
      Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow, ← add_div,
      lt_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) α)] at hlt
    exact hlt
  have h1 : xiOne (fun d : ℕ ↦ (d : ℝ) ^ α) =
      (2 : ℝ) ^ α - 2 / 3 - 1 / 3 * (4 : ℝ) ^ α := by
    rw [xiOne_def]; norm_num
  have h2 : xiTwo (fun d : ℕ ↦ (d : ℝ) ^ α) =
      (3 : ℝ) ^ α - 1 / 3 - 2 / 3 * (4 : ℝ) ^ α := by
    rw [xiTwo_def]; norm_num
  have hleft : 2 * xiTwo (fun d : ℕ ↦ (d : ℝ) ^ α) < xiOne (fun d : ℕ ↦ (d : ℝ) ^ α) := by
    linarith
  have hright : xiOne (fun d : ℕ ↦ (d : ℝ) ^ α) < xiTwo (fun d : ℕ ↦ (d : ℝ) ^ α) / 2 := by
    linarith
  exact ⟨by linarith, by linarith, hleft, hright⟩

/-- Elimination-coefficient inequalities for the general zeroth-order Randić weight `d ↦ d ^ α`:
whenever `0 < α < 1`, both `0 < ξ₁` and `0 < ξ₂` hold together with
`ξ₂ / 2 < ξ₁ < 2 * ξ₂`. -/
theorem xi_ineq_randic_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < xiOne (fun d : ℕ ↦ (d : ℝ) ^ α) ∧ 0 < xiTwo (fun d : ℕ ↦ (d : ℝ) ^ α) ∧
      xiTwo (fun d : ℕ ↦ (d : ℝ) ^ α) / 2 < xiOne (fun d : ℕ ↦ (d : ℝ) ^ α) ∧
      xiOne (fun d : ℕ ↦ (d : ℝ) ^ α) < 2 * xiTwo (fun d : ℕ ↦ (d : ℝ) ^ α) := by
  have h234 : (2 : ℝ) ^ α + (4 : ℝ) ^ α < 2 * (3 : ℝ) ^ α := by
    have hlt := rpow_add_rpow_lt_two (c₁ := 2 / 3) (c₂ := 4 / 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hα0 hα1
    rw [Real.div_rpow (by norm_num) (by norm_num),
      Real.div_rpow (by norm_num) (by norm_num), ← add_div,
      div_lt_iff₀ (Real.rpow_pos_of_pos (by norm_num) α)] at hlt
    exact hlt
  have h123 : 1 + (3 : ℝ) ^ α < 2 * (2 : ℝ) ^ α := by
    have hlt := rpow_add_rpow_lt_two (c₁ := 1 / 2) (c₂ := 3 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hα0 hα1
    rw [Real.div_rpow (by norm_num) (by norm_num),
      Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow, ← add_div,
      div_lt_iff₀ (Real.rpow_pos_of_pos (by norm_num) α)] at hlt
    exact hlt
  have h1 : xiOne (fun d : ℕ ↦ (d : ℝ) ^ α) =
      (2 : ℝ) ^ α - 2 / 3 - 1 / 3 * (4 : ℝ) ^ α := by
    rw [xiOne_def]; norm_num
  have h2 : xiTwo (fun d : ℕ ↦ (d : ℝ) ^ α) =
      (3 : ℝ) ^ α - 1 / 3 - 2 / 3 * (4 : ℝ) ^ α := by
    rw [xiTwo_def]; norm_num
  have hleft : xiTwo (fun d : ℕ ↦ (d : ℝ) ^ α) / 2 < xiOne (fun d : ℕ ↦ (d : ℝ) ^ α) := by
    linarith
  have hright : xiOne (fun d : ℕ ↦ (d : ℝ) ^ α) < 2 * xiTwo (fun d : ℕ ↦ (d : ℝ) ^ α) := by
    linarith
  exact ⟨by linarith, by linarith, hleft, hright⟩

end RandicBound

section RandicCorollaries

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Sharp upper bound on the general zeroth-order Randić index ${}^0\!R_\alpha(G)$ for connected
chemical `(n, m)`-graphs with `5 ≤ n` and `1 < α` or `α < 0`. -/
theorem genZerothOrderRandicIndex_le_randicChemicalBound (hn : 5 ≤ Fintype.card V)
    (hconn : G.Connected) (hmax : G.maxDegree ≤ 4) {α : ℝ} (hα : 1 < α ∨ α < 0) :
    G.genZerothOrderRandicIndex α ≤ randicChemicalBound (Fintype.card V) #G.edgeFinset α ∧
      (G.genZerothOrderRandicIndex α = randicChemicalBound (Fintype.card V) #G.edgeFinset α ↔
        IsExtremalChemicalDegreeSet G) := by
  obtain ⟨h1, h2, hleft, hright⟩ := xi_ineq_randic_neg hα
  have hmain := vertexDegreeFunctionIndex_le_chemicalBound G hn hconn hmax
    (fun d ↦ (d : ℝ) ^ α) h1 h2 hleft hright
  rwa [← genZerothOrderRandicIndex_def, chemicalBound_randic_eq] at hmain

/-- Sharp lower bound on the general zeroth-order Randić index ${}^0\!R_\alpha(G)$ for connected
chemical `(n, m)`-graphs with `5 ≤ n` and `0 < α < 1`. -/
theorem randicChemicalBound_le_genZerothOrderRandicIndex (hn : 5 ≤ Fintype.card V)
    (hconn : G.Connected) (hmax : G.maxDegree ≤ 4) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    randicChemicalBound (Fintype.card V) #G.edgeFinset α ≤ G.genZerothOrderRandicIndex α ∧
      (G.genZerothOrderRandicIndex α = randicChemicalBound (Fintype.card V) #G.edgeFinset α ↔
        IsExtremalChemicalDegreeSet G) := by
  obtain ⟨h1, h2, hleft, hright⟩ := xi_ineq_randic_pos hα0 hα1
  have hmain := chemicalBound_le_vertexDegreeFunctionIndex G hn hconn hmax
    (fun d ↦ (d : ℝ) ^ α) h1 h2 hleft hright
  rwa [← genZerothOrderRandicIndex_def, chemicalBound_randic_eq] at hmain

end RandicCorollaries

section ExdegBound

/-- The chemical `(n, m)`-graph bound expression for the variable sum exdeg index $SEI_a(G)$. -/
noncomputable def exdegChemicalBound (n m : ℕ) (a : ℝ) : ℝ :=
  let r : ℤ := (2 * (m : ℤ) - (n : ℤ)) % 3
  4 * a * (1 - a ^ 3) * (n : ℝ) / 3 + 2 * a * (4 * a ^ 3 - 1) * (m : ℝ) / 3 +
    if r = 1 then 2 * a * (1 - a) * (2 * a ^ 2 + 2 * a - 1) / 3
    else if r = 2 then a * (1 - a) * (8 * a ^ 2 - a - 1) / 3
    else 0

/-- Definitional unfolding of `exdegChemicalBound`. -/
theorem exdegChemicalBound_def (n m : ℕ) (a : ℝ) :
    exdegChemicalBound n m a =
      4 * a * (1 - a ^ 3) * (n : ℝ) / 3 + 2 * a * (4 * a ^ 3 - 1) * (m : ℝ) / 3 +
        if (2 * (m : ℤ) - (n : ℤ)) % 3 = 1 then
          2 * a * (1 - a) * (2 * a ^ 2 + 2 * a - 1) / 3
        else if (2 * (m : ℤ) - (n : ℤ)) % 3 = 2 then
          a * (1 - a) * (8 * a ^ 2 - a - 1) / 3
        else 0 := by rfl

@[simp]
theorem exdegChemicalBound_of_mod_one {n m : ℕ} (hr : (2 * (m : ℤ) - (n : ℤ)) % 3 = 1)
    (a : ℝ) :
    exdegChemicalBound n m a =
      4 * a * (1 - a ^ 3) * (n : ℝ) / 3 + 2 * a * (4 * a ^ 3 - 1) * (m : ℝ) / 3 +
        2 * a * (1 - a) * (2 * a ^ 2 + 2 * a - 1) / 3 := by
  simp [exdegChemicalBound_def, hr]

@[simp]
theorem exdegChemicalBound_of_mod_two {n m : ℕ} (hr : (2 * (m : ℤ) - (n : ℤ)) % 3 = 2)
    (a : ℝ) :
    exdegChemicalBound n m a =
      4 * a * (1 - a ^ 3) * (n : ℝ) / 3 + 2 * a * (4 * a ^ 3 - 1) * (m : ℝ) / 3 +
        a * (1 - a) * (8 * a ^ 2 - a - 1) / 3 := by
  simp [exdegChemicalBound_def, hr]

@[simp]
theorem exdegChemicalBound_of_mod_zero {n m : ℕ} (hr : (2 * (m : ℤ) - (n : ℤ)) % 3 = 0)
    (a : ℝ) :
    exdegChemicalBound n m a =
      4 * a * (1 - a ^ 3) * (n : ℝ) / 3 + 2 * a * (4 * a ^ 3 - 1) * (m : ℝ) / 3 := by
  simp [exdegChemicalBound_def, hr]

private lemma xiOne_exdeg (a : ℝ) :
    xiOne (fun d : ℕ ↦ (d : ℝ) * a ^ d) =
      2 * a * (1 - a) * (2 * a ^ 2 + 2 * a - 1) / 3 := by
  rw [xiOne_def]
  norm_num
  ring

private lemma xiTwo_exdeg (a : ℝ) :
    xiTwo (fun d : ℕ ↦ (d : ℝ) * a ^ d) =
      a * (1 - a) * (8 * a ^ 2 - a - 1) / 3 := by
  rw [xiTwo_def]
  norm_num
  ring

/-- Bridge between `chemicalBound` for `d ↦ d * a ^ d` and `exdegChemicalBound`. -/
theorem chemicalBound_exdeg_eq (n m : ℕ) (a : ℝ) :
    chemicalBound n m (fun d ↦ (d : ℝ) * a ^ d) = exdegChemicalBound n m a := by
  rw [chemicalBound_def, exdegChemicalBound_def, xiOne_exdeg, xiTwo_exdeg]
  norm_num
  ring

private lemma two_mul_xiTwo_sub_xiOne_exdeg (a : ℝ) :
    2 * xiTwo (fun d : ℕ ↦ (d : ℝ) * a ^ d) - xiOne (fun d : ℕ ↦ (d : ℝ) * a ^ d) =
      -2 * a ^ 2 * (a - 1) * (2 * a - 1) := by
  rw [xiOne_exdeg, xiTwo_exdeg]
  ring

private lemma xiOne_sub_xiTwo_half_exdeg (a : ℝ) :
    xiOne (fun d : ℕ ↦ (d : ℝ) * a ^ d) - xiTwo (fun d : ℕ ↦ (d : ℝ) * a ^ d) / 2 =
      -a * (a - 1) * (3 * a - 1) / 2 := by
  rw [xiOne_exdeg, xiTwo_exdeg]
  ring

/-- Elimination-coefficient inequalities for the variable sum exdeg weight `d ↦ d * a ^ d`:
whenever `0 < a < 1 / 3` or `1 < a`, both `ξ₁ < 0` and `ξ₂ < 0` hold together with
`2 * ξ₂ < ξ₁ < ξ₂ / 2`. -/
theorem xi_ineq_exdeg_neg {a : ℝ} (ha : (0 < a ∧ a < 1 / 3) ∨ 1 < a) :
    xiOne (fun d : ℕ ↦ (d : ℝ) * a ^ d) < 0 ∧ xiTwo (fun d : ℕ ↦ (d : ℝ) * a ^ d) < 0 ∧
      2 * xiTwo (fun d : ℕ ↦ (d : ℝ) * a ^ d) < xiOne (fun d : ℕ ↦ (d : ℝ) * a ^ d) ∧
      xiOne (fun d : ℕ ↦ (d : ℝ) * a ^ d) < xiTwo (fun d : ℕ ↦ (d : ℝ) * a ^ d) / 2 := by
  have hdiff1 := two_mul_xiTwo_sub_xiOne_exdeg a
  have hdiff2 := xiOne_sub_xiTwo_half_exdeg a
  have hleft : 2 * xiTwo (fun d : ℕ ↦ (d : ℝ) * a ^ d) <
      xiOne (fun d : ℕ ↦ (d : ℝ) * a ^ d) := by
    rcases ha with ⟨ha0, ha13⟩ | ha1
    · have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha0
      have hp : 0 < (a - 1) * (2 * a - 1) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
      nlinarith
    · have ha2 : 0 < a ^ 2 := sq_pos_of_pos (by linarith)
      have hp : 0 < (a - 1) * (2 * a - 1) := mul_pos (by linarith) (by linarith)
      nlinarith
  have hright : xiOne (fun d : ℕ ↦ (d : ℝ) * a ^ d) <
      xiTwo (fun d : ℕ ↦ (d : ℝ) * a ^ d) / 2 := by
    rcases ha with ⟨ha0, ha13⟩ | ha1
    · have hp : 0 < (a - 1) * (3 * a - 1) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
      nlinarith
    · have ha0 : 0 < a := by linarith
      have hp : 0 < (a - 1) * (3 * a - 1) := mul_pos (by linarith) (by linarith)
      nlinarith
  exact ⟨by linarith, by linarith, hleft, hright⟩

/-- Elimination-coefficient inequalities for the variable sum exdeg weight `d ↦ d * a ^ d`:
whenever `1 / 2 < a < 1`, both `0 < ξ₁` and `0 < ξ₂` hold together with
`ξ₂ / 2 < ξ₁ < 2 * ξ₂`. -/
theorem xi_ineq_exdeg_pos {a : ℝ} (ha0 : 1 / 2 < a) (ha1 : a < 1) :
    0 < xiOne (fun d : ℕ ↦ (d : ℝ) * a ^ d) ∧ 0 < xiTwo (fun d : ℕ ↦ (d : ℝ) * a ^ d) ∧
      xiTwo (fun d : ℕ ↦ (d : ℝ) * a ^ d) / 2 < xiOne (fun d : ℕ ↦ (d : ℝ) * a ^ d) ∧
      xiOne (fun d : ℕ ↦ (d : ℝ) * a ^ d) < 2 * xiTwo (fun d : ℕ ↦ (d : ℝ) * a ^ d) := by
  have hdiff1 := two_mul_xiTwo_sub_xiOne_exdeg a
  have hdiff2 := xiOne_sub_xiTwo_half_exdeg a
  have hposa : 0 < a := by linarith
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos hposa
  have h12 : (a - 1) * (2 * a - 1) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
  have h13 : (a - 1) * (3 * a - 1) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
  have hleft : xiTwo (fun d : ℕ ↦ (d : ℝ) * a ^ d) / 2 <
      xiOne (fun d : ℕ ↦ (d : ℝ) * a ^ d) := by nlinarith
  have hright : xiOne (fun d : ℕ ↦ (d : ℝ) * a ^ d) <
      2 * xiTwo (fun d : ℕ ↦ (d : ℝ) * a ^ d) := by nlinarith
  exact ⟨by linarith, by linarith, hleft, hright⟩

end ExdegBound

section ExdegCorollaries

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Sharp upper bound on the variable sum exdeg index $SEI_a(G)$ for connected chemical
`(n, m)`-graphs with `5 ≤ n` and `0 < a < 1 / 3` or `1 < a`. -/
theorem variableSumExdegIndex_le_exdegChemicalBound (hn : 5 ≤ Fintype.card V)
    (hconn : G.Connected) (hmax : G.maxDegree ≤ 4) {a : ℝ}
    (ha : (0 < a ∧ a < 1 / 3) ∨ 1 < a) :
    G.variableSumExdegIndex a ≤ exdegChemicalBound (Fintype.card V) #G.edgeFinset a ∧
      (G.variableSumExdegIndex a = exdegChemicalBound (Fintype.card V) #G.edgeFinset a ↔
        IsExtremalChemicalDegreeSet G) := by
  obtain ⟨h1, h2, hleft, hright⟩ := xi_ineq_exdeg_neg ha
  have hmain := vertexDegreeFunctionIndex_le_chemicalBound G hn hconn hmax
    (fun d ↦ (d : ℝ) * a ^ d) h1 h2 hleft hright
  rwa [← variableSumExdegIndex_def, chemicalBound_exdeg_eq] at hmain

/-- Sharp lower bound on the variable sum exdeg index $SEI_a(G)$ for connected chemical
`(n, m)`-graphs with `5 ≤ n` and `1 / 2 < a < 1`. -/
theorem exdegChemicalBound_le_variableSumExdegIndex (hn : 5 ≤ Fintype.card V)
    (hconn : G.Connected) (hmax : G.maxDegree ≤ 4) {a : ℝ} (ha0 : 1 / 2 < a) (ha1 : a < 1) :
    exdegChemicalBound (Fintype.card V) #G.edgeFinset a ≤ G.variableSumExdegIndex a ∧
      (G.variableSumExdegIndex a = exdegChemicalBound (Fintype.card V) #G.edgeFinset a ↔
        IsExtremalChemicalDegreeSet G) := by
  obtain ⟨h1, h2, hleft, hright⟩ := xi_ineq_exdeg_pos ha0 ha1
  have hmain := chemicalBound_le_vertexDegreeFunctionIndex G hn hconn hmax
    (fun d ↦ (d : ℝ) * a ^ d) h1 h2 hleft hright
  rwa [← variableSumExdegIndex_def, chemicalBound_exdeg_eq] at hmain

end ExdegCorollaries

section LodegBound

/-- Threshold exponent $(\ln 3 - \ln 4) / (\ln(\ln 2) - \ln(\ln 3))$ for the variable sum lodeg
upper bound. -/
noncomputable def lodegThreshold : ℝ :=
  (Real.log 3 - Real.log 4) / (Real.log (Real.log 2) - Real.log (Real.log 3))

/-- Definitional unfolding of `lodegThreshold`. -/
theorem lodegThreshold_def :
    lodegThreshold =
      (Real.log 3 - Real.log 4) / (Real.log (Real.log 2) - Real.log (Real.log 3)) := by rfl

/-- The threshold `lodegThreshold` is strictly positive. -/
theorem lodegThreshold_pos : 0 < lodegThreshold := by
  rw [lodegThreshold_def]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h23 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have hnum : Real.log 3 - Real.log 4 < 0 :=
    sub_neg.mpr (Real.log_lt_log (by norm_num) (by norm_num))
  have hden : Real.log (Real.log 2) - Real.log (Real.log 3) < 0 :=
    sub_neg.mpr (Real.log_lt_log hlog2 h23)
  exact div_pos_of_neg_of_neg hnum hden

/-- The threshold `lodegThreshold` is strictly less than `1`. -/
theorem lodegThreshold_lt_one : lodegThreshold < 1 := by
  rw [lodegThreshold_def]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h23 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have hden : Real.log (Real.log 2) - Real.log (Real.log 3) < 0 :=
    sub_neg.mpr (Real.log_lt_log hlog2 h23)
  rw [div_lt_iff_of_neg hden, one_mul]
  have hpow : (2 : ℝ) ^ 4 < (3 : ℝ) ^ 3 := by norm_num
  have hlogpow : 4 * Real.log 2 < 3 * Real.log 3 := by
    have hlt := Real.log_lt_log (by positivity) hpow
    simpa [Real.log_pow] using hlt
  have hll : Real.log (4 * Real.log 2) < Real.log (3 * Real.log 3) :=
    Real.log_lt_log (by positivity) hlogpow
  rw [Real.log_mul (by norm_num) hlog2.ne', Real.log_mul (by norm_num) hlog3.ne'] at hll
  linarith

/-- The chemical `(n, m)`-graph bound expression for the variable sum lodeg index $SLI_a(G)$. -/
noncomputable def lodegChemicalBound (n m : ℕ) (a : ℝ) : ℝ :=
  let r : ℤ := (2 * (m : ℤ) - (n : ℤ)) % 3
  8 * (Real.log 4) ^ a / 3 * (m : ℝ) - 4 * (Real.log 4) ^ a / 3 * (n : ℝ) +
    if r = 1 then 2 * (3 * (Real.log 2) ^ a - 2 * (Real.log 4) ^ a) / 3
    else if r = 2 then (9 * (Real.log 3) ^ a - 8 * (Real.log 4) ^ a) / 3
    else 0

/-- Definitional unfolding of `lodegChemicalBound`. -/
theorem lodegChemicalBound_def (n m : ℕ) (a : ℝ) :
    lodegChemicalBound n m a =
      8 * (Real.log 4) ^ a / 3 * (m : ℝ) - 4 * (Real.log 4) ^ a / 3 * (n : ℝ) +
        if (2 * (m : ℤ) - (n : ℤ)) % 3 = 1 then
          2 * (3 * (Real.log 2) ^ a - 2 * (Real.log 4) ^ a) / 3
        else if (2 * (m : ℤ) - (n : ℤ)) % 3 = 2 then
          (9 * (Real.log 3) ^ a - 8 * (Real.log 4) ^ a) / 3
        else 0 := by rfl

@[simp]
theorem lodegChemicalBound_of_mod_one {n m : ℕ} (hr : (2 * (m : ℤ) - (n : ℤ)) % 3 = 1)
    (a : ℝ) :
    lodegChemicalBound n m a =
      8 * (Real.log 4) ^ a / 3 * (m : ℝ) - 4 * (Real.log 4) ^ a / 3 * (n : ℝ) +
        2 * (3 * (Real.log 2) ^ a - 2 * (Real.log 4) ^ a) / 3 := by
  simp [lodegChemicalBound_def, hr]

@[simp]
theorem lodegChemicalBound_of_mod_two {n m : ℕ} (hr : (2 * (m : ℤ) - (n : ℤ)) % 3 = 2)
    (a : ℝ) :
    lodegChemicalBound n m a =
      8 * (Real.log 4) ^ a / 3 * (m : ℝ) - 4 * (Real.log 4) ^ a / 3 * (n : ℝ) +
        (9 * (Real.log 3) ^ a - 8 * (Real.log 4) ^ a) / 3 := by
  simp [lodegChemicalBound_def, hr]

@[simp]
theorem lodegChemicalBound_of_mod_zero {n m : ℕ} (hr : (2 * (m : ℤ) - (n : ℤ)) % 3 = 0)
    (a : ℝ) :
    lodegChemicalBound n m a =
      8 * (Real.log 4) ^ a / 3 * (m : ℝ) - 4 * (Real.log 4) ^ a / 3 * (n : ℝ) := by
  simp [lodegChemicalBound_def, hr]

private lemma xiOne_lodeg {a : ℝ} (ha : 0 < a) :
    xiOne (fun d : ℕ ↦ (d : ℝ) * (Real.log (d : ℝ)) ^ a) =
      2 * (3 * (Real.log 2) ^ a - 2 * (Real.log 4) ^ a) / 3 := by
  rw [xiOne_def]
  have hz : (0 : ℝ) ^ a = 0 := Real.zero_rpow ha.ne'
  norm_num [hz]
  ring

private lemma xiTwo_lodeg {a : ℝ} (ha : 0 < a) :
    xiTwo (fun d : ℕ ↦ (d : ℝ) * (Real.log (d : ℝ)) ^ a) =
      (9 * (Real.log 3) ^ a - 8 * (Real.log 4) ^ a) / 3 := by
  rw [xiTwo_def]
  have hz : (0 : ℝ) ^ a = 0 := Real.zero_rpow ha.ne'
  norm_num [hz]
  ring

/-- Bridge between `chemicalBound` for `d ↦ d * (log d) ^ a` (when `0 < a`) and
`lodegChemicalBound`. -/
theorem chemicalBound_lodeg_eq (n m : ℕ) {a : ℝ} (ha : 0 < a) :
    chemicalBound n m (fun d ↦ (d : ℝ) * (Real.log (d : ℝ)) ^ a) =
      lodegChemicalBound n m a := by
  rw [chemicalBound_def, lodegChemicalBound_def, xiOne_lodeg ha, xiTwo_lodeg ha]
  have hz : (0 : ℝ) ^ a = 0 := Real.zero_rpow ha.ne'
  norm_num [hz]
  ring

private lemma two_mul_rpow_add_one_sub_three_rpow_pos {a : ℝ} (ha : 0 < a) :
    0 < 2 * (2 : ℝ) ^ a + 1 - 3 * (Real.log 3 / Real.log 2) ^ a := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let r : ℝ := Real.log 3 / Real.log 2
  have hr_pos : 0 < r := div_pos hlog3 hlog2
  have hr_gt : 1 < r := by
    rw [one_lt_div hlog2]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hlogr_pos : 0 < Real.log r := Real.log_pos hr_gt
  have hpow29 : (3 : ℝ) ^ 29 < (2 : ℝ) ^ 46 := by norm_num
  have h2946 : 29 * Real.log 3 < 46 * Real.log 2 := by
    have hlt := Real.log_lt_log (by positivity) hpow29
    simpa [Real.log_pow] using hlt
  have hr_lt : r < 46 / 29 := by
    dsimp [r]
    rw [div_lt_iff₀ hlog2]
    linarith
  have hr3 : r ^ 3 < (2 : ℝ) ^ 2 := by
    have h1 : r ^ 3 < (46 / 29 : ℝ) ^ 3 := pow_lt_pow_left₀ hr_lt hr_pos.le (by norm_num)
    have h2 : (46 / 29 : ℝ) ^ 3 < (2 : ℝ) ^ 2 := by norm_num
    exact h1.trans h2
  have h3logr : 3 * Real.log r < 2 * Real.log 2 := by
    have hlt := Real.log_lt_log (pow_pos hr_pos 3) hr3
    simpa [Real.log_pow] using hlt
  have hr_le2 : r ≤ 2 := by linarith
  let φ : ℝ → ℝ := fun x ↦ 2 * (2 : ℝ) ^ x + 1 - 3 * r ^ x
  have hderiv : ∀ x : ℝ,
      HasDerivAt φ (2 * ((2 : ℝ) ^ x * Real.log 2) - 3 * (r ^ x * Real.log r)) x := by
    intro x
    have h1 := ((Real.hasStrictDerivAt_const_rpow (by norm_num : (0 : ℝ) < 2) x).hasDerivAt
      |>.const_mul 2).add_const 1
    have h2 := (Real.hasStrictDerivAt_const_rpow hr_pos x).hasDerivAt.const_mul 3
    exact h1.sub h2
  have hcont : ContinuousOn φ (Set.Ici 0) :=
    fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt
  have hpos_deriv : ∀ x ∈ interior (Set.Ici (0 : ℝ)), 0 < deriv φ x := by
    intro x hx
    rw [interior_Ici] at hx
    rw [(hderiv x).deriv]
    have hx_nonneg : 0 ≤ x := hx.le
    have hrpow_le : r ^ x ≤ (2 : ℝ) ^ x :=
      Real.rpow_le_rpow hr_pos.le hr_le2 hx_nonneg
    have h2x_pos : 0 < (2 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) x
    have hle : 3 * (r ^ x * Real.log r) ≤ 3 * Real.log r * (2 : ℝ) ^ x := by
      rw [show 3 * (r ^ x * Real.log r) = (3 * Real.log r) * r ^ x by ring]
      exact mul_le_mul_of_nonneg_left hrpow_le (by positivity)
    have hlt : 3 * Real.log r * (2 : ℝ) ^ x < (2 * Real.log 2) * (2 : ℝ) ^ x :=
      mul_lt_mul_of_pos_right h3logr h2x_pos
    linarith
  have hmono : StrictMonoOn φ (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hcont hpos_deriv
  have h0a := hmono (Set.self_mem_Ici) ha.le ha
  have hφ0 : φ 0 = 0 := by
    dsimp [φ]
    norm_num
  rw [hφ0] at h0a
  dsimp [φ, r] at h0a
  exact h0a

/-- Elimination-coefficient inequalities for the variable sum lodeg weight `d ↦ d * (log d) ^ a`:
whenever `lodegThreshold < a`, both `ξ₁ < 0` and `ξ₂ < 0` hold together with
`2 * ξ₂ < ξ₁ < ξ₂ / 2`. -/
theorem xi_ineq_lodeg {a : ℝ} (ha : lodegThreshold < a) :
    xiOne (fun d : ℕ ↦ (d : ℝ) * (Real.log (d : ℝ)) ^ a) < 0 ∧
      xiTwo (fun d : ℕ ↦ (d : ℝ) * (Real.log (d : ℝ)) ^ a) < 0 ∧
      2 * xiTwo (fun d : ℕ ↦ (d : ℝ) * (Real.log (d : ℝ)) ^ a) <
        xiOne (fun d : ℕ ↦ (d : ℝ) * (Real.log (d : ℝ)) ^ a) ∧
      xiOne (fun d : ℕ ↦ (d : ℝ) * (Real.log (d : ℝ)) ^ a) <
        xiTwo (fun d : ℕ ↦ (d : ℝ) * (Real.log (d : ℝ)) ^ a) / 2 := by
  have ha_pos : 0 < a := lodegThreshold_pos.trans ha
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hrpow4 : (Real.log 4) ^ a = (2 : ℝ) ^ a * (Real.log 2) ^ a := by
    rw [hlog4, Real.mul_rpow (by norm_num) hlog2.le]
  have hrpow3 : (Real.log 3) ^ a = (Real.log 3 / Real.log 2) ^ a * (Real.log 2) ^ a := by
    have h3eq : Real.log 3 = (Real.log 3 / Real.log 2) * Real.log 2 :=
      (div_mul_cancel₀ _ hlog2.ne').symm
    conv_lhs => rw [h3eq, Real.mul_rpow (div_nonneg hlog3.le hlog2.le) hlog2.le]
  have h1 := xiOne_lodeg ha_pos
  have h2 := xiTwo_lodeg ha_pos
  have hleft : 2 * xiTwo (fun d : ℕ ↦ (d : ℝ) * (Real.log (d : ℝ)) ^ a) <
      xiOne (fun d : ℕ ↦ (d : ℝ) * (Real.log (d : ℝ)) ^ a) := by
    have hphi := two_mul_rpow_add_one_sub_three_rpow_pos ha_pos
    have hlog2a : 0 < (Real.log 2) ^ a := Real.rpow_pos_of_pos hlog2 a
    have hdiff : 2 * xiTwo (fun d : ℕ ↦ (d : ℝ) * (Real.log (d : ℝ)) ^ a) -
        xiOne (fun d : ℕ ↦ (d : ℝ) * (Real.log (d : ℝ)) ^ a) =
        -2 * (Real.log 2) ^ a * (2 * (2 : ℝ) ^ a + 1 - 3 * (Real.log 3 / Real.log 2) ^ a) := by
      rw [h1, h2, hrpow4, hrpow3]
      ring
    nlinarith
  have hright : xiOne (fun d : ℕ ↦ (d : ℝ) * (Real.log (d : ℝ)) ^ a) <
      xiTwo (fun d : ℕ ↦ (d : ℝ) * (Real.log (d : ℝ)) ^ a) / 2 := by
    have h23 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
    have hden : Real.log (Real.log 2) - Real.log (Real.log 3) < 0 :=
      sub_neg.mpr (Real.log_lt_log hlog2 h23)
    have ha_mul : a * (Real.log (Real.log 2) - Real.log (Real.log 3)) <
        Real.log 3 - Real.log 4 := by
      rw [lodegThreshold_def] at ha
      exact (div_lt_iff_of_neg hden).mp ha
    have hexp_lt :
        Real.exp (Real.log 4 + Real.log (Real.log 2) * a) <
          Real.exp (Real.log 3 + Real.log (Real.log 3) * a) :=
      Real.exp_strictMono (by linarith)
    rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4),
      Real.exp_log (by norm_num : (0 : ℝ) < 3), ← Real.rpow_def_of_pos hlog2,
      ← Real.rpow_def_of_pos hlog3] at hexp_lt
    linarith
  exact ⟨by linarith, by linarith, hleft, hright⟩

end LodegBound

section LodegCorollaries

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Sharp upper bound on the variable sum lodeg index $SLI_a(G)$ for connected chemical
`(n, m)`-graphs with `5 ≤ n` and `lodegThreshold < a`. -/
theorem variableSumLodegIndex_le_lodegChemicalBound (hn : 5 ≤ Fintype.card V)
    (hconn : G.Connected) (hmax : G.maxDegree ≤ 4) {a : ℝ} (ha : lodegThreshold < a) :
    G.variableSumLodegIndex a ≤ lodegChemicalBound (Fintype.card V) #G.edgeFinset a ∧
      (G.variableSumLodegIndex a = lodegChemicalBound (Fintype.card V) #G.edgeFinset a ↔
        IsExtremalChemicalDegreeSet G) := by
  have ha_pos : 0 < a := lodegThreshold_pos.trans ha
  obtain ⟨h1, h2, hleft, hright⟩ := xi_ineq_lodeg ha
  have hmain := vertexDegreeFunctionIndex_le_chemicalBound G hn hconn hmax
    (fun d ↦ (d : ℝ) * (Real.log (d : ℝ)) ^ a) h1 h2 hleft hright
  rwa [← variableSumLodegIndex_def, chemicalBound_lodeg_eq _ _ ha_pos] at hmain

end LodegCorollaries

end Papers.arxiv_2207_00353
