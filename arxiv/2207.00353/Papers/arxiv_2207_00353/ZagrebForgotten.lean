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

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multiplicative Zagreb Indices and Forgotten Coindex Bounds (`arXiv:2207.00353`, Corollary 4)

Formalization of Corollary 4 from Section 2 of `arXiv:2207.00353`,
specializing the general sharp bounds of `MainBounds.lean` to:
1. The general multiplicative first Zagreb index `\Pi_{1,a}(G)` via `f d = Real.log ((d : ℝ) ^ a)`.
2. The general multiplicative second Zagreb index `\Pi_{2,a}(G)` via
   `f d = Real.log ((d : ℝ) ^ (a * (d : ℝ)))`.
3. The forgotten topological coindex `\overline{F}(G)` (Lanzhou index) via
   `f d = ((n : ℝ) - 1 - (d : ℝ)) * (d : ℝ) ^ 2` for `11 ≤ n`.

## Main declarations

- `Papers.arxiv_2207_00353.mulFirstZagrebChemicalBound`,
  `Papers.arxiv_2207_00353.mulFirstZagrebChemicalBound_def`,
  `Papers.arxiv_2207_00353.mulFirstZagrebChemicalBound_pos`,
  `Papers.arxiv_2207_00353.xi_ineq_mulFirstZagreb_neg`,
  `Papers.arxiv_2207_00353.xi_ineq_mulFirstZagreb_pos`,
  `Papers.arxiv_2207_00353.log_mulFirstZagrebChemicalBound_eq`,
  `Papers.arxiv_2207_00353.genMulFirstZagrebIndex_le_mulFirstZagrebChemicalBound`,
  `Papers.arxiv_2207_00353.mulFirstZagrebChemicalBound_le_genMulFirstZagrebIndex`.
- `Papers.arxiv_2207_00353.mulSecondZagrebChemicalBound`,
  `Papers.arxiv_2207_00353.mulSecondZagrebChemicalBound_def`,
  `Papers.arxiv_2207_00353.mulSecondZagrebChemicalBound_pos`,
  `Papers.arxiv_2207_00353.xi_ineq_mulSecondZagreb_neg`,
  `Papers.arxiv_2207_00353.xi_ineq_mulSecondZagreb_pos`,
  `Papers.arxiv_2207_00353.log_mulSecondZagrebChemicalBound_eq`,
  `Papers.arxiv_2207_00353.mulSecondZagrebChemicalBound_le_genMulSecondZagrebIndex`,
  `Papers.arxiv_2207_00353.genMulSecondZagrebIndex_le_mulSecondZagrebChemicalBound`.
- `Papers.arxiv_2207_00353.forgottenChemicalBound`,
  `Papers.arxiv_2207_00353.forgottenChemicalBound_def`,
  `Papers.arxiv_2207_00353.xi_ineq_forgotten`,
  `Papers.arxiv_2207_00353.chemicalBound_forgotten_eq`,
  `Papers.arxiv_2207_00353.forgottenCoindex_le_forgottenChemicalBound`.

## Source correspondence

- `main.tex` (Section 2, lines 388–424):
  - Hypothesis verification bullets (`main.tex:389-392`):
    `xi_ineq_mulFirstZagreb_neg`, `xi_ineq_mulFirstZagreb_pos`,
    `xi_ineq_mulSecondZagreb_neg`, `xi_ineq_mulSecondZagreb_pos`, `xi_ineq_forgotten`.
  - Corollary `\label{thm-main-cor-04}`:
    - `\Pi_{1,a}(G)` bounds: `mulFirstZagrebChemicalBound`,
      `genMulFirstZagrebIndex_le_mulFirstZagrebChemicalBound`,
      `mulFirstZagrebChemicalBound_le_genMulFirstZagrebIndex`.
    - `\Pi_{2,a}(G)` bounds: `mulSecondZagrebChemicalBound`,
      `mulSecondZagrebChemicalBound_le_genMulSecondZagrebIndex`,
      `genMulSecondZagrebIndex_le_mulSecondZagrebChemicalBound`.
    - `\overline{F}(G)` bound: `forgottenChemicalBound`,
      `forgottenCoindex_le_forgottenChemicalBound`.

## Formalization Notes

- In the prose preceding Corollary `\label{thm-main-cor-04}` (`main.tex:388`), the choices
  `f(x) = \ln x^{ax}` and `f(x) = \ln x^a` are swapped when paired with `\ln \Pi_{1,a}` and
  `\ln \Pi_{2,a}`. The inequalities in `\label{thm-main-cor-04}` match `main.tex:132,390-391`,
  where `f(x) = \ln x^a` gives `\ln \Pi_{1,a}` and `f(x) = \ln x^{ax}` gives `\ln \Pi_{2,a}`.
- As in `MainBounds.lean`, the equality characterization `IsExtremalChemicalDegreeSet` includes the
  `1 ∉ degreeSet` boundary degree sets `{4}` and `{2, 4}` alongside `{1, 4}` and `{1, 2, 4}`.
-/

public section

namespace Papers.arxiv_2207_00353

open SimpleGraph
open scoped Finset

section Helpers

private lemma log_two_pos : (0 : ℝ) < Real.log 2 :=
  Real.log_pos (by norm_num)

private lemma log_pow_lt_log_pow {a b : ℝ} {m n : ℕ} (ha : 0 < a) (h : a ^ m < b ^ n) :
    (m : ℝ) * Real.log a < (n : ℝ) * Real.log b := by
  have hlog : Real.log (a ^ m) < Real.log (b ^ n) :=
    Real.log_lt_log (pow_pos ha m) h
  simpa only [Real.log_pow] using hlog

private lemma four_mul_log_two_lt_three_mul_log_three :
    4 * Real.log 2 < 3 * Real.log 3 := by
  simpa only [Nat.cast_ofNat] using
    log_pow_lt_log_pow (a := 2) (b := 3) (m := 4) (n := 3) (by norm_num) (by norm_num)

private lemma three_mul_log_three_lt_six_mul_log_two :
    3 * Real.log 3 < 6 * Real.log 2 := by
  simpa only [Nat.cast_ofNat] using
    log_pow_lt_log_pow (a := 3) (b := 2) (m := 3) (n := 6) (by norm_num) (by norm_num)

private lemma three_mul_log_two_lt_two_mul_log_three :
    3 * Real.log 2 < 2 * Real.log 3 := by
  simpa only [Nat.cast_ofNat] using
    log_pow_lt_log_pow (a := 2) (b := 3) (m := 3) (n := 2) (by norm_num) (by norm_num)

private lemma three_mul_log_three_lt_five_mul_log_two :
    3 * Real.log 3 < 5 * Real.log 2 := by
  simpa only [Nat.cast_ofNat] using
    log_pow_lt_log_pow (a := 3) (b := 2) (m := 3) (n := 5) (by norm_num) (by norm_num)

private lemma log_four_rpow (c : ℝ) : Real.log ((4 : ℝ) ^ c) = 2 * c * Real.log 2 := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [Real.log_rpow (by norm_num), h4, Real.log_pow]
  push_cast
  ring

private lemma one_le_degree_of_five_le_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 5 ≤ Fintype.card V) (hconn : G.Connected) (v : V) :
    1 ≤ G.degree v := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact hconn.one_le_degree_of_nontrivial v

private lemma le_and_eq_iff_of_log_le {x y : ℝ} {P : Prop} (hx : 0 < x) (hy : 0 < y)
    (h : Real.log x ≤ Real.log y ∧ (Real.log x = Real.log y ↔ P)) :
    x ≤ y ∧ (x = y ↔ P) :=
  ⟨(Real.log_le_log_iff hx hy).mp h.1, (Real.log_injOn_pos.eq_iff hx hy).symm.trans h.2⟩

private lemma ge_and_eq_iff_of_le_log {x y : ℝ} {P : Prop} (hx : 0 < x) (hy : 0 < y)
    (h : Real.log y ≤ Real.log x ∧ (Real.log x = Real.log y ↔ P)) :
    y ≤ x ∧ (x = y ↔ P) :=
  ⟨(Real.log_le_log_iff hy hx).mp h.1, (Real.log_injOn_pos.eq_iff hx hy).symm.trans h.2⟩

end Helpers

section MulFirstZagreb

/-- Sharp chemical `(n, m)`-graph bound for the general multiplicative first Zagreb index
`\Pi_{1, a}(G)`. -/
noncomputable def mulFirstZagrebChemicalBound (n m : ℕ) (a : ℝ) : ℝ :=
  let r : ℤ := (2 * (m : ℤ) - (n : ℤ)) % 3
  if r = 1 then (2 : ℝ) ^ (a * (4 * (m : ℝ) - 2 * (n : ℝ) + 1) / 3)
  else if r = 2 then (2 : ℝ) ^ (2 * a * (2 * (m : ℝ) - (n : ℝ) - 2) / 3) * (3 : ℝ) ^ a
  else (2 : ℝ) ^ (2 * a * (2 * (m : ℝ) - (n : ℝ)) / 3)

/-- Definitional unfolding of `mulFirstZagrebChemicalBound`. -/
theorem mulFirstZagrebChemicalBound_def (n m : ℕ) (a : ℝ) :
    mulFirstZagrebChemicalBound n m a =
      if (2 * (m : ℤ) - (n : ℤ)) % 3 = 1 then
        (2 : ℝ) ^ (a * (4 * (m : ℝ) - 2 * (n : ℝ) + 1) / 3)
      else if (2 * (m : ℤ) - (n : ℤ)) % 3 = 2 then
        (2 : ℝ) ^ (2 * a * (2 * (m : ℝ) - (n : ℝ) - 2) / 3) * (3 : ℝ) ^ a
      else (2 : ℝ) ^ (2 * a * (2 * (m : ℝ) - (n : ℝ)) / 3) := by rfl

@[simp]
theorem mulFirstZagrebChemicalBound_of_mod_one {n m : ℕ}
    (hr : (2 * (m : ℤ) - (n : ℤ)) % 3 = 1) (a : ℝ) :
    mulFirstZagrebChemicalBound n m a =
      (2 : ℝ) ^ (a * (4 * (m : ℝ) - 2 * (n : ℝ) + 1) / 3) := by
  simp [mulFirstZagrebChemicalBound_def, hr]

@[simp]
theorem mulFirstZagrebChemicalBound_of_mod_two {n m : ℕ}
    (hr : (2 * (m : ℤ) - (n : ℤ)) % 3 = 2) (a : ℝ) :
    mulFirstZagrebChemicalBound n m a =
      (2 : ℝ) ^ (2 * a * (2 * (m : ℝ) - (n : ℝ) - 2) / 3) * (3 : ℝ) ^ a := by
  simp [mulFirstZagrebChemicalBound_def, hr]

@[simp]
theorem mulFirstZagrebChemicalBound_of_mod_zero {n m : ℕ}
    (hr : (2 * (m : ℤ) - (n : ℤ)) % 3 = 0) (a : ℝ) :
    mulFirstZagrebChemicalBound n m a =
      (2 : ℝ) ^ (2 * a * (2 * (m : ℝ) - (n : ℝ)) / 3) := by
  simp [mulFirstZagrebChemicalBound_def, hr]

/-- `mulFirstZagrebChemicalBound n m a` is strictly positive for all `n`, `m`, and `a`. -/
theorem mulFirstZagrebChemicalBound_pos (n m : ℕ) (a : ℝ) :
    0 < mulFirstZagrebChemicalBound n m a := by
  rw [mulFirstZagrebChemicalBound_def]
  split_ifs <;> positivity

private lemma xiOne_log_rpow (a : ℝ) :
    xiOne (fun d ↦ Real.log ((d : ℝ) ^ a)) = a * Real.log 2 / 3 := by
  rw [xiOne_def]
  simp only [Nat.cast_one, Real.one_rpow, Real.log_one, Nat.cast_ofNat,
    Real.log_rpow (by norm_num : (0 : ℝ) < 2), log_four_rpow]
  ring

private lemma xiTwo_log_rpow (a : ℝ) :
    xiTwo (fun d ↦ Real.log ((d : ℝ) ^ a)) = a * (3 * Real.log 3 - 4 * Real.log 2) / 3 := by
  rw [xiTwo_def]
  simp only [Nat.cast_one, Real.one_rpow, Real.log_one, Nat.cast_ofNat,
    Real.log_rpow (by norm_num : (0 : ℝ) < 3), log_four_rpow]
  ring

/-- For `a < 0`, the logarithmic first Zagreb generator `f(d) = Real.log ((d : ℝ) ^ a)` satisfies
the upper-bound elimination inequalities `ξ₁(f) < 0`, `ξ₂(f) < 0`, and
`2 ξ₂(f) < ξ₁(f) < ξ₂(f) / 2`. -/
theorem xi_ineq_mulFirstZagreb_neg {a : ℝ} (ha : a < 0) :
    let f : ℕ → ℝ := fun d ↦ Real.log ((d : ℝ) ^ a)
    xiOne f < 0 ∧ xiTwo f < 0 ∧ 2 * xiTwo f < xiOne f ∧ xiOne f < xiTwo f / 2 := by
  intro f
  have hlog2 : (0 : ℝ) < Real.log 2 := log_two_pos
  have h16_27 := four_mul_log_two_lt_three_mul_log_three
  have h27_64 := three_mul_log_three_lt_six_mul_log_two
  have h8_9 := three_mul_log_two_lt_two_mul_log_three
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [xiOne_log_rpow]; nlinarith
  · rw [xiTwo_log_rpow]; nlinarith
  · rw [xiOne_log_rpow, xiTwo_log_rpow]; nlinarith
  · rw [xiOne_log_rpow, xiTwo_log_rpow]; nlinarith

/-- For `0 < a`, the logarithmic first Zagreb generator `f(d) = Real.log ((d : ℝ) ^ a)` satisfies
the lower-bound elimination inequalities `0 < ξ₁(f)`, `0 < ξ₂(f)`, and
`ξ₂(f) / 2 < ξ₁(f) < 2 ξ₂(f)`. -/
theorem xi_ineq_mulFirstZagreb_pos {a : ℝ} (ha : 0 < a) :
    let f : ℕ → ℝ := fun d ↦ Real.log ((d : ℝ) ^ a)
    0 < xiOne f ∧ 0 < xiTwo f ∧ xiTwo f / 2 < xiOne f ∧ xiOne f < 2 * xiTwo f := by
  intro f
  have hlog2 : (0 : ℝ) < Real.log 2 := log_two_pos
  have h16_27 := four_mul_log_two_lt_three_mul_log_three
  have h27_64 := three_mul_log_three_lt_six_mul_log_two
  have h8_9 := three_mul_log_two_lt_two_mul_log_three
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [xiOne_log_rpow]; nlinarith
  · rw [xiTwo_log_rpow]; nlinarith
  · rw [xiOne_log_rpow, xiTwo_log_rpow]; nlinarith
  · rw [xiOne_log_rpow, xiTwo_log_rpow]; nlinarith

/-- Logarithmic bridge equating `Real.log (mulFirstZagrebChemicalBound n m a)` with
`chemicalBound n m (fun d ↦ Real.log ((d : ℝ) ^ a))`. -/
theorem log_mulFirstZagrebChemicalBound_eq (n m : ℕ) (a : ℝ) :
    Real.log (mulFirstZagrebChemicalBound n m a) =
      chemicalBound n m (fun d ↦ Real.log ((d : ℝ) ^ a)) := by
  set r : ℤ := (2 * (m : ℤ) - (n : ℤ)) % 3
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr with hr | hr | hr
  · rw [mulFirstZagrebChemicalBound_of_mod_zero hr, chemicalBound_of_mod_zero hr,
      Real.log_rpow (by norm_num)]
    simp only [Nat.cast_one, Real.one_rpow, Real.log_one, Nat.cast_ofNat, log_four_rpow]
    ring
  · rw [mulFirstZagrebChemicalBound_of_mod_one hr, chemicalBound_of_mod_one hr,
      Real.log_rpow (by norm_num), xiOne_log_rpow]
    simp only [Nat.cast_one, Real.one_rpow, Real.log_one, Nat.cast_ofNat, log_four_rpow]
    ring
  · rw [mulFirstZagrebChemicalBound_of_mod_two hr, chemicalBound_of_mod_two hr,
      Real.log_mul (Real.rpow_pos_of_pos (by norm_num) _).ne'
        (Real.rpow_pos_of_pos (by norm_num) _).ne',
      Real.log_rpow (by norm_num), Real.log_rpow (by norm_num), xiTwo_log_rpow]
    simp only [Nat.cast_one, Real.one_rpow, Real.log_one, Nat.cast_ofNat, log_four_rpow]
    ring

section GraphBounds

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Sharp upper bound on `\Pi_{1,a}(G)` for a connected chemical `(n, m)`-graph `G` with
`5 ≤ n` and `a < 0`, with equality iff `IsExtremalChemicalDegreeSet G`. -/
theorem genMulFirstZagrebIndex_le_mulFirstZagrebChemicalBound (hn : 5 ≤ Fintype.card V)
    (hconn : G.Connected) (hmax : G.maxDegree ≤ 4) {a : ℝ} (ha : a < 0) :
    G.genMulFirstZagrebIndex a ≤ mulFirstZagrebChemicalBound (Fintype.card V) #G.edgeFinset a ∧
      (G.genMulFirstZagrebIndex a = mulFirstZagrebChemicalBound (Fintype.card V) #G.edgeFinset a ↔
        IsExtremalChemicalDegreeSet G) := by
  let f : ℕ → ℝ := fun d ↦ Real.log ((d : ℝ) ^ a)
  obtain ⟨h1neg, h2neg, hleft, hright⟩ := xi_ineq_mulFirstZagreb_neg ha
  have hdeg : ∀ v : V, 1 ≤ G.degree v := one_le_degree_of_five_le_card G hn hconn
  have hres := vertexDegreeFunctionIndex_le_chemicalBound G hn hconn hmax f
    h1neg h2neg hleft hright
  rw [← G.log_genMulFirstZagrebIndex hdeg a, ← log_mulFirstZagrebChemicalBound_eq] at hres
  exact le_and_eq_iff_of_log_le (G.genMulFirstZagrebIndex_pos hdeg a)
    (mulFirstZagrebChemicalBound_pos _ _ _) hres

/-- Sharp lower bound on `\Pi_{1,a}(G)` for a connected chemical `(n, m)`-graph `G` with
`5 ≤ n` and `0 < a`, with equality iff `IsExtremalChemicalDegreeSet G`. -/
theorem mulFirstZagrebChemicalBound_le_genMulFirstZagrebIndex (hn : 5 ≤ Fintype.card V)
    (hconn : G.Connected) (hmax : G.maxDegree ≤ 4) {a : ℝ} (ha : 0 < a) :
    mulFirstZagrebChemicalBound (Fintype.card V) #G.edgeFinset a ≤ G.genMulFirstZagrebIndex a ∧
      (G.genMulFirstZagrebIndex a = mulFirstZagrebChemicalBound (Fintype.card V) #G.edgeFinset a ↔
        IsExtremalChemicalDegreeSet G) := by
  let f : ℕ → ℝ := fun d ↦ Real.log ((d : ℝ) ^ a)
  obtain ⟨h1pos, h2pos, hleft, hright⟩ := xi_ineq_mulFirstZagreb_pos ha
  have hdeg : ∀ v : V, 1 ≤ G.degree v := one_le_degree_of_five_le_card G hn hconn
  have hres := chemicalBound_le_vertexDegreeFunctionIndex G hn hconn hmax f
    h1pos h2pos hleft hright
  rw [← G.log_genMulFirstZagrebIndex hdeg a, ← log_mulFirstZagrebChemicalBound_eq] at hres
  exact ge_and_eq_iff_of_le_log (G.genMulFirstZagrebIndex_pos hdeg a)
    (mulFirstZagrebChemicalBound_pos _ _ _) hres

end GraphBounds

end MulFirstZagreb

section MulSecondZagreb

/-- Sharp chemical `(n, m)`-graph bound for the general multiplicative second Zagreb index
`\Pi_{2, a}(G)`. -/
noncomputable def mulSecondZagrebChemicalBound (n m : ℕ) (a : ℝ) : ℝ :=
  let r : ℤ := (2 * (m : ℤ) - (n : ℤ)) % 3
  if r = 1 then (2 : ℝ) ^ (2 * a * (8 * (m : ℝ) - 4 * (n : ℝ) - 1) / 3)
  else if r = 2 then (2 : ℝ) ^ (8 * a * (2 * (m : ℝ) - (n : ℝ) - 2) / 3) * (3 : ℝ) ^ (3 * a)
  else (2 : ℝ) ^ (8 * a * (2 * (m : ℝ) - (n : ℝ)) / 3)

/-- Definitional unfolding of `mulSecondZagrebChemicalBound`. -/
theorem mulSecondZagrebChemicalBound_def (n m : ℕ) (a : ℝ) :
    mulSecondZagrebChemicalBound n m a =
      if (2 * (m : ℤ) - (n : ℤ)) % 3 = 1 then
        (2 : ℝ) ^ (2 * a * (8 * (m : ℝ) - 4 * (n : ℝ) - 1) / 3)
      else if (2 * (m : ℤ) - (n : ℤ)) % 3 = 2 then
        (2 : ℝ) ^ (8 * a * (2 * (m : ℝ) - (n : ℝ) - 2) / 3) * (3 : ℝ) ^ (3 * a)
      else (2 : ℝ) ^ (8 * a * (2 * (m : ℝ) - (n : ℝ)) / 3) := by rfl

@[simp]
theorem mulSecondZagrebChemicalBound_of_mod_one {n m : ℕ}
    (hr : (2 * (m : ℤ) - (n : ℤ)) % 3 = 1) (a : ℝ) :
    mulSecondZagrebChemicalBound n m a =
      (2 : ℝ) ^ (2 * a * (8 * (m : ℝ) - 4 * (n : ℝ) - 1) / 3) := by
  simp [mulSecondZagrebChemicalBound_def, hr]

@[simp]
theorem mulSecondZagrebChemicalBound_of_mod_two {n m : ℕ}
    (hr : (2 * (m : ℤ) - (n : ℤ)) % 3 = 2) (a : ℝ) :
    mulSecondZagrebChemicalBound n m a =
      (2 : ℝ) ^ (8 * a * (2 * (m : ℝ) - (n : ℝ) - 2) / 3) * (3 : ℝ) ^ (3 * a) := by
  simp [mulSecondZagrebChemicalBound_def, hr]

@[simp]
theorem mulSecondZagrebChemicalBound_of_mod_zero {n m : ℕ}
    (hr : (2 * (m : ℤ) - (n : ℤ)) % 3 = 0) (a : ℝ) :
    mulSecondZagrebChemicalBound n m a =
      (2 : ℝ) ^ (8 * a * (2 * (m : ℝ) - (n : ℝ)) / 3) := by
  simp [mulSecondZagrebChemicalBound_def, hr]

/-- `mulSecondZagrebChemicalBound n m a` is strictly positive for all `n`, `m`, and `a`. -/
theorem mulSecondZagrebChemicalBound_pos (n m : ℕ) (a : ℝ) :
    0 < mulSecondZagrebChemicalBound n m a := by
  rw [mulSecondZagrebChemicalBound_def]
  split_ifs <;> positivity

private lemma xiOne_log_mul_rpow (a : ℝ) :
    xiOne (fun d ↦ Real.log ((d : ℝ) ^ (a * (d : ℝ)))) = -2 * a * Real.log 2 / 3 := by
  rw [xiOne_def]
  simp only [Nat.cast_one, mul_one, Real.one_rpow, Real.log_one, Nat.cast_ofNat,
    Real.log_rpow (by norm_num : (0 : ℝ) < 2), log_four_rpow]
  ring

private lemma xiTwo_log_mul_rpow (a : ℝ) :
    xiTwo (fun d ↦ Real.log ((d : ℝ) ^ (a * (d : ℝ)))) =
      a * (9 * Real.log 3 - 16 * Real.log 2) / 3 := by
  rw [xiTwo_def]
  simp only [Nat.cast_one, mul_one, Real.one_rpow, Real.log_one, Nat.cast_ofNat,
    Real.log_rpow (by norm_num : (0 : ℝ) < 3), log_four_rpow]
  ring

/-- For `a < 0`, the logarithmic second Zagreb generator
`f(d) = Real.log ((d : ℝ) ^ (a * (d : ℝ)))` satisfies the lower-bound elimination inequalities
`0 < ξ₁(f)`, `0 < ξ₂(f)`, and `ξ₂(f) / 2 < ξ₁(f) < 2 ξ₂(f)`. -/
theorem xi_ineq_mulSecondZagreb_neg {a : ℝ} (ha : a < 0) :
    let f : ℕ → ℝ := fun d ↦ Real.log ((d : ℝ) ^ (a * (d : ℝ)))
    0 < xiOne f ∧ 0 < xiTwo f ∧ xiTwo f / 2 < xiOne f ∧ xiOne f < 2 * xiTwo f := by
  intro f
  have hlog2 : (0 : ℝ) < Real.log 2 := log_two_pos
  have h27_32 := three_mul_log_three_lt_five_mul_log_two
  have h16_27 := four_mul_log_two_lt_three_mul_log_three
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [xiOne_log_mul_rpow]; nlinarith
  · rw [xiTwo_log_mul_rpow]; nlinarith
  · rw [xiOne_log_mul_rpow, xiTwo_log_mul_rpow]; nlinarith
  · rw [xiOne_log_mul_rpow, xiTwo_log_mul_rpow]; nlinarith

/-- For `0 < a`, the logarithmic second Zagreb generator
`f(d) = Real.log ((d : ℝ) ^ (a * (d : ℝ)))` satisfies the upper-bound elimination inequalities
`ξ₁(f) < 0`, `ξ₂(f) < 0`, and `2 ξ₂(f) < ξ₁(f) < ξ₂(f) / 2`. -/
theorem xi_ineq_mulSecondZagreb_pos {a : ℝ} (ha : 0 < a) :
    let f : ℕ → ℝ := fun d ↦ Real.log ((d : ℝ) ^ (a * (d : ℝ)))
    xiOne f < 0 ∧ xiTwo f < 0 ∧ 2 * xiTwo f < xiOne f ∧ xiOne f < xiTwo f / 2 := by
  intro f
  have hlog2 : (0 : ℝ) < Real.log 2 := log_two_pos
  have h27_32 := three_mul_log_three_lt_five_mul_log_two
  have h16_27 := four_mul_log_two_lt_three_mul_log_three
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [xiOne_log_mul_rpow]; nlinarith
  · rw [xiTwo_log_mul_rpow]; nlinarith
  · rw [xiOne_log_mul_rpow, xiTwo_log_mul_rpow]; nlinarith
  · rw [xiOne_log_mul_rpow, xiTwo_log_mul_rpow]; nlinarith

/-- Logarithmic bridge equating `Real.log (mulSecondZagrebChemicalBound n m a)` with
`chemicalBound n m (fun d ↦ Real.log ((d : ℝ) ^ (a * (d : ℝ))))`. -/
theorem log_mulSecondZagrebChemicalBound_eq (n m : ℕ) (a : ℝ) :
    Real.log (mulSecondZagrebChemicalBound n m a) =
      chemicalBound n m (fun d ↦ Real.log ((d : ℝ) ^ (a * (d : ℝ)))) := by
  set r : ℤ := (2 * (m : ℤ) - (n : ℤ)) % 3
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr with hr | hr | hr
  · rw [mulSecondZagrebChemicalBound_of_mod_zero hr, chemicalBound_of_mod_zero hr,
      Real.log_rpow (by norm_num)]
    simp only [Nat.cast_one, mul_one, Real.one_rpow, Real.log_one, Nat.cast_ofNat, log_four_rpow]
    ring
  · rw [mulSecondZagrebChemicalBound_of_mod_one hr, chemicalBound_of_mod_one hr,
      Real.log_rpow (by norm_num), xiOne_log_mul_rpow]
    simp only [Nat.cast_one, mul_one, Real.one_rpow, Real.log_one, Nat.cast_ofNat, log_four_rpow]
    ring
  · rw [mulSecondZagrebChemicalBound_of_mod_two hr, chemicalBound_of_mod_two hr,
      Real.log_mul (Real.rpow_pos_of_pos (by norm_num) _).ne'
        (Real.rpow_pos_of_pos (by norm_num) _).ne',
      Real.log_rpow (by norm_num), Real.log_rpow (by norm_num), xiTwo_log_mul_rpow]
    simp only [Nat.cast_one, mul_one, Real.one_rpow, Real.log_one, Nat.cast_ofNat, log_four_rpow]
    ring

section GraphBounds

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Sharp lower bound on `\Pi_{2,a}(G)` for a connected chemical `(n, m)`-graph `G` with
`5 ≤ n` and `a < 0`, with equality iff `IsExtremalChemicalDegreeSet G`. -/
theorem mulSecondZagrebChemicalBound_le_genMulSecondZagrebIndex (hn : 5 ≤ Fintype.card V)
    (hconn : G.Connected) (hmax : G.maxDegree ≤ 4) {a : ℝ} (ha : a < 0) :
    mulSecondZagrebChemicalBound (Fintype.card V) #G.edgeFinset a ≤ G.genMulSecondZagrebIndex a ∧
      (G.genMulSecondZagrebIndex a =
          mulSecondZagrebChemicalBound (Fintype.card V) #G.edgeFinset a ↔
        IsExtremalChemicalDegreeSet G) := by
  let f : ℕ → ℝ := fun d ↦ Real.log ((d : ℝ) ^ (a * (d : ℝ)))
  obtain ⟨h1pos, h2pos, hleft, hright⟩ := xi_ineq_mulSecondZagreb_neg ha
  have hdeg : ∀ v : V, 1 ≤ G.degree v := one_le_degree_of_five_le_card G hn hconn
  have hres := chemicalBound_le_vertexDegreeFunctionIndex G hn hconn hmax f
    h1pos h2pos hleft hright
  rw [← G.log_genMulSecondZagrebIndex hdeg a, ← log_mulSecondZagrebChemicalBound_eq] at hres
  exact ge_and_eq_iff_of_le_log (G.genMulSecondZagrebIndex_pos a)
    (mulSecondZagrebChemicalBound_pos _ _ _) hres

/-- Sharp upper bound on `\Pi_{2,a}(G)` for a connected chemical `(n, m)`-graph `G` with
`5 ≤ n` and `0 < a`, with equality iff `IsExtremalChemicalDegreeSet G`. -/
theorem genMulSecondZagrebIndex_le_mulSecondZagrebChemicalBound (hn : 5 ≤ Fintype.card V)
    (hconn : G.Connected) (hmax : G.maxDegree ≤ 4) {a : ℝ} (ha : 0 < a) :
    G.genMulSecondZagrebIndex a ≤ mulSecondZagrebChemicalBound (Fintype.card V) #G.edgeFinset a ∧
      (G.genMulSecondZagrebIndex a =
          mulSecondZagrebChemicalBound (Fintype.card V) #G.edgeFinset a ↔
        IsExtremalChemicalDegreeSet G) := by
  let f : ℕ → ℝ := fun d ↦ Real.log ((d : ℝ) ^ (a * (d : ℝ)))
  obtain ⟨h1neg, h2neg, hleft, hright⟩ := xi_ineq_mulSecondZagreb_pos ha
  have hdeg : ∀ v : V, 1 ≤ G.degree v := one_le_degree_of_five_le_card G hn hconn
  have hres := vertexDegreeFunctionIndex_le_chemicalBound G hn hconn hmax f
    h1neg h2neg hleft hright
  rw [← G.log_genMulSecondZagrebIndex hdeg a, ← log_mulSecondZagrebChemicalBound_eq] at hres
  exact le_and_eq_iff_of_log_le (G.genMulSecondZagrebIndex_pos a)
    (mulSecondZagrebChemicalBound_pos _ _ _) hres

end GraphBounds

end MulSecondZagreb

section ForgottenCoindex

/-- Sharp chemical `(n, m)`-graph upper bound for the forgotten topological coindex
`\overline{F}(G)` (Lanzhou index) when `11 ≤ n`. -/
noncomputable def forgottenChemicalBound (n m : ℕ) : ℝ :=
  let r : ℤ := (2 * (m : ℤ) - (n : ℤ)) % 3
  if r = 1 then 2 * ((m : ℝ) * (5 * (n : ℝ) - 26) - (n : ℝ) * (2 * (n : ℝ) - 11) + 8)
  else if r = 2 then 2 * ((m : ℝ) * (5 * (n : ℝ) - 26) - (n : ℝ) * (2 * (n : ℝ) - 11) + 9)
  else 2 * ((m : ℝ) * (5 * (n : ℝ) - 26) - 2 * (n : ℝ) * ((n : ℝ) - 6))

/-- Definitional unfolding of `forgottenChemicalBound`. -/
theorem forgottenChemicalBound_def (n m : ℕ) :
    forgottenChemicalBound n m =
      if (2 * (m : ℤ) - (n : ℤ)) % 3 = 1 then
        2 * ((m : ℝ) * (5 * (n : ℝ) - 26) - (n : ℝ) * (2 * (n : ℝ) - 11) + 8)
      else if (2 * (m : ℤ) - (n : ℤ)) % 3 = 2 then
        2 * ((m : ℝ) * (5 * (n : ℝ) - 26) - (n : ℝ) * (2 * (n : ℝ) - 11) + 9)
      else 2 * ((m : ℝ) * (5 * (n : ℝ) - 26) - 2 * (n : ℝ) * ((n : ℝ) - 6)) := by rfl

@[simp]
theorem forgottenChemicalBound_of_mod_one {n m : ℕ}
    (hr : (2 * (m : ℤ) - (n : ℤ)) % 3 = 1) :
    forgottenChemicalBound n m =
      2 * ((m : ℝ) * (5 * (n : ℝ) - 26) - (n : ℝ) * (2 * (n : ℝ) - 11) + 8) := by
  simp [forgottenChemicalBound_def, hr]

@[simp]
theorem forgottenChemicalBound_of_mod_two {n m : ℕ}
    (hr : (2 * (m : ℤ) - (n : ℤ)) % 3 = 2) :
    forgottenChemicalBound n m =
      2 * ((m : ℝ) * (5 * (n : ℝ) - 26) - (n : ℝ) * (2 * (n : ℝ) - 11) + 9) := by
  simp [forgottenChemicalBound_def, hr]

@[simp]
theorem forgottenChemicalBound_of_mod_zero {n m : ℕ}
    (hr : (2 * (m : ℤ) - (n : ℤ)) % 3 = 0) :
    forgottenChemicalBound n m =
      2 * ((m : ℝ) * (5 * (n : ℝ) - 26) - 2 * (n : ℝ) * ((n : ℝ) - 6)) := by
  simp [forgottenChemicalBound_def, hr]

private lemma xiOne_forgotten (n : ℕ) :
    xiOne (fun d ↦ ((n : ℝ) - 1 - (d : ℝ)) * (d : ℝ) ^ 2) = -2 * (n : ℝ) + 16 := by
  rw [xiOne_def]
  norm_num
  ring

private lemma xiTwo_forgotten (n : ℕ) :
    xiTwo (fun d ↦ ((n : ℝ) - 1 - (d : ℝ)) * (d : ℝ) ^ 2) = -2 * (n : ℝ) + 18 := by
  rw [xiTwo_def]
  norm_num
  ring

/-- For `11 ≤ n`, the forgotten coindex generator
`f(d) = ((n : ℝ) - 1 - (d : ℝ)) * (d : ℝ) ^ 2` satisfies the upper-bound elimination inequalities
`ξ₁(f) < 0`, `ξ₂(f) < 0`, and `2 ξ₂(f) < ξ₁(f) < ξ₂(f) / 2`. -/
theorem xi_ineq_forgotten {n : ℕ} (hn : 11 ≤ n) :
    let f : ℕ → ℝ := fun d ↦ ((n : ℝ) - 1 - (d : ℝ)) * (d : ℝ) ^ 2
    xiOne f < 0 ∧ xiTwo f < 0 ∧ 2 * xiTwo f < xiOne f ∧ xiOne f < xiTwo f / 2 := by
  intro f
  have hnR : (11 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [xiOne_forgotten]; linarith
  · rw [xiTwo_forgotten]; linarith
  · rw [xiOne_forgotten, xiTwo_forgotten]; linarith
  · rw [xiOne_forgotten, xiTwo_forgotten]; linarith

/-- Bridge equating `chemicalBound n m (fun d ↦ ((n : ℝ) - 1 - (d : ℝ)) * (d : ℝ) ^ 2)` with
`forgottenChemicalBound n m`. -/
theorem chemicalBound_forgotten_eq (n m : ℕ) :
    chemicalBound n m (fun d ↦ ((n : ℝ) - 1 - (d : ℝ)) * (d : ℝ) ^ 2) =
      forgottenChemicalBound n m := by
  set r : ℤ := (2 * (m : ℤ) - (n : ℤ)) % 3
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr with hr | hr | hr
  · rw [chemicalBound_of_mod_zero hr, forgottenChemicalBound_of_mod_zero hr]
    norm_num
    ring
  · rw [chemicalBound_of_mod_one hr, forgottenChemicalBound_of_mod_one hr, xiOne_forgotten]
    norm_num
    ring
  · rw [chemicalBound_of_mod_two hr, forgottenChemicalBound_of_mod_two hr, xiTwo_forgotten]
    norm_num
    ring

section GraphBounds

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Sharp upper bound on `\overline{F}(G)` for a connected chemical `(n, m)`-graph `G` with
`11 ≤ n`, with equality iff `IsExtremalChemicalDegreeSet G`. -/
theorem forgottenCoindex_le_forgottenChemicalBound (hn : 11 ≤ Fintype.card V)
    (hconn : G.Connected) (hmax : G.maxDegree ≤ 4) :
    G.forgottenCoindex ≤ forgottenChemicalBound (Fintype.card V) #G.edgeFinset ∧
      (G.forgottenCoindex = forgottenChemicalBound (Fintype.card V) #G.edgeFinset ↔
        IsExtremalChemicalDegreeSet G) := by
  let f : ℕ → ℝ := fun d ↦ ((Fintype.card V : ℝ) - 1 - (d : ℝ)) * (d : ℝ) ^ 2
  obtain ⟨h1neg, h2neg, hleft, hright⟩ := xi_ineq_forgotten hn
  have hres := vertexDegreeFunctionIndex_le_chemicalBound G (by omega) hconn hmax f
    h1neg h2neg hleft hright
  rw [← G.forgottenCoindex_def, chemicalBound_forgotten_eq] at hres
  exact hres

end GraphBounds

end ForgottenCoindex

end Papers.arxiv_2207_00353
