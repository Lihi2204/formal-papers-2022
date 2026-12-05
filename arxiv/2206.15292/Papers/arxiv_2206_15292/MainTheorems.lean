module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huangjun Zhu, Yunting Li, Tianyi Chen,
   "Efficient Verification of Ground States of Frustration-Free Hamiltonians", arXiv:2206.15292
   (v1), https://arxiv.org/abs/2206.15292, DOI: https://doi.org/10.22331/q-2024-01-10-1221.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_15292.VerificationGap

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Spectral Gap and Sample Complexity Bounds for Matching Protocols

This module formalizes Sections 4.2–4.3
of Zhu, Li, and Chen (`arXiv:2206.15292v1`) under standard Lean axioms: the auxiliary spectral-gap
function `f_m(x)`, matching-cover disjointification, Lemma 4 for the ideal matching protocol,
Theorem 1 and its sample complexity and 2-local simple-graph corollaries, and a genuine-carrier
counterexample to the paper's unguarded `γ ≤ 1` claim at `EVGS.tex:952`.

## Main declarations

- `gapAuxFn`, `gapAuxFn_nonneg`, `gapAuxFn_pos`, `gapAuxFn_lt_one`, `gapAuxFn_mono`,
  `gapAuxFn_concaveOn`, `gapAuxFn_ge_linear_of_le_one`, `gapAuxFn_three_ge_div_six_iff`:
  auxiliary spectral-gap function `f_m(x)`, monotonicity, concavity on `[0, ∞)`, linear lower
  bounds on `[0, 1]`, and the exact `x / 6 ≤ f_3(x)` threshold `x ≤ 6 - 2√6`.
- `two_le_of_nonCommuteIndex_pos`, `exists_disjoint_sub_matchingCover`,
  `idealMatchingProj_le_of_subset`, `idealMatchingVerificationOp_le_of_subset`:
  matching-cover cardinality lower bound and disjointification monotonicity.
- `idealMatchingVerificationOp_spectralGap_ge_of_pairwiseDisjoint`,
  `idealMatchingVerificationOp_spectralGap_ge`,
  `idealMatchingVerificationOp_spectralGap_ge_div_six`: Lemma 4 for the ideal matching protocol.
- `matchingVerificationOp_spectralGap_ge`, `matchingVerificationOp_spectralGap_ge_div_six`,
  `matchingVerificationOp_minSampleCount_le`: Theorem 1 spectral-gap and sample-complexity bounds.
- `exists_highGap_frustrationFree_counterexample`: finite-dimensional frustration-free
  counterexample on `K_{1, 8}` with `g = 1`, `γ > 6`, violating `γ ≤ 1` and the unguarded
  `γ / (6 m g²)` linearization.
- `nonCommuteIndex_le_two_mul_maxDegree_sub_two`,
  `matchingVerificationOp_spectralGap_twoLocal_ge`,
  `matchingVerificationOp_spectralGap_twoLocal_vizing_ge`,
  `exists_optimal_matchingVerificationOp_spectralGap_twoLocal_vizing_ge`: 2-local simple-graph
  corollaries.

## Source correspondence

- `\label{eq:fx}` (`EVGS.tex`): `gapAuxFn`.
- `\label{lem:SpectralGap}`, `\label{eq:SpectralGapId}`:
  `idealMatchingVerificationOp_spectralGap_ge`,
  `idealMatchingVerificationOp_spectralGap_ge_div_six`.
- `\label{thm:SpectralGap}`, `\label{eq:TestNumUB}`:
  `matchingVerificationOp_spectralGap_ge`, `matchingVerificationOp_spectralGap_ge_div_six`,
  `matchingVerificationOp_minSampleCount_le`.
- `\label{eq:SpectralGapMat2local}`: `nonCommuteIndex_le_two_mul_maxDegree_sub_two`,
  `matchingVerificationOp_spectralGap_twoLocal_ge`,
  `matchingVerificationOp_spectralGap_twoLocal_vizing_ge`,
  `exists_optimal_matchingVerificationOp_spectralGap_twoLocal_vizing_ge`.

## Formalization Notes

In the proof of Lemma 4 (`EVGS.tex:952` of `arXiv:2206.15292v1`), the paper asserts unconditionally
that `γ ≤ 1` for a frustration-free projector Hamiltonian `H = ∑_{e ∈ E} P_e`, and uses this to
deduce `γ / g² ≤ 1` and `f_m(γ / g²) / m > γ / (6 m g²)`. Because `H` is a sum of unnormalized
orthogonal projectors, `γ` can exceed `1` (up to `|E|`). On `K_{1, 8}` with `H = ℂ³`,
`exists_highGap_frustrationFree_counterexample` exhibits a frustration-free Hamiltonian with
`g = 1`, `γ > 6`, and a matching cover of size `m = 8` for which both `(1 / m) f_m(γ / (s² g²))`
and `(1 / m) f_m(γ / g²)` are strictly smaller than `γ / (6 m g²)`. The linearized `γ / (6 m g²)`
bounds hold conditionally under `γ ≤ g²` (`idealMatchingVerificationOp_spectralGap_ge_div_six`,
`matchingVerificationOp_spectralGap_ge_div_six`, `matchingVerificationOp_minSampleCount_le`), and
the 2-local bound (`matchingVerificationOp_spectralGap_twoLocal_ge`) holds under `γ ≤ (2 Δ - 2)²`.
-/

public section

open scoped Finset Hypergraph

namespace Papers.arxiv_2206_15292

section GapAuxFn

/-- Auxiliary spectral-gap function `f_m(x)` from Eq. `\label{eq:fx}`. -/
noncomputable def gapAuxFn (m : ℕ) (x : ℝ) : ℝ :=
  if m = 2 then (Real.sqrt (1 + x) - 1) / Real.sqrt (1 + x)
  else (Real.sqrt (1 + x) - 1) / (Real.sqrt (1 + x) + 1)

/-- Definitional unfolding of `gapAuxFn`. -/
lemma gapAuxFn_def (m : ℕ) (x : ℝ) :
    gapAuxFn m x =
      if m = 2 then (Real.sqrt (1 + x) - 1) / Real.sqrt (1 + x)
      else (Real.sqrt (1 + x) - 1) / (Real.sqrt (1 + x) + 1) := by
  rfl

/-- Evaluation of `gapAuxFn` at `m = 2`. -/
@[simp]
theorem gapAuxFn_two (x : ℝ) :
    gapAuxFn 2 x = (Real.sqrt (1 + x) - 1) / Real.sqrt (1 + x) := by
  rw [gapAuxFn_def]; simp

/-- Evaluation of `gapAuxFn` when `m ≠ 2`. -/
theorem gapAuxFn_of_ne_two {m : ℕ} (hm : m ≠ 2) (x : ℝ) :
    gapAuxFn m x = (Real.sqrt (1 + x) - 1) / (Real.sqrt (1 + x) + 1) := by
  rw [gapAuxFn_def]; simp [hm]

/-- Evaluation of `gapAuxFn` for `3 ≤ m`. -/
theorem gapAuxFn_of_ge_three {m : ℕ} (hm : 3 ≤ m) (x : ℝ) :
    gapAuxFn m x = (Real.sqrt (1 + x) - 1) / (Real.sqrt (1 + x) + 1) :=
  gapAuxFn_of_ne_two (by omega) x

/-- At `x = 0`, `gapAuxFn m 0 = 0`. -/
@[simp]
theorem gapAuxFn_zero (m : ℕ) : gapAuxFn m 0 = 0 := by
  rw [gapAuxFn_def]; split_ifs <;> norm_num

private lemma one_le_sqrt_one_add {x : ℝ} (hx : 0 ≤ x) : 1 ≤ Real.sqrt (1 + x) := by
  simpa using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ 1 + x)

private lemma one_lt_sqrt_one_add {x : ℝ} (hx : 0 < x) : 1 < Real.sqrt (1 + x) := by
  simpa using Real.sqrt_lt_sqrt zero_le_one (by linarith : (1 : ℝ) < 1 + x)

/-- For `0 ≤ x`, `0 ≤ gapAuxFn m x`. -/
theorem gapAuxFn_nonneg {m : ℕ} {x : ℝ} (hx : 0 ≤ x) : 0 ≤ gapAuxFn m x := by
  have h1 := one_le_sqrt_one_add hx
  rw [gapAuxFn_def]; split_ifs <;> exact div_nonneg (sub_nonneg.mpr h1) (by linarith)

/-- For `0 < x`, `0 < gapAuxFn m x`. -/
theorem gapAuxFn_pos {m : ℕ} {x : ℝ} (hx : 0 < x) : 0 < gapAuxFn m x := by
  have h1 := one_lt_sqrt_one_add hx
  rw [gapAuxFn_def]; split_ifs <;> exact div_pos (sub_pos.mpr h1) (by linarith)

/-- For `0 ≤ x`, `gapAuxFn m x < 1`. -/
theorem gapAuxFn_lt_one {m : ℕ} {x : ℝ} (hx : 0 ≤ x) : gapAuxFn m x < 1 := by
  have h1 := one_le_sqrt_one_add hx
  rw [gapAuxFn_def]; split_ifs <;> rw [div_lt_one (by linarith)] <;> linarith

/-- Monotonicity of `gapAuxFn m` on `[0, ∞)`. -/
theorem gapAuxFn_mono {m : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    gapAuxFn m x ≤ gapAuxFn m y := by
  have h1x := one_le_sqrt_one_add hx
  have h1y := one_le_sqrt_one_add (hx.trans hxy)
  have hsq : Real.sqrt (1 + x) ≤ Real.sqrt (1 + y) := Real.sqrt_le_sqrt (by linarith)
  rw [gapAuxFn_def, gapAuxFn_def]
  split_ifs <;> rw [div_le_div_iff₀ (by linarith) (by linarith)] <;> nlinarith

private lemma concave_frac_aux {a b p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (hpq : a * p + b * q ≠ 0) :
    a / p + b / q - (a + b) ^ 2 / (a * p + b * q) =
      a * b * (p - q) ^ 2 / (p * q * (a * p + b * q)) := by
  field_simp [hp, hq, hpq]; ring

/-- Concavity of `gapAuxFn m` on `[0, ∞)`. -/
theorem gapAuxFn_concaveOn (m : ℕ) : ConcaveOn ℝ (Set.Ici 0) (gapAuxFn m) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_Ici, smul_eq_mul] at hx hy ⊢
  set u := Real.sqrt (1 + x)
  set v := Real.sqrt (1 + y)
  set s := Real.sqrt (1 + (a * x + b * y))
  have hu := one_le_sqrt_one_add hx
  have hv := one_le_sqrt_one_add hy
  have hu_sq : u ^ 2 = 1 + x := Real.sq_sqrt (by linarith)
  have hv_sq : v ^ 2 = 1 + y := Real.sq_sqrt (by linarith)
  have hxy_nn : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hs_sq : s ^ 2 = 1 + (a * x + b * y) := Real.sq_sqrt (by linarith)
  have hw_nn : 0 ≤ a * u + b * v := by positivity
  have hw_le_s : a * u + b * v ≤ s := by
    have hs2_eq : s ^ 2 = (a + b) * (a * u ^ 2 + b * v ^ 2) := by
      calc s ^ 2 = 1 + (a * x + b * y) := hs_sq
        _ = (a + b) + (a * (u ^ 2 - 1) + b * (v ^ 2 - 1)) := by rw [hab, hu_sq, hv_sq]; ring
        _ = a * u ^ 2 + b * v ^ 2 := by ring
        _ = (a + b) * (a * u ^ 2 + b * v ^ 2) := by rw [hab, one_mul]
    have hsq_le : (a * u + b * v) ^ 2 ≤ s ^ 2 := by
      have : 0 ≤ a * b * (u - v) ^ 2 := by positivity
      linarith [show s ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 by rw [hs2_eq]; ring]
    exact (sq_le_sq₀ hw_nn (Real.sqrt_nonneg _)).mp hsq_le
  have hw1 : 1 ≤ a * u + b * v := by nlinarith
  have hs1 : 1 ≤ s := hw1.trans hw_le_s
  by_cases hm : m = 2
  · simp only [gapAuxFn_def, hm, ↓reduceIte]
    have hmono : (a * u + b * v - 1) / (a * u + b * v) ≤ (s - 1) / s := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have hid := concave_frac_aux (a := a) (b := b) (by linarith : u ≠ 0) (by linarith : v ≠ 0)
      (by linarith : a * u + b * v ≠ 0)
    rw [hab, one_pow] at hid
    have hpos : 0 ≤ a * b * (u - v) ^ 2 / (u * v * (a * u + b * v)) := by positivity
    have h1 : (a * u + b * v - 1) / (a * u + b * v) = 1 - 1 / (a * u + b * v) := by
      field_simp [show a * u + b * v ≠ 0 by linarith]
    have h2 : (u - 1) / u = 1 - 1 / u := by field_simp [show u ≠ 0 by linarith]
    have h3 : (v - 1) / v = 1 - 1 / v := by field_simp [show v ≠ 0 by linarith]
    change a * ((u - 1) / u) + b * ((v - 1) / v) ≤ (s - 1) / s
    refine le_trans ?_ hmono
    rw [h1, h2, h3]
    linarith [show a * (1 - 1 / u) + b * (1 - 1 / v) = (a + b) - (a / u + b / v) by ring]
  · simp only [gapAuxFn_def, hm, ↓reduceIte]
    have hmono : (a * u + b * v - 1) / (a * u + b * v + 1) ≤ (s - 1) / (s + 1) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have hden_ne : a * (u + 1) + b * (v + 1) ≠ 0 := by nlinarith
    have hid := concave_frac_aux (a := a) (b := b) (by linarith : u + 1 ≠ 0)
      (by linarith : v + 1 ≠ 0) hden_ne
    have hcomb : a * (u + 1) + b * (v + 1) = a * u + b * v + 1 := by linear_combination hab
    rw [hab, one_pow, hcomb] at hid
    have hpos : 0 ≤ a * b * (u + 1 - (v + 1)) ^ 2 /
        ((u + 1) * (v + 1) * (a * u + b * v + 1)) := by positivity
    have h1 : (a * u + b * v - 1) / (a * u + b * v + 1) = 1 - 2 / (a * u + b * v + 1) := by
      field_simp [show a * u + b * v + 1 ≠ 0 by linarith]; ring
    have h2 : (u - 1) / (u + 1) = 1 - 2 / (u + 1) := by
      field_simp [show u + 1 ≠ 0 by linarith]; ring
    have h3 : (v - 1) / (v + 1) = 1 - 2 / (v + 1) := by
      field_simp [show v + 1 ≠ 0 by linarith]; ring
    change a * ((u - 1) / (u + 1)) + b * ((v - 1) / (v + 1)) ≤ (s - 1) / (s + 1)
    refine le_trans ?_ hmono
    rw [h1, h2, h3]
    linarith [show a * (1 - 2 / (u + 1)) + b * (1 - 2 / (v + 1)) =
        (a + b) - 2 * (a / (u + 1) + b / (v + 1)) by ring,
      show 2 / (a * u + b * v + 1) = 2 * (1 / (a * u + b * v + 1)) by ring]

/-- Representation of `gapAuxFn 2 x` in terms of `1 / Real.sqrt (1 + x)`. -/
theorem gapAuxFn_two_eq_sub_inv_sqrt {x : ℝ} (hx : 0 ≤ x) :
    gapAuxFn 2 x = 1 - 1 / Real.sqrt (1 + x) := by
  have hpos : 0 < Real.sqrt (1 + x) := by linarith [one_le_sqrt_one_add hx]
  rw [gapAuxFn_two]; field_simp [hpos.ne']

/-- Representation of `gapAuxFn m x` (`3 ≤ m`) in terms of `1 / Real.sqrt (1 + x)`. -/
theorem gapAuxFn_ge_three_eq_div_inv_sqrt {m : ℕ} (hm : 3 ≤ m) {x : ℝ} (hx : 0 ≤ x) :
    gapAuxFn m x = (1 - 1 / Real.sqrt (1 + x)) / (1 + 1 / Real.sqrt (1 + x)) := by
  have hpos : 0 < Real.sqrt (1 + x) := by linarith [one_le_sqrt_one_add hx]
  rw [gapAuxFn_of_ge_three hm]; field_simp [hpos.ne']

private lemma gapAuxFn_two_ge_ne_two {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt (1 + x) - 1) / (Real.sqrt (1 + x) + 1) ≤ gapAuxFn 2 x := by
  have h1 := one_le_sqrt_one_add hx
  rw [gapAuxFn_two, div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

private lemma three_sub_two_sqrt_two_gt_div_six : (1 / 6 : ℝ) < 3 - 2 * Real.sqrt 2 := by
  have hsq : (2 * Real.sqrt 2) ^ 2 < (17 / 6 : ℝ) ^ 2 := by
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  linarith [(sq_lt_sq₀ (by positivity) (by norm_num)).mp hsq]

/-- Sharp linear lower bound `(3 - 2√2) x ≤ gapAuxFn m x` and `x / 6 ≤ gapAuxFn m x` on
`0 ≤ x ≤ 1`. -/
theorem gapAuxFn_ge_linear_of_le_one {m : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (3 - 2 * Real.sqrt 2) * x ≤ gapAuxFn m x ∧ x / 6 ≤ gapAuxFn m x := by
  set u := Real.sqrt (1 + x)
  have hu1 := one_le_sqrt_one_add hx0
  have hu2 : u ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by linarith)
  have hu_sq : u ^ 2 = 1 + x := Real.sq_sqrt (by linarith)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnum : (u - 1) / (u + 1) = x / (u + 1) ^ 2 := by
    field_simp [show u + 1 ≠ 0 by linarith]; nlinarith
  have hden : (u + 1) ^ 2 ≤ (Real.sqrt 2 + 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hinv_den : 1 / (Real.sqrt 2 + 1) ^ 2 = 3 - 2 * Real.sqrt 2 := by
    field_simp [show (Real.sqrt 2 + 1) ^ 2 ≠ 0 by positivity]; nlinarith [hs2_sq]
  have hlin : (3 - 2 * Real.sqrt 2) * x ≤ (u - 1) / (u + 1) := by
    rw [hnum, ← hinv_den, mul_comm, ← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_left hx0 (by positivity) hden
  have haux : (3 - 2 * Real.sqrt 2) * x ≤ gapAuxFn m x := by
    rw [gapAuxFn_def]; split_ifs
    · exact hlin.trans (by simpa [gapAuxFn_two] using gapAuxFn_two_ge_ne_two hx0)
    · exact hlin
  exact ⟨haux, (by nlinarith [three_sub_two_sqrt_two_gt_div_six] :
    x / 6 ≤ (3 - 2 * Real.sqrt 2) * x).trans haux⟩

/-- Strict linear bound `x / 6 < gapAuxFn m x` for `0 < x ≤ 1`. -/
theorem gapAuxFn_gt_div_six_of_pos_of_le_one {m : ℕ} {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    x / 6 < gapAuxFn m x := by
  have h1 := (gapAuxFn_ge_linear_of_le_one (m := m) hx0.le hx1).1
  exact (by nlinarith [three_sub_two_sqrt_two_gt_div_six] :
    x / 6 < (3 - 2 * Real.sqrt 2) * x).trans_le h1

/-- Exact characterization of `x / 6 ≤ gapAuxFn 3 x` for `0 < x`: `x ≤ 6 - 2√6`. -/
theorem gapAuxFn_three_ge_div_six_iff {x : ℝ} (hx : 0 < x) :
    x / 6 ≤ gapAuxFn 3 x ↔ x ≤ 6 - 2 * Real.sqrt 6 := by
  set u := Real.sqrt (1 + x)
  have hu1 := one_lt_sqrt_one_add hx
  have hu_sq : u ^ 2 = 1 + x := Real.sq_sqrt (by linarith)
  have hs6_sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs6_gt1 : 1 < Real.sqrt 6 := by
    simpa using Real.sqrt_lt_sqrt zero_le_one (by norm_num : (1 : ℝ) < 6)
  have hfn : gapAuxFn 3 x = x / (u + 1) ^ 2 := by
    rw [gapAuxFn_of_ge_three (le_refl 3)]; field_simp [show u + 1 ≠ 0 by linarith]; nlinarith
  rw [hfn]
  constructor
  · intro hle
    have hmul : (u + 1) ^ 2 ≤ 6 := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)] at hle; nlinarith
    have hu_le : u + 1 ≤ Real.sqrt 6 :=
      (sq_le_sq₀ (by linarith) (Real.sqrt_nonneg 6)).mp (by linarith)
    have hsq : u ^ 2 ≤ (Real.sqrt 6 - 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith
  · intro hx_le
    have hu_le' : u ≤ Real.sqrt 6 - 1 :=
      (sq_le_sq₀ (by linarith) (by linarith)).mp (by nlinarith : u ^ 2 ≤ (Real.sqrt 6 - 1) ^ 2)
    have hden : (u + 1) ^ 2 ≤ 6 := by
      linarith [pow_le_pow_left₀ (by linarith) (by linarith : u + 1 ≤ Real.sqrt 6) 2]
    exact div_le_div_of_nonneg_left hx.le (by positivity) hden

end GapAuxFn

section Disjointification

variable {V : Type*}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma exists_nonCommute_of_nonCommuteIndex_pos [CompleteSpace H] {ι : Type*} [Fintype ι]
    (ham : FrustrationFreeHam ι H) (hg : 1 ≤ ham.nonCommuteIndex) :
    ∃ k j : ι, j ≠ k ∧ ham.proj j * ham.proj k ≠ ham.proj k * ham.proj j := by
  classical
  by_contra hall; push Not at hall
  have hg0 : ham.nonCommuteIndex ≤ 0 := by
    change (Finset.univ.sup fun k : ι ↦
      #{j ∈ (Finset.univ : Finset ι) |
        j ≠ k ∧ ham.proj j * ham.proj k ≠ ham.proj k * ham.proj j}) ≤ 0
    refine Finset.sup_le fun k _ ↦ ?_
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ ⟨hjk, hnc⟩; exact hnc (hall k j hjk)
  omega

private lemma nonCommuteIndex_le_of_forall_card_le [CompleteSpace H] {ι : Type*} [Fintype ι]
    (ham : FrustrationFreeHam ι H) {n : ℕ}
    (h : ∀ k : ι, ∃ S : Finset ι, #S ≤ n ∧
      ∀ j : ι, j ≠ k → ham.proj j * ham.proj k ≠ ham.proj k * ham.proj j → j ∈ S) :
    ham.nonCommuteIndex ≤ n := by
  classical
  change (Finset.univ.sup fun k : ι ↦
    #{j ∈ (Finset.univ : Finset ι) |
      j ≠ k ∧ ham.proj j * ham.proj k ≠ ham.proj k * ham.proj j}) ≤ n
  refine Finset.sup_le fun k _ ↦ ?_
  obtain ⟨S, hSn, hS⟩ := h k
  exact (Finset.card_le_card fun j hj ↦ by
    obtain ⟨_, hjk, hnc⟩ := Finset.mem_filter.mp hj
    exact hS j hjk hnc).trans hSn

private lemma card_le_nonCommuteIndex [CompleteSpace H] {ι : Type*} [Fintype ι]
    (ham : FrustrationFreeHam ι H) (k : ι) (S : Finset ι)
    (hS : ∀ j ∈ S, j ≠ k ∧ ham.proj j * ham.proj k ≠ ham.proj k * ham.proj j) :
    #S ≤ ham.nonCommuteIndex := by
  classical
  change #S ≤ Finset.univ.sup fun k : ι ↦
    #{j ∈ (Finset.univ : Finset ι) |
      j ≠ k ∧ ham.proj j * ham.proj k ≠ ham.proj k * ham.proj j}
  exact (Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hS j hj⟩).trans
    (Finset.le_sup (Finset.mem_univ k)
      (f := fun k : ι ↦ #{j ∈ (Finset.univ : Finset ι) |
        j ≠ k ∧ ham.proj j * ham.proj k ≠ ham.proj k * ham.proj j}))

/-- If disjoint hyperedges commute and `1 ≤ ham.nonCommuteIndex`, every matching cover of `G` has
size at least `2`. -/
theorem two_le_of_nonCommuteIndex_pos [CompleteSpace H] (G : Hypergraph V) [Fintype E(G)]
    {ham : FrustrationFreeHam E(G) H}
    (hcomm : ∀ ⦃e₁ e₂ : E(G)⦄, Disjoint e₁.1 e₂.1 → Commute (ham.proj e₁) (ham.proj e₂))
    {m : ℕ} {M : Fin m → Set (Set V)} (hM : IsHypergraphMatchingCover G m M)
    (hg : 1 ≤ ham.nonCommuteIndex) : 2 ≤ m := by
  obtain ⟨k, j, hjk, hnc⟩ := exists_nonCommute_of_nonCommuteIndex_pos ham hg
  have hndisj : ¬ Disjoint j.1 k.1 := fun hd ↦ hnc (hcomm hd).eq
  obtain ⟨lj, hlj⟩ := Set.mem_iUnion.mp (by rw [hM.2]; exact j.2)
  obtain ⟨lk, hlk⟩ := Set.mem_iUnion.mp (by rw [hM.2]; exact k.2)
  have hne_l : lj ≠ lk := fun h ↦
    hndisj ((hM.1 lj).2 hlj (h ▸ hlk) (Subtype.coe_ne_coe.mpr hjk))
  have hval_ne : lj.val ≠ lk.val := Fin.val_ne_of_ne hne_l
  omega

/-- Disjointification of an arbitrary matching cover `M` into a pairwise-disjoint sub-matching
cover `M'` with `M' l ⊆ M l`. -/
theorem exists_disjoint_sub_matchingCover (G : Hypergraph V) {m : ℕ} {M : Fin m → Set (Set V)}
    (hM : IsHypergraphMatchingCover G m M) :
    ∃ M' : Fin m → Set (Set V),
      (∀ l, M' l ⊆ M l) ∧
      IsHypergraphMatchingCover G m M' ∧
      Pairwise fun l₁ l₂ ↦ Disjoint (M' l₁) (M' l₂) := by
  classical
  let M' : Fin m → Set (Set V) := fun l ↦ {e ∈ M l | ∀ k : Fin m, k < l → e ∉ M k}
  refine ⟨M', fun l _ he ↦ he.1, ⟨fun l ↦ ⟨fun e he ↦ (hM.1 l).1 he.1,
    (hM.1 l).2.subset fun _ he ↦ he.1⟩, ?_⟩, ?_⟩
  · ext e; simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨l, hl⟩; exact hM.2 ▸ Set.mem_iUnion.mpr ⟨l, hl.1⟩
    · intro he
      obtain ⟨l, hl⟩ := Set.mem_iUnion.mp (by rw [hM.2]; exact he)
      let S : Finset (Fin m) := Finset.univ.filter fun l : Fin m ↦ e ∈ M l
      have hS_ne : S.Nonempty := ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩⟩
      refine ⟨S.min' hS_ne, (Finset.mem_filter.mp (S.min'_mem hS_ne)).2, fun k hk hmk ↦ ?_⟩
      exact absurd (S.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hmk⟩))
        (not_le_of_gt hk)
  · intro l₁ l₂ hne; rw [Set.disjoint_left]; intro e he₁ he₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact he₂.2 l₁ hlt he₁.1
    · exact he₁.2 l₂ hgt he₂.1

private lemma commute_one_sub_prodListOp [CompleteSpace H] {G : Hypergraph V} [Fintype E(G)]
    (ham : FrustrationFreeHam E(G) H) (a : E(G)) (bs : List E(G))
    (h : ∀ b ∈ bs, Commute (ham.proj a) (ham.proj b)) :
    Commute (1 - ham.proj a) (prodListOp (bs.map fun e ↦ 1 - ham.proj e)) := by
  induction bs with
  | nil => exact Commute.one_right _
  | cons b bs ih =>
    rw [List.map_cons, prodListOp_cons]
    have h1 : Commute (1 - ham.proj a) (1 - ham.proj b) :=
      (Commute.one_left _).sub_left ((Commute.one_right _).sub_right (h b (by simp)))
    exact h1.mul_right (ih fun e he ↦ h e (List.mem_cons_of_mem b he))

private lemma isOrthProj_prodListOp_one_sub [CompleteSpace H] {G : Hypergraph V} [Fintype E(G)]
    (ham : FrustrationFreeHam E(G) H)
    (hcomm : ∀ ⦃e₁ e₂ : E(G)⦄, Disjoint e₁.1 e₂.1 → Commute (ham.proj e₁) (ham.proj e₂))
    {M : Set (Set V)} (hM : IsHypergraphMatching G M) (es : List E(G))
    (hes : ∀ e ∈ es, e.1 ∈ M) :
    IsOrthProj (prodListOp (es.map fun e ↦ 1 - ham.proj e)) := by
  induction es with
  | nil => exact isOrthProj_one
  | cons a as ih =>
    rw [List.map_cons, prodListOp_cons]
    have ha : a.1 ∈ M := hes a (by simp)
    have has : ∀ e ∈ as, e.1 ∈ M := fun e he ↦ hes e (List.mem_cons_of_mem a he)
    refine (ham.isOrthProj_proj a).one_sub.mul_of_commute (ih has)
      (commute_one_sub_prodListOp ham a as fun b hb ↦ ?_)
    by_cases hab : a = b
    · subst hab; exact Commute.refl _
    · exact hcomm (hM.2 ha (has b hb) (Subtype.coe_ne_coe.mpr hab))

private lemma commute_idealMatchingProj_sdiff [CompleteSpace H] {G : Hypergraph V} [Fintype E(G)]
    (ham : FrustrationFreeHam E(G) H)
    (hcomm : ∀ ⦃e₁ e₂ : E(G)⦄, Disjoint e₁.1 e₂.1 → Commute (ham.proj e₁) (ham.proj e₂))
    {M M' : Set (Set V)} (hM : IsHypergraphMatching G M) (hsub : M' ⊆ M) :
    Commute (idealMatchingProj G ham M') (idealMatchingProj G ham (M \ M')) := by
  rw [idealMatchingProj_def, matchingTestOp_def, idealMatchingProj_def, matchingTestOp_def]
  have hgen : ∀ (as bs : List E(G)), (∀ a ∈ as, a.1 ∈ M') → (∀ b ∈ bs, b.1 ∈ M \ M') →
      Commute (prodListOp (as.map fun e ↦ 1 - ham.proj e))
        (prodListOp (bs.map fun e ↦ 1 - ham.proj e)) := by
    intro as bs has hbs
    induction as with
    | nil => exact Commute.one_left _
    | cons a as iha =>
      rw [List.map_cons, prodListOp_cons]
      have haM' : a.1 ∈ M' := has a (by simp)
      refine (commute_one_sub_prodListOp ham a bs fun b hb ↦ ?_).mul_left
        (iha fun e he ↦ has e (List.mem_cons_of_mem a he))
      have hb' : b.1 ∈ M \ M' := hbs b hb
      exact hcomm (hM.2 (hsub haM') hb'.1 fun h ↦ hb'.2 (h ▸ haM'))
  exact hgen _ _ (fun e he ↦ (mem_edgeFinsetOfSet G M' e).mp (Finset.mem_toList.mp he))
    (fun e he ↦ (mem_edgeFinsetOfSet G (M \ M') e).mp (Finset.mem_toList.mp he))

/-- Monotonicity of ideal matching projectors under subset inclusion: if `M' ⊆ M`, then
`Π_M ≤ Π_{M'}`. -/
theorem idealMatchingProj_le_of_subset [CompleteSpace H] (G : Hypergraph V) [Fintype E(G)]
    (ham : FrustrationFreeHam E(G) H)
    (hcomm : ∀ ⦃e₁ e₂ : E(G)⦄, Disjoint e₁.1 e₂.1 → Commute (ham.proj e₁) (ham.proj e₂))
    {M M' : Set (Set V)} (hM : IsHypergraphMatching G M) (hsub : M' ⊆ M) :
    loewnerLE (idealMatchingProj G ham M) (idealMatchingProj G ham M') := by
  have hM' : IsHypergraphMatching G M' := ⟨hsub.trans hM.1, hM.2.subset hsub⟩
  have hMd : IsHypergraphMatching G (M \ M') :=
    ⟨Set.sdiff_subset.trans hM.1, hM.2.subset Set.sdiff_subset⟩
  let S₁ := edgeFinsetOfSet G M'
  let S₂ := edgeFinsetOfSet G (M \ M')
  have hnd : (S₁.toList ++ S₂.toList).Nodup := by
    rw [List.nodup_append]
    refine ⟨Finset.nodup_toList _, Finset.nodup_toList _, fun a ha b hb hab ↦ ?_⟩
    subst hab
    exact ((mem_edgeFinsetOfSet G (M \ M') a).mp (Finset.mem_toList.mp hb)).2
      ((mem_edgeFinsetOfSet G M' a).mp (Finset.mem_toList.mp ha))
  have hmem : ∀ e : E(G), e ∈ S₁.toList ++ S₂.toList ↔ e.1 ∈ M := fun e ↦ by
    simp only [List.mem_append, Finset.mem_toList, mem_edgeFinsetOfSet, S₁, S₂]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ hsub h1) (fun h2 ↦ h2.1),
      fun he ↦ by by_cases h' : e.1 ∈ M' <;> [exact Or.inl h'; exact Or.inr ⟨he, h'⟩]⟩
  have hsplit : idealMatchingProj G ham M =
      idealMatchingProj G ham M' * idealMatchingProj G ham (M \ M') := by
    rw [idealMatchingProj_eq_prodListOp G hcomm hM hnd hmem, List.map_append, prodListOp_append,
      idealMatchingProj_def, matchingTestOp_def, idealMatchingProj_def, matchingTestOp_def]
  have hP1 : IsOrthProj (idealMatchingProj G ham M') := by
    rw [idealMatchingProj_def, matchingTestOp_def]
    exact isOrthProj_prodListOp_one_sub ham hcomm hM' _ fun e he ↦
      (mem_edgeFinsetOfSet G M' e).mp (Finset.mem_toList.mp he)
  have hP2 : IsOrthProj (idealMatchingProj G ham (M \ M')) := by
    rw [idealMatchingProj_def, matchingTestOp_def]
    exact isOrthProj_prodListOp_one_sub ham hcomm hMd _ fun e he ↦
      (mem_edgeFinsetOfSet G (M \ M') e).mp (Finset.mem_toList.mp he)
  have hPdiff : IsOrthProj (idealMatchingProj G ham M' - idealMatchingProj G ham M) := by
    rw [show idealMatchingProj G ham M' - idealMatchingProj G ham M =
        idealMatchingProj G ham M' * (1 - idealMatchingProj G ham (M \ M')) by
      rw [hsplit, mul_sub, mul_one]]
    exact hP1.mul_of_commute hP2.one_sub
      ((Commute.one_right _).sub_right (commute_idealMatchingProj_sdiff ham hcomm hM hsub))
  rw [loewnerLE_def]; intro v
  simpa [loewnerLE_def] using hPdiff.loewnerLE_zero_and_one.1 v

/-- Operator Loewner monotonicity and spectral-gap monotonicity under matching-cover refinement. -/
theorem idealMatchingVerificationOp_le_of_subset [CompleteSpace H] [FiniteDimensional ℂ H]
    (G : Hypergraph V) [Fintype E(G)] (ham : FrustrationFreeHam E(G) H)
    (hcomm : ∀ ⦃e₁ e₂ : E(G)⦄, Disjoint e₁.1 e₂.1 → Commute (ham.proj e₁) (ham.proj e₂))
    {m : ℕ} {M M' : Fin m → Set (Set V)}
    (hM : ∀ l, IsHypergraphMatching G (M l)) (hsub : ∀ l, M' l ⊆ M l) :
    loewnerLE (idealMatchingVerificationOp G ham M) (idealMatchingVerificationOp G ham M') ∧
      subspaceSpectralGap ham.groundProjector (idealMatchingVerificationOp G ham M') ≤
        subspaceSpectralGap ham.groundProjector (idealMatchingVerificationOp G ham M) := by
  have hlo : loewnerLE (idealMatchingVerificationOp G ham M)
      (idealMatchingVerificationOp G ham M') := by
    rw [idealMatchingVerificationOp_def, uniformMatchingVerificationOp_def,
      matchingVerificationOp_def, verificationOp_def, idealMatchingVerificationOp_def,
      uniformMatchingVerificationOp_def, matchingVerificationOp_def, verificationOp_def]
    intro x
    have hdiff :
        (∑ l : Fin m, ((1 / (m : ℝ) : ℝ) : ℂ) • matchingTestOp G (fun e ↦ 1 - ham.proj e) (M' l)) -
          ∑ l : Fin m, ((1 / (m : ℝ) : ℝ) : ℂ) • matchingTestOp G (fun e ↦ 1 - ham.proj e) (M l) =
          ∑ l : Fin m, ((1 / (m : ℝ) : ℝ) : ℂ) •
            (idealMatchingProj G ham (M' l) - idealMatchingProj G ham (M l)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← smul_sub, idealMatchingProj_def, idealMatchingProj_def]
    rw [hdiff]
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, inner_sum, inner_smul_right,
      Complex.re_sum, Complex.re_ofReal_mul]
    refine Finset.sum_nonneg fun l _ ↦ mul_nonneg (by positivity) ?_
    simpa using idealMatchingProj_le_of_subset G ham hcomm (hM l) (hsub l) x
  refine ⟨hlo, ?_⟩
  by_cases hm : 1 ≤ m
  · have hΩ₁ : IsSubspaceTest ham.groundProjector (idealMatchingVerificationOp G ham M) := by
      rw [idealMatchingVerificationOp_def]
      exact isSubspaceTest_uniformMatchingVerificationOp G
        (isLocalBondProtocol_ideal G ham hcomm) hm hM
    exact (subspaceSpectralGap_anti_of_loewnerLE (isOrthProj_starProjection ham.groundSpace)
      hΩ₁ hlo).2
  · have hm0 : m = 0 := by omega
    subst hm0
    have heq : idealMatchingVerificationOp G ham M' = idealMatchingVerificationOp G ham M := by
      rw [idealMatchingVerificationOp_def, uniformMatchingVerificationOp_def,
        matchingVerificationOp_def, verificationOp_def, idealMatchingVerificationOp_def,
        uniformMatchingVerificationOp_def, matchingVerificationOp_def, verificationOp_def]
      simp
    rw [heq]

end Disjointification

section Lemma4AndTheorem1

variable {V : Type*}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]

private lemma inv_add_one_div_one_sub_mono {a b : ℝ} (ha : -1 < a) (hab : a ≤ b) :
    (1 - b) / (1 + b) ≤ (1 - a) / (1 + a) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

/-- Lemma 4 (`\label{lem:SpectralGap}`, Eq. `\label{eq:SpectralGapId}`) for a pairwise-disjoint
matching cover. -/
theorem idealMatchingVerificationOp_spectralGap_ge_of_pairwiseDisjoint
    (G : Hypergraph V) [Fintype E(G)] (ham : FrustrationFreeHam E(G) H)
    (hcomm : ∀ ⦃e₁ e₂ : E(G)⦄, Disjoint e₁.1 e₂.1 → Commute (ham.proj e₁) (ham.proj e₂))
    {m : ℕ} {M : Fin m → Set (Set V)} (hM : IsHypergraphMatchingCover G m M)
    (hdisj : Pairwise fun l₁ l₂ ↦ Disjoint (M l₁) (M l₂))
    (hne : ham.groundProjector ≠ 1) (hg : 1 ≤ ham.nonCommuteIndex) :
    let γ := ham.spectralGap
    let s := maxPairwiseNonUnitSingular ham.proj
    let g := (ham.nonCommuteIndex : ℝ)
    (1 / (m : ℝ)) * gapAuxFn m (γ / (s ^ 2 * g ^ 2)) ≤
        subspaceSpectralGap ham.groundProjector (idealMatchingVerificationOp G ham M) ∧
      (1 / (m : ℝ)) * gapAuxFn m (γ / g ^ 2) ≤
        (1 / (m : ℝ)) * gapAuxFn m (γ / (s ^ 2 * g ^ 2)) := by
  intro γ s g
  have hm2 : 2 ≤ m := two_le_of_nonCommuteIndex_pos G hcomm hM hg
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hγ_pos : 0 < γ := (spectralGap_pos_iff_groundProjector_ne_one ham).mpr hne
  have hs_pos : 0 < s := maxPairwiseNonUnitSingular_pos_of_nonCommuteIndex_pos ham hg
  have hs_lt1 : s < 1 := maxPairwiseNonUnitSingular_lt_one ham.isOrthProj_proj
  have hg_ge1 : (1 : ℝ) ≤ g := by dsimp [g]; exact_mod_cast hg
  have hsg_pos : 0 < s ^ 2 * g ^ 2 := by positivity
  have hs2_le1 : s ^ 2 ≤ 1 := by nlinarith
  have hsg_le : s ^ 2 * g ^ 2 ≤ g ^ 2 := mul_le_of_le_one_left (sq_nonneg g) hs2_le1
  have hbound2 : (1 / (m : ℝ)) * gapAuxFn m (γ / g ^ 2) ≤
      (1 / (m : ℝ)) * gapAuxFn m (γ / (s ^ 2 * g ^ 2)) :=
    mul_le_mul_of_nonneg_left
      (gapAuxFn_mono (by positivity) (div_le_div_of_nonneg_left hγ_pos.le hsg_pos hsg_le))
      (by positivity)
  let Q₀ := ham.groundProjector
  let PiBar : Fin m → (H →L[ℂ] H) := fun l ↦ (1 - Q₀) * idealMatchingProj G ham (M l) * (1 - Q₀)
  have hPi_orth : ∀ l, IsOrthProj (PiBar l) := fun l ↦ by
    have h := idealMatchingProj_isOrthProj G hcomm (hM.1 l)
    dsimp only [PiBar]; rw [h.2.1]; exact h.2.2
  have hPiBar_eq : ∀ l, PiBar l = idealMatchingProj G ham (M l) - Q₀ := fun l ↦
    (idealMatchingProj_isOrthProj G hcomm (hM.1 l)).2.1
  let M_fin : Fin m → Finset E(G) := fun l ↦ edgeFinsetOfSet G (M l)
  have hdisj_fin : Pairwise fun l₁ l₂ ↦ Disjoint (M_fin l₁) (M_fin l₂) := by
    intro l₁ l₂ hne_l; rw [Finset.disjoint_left]; intro e he₁ he₂
    exact Set.disjoint_left.mp (hdisj hne_l)
      ((mem_edgeFinsetOfSet G (M l₁) e).mp he₁) ((mem_edgeFinsetOfSet G (M l₂) e).mp he₂)
  have hcov_fin : ∀ e : E(G), ∃ l : Fin m, e ∈ M_fin l := fun e ↦ by
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp (by rw [hM.2]; exact e.2)
    exact ⟨l, (mem_edgeFinsetOfSet G (M l) e).mpr hl⟩
  have hPi_list : ∀ l : Fin m, ∃ es : List E(G), es.Nodup ∧ (∀ e, e ∈ es ↔ e ∈ M_fin l) ∧
      idealMatchingProj G ham (M l) = prodListOp (es.map (fun e ↦ 1 - ham.proj e)) := fun l ↦
    ⟨(M_fin l).toList, Finset.nodup_toList _, fun _ ↦ Finset.mem_toList, by
      rw [idealMatchingProj_def, matchingTestOp_def]⟩
  have hdl := (norm_sq_prod_coarseComplementProj_le ham hne hdisj_fin hcov_fin hPi_list).1
  change ‖prodListOp (List.ofFn PiBar)‖ ^ 2 ≤ (s ^ 2 * g ^ 2) / (γ + s ^ 2 * g ^ 2) at hdl
  set x := γ / (s ^ 2 * g ^ 2)
  have hx_pos : 0 < x := div_pos hγ_pos hsg_pos
  have hratio : (s ^ 2 * g ^ 2) / (γ + s ^ 2 * g ^ 2) = 1 / (1 + x) := by
    dsimp [x]; field_simp [hsg_pos.ne']; ring
  set T := ‖prodListOp (List.ofFn PiBar)‖
  have hT_le : T ≤ 1 / Real.sqrt (1 + x) := by
    have hsqrt := Real.sqrt_le_sqrt (hratio ▸ hdl)
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_div zero_le_one, Real.sqrt_one] at hsqrt
  have hΩ_sub : idealMatchingVerificationOp G ham M - Q₀ =
      ((1 / (m : ℝ) : ℝ) : ℂ) • ∑ l : Fin m, PiBar l := by
    rw [idealMatchingVerificationOp_def, uniformMatchingVerificationOp_def,
      matchingVerificationOp_def, verificationOp_def, Finset.smul_sum]
    have hQ_eq : Q₀ = ∑ _l : Fin m, ((1 / (m : ℝ) : ℝ) : ℂ) • Q₀ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
        smul_smul, show (m : ℂ) * ((1 / (m : ℝ) : ℝ) : ℂ) = 1 by
          exact_mod_cast mul_one_div_cancel hm_pos.ne', one_smul]
    conv_lhs => rw [hQ_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← smul_sub, ← idealMatchingProj_def, ← hPiBar_eq l]
  have hgap_eq : subspaceSpectralGap Q₀ (idealMatchingVerificationOp G ham M) =
      1 - ‖((1 / (m : ℝ) : ℝ) : ℂ) • ∑ l : Fin m, PiBar l‖ := by
    rw [subspaceSpectralGap_def, subspaceBeta_def, hΩ_sub]
  have hbound1 : (1 / (m : ℝ)) * gapAuxFn m x ≤
      subspaceSpectralGap Q₀ (idealMatchingVerificationOp G ham M) := by
    rw [hgap_eq]
    by_cases hm_eq : m = 2
    · subst hm_eq
      have hprod2 : prodListOp (List.ofFn PiBar) = PiBar 0 * PiBar 1 := by
        rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, prodListOp_cons, prodListOp_singleton]
        rfl
      have hT2 : ‖PiBar 0 * PiBar 1‖ = T := by dsimp [T]; rw [hprod2]
      have hqub := one_sub_norm_avg_two_proj_ge (hPi_orth 0) (hPi_orth 1)
      have hc2 : ((1 / ((2 : ℕ) : ℝ) : ℝ) : ℂ) = ((1 / (2 : ℝ) : ℂ)) := by norm_num
      rw [Fin.sum_univ_two, hc2, gapAuxFn_two_eq_sub_inv_sqrt hx_pos.le]
      rw [hT2] at hqub; linarith
    · have hm3 : 3 ≤ m := by omega
      have hqub := one_sub_norm_avg_proj_ge (by omega : 1 ≤ m) hPi_orth
      have hc_m : ((1 / (m : ℝ) : ℝ) : ℂ) = ((1 / (m : ℝ) : ℂ)) := by push_cast; rfl
      rw [hc_m]
      change (1 / (m : ℝ)) * gapAuxFn m x ≤ 1 - ‖((1 / (m : ℝ) : ℂ)) • ∑ l : Fin m, PiBar l‖
      have hmono := inv_add_one_div_one_sub_mono
        (by linarith [norm_nonneg (prodListOp (List.ofFn PiBar))]) hT_le
      have hdiv : (1 / (m : ℝ)) * ((1 - 1 / Real.sqrt (1 + x)) / (1 + 1 / Real.sqrt (1 + x))) ≤
          (1 - T) / ((m : ℝ) * (1 + T)) := by
        have hpos_s : 0 < Real.sqrt (1 + x) := by linarith [one_le_sqrt_one_add hx_pos.le]
        have h1 : (1 - 1 / Real.sqrt (1 + x)) / ((m : ℝ) * (1 + 1 / Real.sqrt (1 + x))) =
            (1 / (m : ℝ)) * ((1 - 1 / Real.sqrt (1 + x)) / (1 + 1 / Real.sqrt (1 + x))) := by
          field_simp [hm_pos.ne', hpos_s.ne']
        have h2 : (1 - T) / ((m : ℝ) * (1 + T)) = (1 / (m : ℝ)) * ((1 - T) / (1 + T)) := by
          field_simp [hm_pos.ne', show 1 + T ≠ 0 by
            linarith [norm_nonneg (prodListOp (List.ofFn PiBar))]]
        rw [← h1, h2]
        exact h1 ▸ mul_le_mul_of_nonneg_left hmono (by positivity)
      rw [gapAuxFn_ge_three_eq_div_inv_sqrt hm3 hx_pos.le]
      exact hdiv.trans (by simpa [T] using hqub)
  exact ⟨hbound1, hbound2⟩

/-- Lemma 4 (`\label{lem:SpectralGap}`, Eq. `\label{eq:SpectralGapId}`) for an arbitrary matching
cover. -/
theorem idealMatchingVerificationOp_spectralGap_ge
    (G : Hypergraph V) [Fintype E(G)] (ham : FrustrationFreeHam E(G) H)
    (hcomm : ∀ ⦃e₁ e₂ : E(G)⦄, Disjoint e₁.1 e₂.1 → Commute (ham.proj e₁) (ham.proj e₂))
    {m : ℕ} {M : Fin m → Set (Set V)} (hM : IsHypergraphMatchingCover G m M)
    (hne : ham.groundProjector ≠ 1) (hg : 1 ≤ ham.nonCommuteIndex) :
    let γ := ham.spectralGap
    let s := maxPairwiseNonUnitSingular ham.proj
    let g := (ham.nonCommuteIndex : ℝ)
    (1 / (m : ℝ)) * gapAuxFn m (γ / (s ^ 2 * g ^ 2)) ≤
        subspaceSpectralGap ham.groundProjector (idealMatchingVerificationOp G ham M) ∧
      (1 / (m : ℝ)) * gapAuxFn m (γ / g ^ 2) ≤
        (1 / (m : ℝ)) * gapAuxFn m (γ / (s ^ 2 * g ^ 2)) := by
  obtain ⟨M', hsub, hM', hdisj⟩ := exists_disjoint_sub_matchingCover G hM
  have hpd := idealMatchingVerificationOp_spectralGap_ge_of_pairwiseDisjoint G ham hcomm hM' hdisj
    hne hg
  exact ⟨hpd.1.trans (idealMatchingVerificationOp_le_of_subset G ham hcomm hM.1 hsub).2, hpd.2⟩

/-- Linearized Lemma 4 bound under
`ham.spectralGap ≤ (ham.nonCommuteIndex : ℝ) ^ 2` (in particular whenever `ham.spectralGap ≤ 1`). -/
theorem idealMatchingVerificationOp_spectralGap_ge_div_six
    (G : Hypergraph V) [Fintype E(G)] (ham : FrustrationFreeHam E(G) H)
    (hcomm : ∀ ⦃e₁ e₂ : E(G)⦄, Disjoint e₁.1 e₂.1 → Commute (ham.proj e₁) (ham.proj e₂))
    {m : ℕ} {M : Fin m → Set (Set V)} (hM : IsHypergraphMatchingCover G m M)
    (hne : ham.groundProjector ≠ 1) (hg : 1 ≤ ham.nonCommuteIndex)
    (hγg : ham.spectralGap ≤ (ham.nonCommuteIndex : ℝ) ^ 2) :
    let γ := ham.spectralGap
    let g := (ham.nonCommuteIndex : ℝ)
    (3 - 2 * Real.sqrt 2) * γ / ((m : ℝ) * g ^ 2) ≤
        (1 / (m : ℝ)) * gapAuxFn m (γ / g ^ 2) ∧
      γ / (6 * (m : ℝ) * g ^ 2) ≤ (1 / (m : ℝ)) * gapAuxFn m (γ / g ^ 2) ∧
      γ / (6 * (m : ℝ) * g ^ 2) ≤
        subspaceSpectralGap ham.groundProjector (idealMatchingVerificationOp G ham M) := by
  intro γ g
  have hm2 : 2 ≤ m := two_le_of_nonCommuteIndex_pos G hcomm hM hg
  have hγ_pos : 0 < γ := (spectralGap_pos_iff_groundProjector_ne_one ham).mpr hne
  have hg_ge1 : (1 : ℝ) ≤ g := by dsimp [g]; exact_mod_cast hg
  have hg2_pos : 0 < g ^ 2 := by positivity
  obtain ⟨hlin1, hlin2⟩ := gapAuxFn_ge_linear_of_le_one (m := m)
    (div_nonneg hγ_pos.le hg2_pos.le) ((div_le_one hg2_pos).mpr hγg)
  have h1 : (3 - 2 * Real.sqrt 2) * γ / ((m : ℝ) * g ^ 2) ≤
      (1 / (m : ℝ)) * gapAuxFn m (γ / g ^ 2) := by
    rw [show (3 - 2 * Real.sqrt 2) * γ / ((m : ℝ) * g ^ 2) =
        (1 / (m : ℝ)) * ((3 - 2 * Real.sqrt 2) * (γ / g ^ 2)) by ring]
    exact mul_le_mul_of_nonneg_left hlin1 (by positivity)
  have h2 : γ / (6 * (m : ℝ) * g ^ 2) ≤ (1 / (m : ℝ)) * gapAuxFn m (γ / g ^ 2) := by
    rw [show γ / (6 * (m : ℝ) * g ^ 2) = (1 / (m : ℝ)) * ((γ / g ^ 2) / 6) by ring]
    exact mul_le_mul_of_nonneg_left hlin2 (by positivity)
  have hlemma4 := idealMatchingVerificationOp_spectralGap_ge G ham hcomm hM hne hg
  exact ⟨h1, h2, h2.trans (hlemma4.2.trans hlemma4.1)⟩

/-- Theorem 1 (`\label{thm:SpectralGap}`, Eq. `\label{eq:SpectralGapMat}`): lower bound on the
spectral gap of the uniform matching verification operator `Ω(M)`. -/
theorem matchingVerificationOp_spectralGap_ge
    (G : Hypergraph V) [Fintype E(G)] {ham : FrustrationFreeHam E(G) H}
    {Ω_bond : E(G) → (H →L[ℂ] H)} (hprot : IsLocalBondProtocol G ham Ω_bond)
    {m : ℕ} {M : Fin m → Set (Set V)} (hM : IsHypergraphMatchingCover G m M)
    (hne : ham.groundProjector ≠ 1) (hg : 1 ≤ ham.nonCommuteIndex) :
    let γ := ham.spectralGap
    let s := maxPairwiseNonUnitSingular ham.proj
    let g := (ham.nonCommuteIndex : ℝ)
    minBondSpectralGap G ham Ω_bond / (m : ℝ) * gapAuxFn m (γ / (s ^ 2 * g ^ 2)) ≤
        subspaceSpectralGap ham.groundProjector (uniformMatchingVerificationOp G Ω_bond M) ∧
      minBondSpectralGap G ham Ω_bond / (m : ℝ) * gapAuxFn m (γ / g ^ 2) ≤
        minBondSpectralGap G ham Ω_bond / (m : ℝ) * gapAuxFn m (γ / (s ^ 2 * g ^ 2)) := by
  intro γ s g
  have hm2 : 2 ≤ m := two_le_of_nonCommuteIndex_pos G hprot.commute_proj hM hg
  have hν_nn : 0 ≤ minBondSpectralGap G ham Ω_bond := (maxBondBeta_le_one G hprot).2
  have hred := uniformMatchingVerificationOp_spectralGap_ge G hprot (by omega : 1 ≤ m) hM.1
  have hlem4 := idealMatchingVerificationOp_spectralGap_ge G ham hprot.commute_proj hM hne hg
  have heq : ∀ y, minBondSpectralGap G ham Ω_bond / (m : ℝ) * y =
      minBondSpectralGap G ham Ω_bond * ((1 / (m : ℝ)) * y) := fun y ↦ by ring
  rw [heq, heq]
  exact ⟨(mul_le_mul_of_nonneg_left hlem4.1 hν_nn).trans hred,
    mul_le_mul_of_nonneg_left hlem4.2 hν_nn⟩

/-- Theorem 1 linearized lower bound under `γ ≤ g²`. -/
theorem matchingVerificationOp_spectralGap_ge_div_six
    (G : Hypergraph V) [Fintype E(G)] {ham : FrustrationFreeHam E(G) H}
    {Ω_bond : E(G) → (H →L[ℂ] H)} (hprot : IsLocalBondProtocol G ham Ω_bond)
    {m : ℕ} {M : Fin m → Set (Set V)} (hM : IsHypergraphMatchingCover G m M)
    (hne : ham.groundProjector ≠ 1) (hg : 1 ≤ ham.nonCommuteIndex)
    (hγg : ham.spectralGap ≤ (ham.nonCommuteIndex : ℝ) ^ 2) :
    let γ := ham.spectralGap
    let s := maxPairwiseNonUnitSingular ham.proj
    let g := (ham.nonCommuteIndex : ℝ)
    minBondSpectralGap G ham Ω_bond * γ / (6 * (m : ℝ) * g ^ 2) ≤
        minBondSpectralGap G ham Ω_bond / (m : ℝ) * gapAuxFn m (γ / (s ^ 2 * g ^ 2)) ∧
      minBondSpectralGap G ham Ω_bond * γ / (6 * (m : ℝ) * g ^ 2) ≤
        subspaceSpectralGap ham.groundProjector (uniformMatchingVerificationOp G Ω_bond M) := by
  intro γ s g
  have hν_nn : 0 ≤ minBondSpectralGap G ham Ω_bond := (maxBondBeta_le_one G hprot).2
  have hlem4 := idealMatchingVerificationOp_spectralGap_ge G ham hprot.commute_proj hM hne hg
  have hdiv6 := idealMatchingVerificationOp_spectralGap_ge_div_six G ham hprot.commute_proj hM hne
    hg hγg
  have h1 : minBondSpectralGap G ham Ω_bond * γ / (6 * (m : ℝ) * g ^ 2) ≤
      minBondSpectralGap G ham Ω_bond / (m : ℝ) * gapAuxFn m (γ / (s ^ 2 * g ^ 2)) := by
    rw [show minBondSpectralGap G ham Ω_bond * γ / (6 * (m : ℝ) * g ^ 2) =
        minBondSpectralGap G ham Ω_bond * (γ / (6 * (m : ℝ) * g ^ 2)) by ring,
      show minBondSpectralGap G ham Ω_bond / (m : ℝ) * gapAuxFn m (γ / (s ^ 2 * g ^ 2)) =
        minBondSpectralGap G ham Ω_bond *
          ((1 / (m : ℝ)) * gapAuxFn m (γ / (s ^ 2 * g ^ 2))) by ring]
    exact mul_le_mul_of_nonneg_left (hdiv6.2.1.trans hlem4.2) hν_nn
  exact ⟨h1, h1.trans (matchingVerificationOp_spectralGap_ge G hprot hM hne hg).1⟩

/-- Theorem 1 sample complexity upper bound (Eq. `\label{eq:TestNumUB}`). -/
theorem matchingVerificationOp_minSampleCount_le
    (G : Hypergraph V) [Fintype E(G)] {ham : FrustrationFreeHam E(G) H}
    {Ω_bond : E(G) → (H →L[ℂ] H)} (hprot : IsLocalBondProtocol G ham Ω_bond)
    {m : ℕ} {M : Fin m → Set (Set V)} (hM : IsHypergraphMatchingCover G m M)
    (hne : ham.groundProjector ≠ 1) (hg : 1 ≤ ham.nonCommuteIndex)
    (hν_pos : 0 < minBondSpectralGap G ham Ω_bond)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let γ := ham.spectralGap
    let s := maxPairwiseNonUnitSingular ham.proj
    let g := (ham.nonCommuteIndex : ℝ)
    let ν := subspaceSpectralGap ham.groundProjector (uniformMatchingVerificationOp G Ω_bond M)
    minSampleCount ν ε δ ≤
        Nat.ceil ((m : ℝ) * Real.log δ⁻¹ /
          (minBondSpectralGap G ham Ω_bond * ε * gapAuxFn m (γ / (s ^ 2 * g ^ 2)))) ∧
      (γ ≤ g ^ 2 →
        Nat.ceil ((m : ℝ) * Real.log δ⁻¹ /
          (minBondSpectralGap G ham Ω_bond * ε * gapAuxFn m (γ / (s ^ 2 * g ^ 2)))) ≤
        Nat.ceil (6 * (m : ℝ) * g ^ 2 * Real.log δ⁻¹ /
          (minBondSpectralGap G ham Ω_bond * γ * ε))) := by
  intro γ s g ν
  have hm2 : 2 ≤ m := two_le_of_nonCommuteIndex_pos G hprot.commute_proj hM hg
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hγ_pos : 0 < γ := (spectralGap_pos_iff_groundProjector_ne_one ham).mpr hne
  have hs_pos : 0 < s := maxPairwiseNonUnitSingular_pos_of_nonCommuteIndex_pos ham hg
  have hg_ge1 : (1 : ℝ) ≤ g := by dsimp [g]; exact_mod_cast hg
  have hg2_pos : 0 < g ^ 2 := by positivity
  have hf_pos : 0 < gapAuxFn m (γ / (s ^ 2 * g ^ 2)) := gapAuxFn_pos (by positivity)
  have hlow_pos :
      0 < minBondSpectralGap G ham Ω_bond / (m : ℝ) * gapAuxFn m (γ / (s ^ 2 * g ^ 2)) := by
    positivity
  have hgap_ge := (matchingVerificationOp_spectralGap_ge G hprot hM hne hg).1
  have hν_pos' : 0 < ν := hlow_pos.trans_le hgap_ge
  have hν_le1 : ν ≤ 1 := by
    dsimp [ν]; rw [subspaceSpectralGap_def, subspaceBeta_def]
    linarith [norm_nonneg (uniformMatchingVerificationOp G Ω_bond M - ham.groundProjector)]
  have hlog_nn : 0 ≤ Real.log δ⁻¹ := Real.log_nonneg ((one_le_inv₀ hδ0).mpr hδ1.le)
  have hsample := minSampleCount_le_div hδ0 hδ1 (mul_pos hν_pos' hε0) (by nlinarith)
  have heq1 : (m : ℝ) * Real.log δ⁻¹ /
        (minBondSpectralGap G ham Ω_bond * ε * gapAuxFn m (γ / (s ^ 2 * g ^ 2))) =
      Real.log δ⁻¹ /
        ((minBondSpectralGap G ham Ω_bond / (m : ℝ) * gapAuxFn m (γ / (s ^ 2 * g ^ 2))) * ε) := by
    field_simp [hm_pos.ne', hν_pos.ne', hε0.ne', hf_pos.ne']
  refine ⟨hsample.trans (Nat.ceil_mono (heq1 ▸ div_le_div_of_nonneg_left hlog_nn
    (mul_pos hlow_pos hε0) (mul_le_mul_of_nonneg_right hgap_ge hε0.le))), fun hγg ↦ ?_⟩
  apply Nat.ceil_mono
  have hdiv6 := (matchingVerificationOp_spectralGap_ge_div_six G hprot hM hne hg hγg).1
  have hlo6_pos : 0 < minBondSpectralGap G ham Ω_bond * γ / (6 * (m : ℝ) * g ^ 2) := by
    positivity
  have heq2 : 6 * (m : ℝ) * g ^ 2 * Real.log δ⁻¹ /
        (minBondSpectralGap G ham Ω_bond * γ * ε) =
      Real.log δ⁻¹ /
        ((minBondSpectralGap G ham Ω_bond * γ / (6 * (m : ℝ) * g ^ 2)) * ε) := by
    field_simp [hm_pos.ne', hν_pos.ne', hε0.ne', hγ_pos.ne', hg2_pos.ne']
  rw [heq1, heq2]
  exact div_le_div_of_nonneg_left hlog_nn (mul_pos hlo6_pos hε0)
    (mul_le_mul_of_nonneg_right hdiv6 hε0.le)

end Lemma4AndTheorem1

section Counterexample

private def starGraph8 : SimpleGraph (Fin 9) where
  Adj i j := (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact h rfl⟩

private lemma zero_mem_edge_starGraph8 {e : Set (Fin 9)}
    (he : e ∈ E(hypergraphOfSimpleGraph starGraph8)) : (0 : Fin 9) ∈ e := by
  rcases he with ⟨u, v, huv, rfl⟩
  rcases huv with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact Set.mem_insert 0 {v}
  · exact Set.mem_insert_of_mem u (Set.mem_singleton 0)

/-- Genuine-carrier counterexample to the unguarded `γ ≤ 1` claim in the proof of Lemma 4 and
its `γ / (6 m g²)` linearization: on `K_{1, 8}` with Hilbert space `ℂ³`, `ham` is a
frustration-free projector Hamiltonian with `g = 1`, `γ > 6`, and an optimal pairwise-disjoint
matching cover of size `m = 8` for which both `(1 / m) f_m(γ / (s² g²))` and `(1 / m) f_m(γ / g²)`
are strictly less than `γ / (6 m g²)`. -/
theorem exists_highGap_frustrationFree_counterexample :
    ∃ (G : Hypergraph (Fin 9)) (inst : Fintype E(G))
      (ham : @FrustrationFreeHam E(G) inst (EuclideanSpace ℂ (Fin 3)) _ _ _)
      (M : Fin 8 → Set (Set (Fin 9))),
      (∀ ⦃e₁ e₂ : E(G)⦄, Disjoint e₁.1 e₂.1 → Commute (ham.proj e₁) (ham.proj e₂)) ∧
      IsHypergraphMatchingCover G 8 M ∧
      (Pairwise fun l₁ l₂ ↦ Disjoint (M l₁) (M l₂)) ∧
      ham.groundProjector ≠ 1 ∧
      ham.nonCommuteIndex = 1 ∧
      6 < ham.spectralGap ∧
      (1 / (8 : ℝ)) * gapAuxFn 8 (ham.spectralGap /
        (maxPairwiseNonUnitSingular ham.proj ^ 2 * (ham.nonCommuteIndex : ℝ) ^ 2)) <
        ham.spectralGap / (6 * (8 : ℝ) * (ham.nonCommuteIndex : ℝ) ^ 2) ∧
      (1 / (8 : ℝ)) * gapAuxFn 8 (ham.spectralGap / (ham.nonCommuteIndex : ℝ) ^ 2) <
        ham.spectralGap / (6 * (8 : ℝ) * (ham.nonCommuteIndex : ℝ) ^ 2) := by
  classical
  let G := hypergraphOfSimpleGraph starGraph8
  let inst : Fintype E(G) := Fintype.ofFinite E(G)
  let b := EuclideanSpace.basisFun (Fin 3) ℂ
  let Q₀ : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) := pureStateProj (b 0)
  let Q₂ : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) := pureStateProj (b 2)
  let u : EuclideanSpace ℂ (Fin 3) := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (b 1 - b 2)
  let Qu : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) := pureStateProj u
  let P₁₂ : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) := 1 - Q₀
  have hb0 : ‖b 0‖ = 1 := b.norm_eq_one 0
  have hb1 : ‖b 1‖ = 1 := b.norm_eq_one 1
  have hb2 : ‖b 2‖ = 1 := b.norm_eq_one 2
  have hu_norm : ‖u‖ = 1 := by
    have hdiff_sq : ‖b 1 - b 2‖ ^ 2 = 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), hb1, hb2, b.inner_eq_zero (by decide)]; norm_num
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      ← Real.sqrt_sq (norm_nonneg (b 1 - b 2)), hdiff_sq,
      one_div_mul_cancel (Real.sqrt_pos.mpr (by norm_num)).ne']
  have hQ₀ : IsOrthProj Q₀ := isOrthProj_pureStateProj hb0
  have hQ₂ : IsOrthProj Q₂ := isOrthProj_pureStateProj hb2
  have hQu : IsOrthProj Qu := isOrthProj_pureStateProj hu_norm
  have hP₁₂ : IsOrthProj P₁₂ := hQ₀.one_sub
  let projFn : E(G) → (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) := fun e ↦
    if (1 : Fin 9) ∈ e.1 then Q₂ else if (2 : Fin 9) ∈ e.1 then Qu else P₁₂
  have hproj_orth : ∀ e : E(G), IsOrthProj (projFn e) := fun e ↦ by
    dsimp [projFn]; split_ifs <;> assumption
  have hin_u_b0 : inner ℂ u (b 0) = 0 := by
    simp only [u, inner_smul_left, inner_sub_left, b.inner_eq_zero (by decide : (1 : Fin 3) ≠ 0),
      b.inner_eq_zero (by decide : (2 : Fin 3) ≠ 0), sub_self, mul_zero]
  have hQ₀_b0 : Q₀ (b 0) = b 0 := by
    dsimp [Q₀]; rw [pureStateProj_def, InnerProductSpace.rankOne_apply,
      inner_self_eq_norm_sq_to_K, hb0]; simp
  have hQ₂_b0 : Q₂ (b 0) = 0 := by
    dsimp [Q₂]; rw [pureStateProj_def, InnerProductSpace.rankOne_apply,
      b.inner_eq_zero (by decide), zero_smul]
  have hQu_b0 : Qu (b 0) = 0 := by
    dsimp [Qu]; rw [pureStateProj_def, InnerProductSpace.rankOne_apply, hin_u_b0, zero_smul]
  have hP₁₂_b0 : P₁₂ (b 0) = 0 := by simp [P₁₂, hQ₀_b0]
  have hb0_ker : ∀ e : E(G), b 0 ∈ (projFn e).ker := fun e ↦ by
    change projFn e (b 0) = 0; dsimp [projFn]; split_ifs <;> assumption
  have hground_ne : (⨅ e : E(G), (projFn e).ker) ≠ ⊥ := fun hbot ↦ by
    have hb0_mem : b 0 ∈ (⨅ e : E(G), (projFn e).ker) := (Submodule.mem_iInf _).mpr hb0_ker
    rw [hbot, Submodule.mem_bot] at hb0_mem
    rw [hb0_mem, norm_zero] at hb0; norm_num at hb0
  let ham : @FrustrationFreeHam E(G) inst (EuclideanSpace ℂ (Fin 3)) _ _ _ :=
    ⟨projFn, hproj_orth, hground_ne⟩
  have hcomm_vac : ∀ ⦃e₁ e₂ : E(G)⦄, Disjoint e₁.1 e₂.1 → Commute (ham.proj e₁) (ham.proj e₂) :=
    fun e₁ e₂ hd ↦ absurd (Set.disjoint_left.mp hd (zero_mem_edge_starGraph8 e₁.2))
      (fun hn ↦ hn (zero_mem_edge_starGraph8 e₂.2))
  let M : Fin 8 → Set (Set (Fin 9)) := fun l ↦ {{0, l.succ}}
  have hM_cov : IsHypergraphMatchingCover G 8 M := by
    refine ⟨fun l ↦ ⟨fun e he ↦ ?_, fun _ h₁ _ h₂ hne ↦ absurd (h₁.trans h₂.symm) hne⟩, ?_⟩
    · rw [Set.mem_singleton_iff.mp he]; exact ⟨0, l.succ, Or.inl ⟨rfl, Fin.succ_ne_zero l⟩, rfl⟩
    · ext e; simp only [Set.mem_iUnion, Set.mem_singleton_iff, M]
      refine ⟨fun ⟨l, h⟩ ↦ h ▸ ⟨0, l.succ, Or.inl ⟨rfl, Fin.succ_ne_zero l⟩, rfl⟩, ?_⟩
      rintro ⟨x, y, hxy, rfl⟩
      rcases hxy with ⟨rfl, hy⟩ | ⟨rfl, hx⟩
      · obtain ⟨l, rfl⟩ := Fin.eq_succ_of_ne_zero hy; exact ⟨l, rfl⟩
      · obtain ⟨l, rfl⟩ := Fin.eq_succ_of_ne_zero hx; exact ⟨l, Set.pair_comm _ _⟩
  have hM_disj : Pairwise fun l₁ l₂ ↦ Disjoint (M l₁) (M l₂) := by
    intro l₁ l₂ hne; rw [Set.disjoint_left]; intro e he₁ he₂
    have hp : ({0, l₁.succ} : Set (Fin 9)) = {0, l₂.succ} :=
      (Set.mem_singleton_iff.mp he₁).symm.trans (Set.mem_singleton_iff.mp he₂)
    rcases Set.pair_eq_pair_iff.mp hp with ⟨_, hs⟩ | ⟨_, h1⟩
    · exact hne (Fin.succ_inj.mp hs)
    · exact absurd h1 (Fin.succ_ne_zero l₁)
  let eOf : Fin 8 → E(G) := fun l ↦
    ⟨{0, l.succ}, ⟨0, l.succ, Or.inl ⟨rfl, Fin.succ_ne_zero l⟩, rfl⟩⟩
  have heOf_bij : Function.Bijective eOf := by
    refine ⟨fun l₁ l₂ h ↦ ?_, fun e ↦ ?_⟩
    · rcases Set.pair_eq_pair_iff.mp (congrArg Subtype.val h) with ⟨_, hs⟩ | ⟨_, h1⟩
      · exact Fin.succ_inj.mp hs
      · exact absurd h1 (Fin.succ_ne_zero l₁)
    · obtain ⟨l, hl⟩ := Set.mem_iUnion.mp (by rw [hM_cov.2]; exact e.2)
      exact ⟨l, Subtype.ext (Set.mem_singleton_iff.mp hl).symm⟩
  have hnot_mem : ∀ l : Fin 8, ∀ k : Fin 9, k ≠ 0 → k.val ≠ l.val + 1 → k ∉ (eOf l).1 := by
    intro l k hk0 hkl hmem
    simp only [eOf, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | h
    · exact hk0 rfl
    · exact hkl (by have hv := congrArg Fin.val h; simpa [Fin.val_succ] using hv)
  have hproj_eOf0 : ham.proj (eOf 0) = Q₂ := by
    have h1 : (1 : Fin 9) ∈ (eOf 0).1 := by simp [eOf]
    dsimp only [ham, projFn]; split_ifs; rfl
  have hproj_eOf1 : ham.proj (eOf 1) = Qu := by
    have h1 : (1 : Fin 9) ∉ (eOf 1).1 := hnot_mem 1 1 (by decide) (by decide)
    have h2 : (2 : Fin 9) ∈ (eOf 1).1 := by simp [eOf]
    dsimp only [ham, projFn]; split_ifs; rfl
  have hproj_eOf_ge2 : ∀ l : Fin 8, 2 ≤ l.val → ham.proj (eOf l) = P₁₂ := fun l hl ↦ by
    have h1 : (1 : Fin 9) ∉ (eOf l).1 := hnot_mem l 1 (by decide) (by simp; omega)
    have h2 : (2 : Fin 9) ∉ (eOf l).1 := hnot_mem l 2 (by decide) (by simp; omega)
    dsimp only [ham, projFn]; split_ifs; rfl
  have hcomm_P₁₂_Q₂ : Commute P₁₂ Q₂ := by
    have h02 : Q₀ * Q₂ = 0 := by
      ext x; simp [Q₀, Q₂, pureStateProj_def, InnerProductSpace.rankOne_apply,
        b.inner_eq_zero (by decide : (0 : Fin 3) ≠ 2)]
    have h20 : Q₂ * Q₀ = 0 := by
      ext x; simp [Q₀, Q₂, pureStateProj_def, InnerProductSpace.rankOne_apply,
        b.inner_eq_zero (by decide : (2 : Fin 3) ≠ 0)]
    change (1 - Q₀) * Q₂ = Q₂ * (1 - Q₀); rw [sub_mul, one_mul, mul_sub, mul_one, h02, h20]
  have hcomm_P₁₂_Qu : Commute P₁₂ Qu := by
    have hin_b0_u : inner ℂ (b 0) u = 0 := by rw [← inner_conj_symm, hin_u_b0, map_zero]
    have h0u : Q₀ * Qu = 0 := by
      ext x; simp [Q₀, Qu, pureStateProj_def, InnerProductSpace.rankOne_apply, hin_b0_u]
    have hu0 : Qu * Q₀ = 0 := by
      ext x; simp [Q₀, Qu, pureStateProj_def, InnerProductSpace.rankOne_apply, hin_u_b0]
    change (1 - Q₀) * Qu = Qu * (1 - Q₀); rw [sub_mul, one_mul, mul_sub, mul_one, h0u, hu0]
  have hnc_Q₂_Qu : Q₂ * Qu ≠ Qu * Q₂ := fun h ↦ by
    have h1 := DFunLike.congr_fun h (b 1)
    have hQ₂b1 : Q₂ (b 1) = 0 := by
      simp [Q₂, pureStateProj_def, InnerProductSpace.rankOne_apply,
        b.inner_eq_zero (by decide : (2 : Fin 3) ≠ 1)]
    have hin1 : inner ℂ u (b 1) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
      simp only [u, inner_smul_left, inner_sub_left, b.inner_eq_one,
        b.inner_eq_zero (by decide : (2 : Fin 3) ≠ 1), sub_zero, mul_one, Complex.conj_ofReal]
    have hin2 : inner ℂ (b 2) u = ((-1 / Real.sqrt 2 : ℝ) : ℂ) := by
      simp only [u, inner_smul_right, inner_sub_right,
        b.inner_eq_zero (by decide : (2 : Fin 3) ≠ 1), b.inner_eq_one, zero_sub]
      push_cast; ring
    have hnz : (Q₂ * Qu) (b 1) ≠ 0 := fun hz ↦ by
      change Q₂ (Qu (b 1)) = 0 at hz
      simp only [Qu, Q₂, pureStateProj_def, InnerProductSpace.rankOne_apply, hin1,
        inner_smul_right, hin2] at hz
      have hn : ‖(((-1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) • b 2‖ = 0 := by
        rw [mul_comm, hz, norm_zero]
      rw [norm_smul, hb2, mul_one, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs] at hn
      have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hpos_hn : 0 < |(-1 : ℝ) / Real.sqrt 2| * |1 / Real.sqrt 2| := by
        rw [abs_div, abs_neg, abs_one, abs_div, abs_one, abs_of_pos hs2_pos]
        positivity
      linarith
    apply hnz; rw [h1]; change Qu (Q₂ (b 1)) = 0; rw [hQ₂b1, map_zero]
  have hg1 : ham.nonCommuteIndex = 1 := by
    apply le_antisymm
    · refine nonCommuteIndex_le_of_forall_card_le ham fun e ↦ ?_
      obtain ⟨l, rfl⟩ := heOf_bij.2 e
      refine ⟨if l = 0 then {eOf 1} else if l = 1 then {eOf 0} else ∅,
        by split_ifs <;> simp, fun j hj hnc ↦ ?_⟩
      obtain ⟨lj, rfl⟩ := heOf_bij.2 j
      by_cases hl0 : l = 0
      · subst hl0; simp only [ite_true, Finset.mem_singleton, heOf_bij.1.eq_iff]
        by_contra h1
        have hl2 : 2 ≤ lj.val := by
          have h0 : lj ≠ 0 := fun h0 ↦ hj (congrArg eOf h0)
          omega
        rw [hproj_eOf0, hproj_eOf_ge2 lj hl2] at hnc; exact hnc hcomm_P₁₂_Q₂.eq
      · by_cases hl1 : l = 1
        · subst hl1; have h10 : (1 : Fin 8) ≠ 0 := by decide
          simp only [h10, ite_false, ite_true, Finset.mem_singleton, heOf_bij.1.eq_iff]
          by_contra h0
          have hl2 : 2 ≤ lj.val := by
            have h1 : lj ≠ 1 := fun h1 ↦ hj (congrArg eOf h1)
            omega
          rw [hproj_eOf1, hproj_eOf_ge2 lj hl2] at hnc; exact hnc hcomm_P₁₂_Qu.eq
        · rw [hproj_eOf_ge2 l (by omega)] at hnc
          by_cases h0 : lj = 0
          · subst h0; rw [hproj_eOf0] at hnc; exact absurd hcomm_P₁₂_Q₂.symm.eq hnc
          · by_cases h1 : lj = 1
            · subst h1; rw [hproj_eOf1] at hnc; exact absurd hcomm_P₁₂_Qu.symm.eq hnc
            · rw [hproj_eOf_ge2 lj (by omega)] at hnc; exact absurd rfl hnc
    · refine le_trans (by simp) (card_le_nonCommuteIndex ham (eOf 0) {eOf 1} fun j hj ↦ ?_)
      rw [Finset.mem_singleton.mp hj, hproj_eOf0, hproj_eOf1]
      exact ⟨heOf_bij.1.ne (by decide : (1 : Fin 8) ≠ 0), hnc_Q₂_Qu.symm⟩
  have hP₁₂_b1 : P₁₂ (b 1) = b 1 := by
    have h01 : Q₀ (b 1) = 0 := by
      simp [Q₀, pureStateProj_def, InnerProductSpace.rankOne_apply,
        b.inner_eq_zero (by decide : (0 : Fin 3) ≠ 1)]
    simp [P₁₂, h01]
  have hne_Q₀ : ham.groundProjector ≠ 1 := fun h1 ↦ by
    have hmem : b 1 ∈ ham.groundSpace := by
      have h := ham.groundSpace.starProjection_apply_mem (b 1)
      change ham.groundProjector (b 1) ∈ ham.groundSpace at h
      rwa [h1, one_apply_eq_self] at h
    have hz : ham.proj (eOf 2) (b 1) = 0 := (Submodule.mem_iInf _).mp hmem (eOf 2)
    rw [hproj_eOf_ge2 2 (by decide), hP₁₂_b1] at hz
    rw [hz, norm_zero] at hb1; norm_num at hb1
  have hop_eq : ham.op = Q₂ + Qu + (6 : ℂ) • P₁₂ := by
    rw [FrustrationFreeHam.op_def, ← Fintype.sum_bijective eOf heOf_bij _ _ fun _ ↦ rfl]
    have hfilt : (Finset.univ : Finset (Fin 8)) =
        insert 0 (insert 1 (Finset.univ.filter (fun l : Fin 8 ↦ 2 ≤ l.val))) := by
      ext l; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
      omega
    rw [hfilt, Finset.sum_insert (by simp), Finset.sum_insert (by simp), add_assoc,
      hproj_eOf0, hproj_eOf1, Finset.sum_congr rfl fun l hl ↦
        hproj_eOf_ge2 l (Finset.mem_filter.mp hl).2, Finset.sum_const,
      show #(Finset.univ.filter (fun l : Fin 8 ↦ 2 ≤ l.val)) = 6 by decide,
      ← Nat.cast_smul_eq_nsmul ℂ]
    norm_num
  have hgap_gt6 : 6 < ham.spectralGap := by
    obtain ⟨v, hv_norm, hv_orth, _, hv_eig⟩ := exists_unit_eigenvector_spectralGap ham hne_Q₀
    have hc0 : inner ℂ (b 0) v = 0 := hv_orth (b 0) ((Submodule.mem_iInf _).mpr hb0_ker)
    have hQ₀_v : Q₀ v = 0 := by
      dsimp [Q₀]; rw [pureStateProj_def, InnerProductSpace.rankOne_apply, hc0, zero_smul]
    have hP₁₂_v : P₁₂ v = v := by simp [P₁₂, hQ₀_v]
    have hv_norm_sq : ‖inner ℂ (b 1) v‖ ^ 2 + ‖inner ℂ (b 2) v‖ ^ 2 = 1 := by
      have hsum : ‖b.repr v‖ ^ 2 = ‖v‖ ^ 2 := by rw [b.repr.norm_map v]
      rw [PiLp.norm_sq_eq_of_L2, hv_norm, one_pow, Fin.sum_univ_three] at hsum
      simp only [OrthonormalBasis.repr_apply_apply, hc0, norm_zero, zero_pow two_ne_zero,
        zero_add] at hsum
      exact hsum
    set c₁ := inner ℂ (b 1) v
    set c₂ := inner ℂ (b 2) v
    have hQ₂_sq : ‖Q₂ v‖ ^ 2 = ‖c₂‖ ^ 2 := by
      dsimp [Q₂]; rw [pureStateProj_def, InnerProductSpace.rankOne_apply, norm_smul, hb2, mul_one]
    have hQu_sq : ‖Qu v‖ ^ 2 = (1 / 2 : ℝ) * ‖c₁ - c₂‖ ^ 2 := by
      have hinu : inner ℂ u v = ((1 / Real.sqrt 2 : ℝ) : ℂ) * (c₁ - c₂) := by
        simp only [u, inner_smul_left, inner_sub_left, Complex.conj_ofReal]; rfl
      dsimp [Qu]; rw [pureStateProj_def, InnerProductSpace.rankOne_apply, norm_smul, hu_norm,
        mul_one, hinu, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
        div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have hquad : (1 / 4 : ℝ) * (‖c₁‖ ^ 2 + ‖c₂‖ ^ 2) ≤
        ‖c₂‖ ^ 2 + (1 / 2 : ℝ) * ‖c₁ - c₂‖ ^ 2 := by
      have hsub_sq : ‖c₁ - c₂‖ ^ 2 =
          ‖c₁‖ ^ 2 - 2 * Complex.re (inner ℂ c₁ c₂) + ‖c₂‖ ^ 2 := by
        simpa [RCLike.re_to_complex] using norm_sub_sq (𝕜 := ℂ) c₁ c₂
      have hexp : ‖((1 / 2 : ℝ) : ℂ) • c₁ - c₂‖ ^ 2 =
          (1 / 4 : ℝ) * ‖c₁‖ ^ 2 - Complex.re (inner ℂ c₁ c₂) + ‖c₂‖ ^ 2 := by
        rw [norm_sub_sq (𝕜 := ℂ), norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
          inner_smul_left, Complex.conj_ofReal, RCLike.re_to_complex, Complex.re_ofReal_mul]
        ring
      linarith [sq_nonneg ‖((1 / 2 : ℝ) : ℂ) • c₁ - c₂‖, sq_nonneg ‖c₂‖]
    have hre_op : Complex.re (inner ℂ v (ham.op v)) = ham.spectralGap := by
      rw [hv_eig, inner_smul_right, inner_self_eq_norm_sq_to_K, hv_norm]; norm_num
    have hre_exp : Complex.re (inner ℂ v (ham.op v)) =
        ‖Q₂ v‖ ^ 2 + ‖Qu v‖ ^ 2 + 6 * ‖v‖ ^ 2 := by
      rw [hop_eq, add_apply, add_apply, smul_apply, inner_add_right, inner_add_right,
        inner_smul_right, Complex.add_re, Complex.add_re, show (6 : ℂ) = ((6 : ℝ) : ℂ) by norm_num,
        Complex.re_ofReal_mul, ← hQ₂.norm_sq_eq_re_inner, ← hQu.norm_sq_eq_re_inner,
        ← hP₁₂.norm_sq_eq_re_inner, hP₁₂_v]
    rw [← hre_op, hre_exp, hv_norm, one_pow, mul_one, hQ₂_sq, hQu_sq]
    nlinarith [hv_norm_sq, hquad]
  have hf_lt1 : ∀ x : ℝ, 0 ≤ x → (1 / (8 : ℝ)) * gapAuxFn 8 x <
      ham.spectralGap / (6 * (8 : ℝ) * (ham.nonCommuteIndex : ℝ) ^ 2) := fun x hx ↦ by
    have h1 : (1 / (8 : ℝ)) * gapAuxFn 8 x < 1 / 8 := by nlinarith [gapAuxFn_lt_one (m := 8) hx]
    have h2 : (1 / 8 : ℝ) < ham.spectralGap / (6 * (8 : ℝ) * (ham.nonCommuteIndex : ℝ) ^ 2) := by
      rw [hg1]; norm_num; linarith
    exact h1.trans h2
  exact ⟨G, inst, ham, M, hcomm_vac, hM_cov, hM_disj, hne_Q₀, hg1, hgap_gt6,
    hf_lt1 _ (by positivity), hf_lt1 _ (by positivity)⟩

end Counterexample

section TwoLocalCorollaries

variable {V : Type*}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma mem_edgeSet_hypergraphOfSimpleGraph (G' : SimpleGraph V) (e : Set V) :
    e ∈ E(hypergraphOfSimpleGraph G') ↔ ∃ u v : V, G'.Adj u v ∧ e = {u, v} := Iff.rfl

/-- For a frustration-free Hamiltonian on a 2-local simple graph `G'` where disjoint edges
commute, the non-commutation index satisfies `g(H) ≤ 2 Δ(G') - 2`. -/
theorem nonCommuteIndex_le_two_mul_maxDegree_sub_two [Fintype V]
    (G' : SimpleGraph V) [DecidableRel G'.Adj]
    [Fintype E(hypergraphOfSimpleGraph G')]
    (ham : FrustrationFreeHam E(hypergraphOfSimpleGraph G') H)
    (hcomm : ∀ ⦃e₁ e₂ : E(hypergraphOfSimpleGraph G')⦄,
      Disjoint e₁.1 e₂.1 → Commute (ham.proj e₁) (ham.proj e₂)) :
    ham.nonCommuteIndex ≤ 2 * G'.maxDegree - 2 := by
  classical
  refine nonCommuteIndex_le_of_forall_card_le ham fun e ↦ ?_
  obtain ⟨u, v, huv, he_eq⟩ := (mem_edgeSet_hypergraphOfSimpleGraph G' e.1).mp e.2
  let adjSet (a b : V) : Finset E(hypergraphOfSimpleGraph G') :=
    ((G'.neighborFinset a).erase b).attach.image fun w ↦
      ⟨{a, w.1}, ⟨a, w.1, (G'.mem_neighborFinset a w.1).mp (Finset.mem_of_mem_erase w.2), rfl⟩⟩
  have hmem_adj : ∀ {a b : V} {e' : E(hypergraphOfSimpleGraph G')} (z : V),
      G'.Adj a z → z ≠ b → ({a, z} : Set V) = e'.1 → e' ∈ adjSet a b := by
    intro a b e' z haz hzb hset
    refine Finset.mem_image.mpr ⟨⟨z, Finset.mem_erase.mpr
      ⟨hzb, (G'.mem_neighborFinset a z).mpr haz⟩⟩, Finset.mem_attach _ _, ?_⟩
    apply Subtype.ext; change ({a, z} : Set V) = e'.1; exact hset
  have hcard_adj : ∀ {a b : V}, G'.Adj a b → #(adjSet a b) ≤ G'.maxDegree - 1 := by
    intro a b hab
    calc #(adjSet a b) ≤ #(((G'.neighborFinset a).erase b).attach) := Finset.card_image_le
      _ = #(G'.neighborFinset a) - 1 := by
        rw [Finset.card_attach, Finset.card_erase_of_mem ((G'.mem_neighborFinset a b).mpr hab)]
      _ ≤ G'.maxDegree - 1 := by
        rw [G'.card_neighborFinset_eq_degree a]
        exact Nat.sub_le_sub_right (G'.degree_le_maxDegree a) 1
  refine ⟨adjSet u v ∪ adjSet v u, ?_, fun e' hne hnc ↦ ?_⟩
  · have hsum := Nat.add_le_add (hcard_adj huv) (hcard_adj huv.symm)
    exact (Finset.card_union_le _ _).trans (by omega)
  · obtain ⟨w, hwe', hwe⟩ := Set.not_disjoint_iff.mp fun hd ↦ hnc (hcomm hd).eq
    obtain ⟨x, y, hxy, he'_eq⟩ := (mem_edgeSet_hypergraphOfSimpleGraph G' e'.1).mp e'.2
    rw [he_eq] at hwe; rw [he'_eq] at hwe'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hwe hwe'
    rw [Finset.mem_union]
    rcases hwe with rfl | rfl
    · left
      rcases hwe' with rfl | rfl
      · exact hmem_adj y hxy (fun hy ↦ hne (Subtype.ext (by rw [he'_eq, he_eq, hy]))) he'_eq.symm
      · exact hmem_adj x hxy.symm (fun hx ↦ hne (Subtype.ext (by
          rw [he'_eq, he_eq, hx, Set.pair_comm]))) (by rw [he'_eq, Set.pair_comm])
    · right
      rcases hwe' with rfl | rfl
      · exact hmem_adj y hxy (fun hy ↦ hne (Subtype.ext (by
          rw [he'_eq, he_eq, hy, Set.pair_comm]))) he'_eq.symm
      · exact hmem_adj x hxy.symm (fun hx ↦ hne (Subtype.ext (by rw [he'_eq, he_eq, hx])))
          (by rw [he'_eq, Set.pair_comm])

/-- Theorem 1 corollary for 2-local Hamiltonians on simple graphs
(Eq. `\label{eq:SpectralGapMat2local}`). -/
theorem matchingVerificationOp_spectralGap_twoLocal_ge [FiniteDimensional ℂ H]
    [Fintype V] (G' : SimpleGraph V) [DecidableRel G'.Adj]
    [Fintype E(hypergraphOfSimpleGraph G')]
    {ham : FrustrationFreeHam E(hypergraphOfSimpleGraph G') H}
    {Ω_bond : E(hypergraphOfSimpleGraph G') → (H →L[ℂ] H)}
    (hprot : IsLocalBondProtocol (hypergraphOfSimpleGraph G') ham Ω_bond)
    {m : ℕ} {M : Fin m → Set (Set V)}
    (hM : IsHypergraphMatchingCover (hypergraphOfSimpleGraph G') m M)
    (hne : ham.groundProjector ≠ 1) (hg : 1 ≤ ham.nonCommuteIndex)
    (hΔ : 2 ≤ G'.maxDegree)
    (hγ : ham.spectralGap ≤ (2 * (G'.maxDegree : ℝ) - 2) ^ 2) :
    minBondSpectralGap (hypergraphOfSimpleGraph G') ham Ω_bond * ham.spectralGap /
        (24 * (m : ℝ) * ((G'.maxDegree : ℝ) - 1) ^ 2) ≤
      subspaceSpectralGap ham.groundProjector
        (uniformMatchingVerificationOp (hypergraphOfSimpleGraph G') Ω_bond M) := by
  let G := hypergraphOfSimpleGraph G'
  set γ := ham.spectralGap
  set g := (ham.nonCommuteIndex : ℝ)
  set Δ := (G'.maxDegree : ℝ)
  have hm2 : 2 ≤ m := two_le_of_nonCommuteIndex_pos G hprot.commute_proj hM hg
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hγ_pos : 0 < γ := (spectralGap_pos_iff_groundProjector_ne_one ham).mpr hne
  have hν_nn : 0 ≤ minBondSpectralGap G ham Ω_bond := (maxBondBeta_le_one G hprot).2
  have hg_le_nat := nonCommuteIndex_le_two_mul_maxDegree_sub_two G' ham hprot.commute_proj
  have hg_le : g ≤ 2 * Δ - 2 := by
    have hcast : (ham.nonCommuteIndex : ℝ) ≤ ((2 * G'.maxDegree - 2 : ℕ) : ℝ) := by
      exact_mod_cast hg_le_nat
    have hsub : ((2 * G'.maxDegree - 2 : ℕ) : ℝ) = 2 * Δ - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ 2 * G'.maxDegree), Nat.cast_mul]; norm_num [Δ]
    exact hcast.trans_eq hsub
  have hg_pos : 0 < g := by
    have h1 : (1 : ℝ) ≤ g := by dsimp [g]; exact_mod_cast hg
    linarith
  have hΔ2 : 2 ≤ Δ := by dsimp [Δ]; exact_mod_cast hΔ
  have h2Δ_pos : 0 < 2 * Δ - 2 := by linarith
  have hx_le_g : γ / (2 * Δ - 2) ^ 2 ≤ γ / g ^ 2 :=
    div_le_div_of_nonneg_left hγ_pos.le (sq_pos_of_pos hg_pos) (pow_le_pow_left₀ hg_pos.le hg_le 2)
  have hx0 : 0 ≤ γ / (2 * Δ - 2) ^ 2 := by positivity
  have hlin := (gapAuxFn_ge_linear_of_le_one (m := m) hx0
    ((div_le_one (sq_pos_of_pos h2Δ_pos)).mpr hγ)).2
  have hthm1 := matchingVerificationOp_spectralGap_ge G hprot hM hne hg
  have hstep :
      minBondSpectralGap G ham Ω_bond / (m : ℝ) * gapAuxFn m (γ / (2 * Δ - 2) ^ 2) ≤
        subspaceSpectralGap ham.groundProjector (uniformMatchingVerificationOp G Ω_bond M) :=
    (mul_le_mul_of_nonneg_left (gapAuxFn_mono hx0 hx_le_g) (by positivity)).trans
      (hthm1.2.trans hthm1.1)
  have heq : minBondSpectralGap G ham Ω_bond * γ / (24 * (m : ℝ) * (Δ - 1) ^ 2) =
      minBondSpectralGap G ham Ω_bond / (m : ℝ) * ((γ / (2 * Δ - 2) ^ 2) / 6) := by
    field_simp [hm_pos.ne', show Δ - 1 ≠ 0 by linarith, show 2 * Δ - 2 ≠ 0 by linarith]; ring
  rw [heq]
  exact (mul_le_mul_of_nonneg_left hlin (by positivity)).trans hstep

/-- Vizing-based 2-local corollary: when `m ≤ G'.maxDegree + 1`, the spectral gap is bounded below
by `ν_E γ / (24 (Δ + 1)(Δ - 1)²) ≥ ν_E γ / (24 Δ³)`. -/
theorem matchingVerificationOp_spectralGap_twoLocal_vizing_ge [FiniteDimensional ℂ H]
    [Fintype V] (G' : SimpleGraph V) [DecidableRel G'.Adj]
    [Fintype E(hypergraphOfSimpleGraph G')]
    {ham : FrustrationFreeHam E(hypergraphOfSimpleGraph G') H}
    {Ω_bond : E(hypergraphOfSimpleGraph G') → (H →L[ℂ] H)}
    (hprot : IsLocalBondProtocol (hypergraphOfSimpleGraph G') ham Ω_bond)
    {m : ℕ} {M : Fin m → Set (Set V)}
    (hM : IsHypergraphMatchingCover (hypergraphOfSimpleGraph G') m M)
    (hm_le : m ≤ G'.maxDegree + 1)
    (hne : ham.groundProjector ≠ 1) (hg : 1 ≤ ham.nonCommuteIndex)
    (hΔ : 2 ≤ G'.maxDegree)
    (hγ : ham.spectralGap ≤ (2 * (G'.maxDegree : ℝ) - 2) ^ 2) :
    minBondSpectralGap (hypergraphOfSimpleGraph G') ham Ω_bond * ham.spectralGap /
        (24 * ((G'.maxDegree : ℝ) + 1) * ((G'.maxDegree : ℝ) - 1) ^ 2) ≤
      subspaceSpectralGap ham.groundProjector
        (uniformMatchingVerificationOp (hypergraphOfSimpleGraph G') Ω_bond M) ∧
      minBondSpectralGap (hypergraphOfSimpleGraph G') ham Ω_bond * ham.spectralGap /
          (24 * (G'.maxDegree : ℝ) ^ 3) ≤
        minBondSpectralGap (hypergraphOfSimpleGraph G') ham Ω_bond * ham.spectralGap /
          (24 * ((G'.maxDegree : ℝ) + 1) * ((G'.maxDegree : ℝ) - 1) ^ 2) := by
  let G := hypergraphOfSimpleGraph G'
  have hm2 : 2 ≤ m := two_le_of_nonCommuteIndex_pos G hprot.commute_proj hM hg
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_cast : (m : ℝ) ≤ (G'.maxDegree : ℝ) + 1 := by exact_mod_cast hm_le
  have hΔ2 : (2 : ℝ) ≤ (G'.maxDegree : ℝ) := by exact_mod_cast hΔ
  have hΔsub : (0 : ℝ) < (G'.maxDegree : ℝ) - 1 := by linarith
  have hν_nn : 0 ≤ minBondSpectralGap G ham Ω_bond := (maxBondBeta_le_one G hprot).2
  have hγ_pos : 0 < ham.spectralGap :=
    (spectralGap_pos_iff_groundProjector_ne_one ham).mpr hne
  have hnum_nn : 0 ≤ minBondSpectralGap G ham Ω_bond * ham.spectralGap :=
    mul_nonneg hν_nn hγ_pos.le
  have h1 :
      minBondSpectralGap G ham Ω_bond * ham.spectralGap /
          (24 * ((G'.maxDegree : ℝ) + 1) * ((G'.maxDegree : ℝ) - 1) ^ 2) ≤
        minBondSpectralGap G ham Ω_bond * ham.spectralGap /
          (24 * (m : ℝ) * ((G'.maxDegree : ℝ) - 1) ^ 2) :=
    div_le_div_of_nonneg_left hnum_nn (by positivity)
      (by nlinarith [sq_nonneg ((G'.maxDegree : ℝ) - 1)])
  have h2 :
      minBondSpectralGap G ham Ω_bond * ham.spectralGap / (24 * (G'.maxDegree : ℝ) ^ 3) ≤
        minBondSpectralGap G ham Ω_bond * ham.spectralGap /
          (24 * ((G'.maxDegree : ℝ) + 1) * ((G'.maxDegree : ℝ) - 1) ^ 2) :=
    div_le_div_of_nonneg_left hnum_nn (by positivity) (by nlinarith)
  exact ⟨h1.trans (matchingVerificationOp_spectralGap_twoLocal_ge G' hprot hM hne hg hΔ hγ), h2⟩

/-- Existential optimal-coloring realization of the 2-local Vizing bound (`EVGS.tex:853-857`):
using a pairwise-disjoint optimal matching cover of size `m = χ'(G') ≤ Δ(G') + 1`. -/
theorem exists_optimal_matchingVerificationOp_spectralGap_twoLocal_vizing_ge
    [FiniteDimensional ℂ H] [Fintype V] (G' : SimpleGraph V) [DecidableRel G'.Adj]
    [Fintype E(hypergraphOfSimpleGraph G')]
    {ham : FrustrationFreeHam E(hypergraphOfSimpleGraph G') H}
    {Ω_bond : E(hypergraphOfSimpleGraph G') → (H →L[ℂ] H)}
    (hprot : IsLocalBondProtocol (hypergraphOfSimpleGraph G') ham Ω_bond)
    (hne : ham.groundProjector ≠ 1) (hg : 1 ≤ ham.nonCommuteIndex)
    (hΔ : 2 ≤ G'.maxDegree)
    (hγ : ham.spectralGap ≤ (2 * (G'.maxDegree : ℝ) - 2) ^ 2) :
    let G := hypergraphOfSimpleGraph G'
    let m := G.chromaticIndex
    ∃ M : Fin m → Set (Set V),
      m ≤ G'.maxDegree + 1 ∧
      IsHypergraphMatchingCover G m M ∧
      (Pairwise fun l₁ l₂ ↦ Disjoint (M l₁) (M l₂)) ∧
      minBondSpectralGap G ham Ω_bond * ham.spectralGap /
          (24 * ((G'.maxDegree : ℝ) + 1) * ((G'.maxDegree : ℝ) - 1) ^ 2) ≤
        subspaceSpectralGap ham.groundProjector (uniformMatchingVerificationOp G Ω_bond M) ∧
      minBondSpectralGap G ham Ω_bond * ham.spectralGap / (24 * (G'.maxDegree : ℝ) ^ 3) ≤
        minBondSpectralGap G ham Ω_bond * ham.spectralGap /
          (24 * ((G'.maxDegree : ℝ) + 1) * ((G'.maxDegree : ℝ) - 1) ^ 2) := by
  let G := hypergraphOfSimpleGraph G'
  obtain ⟨M, hM, hdisj⟩ :=
    exists_pairwiseDisjoint_matchingCover_chromaticIndex G (Set.toFinite E(G))
  have hm_le : G.chromaticIndex ≤ G'.maxDegree + 1 := (vizing_chromaticIndex_bounds G').2
  have hvizing := matchingVerificationOp_spectralGap_twoLocal_vizing_ge G' hprot hM hm_le hne hg hΔ
    hγ
  exact ⟨M, hm_le, hM, hdisj, hvizing.1, hvizing.2⟩

end TwoLocalCorollaries

end Papers.arxiv_2206_15292
