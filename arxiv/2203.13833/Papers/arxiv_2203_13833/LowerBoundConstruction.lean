module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, John Haslegrave, Ross J.
   Kang, "When removing an independent set is optimal for reducing the chromatic number",
   arXiv:2203.13833, https://arxiv.org/abs/2203.13833, DOI:
   https://doi.org/10.1016/j.ejc.2023.103781. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.VertexStability.Defs

import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Lower Bound Construction for Chromatic Vertex Stability (`Δ = χ + Θ(√χ)`)

Formalization under standard Lean axioms of Section 3 (lines 221–272) and the `12`-vertex
benchmark of Section 5 (Figure 7, lines 540, 557–588) of Stijn Cambie, John Haslegrave, and Ross
J. Kang, *When removing an independent set is optimal for reducing the chromatic number*
(*European J. Combin.* **115** (2024), 103781, `arXiv:2203.13833v2`, source `ivs5.tex`):

1. **Ceiling square-root parameter (`Papers.arxiv_2203_13833.sqrtBoundParam`)**: computable
   `a = if χ = 0 then 0 else (χ - 1).sqrt + 1`, equal to `⌈Real.sqrt (χ : ℝ)⌉₊`
   (`Papers.arxiv_2203_13833.sqrtBoundParam_eq_ceil_sqrt`), with quadratic bounds
   `(a - 1) ^ 2 < χ ≤ a ^ 2` (`1 ≤ χ`), `⌈(χ : ℝ) / (a : ℝ)⌉₊ = (χ + a - 1) / a`, bounds for
   `4 ≤ χ` and `7 ≤ χ`, and `ℕ`-to-`ℤ` cast agreement
   (`Papers.arxiv_2203_13833.maxDegree_formula_intCast`).
2. **Parameterized graph (`Papers.arxiv_2203_13833.sqrtBoundGraph`)**: computable graph on
   `Fin χ ⊕ (Fin m × (Fin (χ - 2) ⊕ Fin (sqrtBoundParam χ)))` with central `K_χ` partitioned
   modulo `a` into `a` nonempty fibers `V_r` and `m` disjoint copies of `K_{χ - 2} ∨ a K_1`
   joined fiberwise to `V_r`. For `4 ≤ χ`: `cliqueNum = χ`, `chromaticNumber = χ`,
   `indepChromaticVertexStability = m + 1`; for `4 ≤ χ` and `1 ≤ m`:
   `chromaticVertexStability = 2` and
   `maxDegree = max (χ - 1 + m) (χ - 2 + ⌈(χ : ℝ) / (⌈Real.sqrt (χ : ℝ)⌉₊ : ℝ)⌉₊)`.
3. **Lower-bound results and benchmark**: Proposition 9 (`m = 2`, illustrated in Figure 1),
   Remark 10 (`m = ⌈χ / ⌈√χ⌉⌉₊ - 1`, unbounded additive gap plus `χ = 4` degree sharpness
   `Papers.arxiv_2203_13833.maxDegree_sqrtBoundGraph_four_ceil_sub_one_lt_two`), and Figure 7
   (`Papers.arxiv_2203_13833.fig5Graph` on `Fin 12` with `Δ = 5, χ = ω = 4, vs_χ = 2, ivs_χ = 3`).

## Main declarations

- **Ceiling square-root arithmetic**:
  `Papers.arxiv_2203_13833.sqrtBoundParam`,
  `Papers.arxiv_2203_13833.sqrtBoundParam_def`,
  `Papers.arxiv_2203_13833.sqrtBoundParam_zero`,
  `Papers.arxiv_2203_13833.sqrtBoundParam_of_one_le`,
  `Papers.arxiv_2203_13833.sqrtBoundParam_sq_bounds`,
  `Papers.arxiv_2203_13833.sqrtBoundParam_eq_ceil_sqrt`,
  `Papers.arxiv_2203_13833.ceil_sqrt_eq_nat_sqrt_add_one`,
  `Papers.arxiv_2203_13833.ceil_sqrt_sq_bounds`,
  `Papers.arxiv_2203_13833.ceil_div_ceil_sqrt_eq`,
  `Papers.arxiv_2203_13833.sqrtBoundParam_bounds_of_four_le`,
  `Papers.arxiv_2203_13833.three_le_ceil_div_ceil_sqrt`,
  `Papers.arxiv_2203_13833.maxDegree_formula_intCast`.
- **Graph construction and adjacency API**:
  `Papers.arxiv_2203_13833.sqrtBoundGraph`,
  `Papers.arxiv_2203_13833.instDecidableRelSqrtBoundGraph`,
  `Papers.arxiv_2203_13833.sqrtBoundGraph_def`,
  `Papers.arxiv_2203_13833.sqrtBoundGraph_adj_inl_inl`,
  `Papers.arxiv_2203_13833.sqrtBoundGraph_adj_inl_inr_inr`,
  `Papers.arxiv_2203_13833.not_sqrtBoundGraph_adj_inl_inr_inl`,
  `Papers.arxiv_2203_13833.sqrtBoundGraph_adj_inr_inr_inl`,
  `Papers.arxiv_2203_13833.not_sqrtBoundGraph_adj_inr_inl_inl`,
  `Papers.arxiv_2203_13833.sqrtBoundGraph_adj_inr_inl_inr_inl`,
  `Papers.arxiv_2203_13833.sqrtBoundGraph_adj_inr_inl_inr_inr`,
  `Papers.arxiv_2203_13833.sqrtBoundGraph_adj_inr_inr_inr_inl`,
  `Papers.arxiv_2203_13833.not_sqrtBoundGraph_adj_inr_inr_inr_inr`.
- **Exact invariants**:
  `Papers.arxiv_2203_13833.maxDegree_sqrtBoundGraph`,
  `Papers.arxiv_2203_13833.maxDegree_sqrtBoundGraph_two`,
  `Papers.arxiv_2203_13833.maxDegree_sqrtBoundGraph_two_intCast`,
  `Papers.arxiv_2203_13833.cliqueNum_sqrtBoundGraph`,
  `Papers.arxiv_2203_13833.colorable_sqrtBoundGraph`,
  `Papers.arxiv_2203_13833.chromaticNumber_sqrtBoundGraph`,
  `Papers.arxiv_2203_13833.chromaticVertexStability_sqrtBoundGraph`,
  `Papers.arxiv_2203_13833.indepChromaticVertexStability_sqrtBoundGraph`,
  `Papers.arxiv_2203_13833.chromaticVertexStability_sqrtBoundGraph_two`,
  `Papers.arxiv_2203_13833.indepChromaticVertexStability_sqrtBoundGraph_two`.
- **Main lower-bound results, unbounded gap, and `Fin 12` benchmark**:
  `Papers.arxiv_2203_13833.exists_graph_chi_add_sqrt_bound`,
  `Papers.arxiv_2203_13833.exists_graph_chi_add_sqrt_bound_fin`,
  `Papers.arxiv_2203_13833.exists_graph_chi_add_sqrt_bound_fin_exact`,
  `Papers.arxiv_2203_13833.chromaticVertexStability_sqrtBoundGraph_ceil_sub_one`,
  `Papers.arxiv_2203_13833.indepChromaticVertexStability_sqrtBoundGraph_ceil_sub_one`,
  `Papers.arxiv_2203_13833.maxDegree_sqrtBoundGraph_ceil_sub_one`,
  `Papers.arxiv_2203_13833.maxDegree_sqrtBoundGraph_ceil_sub_one_eq_two`,
  `Papers.arxiv_2203_13833.maxDegree_sqrtBoundGraph_four_ceil_sub_one_lt_two`,
  `Papers.arxiv_2203_13833.exists_unbounded_indep_sub_chromaticVertexStability`,
  `Papers.arxiv_2203_13833.sqrtBoundParam_four`,
  `Papers.arxiv_2203_13833.fig5Equiv`,
  `Papers.arxiv_2203_13833.fig5Equiv_def`,
  `Papers.arxiv_2203_13833.fig5Graph`,
  `Papers.arxiv_2203_13833.instDecidableRelFig5Graph`,
  `Papers.arxiv_2203_13833.fig5Graph_def`,
  `Papers.arxiv_2203_13833.fig5Graph_adj`,
  `Papers.arxiv_2203_13833.fig5GraphIso`,
  `Papers.arxiv_2203_13833.cliqueNum_fig5Graph`,
  `Papers.arxiv_2203_13833.maxDegree_fig5Graph`,
  `Papers.arxiv_2203_13833.chromaticNumber_fig5Graph`,
  `Papers.arxiv_2203_13833.chromaticVertexStability_fig5Graph`,
  `Papers.arxiv_2203_13833.indepChromaticVertexStability_fig5Graph`.

## Source correspondence

Corresponds to `ivs5.tex` (`arXiv:2203.13833v2`), Section 3 (lines 221–272) and Section 5
(Figure 7, lines 540, 557–588):
- Proposition 9 (lines 223–266) and Figure 1 (lines 83–121):
  `Papers.arxiv_2203_13833.sqrtBoundGraph`,
  `Papers.arxiv_2203_13833.cliqueNum_sqrtBoundGraph`,
  `Papers.arxiv_2203_13833.chromaticNumber_sqrtBoundGraph`,
  `Papers.arxiv_2203_13833.chromaticVertexStability_sqrtBoundGraph`,
  `Papers.arxiv_2203_13833.indepChromaticVertexStability_sqrtBoundGraph`,
  `Papers.arxiv_2203_13833.maxDegree_sqrtBoundGraph_two`,
  `Papers.arxiv_2203_13833.maxDegree_sqrtBoundGraph_two_intCast`,
  `Papers.arxiv_2203_13833.exists_graph_chi_add_sqrt_bound`,
  `Papers.arxiv_2203_13833.exists_graph_chi_add_sqrt_bound_fin`,
  `Papers.arxiv_2203_13833.exists_graph_chi_add_sqrt_bound_fin_exact`.
- Remark 10 (lines 268–272):
  `Papers.arxiv_2203_13833.chromaticVertexStability_sqrtBoundGraph_ceil_sub_one`,
  `Papers.arxiv_2203_13833.indepChromaticVertexStability_sqrtBoundGraph_ceil_sub_one`,
  `Papers.arxiv_2203_13833.maxDegree_sqrtBoundGraph_ceil_sub_one`,
  `Papers.arxiv_2203_13833.maxDegree_sqrtBoundGraph_ceil_sub_one_eq_two`,
  `Papers.arxiv_2203_13833.maxDegree_sqrtBoundGraph_four_ceil_sub_one_lt_two`,
  `Papers.arxiv_2203_13833.exists_unbounded_indep_sub_chromaticVertexStability`.
- Figure 7 (lines 557–588; named `fig5Graph` from the v1 figure counter):
  `Papers.arxiv_2203_13833.fig5Graph`,
  `Papers.arxiv_2203_13833.fig5GraphIso`,
  `Papers.arxiv_2203_13833.cliqueNum_fig5Graph`,
  `Papers.arxiv_2203_13833.maxDegree_fig5Graph`,
  `Papers.arxiv_2203_13833.chromaticNumber_fig5Graph`,
  `Papers.arxiv_2203_13833.chromaticVertexStability_fig5Graph`,
  `Papers.arxiv_2203_13833.indepChromaticVertexStability_fig5Graph`.

## Formalization notes

None for Proposition 9 or Figure 7.
In Remark 10 (lines 268–272), `m_χ = ⌈χ / ⌈√χ⌉⌉₊ - 1` copies gives `chromaticVertexStability = 2`
and `indepChromaticVertexStability = ⌈χ / ⌈√χ⌉⌉₊` for all `4 ≤ χ`, and attains the same maximum
degree `χ + max 1 (⌈χ / ⌈√χ⌉⌉₊ - 2)` as `m = 2` whenever `7 ≤ χ` (`2 ≤ m_χ`); for `4 ≤ χ ≤ 6`,
`m_χ = 1` gives maximum degree `χ` rather than `χ + 1` (witnessed at `χ = 4` by
`Papers.arxiv_2203_13833.maxDegree_sqrtBoundGraph_four_ceil_sub_one_lt_two`).
-/

public section

namespace Papers.arxiv_2203_13833

open SimpleGraph
open scoped Finset

/-! ### 1. Ceiling Square-Root Parameter and Ratio Arithmetic -/

section Parameters

/-- Computable partition parameter `a = if χ = 0 then 0 else (χ - 1).sqrt + 1` for
`sqrtBoundGraph`, equal to `⌈Real.sqrt (χ : ℝ)⌉₊` for every `χ : ℕ`. -/
def sqrtBoundParam (χ : ℕ) : ℕ := if χ = 0 then 0 else (χ - 1).sqrt + 1

/-- Definitional expansion of `sqrtBoundParam`. -/
lemma sqrtBoundParam_def (χ : ℕ) :
    sqrtBoundParam χ = if χ = 0 then 0 else (χ - 1).sqrt + 1 := by rfl

@[simp] theorem sqrtBoundParam_zero : sqrtBoundParam 0 = 0 := by rfl

/-- For `1 ≤ χ`, `sqrtBoundParam χ` equals `(χ - 1).sqrt + 1`. -/
theorem sqrtBoundParam_of_one_le {χ : ℕ} (hχ : 1 ≤ χ) :
    sqrtBoundParam χ = (χ - 1).sqrt + 1 := by
  simp [sqrtBoundParam_def, show χ ≠ 0 by omega]

/-- Exact quadratic sandwich `(sqrtBoundParam χ - 1) ^ 2 < χ ≤ sqrtBoundParam χ ^ 2` for every
`1 ≤ χ`. -/
theorem sqrtBoundParam_sq_bounds {χ : ℕ} (hχ : 1 ≤ χ) :
    (sqrtBoundParam χ - 1) ^ 2 < χ ∧ χ ≤ sqrtBoundParam χ ^ 2 := by
  rw [sqrtBoundParam_of_one_le hχ, Nat.add_sub_cancel, sq, sq]
  have hle : (χ - 1).sqrt * (χ - 1).sqrt ≤ χ - 1 := Nat.sqrt_le (χ - 1)
  have hlt : χ - 1 < ((χ - 1).sqrt + 1) * ((χ - 1).sqrt + 1) := Nat.lt_succ_sqrt (χ - 1)
  omega

/-- At `χ = 4`, `sqrtBoundParam 4` equals `2`. -/
@[simp] theorem sqrtBoundParam_four : sqrtBoundParam 4 = 2 := by
  obtain ⟨hlt, hle⟩ := sqrtBoundParam_sq_bounds (χ := 4) (by decide)
  rw [sqrtBoundParam_of_one_le (by decide)] at hlt hle ⊢
  rw [Nat.add_sub_cancel] at hlt
  set s := (4 - 1).sqrt; have : s = 1 := by nlinarith
  omega

/-- Exact agreement `sqrtBoundParam χ = ⌈Real.sqrt (χ : ℝ)⌉₊` for every `χ : ℕ`. -/
theorem sqrtBoundParam_eq_ceil_sqrt (χ : ℕ) : sqrtBoundParam χ = ⌈Real.sqrt (χ : ℝ)⌉₊ := by
  rcases Nat.eq_zero_or_pos χ with rfl | hpos
  · simp
  · symm
    have ha_pos : sqrtBoundParam χ ≠ 0 := by rw [sqrtBoundParam_of_one_le hpos]; omega
    obtain ⟨hlt, hle⟩ := sqrtBoundParam_sq_bounds hpos
    rw [Nat.ceil_eq_iff ha_pos]
    exact ⟨Real.lt_sqrt_of_sq_lt (by exact_mod_cast hlt),
      Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast hle⟩⟩

/-- Pure-`ℕ` characterization `⌈Real.sqrt (χ : ℝ)⌉₊ = (χ - 1).sqrt + 1` for `1 ≤ χ`. -/
theorem ceil_sqrt_eq_nat_sqrt_add_one {χ : ℕ} (hχ : 1 ≤ χ) :
    ⌈Real.sqrt (χ : ℝ)⌉₊ = (χ - 1).sqrt + 1 :=
  (sqrtBoundParam_eq_ceil_sqrt χ).symm.trans (sqrtBoundParam_of_one_le hχ)

/-- Quadratic characterization `(⌈√χ⌉₊ - 1) ^ 2 < χ ≤ ⌈√χ⌉₊ ^ 2` for `1 ≤ χ`. -/
theorem ceil_sqrt_sq_bounds {χ : ℕ} (hχ : 1 ≤ χ) :
    (⌈Real.sqrt (χ : ℝ)⌉₊ - 1) ^ 2 < χ ∧ χ ≤ ⌈Real.sqrt (χ : ℝ)⌉₊ ^ 2 :=
  sqrtBoundParam_eq_ceil_sqrt χ ▸ sqrtBoundParam_sq_bounds hχ

/-- Ceiling-division identity `⌈(χ : ℝ) / (⌈√χ⌉₊ : ℝ)⌉₊ = (χ + ⌈√χ⌉₊ - 1) / ⌈√χ⌉₊` for `1 ≤ χ`. -/
theorem ceil_div_ceil_sqrt_eq {χ : ℕ} (hχ : 1 ≤ χ) :
    ⌈(χ : ℝ) / (⌈Real.sqrt (χ : ℝ)⌉₊ : ℝ)⌉₊ =
      (χ + ⌈Real.sqrt (χ : ℝ)⌉₊ - 1) / ⌈Real.sqrt (χ : ℝ)⌉₊ := by
  set a := ⌈Real.sqrt (χ : ℝ)⌉₊
  have ha1 : 1 ≤ a := by dsimp [a]; rw [ceil_sqrt_eq_nat_sqrt_add_one hχ]; omega
  set b := (χ + a - 1) / a
  have hb1 : 1 ≤ b := (Nat.le_div_iff_mul_le ha1).mpr (by omega)
  obtain ⟨t, ht⟩ : ∃ t, b = t + 1 := ⟨b - 1, by omega⟩
  have hdiv : a * b + (χ + a - 1) % a = χ + a - 1 := Nat.div_add_mod (χ + a - 1) a
  have hmod : (χ + a - 1) % a < a := Nat.mod_lt (χ + a - 1) ha1
  have hab1 : a * b = t * a + a := by rw [ht]; ring
  have hab2 : a * b = b * a := Nat.mul_comm a b
  have hlow : (b - 1) * a < χ := by rw [show b - 1 = t by omega]; omega
  have hhigh : χ ≤ b * a := by omega
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  rw [Nat.ceil_eq_iff (by omega)]
  exact ⟨(lt_div_iff₀ ha_pos).mpr (by exact_mod_cast hlow),
    (div_le_iff₀ ha_pos).mpr (by exact_mod_cast hhigh)⟩

private lemma sqrtBoundParam_add_two_le {χ : ℕ} (hχ : 4 ≤ χ) : sqrtBoundParam χ + 2 ≤ χ := by
  obtain ⟨hlt, hle⟩ := sqrtBoundParam_sq_bounds (by omega : 1 ≤ χ)
  rw [sqrtBoundParam_of_one_le (by omega)] at hlt hle ⊢
  rw [Nat.add_sub_cancel] at hlt
  set s := (χ - 1).sqrt
  have hs1 : 1 ≤ s := by nlinarith
  by_cases hs2 : s = 1
  · omega
  · obtain ⟨u, hu⟩ : ∃ u, s = u + 2 := ⟨s - 2, by omega⟩
    rw [hu] at hlt ⊢; nlinarith

/-- Structural parameter inequalities for `4 ≤ χ`: writing `a = ⌈Real.sqrt (χ : ℝ)⌉₊`, one has
`2 ≤ a`, `a ≤ χ`, `2 ≤ ⌈(χ : ℝ) / (a : ℝ)⌉₊`, `⌈(χ : ℝ) / (a : ℝ)⌉₊ = (χ + a - 1) / a`, and
`a - 1 ≤ (χ + a - 1) / a`. -/
theorem sqrtBoundParam_bounds_of_four_le {χ : ℕ} (hχ : 4 ≤ χ) :
    2 ≤ ⌈Real.sqrt (χ : ℝ)⌉₊ ∧ ⌈Real.sqrt (χ : ℝ)⌉₊ ≤ χ ∧
      2 ≤ ⌈(χ : ℝ) / (⌈Real.sqrt (χ : ℝ)⌉₊ : ℝ)⌉₊ ∧
      ⌈(χ : ℝ) / (⌈Real.sqrt (χ : ℝ)⌉₊ : ℝ)⌉₊ =
        (χ + ⌈Real.sqrt (χ : ℝ)⌉₊ - 1) / ⌈Real.sqrt (χ : ℝ)⌉₊ ∧
      ⌈Real.sqrt (χ : ℝ)⌉₊ - 1 ≤ (χ + ⌈Real.sqrt (χ : ℝ)⌉₊ - 1) / ⌈Real.sqrt (χ : ℝ)⌉₊ := by
  have hceil := ceil_div_ceil_sqrt_eq (by omega : 1 ≤ χ)
  rw [← sqrtBoundParam_eq_ceil_sqrt χ] at hceil ⊢
  have ha_add2 := sqrtBoundParam_add_two_le hχ
  obtain ⟨hlt, hle⟩ := sqrtBoundParam_sq_bounds (by omega : 1 ≤ χ)
  have ha_eq := sqrtBoundParam_of_one_le (by omega : 1 ≤ χ)
  rw [ha_eq] at hlt hle; rw [Nat.add_sub_cancel] at hlt
  set s := (χ - 1).sqrt
  have ha2 : 2 ≤ sqrtBoundParam χ := by rw [ha_eq]; nlinarith
  have hb2 : 2 ≤ (χ + sqrtBoundParam χ - 1) / sqrtBoundParam χ :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hab : sqrtBoundParam χ - 1 ≤ (χ + sqrtBoundParam χ - 1) / sqrtBoundParam χ :=
    (Nat.le_div_iff_mul_le (by omega)).mpr <| by
      rw [ha_eq, Nat.add_sub_cancel, show χ + (s + 1) - 1 = χ + s by omega]; nlinarith
  exact ⟨ha2, by omega, hceil ▸ hb2, hceil, hab⟩

/-- For every `7 ≤ χ`, `3 ≤ ⌈(χ : ℝ) / (⌈Real.sqrt (χ : ℝ)⌉₊ : ℝ)⌉₊`. -/
theorem three_le_ceil_div_ceil_sqrt {χ : ℕ} (hχ : 7 ≤ χ) :
    3 ≤ ⌈(χ : ℝ) / (⌈Real.sqrt (χ : ℝ)⌉₊ : ℝ)⌉₊ := by
  obtain ⟨hlt, hle⟩ := sqrtBoundParam_sq_bounds (by omega : 1 ≤ χ)
  rw [sqrtBoundParam_of_one_le (by omega)] at hlt hle; rw [Nat.add_sub_cancel] at hlt
  rw [ceil_div_ceil_sqrt_eq (by omega), ← sqrtBoundParam_eq_ceil_sqrt χ,
    sqrtBoundParam_of_one_le (by omega)]
  set s := (χ - 1).sqrt
  refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
  rw [show χ + (s + 1) - 1 = χ + s by omega]
  by_cases hs2 : s ≤ 2
  · omega
  · obtain ⟨u, hu⟩ : ∃ u, s = u + 3 := ⟨s - 3, by omega⟩
    rw [hu] at hlt ⊢; nlinarith

/-- Exact agreement between the `ℕ` truncated-subtraction formula and the `ℤ` formula for
`χ + max 1 (⌈(χ : ℝ) / (⌈Real.sqrt (χ : ℝ)⌉₊ : ℝ)⌉₊ - 2)`. -/
theorem maxDegree_formula_intCast (χ : ℕ) :
    ((χ + max 1 (⌈(χ : ℝ) / (⌈Real.sqrt (χ : ℝ)⌉₊ : ℝ)⌉₊ - 2) : ℕ) : ℤ) =
      (χ : ℤ) + max 1 ((⌈(χ : ℝ) / (⌈Real.sqrt (χ : ℝ)⌉₊ : ℝ)⌉₊ : ℤ) - 2) := by
  omega

end Parameters

/-! ### 2. Unified Parameterized Graph `sqrtBoundGraph` and Modular Partition Fibers -/

section GraphDef

/-- Parameterized lower-bound graph on
`Fin χ ⊕ (Fin m × (Fin (χ - 2) ⊕ Fin (sqrtBoundParam χ)))` (`a = sqrtBoundParam χ`):
- `Sum.inl u` (`u : Fin χ`) forms a central clique $K_\chi$ partitioned into `a` fibers
  $V_r = \{u \in \mathrm{Fin}\,\chi \mid u \bmod a = r\}$ (`r : Fin a`);
- `Sum.inr (j, Sum.inl w)` (`j : Fin m`, `w : Fin (χ - 2)`) is copy `j` of $K_{\chi - 2}$;
- `Sum.inr (j, Sum.inr r)` (`j : Fin m`, `r : Fin a`) is copy `j` of the independent set $a K_1$,
  joined completely to copy `j` of $K_{\chi - 2}$ and joined to fiber $V_r$ of the central
  $K_\chi$. -/
def sqrtBoundGraph (χ m : ℕ) :
    SimpleGraph (Fin χ ⊕ (Fin m × (Fin (χ - 2) ⊕ Fin (sqrtBoundParam χ)))) where
  Adj
    | .inl u₁, .inl u₂ => u₁ ≠ u₂
    | .inl u, .inr (_, .inr r) => u.val % sqrtBoundParam χ = r.val
    | .inl _, .inr (_, .inl _) => False
    | .inr (_, .inr r), .inl u => u.val % sqrtBoundParam χ = r.val
    | .inr (_, .inl _), .inl _ => False
    | .inr (j₁, .inl w₁), .inr (j₂, .inl w₂) => j₁ = j₂ ∧ w₁ ≠ w₂
    | .inr (j₁, .inl _), .inr (j₂, .inr _) => j₁ = j₂
    | .inr (j₁, .inr _), .inr (j₂, .inl _) => j₁ = j₂
    | .inr (_, .inr _), .inr (_, .inr _) => False
  symm := ⟨fun x y h ↦ by
    rcases x with u₁ | ⟨j₁, w₁ | r₁⟩ <;> rcases y with u₂ | ⟨j₂, w₂ | r₂⟩ <;>
      simp_all [eq_comm]⟩
  loopless := ⟨fun x h ↦ by rcases x with u | ⟨j, w | r⟩ <;> simp at h⟩

/-- Definitional expansion of `(sqrtBoundGraph χ m).Adj`. -/
lemma sqrtBoundGraph_def (χ m : ℕ) :
    (sqrtBoundGraph χ m).Adj = fun x y ↦ match x, y with
      | .inl u₁, .inl u₂ => u₁ ≠ u₂
      | .inl u, .inr (_, .inr r) => u.val % sqrtBoundParam χ = r.val
      | .inl _, .inr (_, .inl _) => False
      | .inr (_, .inr r), .inl u => u.val % sqrtBoundParam χ = r.val
      | .inr (_, .inl _), .inl _ => False
      | .inr (j₁, .inl w₁), .inr (j₂, .inl w₂) => j₁ = j₂ ∧ w₁ ≠ w₂
      | .inr (j₁, .inl _), .inr (j₂, .inr _) => j₁ = j₂
      | .inr (j₁, .inr _), .inr (j₂, .inl _) => j₁ = j₂
      | .inr (_, .inr _), .inr (_, .inr _) => False := by rfl

@[simp, grind =] theorem sqrtBoundGraph_adj_inl_inl {χ m : ℕ} {u₁ u₂ : Fin χ} :
    (sqrtBoundGraph χ m).Adj (.inl u₁) (.inl u₂) ↔ u₁ ≠ u₂ := by rfl
@[simp, grind =] theorem sqrtBoundGraph_adj_inl_inr_inr {χ m : ℕ} {u : Fin χ} {j : Fin m}
    {r : Fin (sqrtBoundParam χ)} :
    (sqrtBoundGraph χ m).Adj (.inl u) (.inr (j, .inr r)) ↔ u.val % sqrtBoundParam χ = r.val := by
  rfl
@[simp] theorem not_sqrtBoundGraph_adj_inl_inr_inl {χ m : ℕ} (u : Fin χ) (j : Fin m)
    (w : Fin (χ - 2)) : ¬ (sqrtBoundGraph χ m).Adj (.inl u) (.inr (j, .inl w)) := by exact id
@[simp, grind =] theorem sqrtBoundGraph_adj_inr_inr_inl {χ m : ℕ} {j : Fin m}
    {r : Fin (sqrtBoundParam χ)} {u : Fin χ} :
    (sqrtBoundGraph χ m).Adj (.inr (j, .inr r)) (.inl u) ↔ u.val % sqrtBoundParam χ = r.val := by
  rfl
@[simp] theorem not_sqrtBoundGraph_adj_inr_inl_inl {χ m : ℕ} (j : Fin m) (w : Fin (χ - 2))
    (u : Fin χ) : ¬ (sqrtBoundGraph χ m).Adj (.inr (j, .inl w)) (.inl u) := by exact id
@[simp, grind =] theorem sqrtBoundGraph_adj_inr_inl_inr_inl {χ m : ℕ} {j₁ j₂ : Fin m}
    {w₁ w₂ : Fin (χ - 2)} :
    (sqrtBoundGraph χ m).Adj (.inr (j₁, .inl w₁)) (.inr (j₂, .inl w₂)) ↔ j₁ = j₂ ∧ w₁ ≠ w₂ := by
  rfl
@[simp, grind =] theorem sqrtBoundGraph_adj_inr_inl_inr_inr {χ m : ℕ} {j₁ j₂ : Fin m}
    {w : Fin (χ - 2)} {r : Fin (sqrtBoundParam χ)} :
    (sqrtBoundGraph χ m).Adj (.inr (j₁, .inl w)) (.inr (j₂, .inr r)) ↔ j₁ = j₂ := by rfl
@[simp, grind =] theorem sqrtBoundGraph_adj_inr_inr_inr_inl {χ m : ℕ} {j₁ j₂ : Fin m}
    {r : Fin (sqrtBoundParam χ)} {w : Fin (χ - 2)} :
    (sqrtBoundGraph χ m).Adj (.inr (j₁, .inr r)) (.inr (j₂, .inl w)) ↔ j₁ = j₂ := by rfl
@[simp] theorem not_sqrtBoundGraph_adj_inr_inr_inr_inr {χ m : ℕ} (j₁ j₂ : Fin m)
    (r₁ r₂ : Fin (sqrtBoundParam χ)) :
    ¬ (sqrtBoundGraph χ m).Adj (.inr (j₁, .inr r₁)) (.inr (j₂, .inr r₂)) := by exact id

/-- Computable decidable adjacency instance for `sqrtBoundGraph`. -/
scoped instance instDecidableRelSqrtBoundGraph (χ m : ℕ) : DecidableRel (sqrtBoundGraph χ m).Adj
  | .inl u₁, .inl u₂ => decidable_of_iff' (u₁ ≠ u₂) sqrtBoundGraph_adj_inl_inl
  | .inl u, .inr (_, .inr r) =>
      decidable_of_iff' (u.val % sqrtBoundParam χ = r.val) sqrtBoundGraph_adj_inl_inr_inr
  | .inl u, .inr (j, .inl w) => isFalse (not_sqrtBoundGraph_adj_inl_inr_inl u j w)
  | .inr (_, .inr r), .inl u =>
      decidable_of_iff' (u.val % sqrtBoundParam χ = r.val) sqrtBoundGraph_adj_inr_inr_inl
  | .inr (j, .inl w), .inl u => isFalse (not_sqrtBoundGraph_adj_inr_inl_inl j w u)
  | .inr (j₁, .inl w₁), .inr (j₂, .inl w₂) =>
      decidable_of_iff' (j₁ = j₂ ∧ w₁ ≠ w₂) sqrtBoundGraph_adj_inr_inl_inr_inl
  | .inr (j₁, .inl _), .inr (j₂, .inr _) =>
      decidable_of_iff' (j₁ = j₂) sqrtBoundGraph_adj_inr_inl_inr_inr
  | .inr (j₁, .inr _), .inr (j₂, .inl _) =>
      decidable_of_iff' (j₁ = j₂) sqrtBoundGraph_adj_inr_inr_inr_inl
  | .inr (j₁, .inr r₁), .inr (j₂, .inr r₂) =>
      isFalse (not_sqrtBoundGraph_adj_inr_inr_inr_inr j₁ j₂ r₁ r₂)

private abbrev SqrtBoundV (χ m : ℕ) :=
  Fin χ ⊕ (Fin m × (Fin (χ - 2) ⊕ Fin (sqrtBoundParam χ)))

private lemma card_filter_mod_eq {χ a : ℕ} (r : Fin a) :
    #(Finset.univ.filter fun u : Fin χ ↦ u.val % a = r.val) = (χ + a - 1 - r.val) / a := by
  have ha_pos : 0 < a := Nat.zero_lt_of_lt r.isLt
  set k := (χ + a - 1 - r.val) / a
  let emb : Fin k ↪ Fin χ :=
    { toFun := fun q ↦ ⟨q.val * a + r.val, by
        have hq : (q.val + 1) * a ≤ χ + a - 1 - r.val :=
          (Nat.le_div_iff_mul_le ha_pos).mp (by omega)
        have hmul : (q.val + 1) * a = q.val * a + a := Nat.succ_mul q.val a
        have hr_lt := r.isLt
        omega⟩
      inj' := fun q₁ q₂ h ↦ Fin.ext <| by
        have hv : q₁.val * a + r.val = q₂.val * a + r.val := congrArg Fin.val h
        exact Nat.eq_of_mul_eq_mul_right ha_pos (by omega) }
  have hmap : Finset.univ.map emb = Finset.univ.filter (fun u : Fin χ ↦ u.val % a = r.val) := by
    ext u
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
    refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun hmod ↦ ?_⟩
    · rw [← hq]; change (q.val * a + r.val) % a = r.val
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
    · have hdiv := Nat.div_add_mod u.val a
      have hu_lt := u.isLt
      have hr_lt := r.isLt
      have hmul := Nat.mul_comm a (u.val / a)
      have hq_le : (u.val / a + 1) * a ≤ χ + a - 1 - r.val := by rw [Nat.succ_mul]; omega
      have hq_lt : u.val / a < k := by
        have := (Nat.le_div_iff_mul_le ha_pos).mpr hq_le; omega
      exact ⟨⟨u.val / a, hq_lt⟩, Fin.ext (by change (u.val / a) * a + r.val = u.val; omega)⟩
  rw [← hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]

end GraphDef

/-! ### 3. Exact Invariants of `sqrtBoundGraph` -/

section DegreesAndMaxDegree

private lemma degree_sqrtBoundGraph_inl {χ m : ℕ} (hχ : 4 ≤ χ) (u : Fin χ) :
    (sqrtBoundGraph χ m).degree (.inl u) = χ - 1 + m := by
  have ha_pos : 0 < sqrtBoundParam χ := by rw [sqrtBoundParam_of_one_le (by omega)]; omega
  let r₀ : Fin (sqrtBoundParam χ) := ⟨u.val % sqrtBoundParam χ, Nat.mod_lt _ ha_pos⟩
  rw [← card_neighborFinset_eq_degree]
  let A : Finset (SqrtBoundV χ m) := (Finset.univ.erase u).image Sum.inl
  let B : Finset (SqrtBoundV χ m) := Finset.univ.image fun j : Fin m ↦ Sum.inr (j, Sum.inr r₀)
  have heq : (sqrtBoundGraph χ m).neighborFinset (.inl u) = A ∪ B := by
    ext x; rcases x with u' | ⟨j, w | r⟩
    · simp [mem_neighborFinset, A, B, ne_comm]
    · simp [mem_neighborFinset, A, B]
    · simp only [mem_neighborFinset, sqrtBoundGraph_adj_inl_inr_inr, Finset.mem_union,
        Finset.mem_image, Finset.mem_erase, reduceCtorEq, and_false, exists_false, Finset.mem_univ,
        true_and, Sum.inr.injEq, Prod.mk.injEq, exists_eq_left, false_or, A, B]
      exact ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun x ha hb ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hb; cases hEq
  rw [heq, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin,
    Finset.card_univ, Fintype.card_fin]
private lemma degree_sqrtBoundGraph_cliqueCopy {χ m : ℕ} (hχ : 4 ≤ χ) (j : Fin m)
    (w : Fin (χ - 2)) :
    (sqrtBoundGraph χ m).degree (.inr (j, .inl w)) = χ - 3 + sqrtBoundParam χ := by
  rw [← card_neighborFinset_eq_degree]
  let A : Finset (SqrtBoundV χ m) := (Finset.univ.erase w).image fun w' ↦ Sum.inr (j, Sum.inl w')
  let B : Finset (SqrtBoundV χ m) := Finset.univ.image fun r ↦ Sum.inr (j, Sum.inr r)
  have heq : (sqrtBoundGraph χ m).neighborFinset (.inr (j, .inl w)) = A ∪ B := by
    ext x; rcases x with u | ⟨j', w' | r⟩ <;> simp [mem_neighborFinset, A, B, eq_comm, and_comm]
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun x ha hb ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hb; cases hEq
  rw [heq, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
    Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
    Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, Fintype.card_fin,
    Finset.card_univ, Fintype.card_fin]; omega
private lemma degree_sqrtBoundGraph_indepCopy {χ m : ℕ} (j : Fin m)
    (r : Fin (sqrtBoundParam χ)) : (sqrtBoundGraph χ m).degree (.inr (j, .inr r)) =
      (χ - 2) + (χ + sqrtBoundParam χ - 1 - r.val) / sqrtBoundParam χ := by
  rw [← card_neighborFinset_eq_degree]
  let A : Finset (SqrtBoundV χ m) :=
    (Finset.univ.filter fun u : Fin χ ↦ u.val % sqrtBoundParam χ = r.val).image Sum.inl
  let B : Finset (SqrtBoundV χ m) := Finset.univ.image fun w ↦ Sum.inr (j, Sum.inl w)
  have heq : (sqrtBoundGraph χ m).neighborFinset (.inr (j, .inr r)) = A ∪ B := by
    ext x; rcases x with u | ⟨j', w | r'⟩ <;> simp [mem_neighborFinset, A, B, eq_comm]
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun x ha hb ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hb; cases hEq
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
    card_filter_mod_eq r, Finset.card_univ, Fintype.card_fin, Nat.add_comm]

/-- For every `4 ≤ χ` and `1 ≤ m`, the maximum degree of `sqrtBoundGraph χ m` equals
`max (χ - 1 + m) (χ - 2 + ⌈(χ : ℝ) / (⌈Real.sqrt (χ : ℝ)⌉₊ : ℝ)⌉₊)`. -/
theorem maxDegree_sqrtBoundGraph {χ m : ℕ} (hχ : 4 ≤ χ) (hm : 1 ≤ m) :
    (sqrtBoundGraph χ m).maxDegree =
      max (χ - 1 + m) (χ - 2 + ⌈(χ : ℝ) / (⌈Real.sqrt (χ : ℝ)⌉₊ : ℝ)⌉₊) := by
  obtain ⟨ha2, _, _, hceil, hab⟩ := sqrtBoundParam_bounds_of_four_le hχ
  rw [hceil]; rw [← sqrtBoundParam_eq_ceil_sqrt χ] at ha2 hab ⊢
  refine le_antisymm ((sqrtBoundGraph χ m).maxDegree_le_of_forall_degree_le _ ?_) (max_le ?_ ?_)
  · rintro (u | ⟨j, w | r⟩)
    · rw [degree_sqrtBoundGraph_inl hχ]; exact le_max_left _ _
    · rw [degree_sqrtBoundGraph_cliqueCopy hχ]; exact le_trans (by omega) (le_max_right _ _)
    · rw [degree_sqrtBoundGraph_indepCopy]
      have hdiv : (χ + sqrtBoundParam χ - 1 - r.val) / sqrtBoundParam χ ≤
          (χ + sqrtBoundParam χ - 1) / sqrtBoundParam χ := Nat.div_le_div_right (by omega)
      exact le_trans (by omega) (le_max_right _ _)
  · exact (degree_sqrtBoundGraph_inl hχ ⟨0, by omega⟩).symm.trans_le
      ((sqrtBoundGraph χ m).degree_le_maxDegree _)
  · have hdeg := degree_sqrtBoundGraph_indepCopy (χ := χ) ⟨0, hm⟩ ⟨0, by omega⟩
    simp only [Nat.sub_zero] at hdeg
    exact hdeg.symm.trans_le ((sqrtBoundGraph χ m).degree_le_maxDegree _)

/-- For `4 ≤ χ`, `(sqrtBoundGraph χ 2).maxDegree = χ + max 1 (⌈(χ : ℝ) / (⌈√χ⌉₊ : ℝ)⌉₊ - 2)`. -/
theorem maxDegree_sqrtBoundGraph_two {χ : ℕ} (hχ : 4 ≤ χ) :
    (sqrtBoundGraph χ 2).maxDegree =
      χ + max 1 (⌈(χ : ℝ) / (⌈Real.sqrt (χ : ℝ)⌉₊ : ℝ)⌉₊ - 2) := by
  rw [maxDegree_sqrtBoundGraph hχ (by omega)]
  have := (sqrtBoundParam_bounds_of_four_le hχ).2.2.1; omega

/-- Integer-cast form of `maxDegree_sqrtBoundGraph_two`. -/
theorem maxDegree_sqrtBoundGraph_two_intCast {χ : ℕ} (hχ : 4 ≤ χ) :
    ((sqrtBoundGraph χ 2).maxDegree : ℤ) =
      (χ : ℤ) + max 1 ((⌈(χ : ℝ) / (⌈Real.sqrt (χ : ℝ)⌉₊ : ℝ)⌉₊ : ℤ) - 2) := by
  rw [maxDegree_sqrtBoundGraph_two hχ, maxDegree_formula_intCast]

end DegreesAndMaxDegree

section CliqueAndChromatic

private lemma card_le_of_isClique_sqrtBoundGraph {χ m : ℕ} (hχ : 4 ≤ χ)
    {Q : Finset (SqrtBoundV χ m)} (hQ : (sqrtBoundGraph χ m).IsClique (Q : Set _)) : #Q ≤ χ := by
  by_cases hK : ∃ j : Fin m, ∃ w : Fin (χ - 2), Sum.inr (j, Sum.inl w) ∈ Q
  · obtain ⟨j, w₀, hw₀⟩ := hK
    let KW : Finset (SqrtBoundV χ m) :=
      Finset.univ.image fun w : Fin (χ - 2) ↦ Sum.inr (j, Sum.inl w)
    let AR : Finset (SqrtBoundV χ m) :=
      Q.filter fun x ↦ ∃ r : Fin (sqrtBoundParam χ), x = Sum.inr (j, Sum.inr r)
    have hsub : Q ⊆ KW ∪ AR := fun x hx ↦ by
      rcases eq_or_ne x (.inr (j, .inl w₀)) with rfl | hne
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ w₀))
      · have hadj := hQ hx hw₀ hne
        rcases x with u | ⟨j', w' | r⟩
        · exact (not_sqrtBoundGraph_adj_inl_inr_inl u j w₀ hadj).elim
        · obtain ⟨rfl, _⟩ := hadj
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ w'))
        · have hj : j' = j := hadj
          subst hj
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, r, rfl⟩)
    have hAR_le : #AR ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by
      obtain ⟨hxQ, r₁, rfl⟩ := Finset.mem_filter.mp hx
      obtain ⟨hyQ, r₂, rfl⟩ := Finset.mem_filter.mp hy
      by_contra hne; exact not_sqrtBoundGraph_adj_inr_inr_inr_inr j j r₁ r₂ (hQ hxQ hyQ hne)
    have hKW_card : #KW = χ - 2 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
        Finset.card_univ, Fintype.card_fin]
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le KW AR)
    omega
  · push Not at hK
    by_cases hA : ∃ j : Fin m, ∃ r : Fin (sqrtBoundParam χ), Sum.inr (j, Sum.inr r) ∈ Q
    · obtain ⟨j, r₀, hr₀⟩ := hA
      have ha2 : 2 ≤ sqrtBoundParam χ := by
        rw [sqrtBoundParam_eq_ceil_sqrt]; exact (sqrtBoundParam_bounds_of_four_le hχ).1
      let u_miss : Fin χ := if r₀.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hu_miss : u_miss.val % sqrtBoundParam χ ≠ r₀.val := by
        dsimp [u_miss]; split_ifs with hr0
        · change 1 % sqrtBoundParam χ ≠ r₀.val; rw [Nat.mod_eq_of_lt (by omega), hr0]; decide
        · change 0 % sqrtBoundParam χ ≠ r₀.val; simpa using Ne.symm hr0
      let U : Finset (SqrtBoundV χ m) :=
        insert (.inr (j, .inr r₀)) ((Finset.univ.erase u_miss).image Sum.inl)
      have hsub : Q ⊆ U := fun x hx ↦ by
        rcases eq_or_ne x (.inr (j, .inr r₀)) with rfl | hne
        · exact Finset.mem_insert_self _ _
        · have hadj := hQ hx hr₀ hne
          rcases x with u | ⟨j', w' | r'⟩
          · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr
              ⟨fun huEq ↦ hu_miss (huEq ▸ hadj), Finset.mem_univ u⟩))
          · exact (hK j' w' hx).elim
          · exact (not_sqrtBoundGraph_adj_inr_inr_inr_inr j' j r' r₀ hadj).elim
      have hnotMem : (.inr (j, .inr r₀) : SqrtBoundV χ m) ∉
          (Finset.univ.erase u_miss).image Sum.inl := by
        intro h; obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h; cases hEq
      have hU_card : #U = χ := by
        dsimp [U]
        rw [Finset.card_insert_of_notMem hnotMem,
          Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_erase_of_mem (Finset.mem_univ u_miss), Finset.card_univ, Fintype.card_fin]
        omega
      exact (Finset.card_le_card hsub).trans_eq hU_card
    · push Not at hA
      have hsub : Q ⊆ Finset.univ.image Sum.inl := fun x hx ↦ by
        rcases x with u | ⟨j, w | r⟩
        · exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
        · exact (hK j w hx).elim
        · exact (hA j r hx).elim
      exact (Finset.card_le_card hsub).trans_eq <| by
        rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]

/-- For every `4 ≤ χ` and `m : ℕ`, `sqrtBoundGraph χ m` has clique number `χ`. -/
theorem cliqueNum_sqrtBoundGraph {χ m : ℕ} (hχ : 4 ≤ χ) :
    (sqrtBoundGraph χ m).cliqueNum = χ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨Q, hQ⟩ := (sqrtBoundGraph χ m).exists_isNClique_cliqueNum
    exact hQ.card_eq ▸ card_le_of_isClique_sqrtBoundGraph hχ hQ.isClique
  · let K : Finset (SqrtBoundV χ m) := Finset.univ.image Sum.inl
    have hK : (sqrtBoundGraph χ m).IsNClique χ K := by
      refine ⟨fun x hx y hy hxy ↦ ?_, ?_⟩
      · obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
        obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        exact fun hEq ↦ hxy (congrArg Sum.inl hEq)
      · rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
    exact hK.card_eq.symm.trans_le hK.isClique.card_le_cliqueNum

private lemma fullColor_inl_inr_ne {χ : ℕ} (hχ : 4 ≤ χ) (ha2 : 2 ≤ sqrtBoundParam χ) (u : Fin χ)
    (r : Fin (sqrtBoundParam χ)) (hmod : u.val % sqrtBoundParam χ = r.val) :
    u ≠ (if r.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩) := fun hEq ↦ by
  split_ifs at hEq with hr0
  · have hu1 : u.val = 1 := by simpa using congrArg Fin.val hEq
    have : u.val % sqrtBoundParam χ = 1 := by rw [hu1, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hu0 : u.val = 0 := by simpa using congrArg Fin.val hEq
    have : u.val % sqrtBoundParam χ = 0 := by simp [hu0]
    exact hr0 (hmod.symm.trans this)

/-- For every `4 ≤ χ` and `m : ℕ`, `sqrtBoundGraph χ m` is `χ`-colorable. -/
theorem colorable_sqrtBoundGraph {χ m : ℕ} (hχ : 4 ≤ χ) : (sqrtBoundGraph χ m).Colorable χ := by
  have ha2 : 2 ≤ sqrtBoundParam χ := by
    rw [sqrtBoundParam_eq_ceil_sqrt]; exact (sqrtBoundParam_bounds_of_four_le hχ).1
  refine ⟨Coloring.mk (fun
      | .inl u => u
      | .inr (_, .inr r) => if r.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      | .inr (_, .inl w) => ⟨w.val + 2, by omega⟩) fun {x y} hadj hEq ↦ ?_⟩
  rcases x with u₁ | ⟨j₁, w₁ | r₁⟩ <;> rcases y with u₂ | ⟨j₂, w₂ | r₂⟩
  · exact hadj hEq
  · exact hadj
  · exact fullColor_inl_inr_ne hχ ha2 u₁ r₂ hadj hEq
  · exact hadj
  · exact hadj.2 (Fin.ext (by have := congrArg Fin.val hEq; dsimp at this; omega))
  · dsimp at hEq; split_ifs at hEq <;> { have hv := congrArg Fin.val hEq; dsimp at hv; omega }
  · exact fullColor_inl_inr_ne hχ ha2 u₂ r₁ hadj hEq.symm
  · dsimp at hEq; split_ifs at hEq <;> { have hv := congrArg Fin.val hEq; dsimp at hv; omega }
  · exact hadj

/-- For every `4 ≤ χ` and `m : ℕ`, `sqrtBoundGraph χ m` has chromatic number `χ`. -/
theorem chromaticNumber_sqrtBoundGraph {χ m : ℕ} (hχ : 4 ≤ χ) :
    (sqrtBoundGraph χ m).chromaticNumber = (χ : ℕ) :=
  le_antisymm (chromaticNumber_le_iff_colorable.mpr (colorable_sqrtBoundGraph hχ))
    ((congrArg Nat.cast (cliqueNum_sqrtBoundGraph (m := m) hχ)).symm.trans_le
      (sqrtBoundGraph χ m).cliqueNum_le_chromaticNumber)

end CliqueAndChromatic

section VertexStability

private lemma not_colorable_sub_one_of_central_disjoint {χ m : ℕ} (hχ : 4 ≤ χ)
    {S : Set (SqrtBoundV χ m)} (hcent : ∀ u : Fin χ, Sum.inl u ∉ S) :
    ¬ ((sqrtBoundGraph χ m).induce Sᶜ).Colorable (χ - 1) := by
  rintro ⟨C⟩
  let f : Fin χ → Fin (χ - 1) := fun u ↦ C ⟨.inl u, hcent u⟩
  have hinj : Function.Injective f := fun u₁ u₂ hEq ↦ by
    by_contra hne
    have hadj : ((sqrtBoundGraph χ m).induce Sᶜ).Adj ⟨.inl u₁, hcent u₁⟩ ⟨.inl u₂, hcent u₂⟩ := hne
    exact C.valid hadj hEq
  have hcard := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at hcard; omega

private lemma not_colorable_sub_one_of_copy_disjoint {χ m : ℕ} (hχ : 4 ≤ χ)
    {S : Set (SqrtBoundV χ m)} (u₀ : Fin χ) (hu₀ : ∀ u : Fin χ, u ≠ u₀ → Sum.inl u ∉ S)
    (j : Fin m) (hj : ∀ x : Fin (χ - 2) ⊕ Fin (sqrtBoundParam χ), Sum.inr (j, x) ∉ S) :
    ¬ ((sqrtBoundGraph χ m).induce Sᶜ).Colorable (χ - 1) := by
  rintro ⟨C⟩
  have ha_pos : 0 < sqrtBoundParam χ := by rw [sqrtBoundParam_of_one_le (by omega)]; omega
  let kVert : Fin (χ - 2) → (Sᶜ : Set (SqrtBoundV χ m)) := fun w ↦ ⟨.inr (j, .inl w), hj (.inl w)⟩
  let aVert : Fin (sqrtBoundParam χ) → (Sᶜ : Set (SqrtBoundV χ m)) :=
    fun r ↦ ⟨.inr (j, .inr r), hj (.inr r)⟩
  have hk_inj : Function.Injective (fun w ↦ C (kVert w)) := fun w₁ w₂ hEq ↦ by
    by_contra hne
    have hadj : ((sqrtBoundGraph χ m).induce Sᶜ).Adj (kVert w₁) (kVert w₂) := ⟨rfl, hne⟩
    exact C.valid hadj hEq
  let KColors : Finset (Fin (χ - 1)) := Finset.univ.image (fun w ↦ C (kVert w))
  have hK_card : #KColors = χ - 2 := by
    rw [Finset.card_image_of_injective _ hk_inj, Finset.card_univ, Fintype.card_fin]
  have hcompl_card : #(Finset.univ \ KColors) = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hK_card]; omega
  obtain ⟨γ₀, hγ₀⟩ := Finset.card_eq_one.mp hcompl_card
  have ha_color : ∀ r : Fin (sqrtBoundParam χ), C (aVert r) = γ₀ := fun r ↦ by
    have hnot : C (aVert r) ∉ KColors := fun hmem ↦ by
      obtain ⟨w, _, hwEq⟩ := Finset.mem_image.mp hmem
      have hadj : ((sqrtBoundGraph χ m).induce Sᶜ).Adj (kVert w) (aVert r) := rfl
      exact C.valid hadj hwEq
    exact Finset.mem_singleton.mp (hγ₀ ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
  let cVert : {u : Fin χ // u ≠ u₀} → (Sᶜ : Set (SqrtBoundV χ m)) :=
    fun u ↦ ⟨.inl u.1, hu₀ u.1 u.2⟩
  have hc_inj : Function.Injective (fun u ↦ C (cVert u)) := fun u₁ u₂ hEq ↦ by
    by_contra hne
    have hadj : ((sqrtBoundGraph χ m).induce Sᶜ).Adj (cVert u₁) (cVert u₂) :=
      fun h ↦ hne (Subtype.ext h)
    exact C.valid hadj hEq
  let CColors : Finset (Fin (χ - 1)) := Finset.univ.image (fun u ↦ C (cVert u))
  have hC_sub : CColors ⊆ Finset.univ.erase γ₀ := fun γ hγ ↦ by
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hγ
    refine Finset.mem_erase.mpr ⟨fun hEq ↦ ?_, Finset.mem_univ _⟩
    let r_u : Fin (sqrtBoundParam χ) := ⟨u.1.val % sqrtBoundParam χ, Nat.mod_lt _ ha_pos⟩
    have hadj : ((sqrtBoundGraph χ m).induce Sᶜ).Adj (cVert u) (aVert r_u) := rfl
    exact C.valid hadj (hEq.trans (ha_color r_u).symm)
  have hC_card : #CColors = χ - 1 := by
    rw [Finset.card_image_of_injective _ hc_inj, Finset.card_univ, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_unique]
  have herase_card : #(Finset.univ.erase γ₀) = χ - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ γ₀), Finset.card_univ, Fintype.card_fin]; omega
  have hle := Finset.card_le_card hC_sub
  omega

private lemma colorable_sub_one_of_compl_witness {χ m : ℕ} (hχ : 4 ≤ χ)
    {S : Set (SqrtBoundV χ m)} (h0 : (.inl ⟨0, by omega⟩ : SqrtBoundV χ m) ∈ S)
    (h1 : (.inl ⟨1, by omega⟩ : SqrtBoundV χ m) ∈ S ∨
      ∀ j : Fin m, ∀ r : Fin (sqrtBoundParam χ), r.val = 1 →
        (.inr (j, .inr r) : SqrtBoundV χ m) ∈ S) :
    ((sqrtBoundGraph χ m).induce Sᶜ).Colorable (χ - 1) := by
  have ha2 : 2 ≤ sqrtBoundParam χ := by
    rw [sqrtBoundParam_eq_ceil_sqrt]; exact (sqrtBoundParam_bounds_of_four_le hχ).1
  have hnot0 : ∀ u : Fin χ, (.inl u : SqrtBoundV χ m) ∉ S → u.val ≠ 0 := fun u hu h ↦
    hu (by have huEq : u = ⟨0, by omega⟩ := Fin.ext h; rwa [huEq])
  have hinl_inr : ∀ (u : Fin χ) (j : Fin m) (r : Fin (sqrtBoundParam χ)),
      (.inl u : SqrtBoundV χ m) ∉ S → (.inr (j, .inr r) : SqrtBoundV χ m) ∉ S →
      u.val % sqrtBoundParam χ = r.val → u.val - 1 ≠ 0 := fun u j r hu hr hmod hv ↦ by
    have hu_ne := hnot0 u hu
    have hu_eq : u.val = 1 := by omega
    have hu_fin : u = ⟨1, by omega⟩ := Fin.ext hu_eq
    rcases h1 with h1L | h1R
    · exact hu (hu_fin ▸ h1L)
    · rw [hu_eq, Nat.mod_eq_of_lt (by omega)] at hmod; exact hr (h1R j r hmod.symm)
  refine ⟨Coloring.mk (fun x ↦ match x with
      | ⟨.inl u, hu⟩ => ⟨u.val - 1, by have := hnot0 u hu; omega⟩
      | ⟨.inr (_, .inr _), _⟩ => ⟨0, by omega⟩
      | ⟨.inr (_, .inl w), _⟩ => ⟨w.val + 1, by omega⟩) ?_⟩
  intro x y hadj hEq
  rcases x with ⟨u₁ | ⟨j₁, w₁ | r₁⟩, hx⟩ <;> rcases y with ⟨u₂ | ⟨j₂, w₂ | r₂⟩, hy⟩
  · have := hnot0 u₁ hx; have := hnot0 u₂ hy
    have hv : u₁.val - 1 = u₂.val - 1 := congrArg Fin.val hEq
    exact hadj (Fin.ext (by omega))
  · exact hadj
  · exact hinl_inr u₁ j₂ r₂ hx hy hadj (congrArg Fin.val hEq)
  · exact hadj
  · have hv : w₁.val + 1 = w₂.val + 1 := congrArg Fin.val hEq
    exact hadj.2 (Fin.ext (by omega))
  · have hv : w₁.val + 1 = 0 := congrArg Fin.val hEq; omega
  · exact hinl_inr u₂ j₁ r₁ hy hx hadj (congrArg Fin.val hEq).symm
  · have hv : 0 = w₂.val + 1 := congrArg Fin.val hEq; omega
  · exact hadj

/-- For every `4 ≤ χ` and `1 ≤ m`, `sqrtBoundGraph χ m` has chromatic vertex stability `2`. -/
theorem chromaticVertexStability_sqrtBoundGraph {χ m : ℕ} (hχ : 4 ≤ χ) (hm : 1 ≤ m) :
    (sqrtBoundGraph χ m).chromaticVertexStability = 2 := by
  have hchi := chromaticNumber_sqrtBoundGraph (m := m) hχ
  refine le_antisymm ?_ ?_
  · let u₀ : SqrtBoundV χ m := .inl ⟨0, by omega⟩
    let u₁ : SqrtBoundV χ m := .inl ⟨1, by omega⟩
    let S₀ : Finset (SqrtBoundV χ m) := {u₀, u₁}
    have hne : u₀ ≠ u₁ := fun h ↦ by
      injection h with h'; have hv : (0 : ℕ) = 1 := congrArg Fin.val h'; omega
    have hcard : #S₀ = 2 := Finset.card_pair hne
    have hcol : ((sqrtBoundGraph χ m).induce (S₀ : Set _)ᶜ).Colorable (χ - 1) :=
      colorable_sub_one_of_compl_witness hχ (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
        (Or.inl (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
    have hlt := (chromaticNumber_induce_compl_lt_iff_colorable hchi (by omega)).mpr hcol
    exact ((sqrtBoundGraph χ m).chromaticVertexStability_le_card_of_lt hlt).trans_eq
      (by simp [hcard])
  · rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, natCast_le_chromaticVertexStability_iff]
    intro S hlt
    have hcol := (chromaticNumber_induce_compl_lt_iff_colorable hchi (by omega)).mp hlt
    by_contra! hcard
    rcases eq_or_lt_of_le (by omega : #S ≤ 1) with h1 | hlt1
    · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1; rw [hv] at hcol
      rcases v with u₀ | ⟨j₀, x₀⟩
      · exact not_colorable_sub_one_of_copy_disjoint hχ u₀
          (fun u hu hmem ↦ hu (by simpa using hmem)) ⟨0, hm⟩ (fun x hmem ↦ by simp at hmem) hcol
      · exact not_colorable_sub_one_of_central_disjoint hχ (fun u hmem ↦ by simp at hmem) hcol
    · rw [Finset.card_eq_zero.mp (by omega : #S = 0)] at hcol
      exact not_colorable_sub_one_of_central_disjoint hχ (fun _ hmem ↦ by simp at hmem) hcol

/-- For every `4 ≤ χ` and `m : ℕ`, `sqrtBoundGraph χ m` has independent chromatic vertex stability
`m + 1`. -/
theorem indepChromaticVertexStability_sqrtBoundGraph {χ m : ℕ} (hχ : 4 ≤ χ) :
    (sqrtBoundGraph χ m).indepChromaticVertexStability = (m + 1 : ℕ) := by
  have hchi := chromaticNumber_sqrtBoundGraph (m := m) hχ
  have ha2 : 2 ≤ sqrtBoundParam χ := by
    rw [sqrtBoundParam_eq_ceil_sqrt]; exact (sqrtBoundParam_bounds_of_four_le hχ).1
  refine le_antisymm ?_ ?_
  · let u₀ : Fin χ := ⟨0, by omega⟩
    let r₁ : Fin (sqrtBoundParam χ) := ⟨1, by omega⟩
    let B : Finset (SqrtBoundV χ m) := Finset.univ.image fun j : Fin m ↦ Sum.inr (j, Sum.inr r₁)
    let I₀ : Finset (SqrtBoundV χ m) := insert (.inl u₀) B
    have hnotMem : (.inl u₀ : SqrtBoundV χ m) ∉ B := by
      intro h; obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h; cases hEq
    have hcard : #I₀ = m + 1 := by
      rw [Finset.card_insert_of_notMem hnotMem,
        Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
        Finset.card_univ, Fintype.card_fin, Nat.add_comm]
    have hI₀_ind : (sqrtBoundGraph χ m).IsIndepSet (I₀ : Set _) := by
      intro x hx y hy hxy hadj
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxB <;>
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hyB
      · exact hxy rfl
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyB
        have hmod : (0 : ℕ) % sqrtBoundParam χ = 1 := hadj; simp at hmod
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxB
        have hmod : (0 : ℕ) % sqrtBoundParam χ = 1 := hadj; simp at hmod
      · obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hxB
        obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hyB; exact hadj
    have hcol : ((sqrtBoundGraph χ m).induce (I₀ : Set _)ᶜ).Colorable (χ - 1) :=
      colorable_sub_one_of_compl_witness hχ (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
        (Or.inr fun j r hr ↦ by
          have hrEq : r = r₁ := Fin.ext hr; subst hrEq
          exact Finset.mem_coe.mpr
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
    have hlt := (chromaticNumber_induce_compl_lt_iff_colorable hchi (by omega)).mpr hcol
    exact hcard ▸ (sqrtBoundGraph χ m).indepChromaticVertexStability_le_card_of_lt hI₀_ind hlt
  · rw [natCast_le_indepChromaticVertexStability_iff]
    intro I hI hlt
    have hcol := (chromaticNumber_induce_compl_lt_iff_colorable hchi (by omega)).mp hlt
    let IC : Finset (Fin χ) := Finset.univ.filter fun u ↦ (.inl u : SqrtBoundV χ m) ∈ I
    have hIC_nonempty : IC.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      refine not_colorable_sub_one_of_central_disjoint hχ (fun u hu ↦ ?_) hcol
      have : u ∈ IC := Finset.mem_filter.mpr ⟨Finset.mem_univ u, Finset.mem_coe.mp hu⟩
      rw [hempty] at this; exact Finset.notMem_empty u this
    have hIC_le_one : #IC ≤ 1 := Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ ↦ by
      by_contra hne
      exact hI (Finset.mem_coe.mpr (Finset.mem_filter.mp hu₁).2)
        (Finset.mem_coe.mpr (Finset.mem_filter.mp hu₂).2) (Sum.inl_injective.ne hne) hne
    obtain ⟨u₀, hu₀_eq⟩ := Finset.card_eq_one.mp
      (le_antisymm hIC_le_one (Finset.card_pos.mpr hIC_nonempty))
    have hu₀_not : ∀ u : Fin χ, u ≠ u₀ → (.inl u : SqrtBoundV χ m) ∉ (I : Set (SqrtBoundV χ m)) :=
      fun u hne hmem ↦ hne <| Finset.mem_singleton.mp <| hu₀_eq ▸
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, Finset.mem_coe.mp hmem⟩
    let copyHit : Fin m → Finset (SqrtBoundV χ m) := fun j ↦ I.filter fun v ↦ ∃ x, v = .inr (j, x)
    have hcopy_pos : ∀ j : Fin m, 1 ≤ #(copyHit j) := fun j ↦ Finset.card_pos.mpr <| by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      refine not_colorable_sub_one_of_copy_disjoint hχ u₀ hu₀_not j (fun x hx ↦ ?_) hcol
      have : (.inr (j, x) : SqrtBoundV χ m) ∈ copyHit j :=
        Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hx, x, rfl⟩
      rw [hempty] at this; exact Finset.notMem_empty _ this
    let U : Finset (SqrtBoundV χ m) := Finset.univ.biUnion copyHit
    have hdisj_copies : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m))) copyHit :=
      fun j₁ _ j₂ _ hj ↦ Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
        obtain ⟨_, x₁, rfl⟩ := Finset.mem_filter.mp hv₁
        obtain ⟨_, x₂, hEq⟩ := Finset.mem_filter.mp hv₂; cases hEq; exact hj rfl
    have hU_card : m ≤ #U :=
      calc m = ∑ _j : Fin m, 1 := by simp
        _ ≤ ∑ j : Fin m, #(copyHit j) := Finset.sum_le_sum fun j _ ↦ hcopy_pos j
        _ = #U := (Finset.card_biUnion hdisj_copies).symm
    have hu₀_in_I : (.inl u₀ : SqrtBoundV χ m) ∈ I := by
      have : u₀ ∈ IC := by rw [hu₀_eq]; exact Finset.mem_singleton_self u₀
      exact (Finset.mem_filter.mp this).2
    have hu₀_not_U : (.inl u₀ : SqrtBoundV χ m) ∉ U := fun hmem ↦ by
      obtain ⟨j, _, hv⟩ := Finset.mem_biUnion.mp hmem
      obtain ⟨_, x, hEq⟩ := Finset.mem_filter.mp hv; cases hEq
    have hsub : insert (.inl u₀) U ⊆ I := fun v hv ↦ by
      rcases Finset.mem_insert.mp hv with rfl | hvU
      · exact hu₀_in_I
      · obtain ⟨j, _, hvj⟩ := Finset.mem_biUnion.mp hvU; exact (Finset.mem_filter.mp hvj).1
    have hcard_ins := Finset.card_insert_of_notMem hu₀_not_U
    have hle := Finset.card_le_card hsub
    omega

/-- For `4 ≤ χ`, `(sqrtBoundGraph χ 2).chromaticVertexStability = 2`. -/
theorem chromaticVertexStability_sqrtBoundGraph_two {χ : ℕ} (hχ : 4 ≤ χ) :
    (sqrtBoundGraph χ 2).chromaticVertexStability = 2 :=
  chromaticVertexStability_sqrtBoundGraph hχ (by omega)

/-- For `4 ≤ χ`, `(sqrtBoundGraph χ 2).indepChromaticVertexStability = 3`. -/
theorem indepChromaticVertexStability_sqrtBoundGraph_two {χ : ℕ} (hχ : 4 ≤ χ) :
    (sqrtBoundGraph χ 2).indepChromaticVertexStability = 3 :=
  indepChromaticVertexStability_sqrtBoundGraph hχ

end VertexStability

/-! ### 4. Main Lower-Bound Results, Unbounded-Gap Family, and `Fin 12` Benchmark -/

section MainResults

private noncomputable def transferToFin {V : Type*} [Fintype V] (G : SimpleGraph V) :
    SimpleGraph (Fin (Fintype.card V)) where
  Adj u v := G.Adj ((Fintype.equivFin V).symm u) ((Fintype.equivFin V).symm v)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h⟩
private noncomputable instance instDecidableRelTransferToFin {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : DecidableRel (transferToFin G).Adj := fun u v ↦
  inferInstanceAs (Decidable (G.Adj ((Fintype.equivFin V).symm u) ((Fintype.equivFin V).symm v)))
private noncomputable def isoTransferToFin {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G ≃g transferToFin G where
  toEquiv := Fintype.equivFin V
  map_rel_iff' := fun {u v} ↦ by
    change G.Adj ((Fintype.equivFin V).symm (Fintype.equivFin V u))
      ((Fintype.equivFin V).symm (Fintype.equivFin V v)) ↔ G.Adj u v; simp

/-- For every integer `4 ≤ χ`, there exists a finite simple graph `G` on `Fin n` with decidable
adjacency satisfying `G.cliqueNum = χ`, `G.chromaticNumber = χ`,
`G.maxDegree = χ + max 1 (⌈(χ : ℝ) / (⌈Real.sqrt (χ : ℝ)⌉₊ : ℝ)⌉₊ - 2)`,
`G.chromaticVertexStability = 2`, and `G.indepChromaticVertexStability = 3`. -/
theorem exists_graph_chi_add_sqrt_bound_fin_exact {χ : ℕ} (hχ : 4 ≤ χ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.cliqueNum = χ ∧ G.chromaticNumber = (χ : ℕ) ∧
      G.maxDegree = χ + max 1 (⌈(χ : ℝ) / (⌈Real.sqrt (χ : ℝ)⌉₊ : ℝ)⌉₊ - 2) ∧
      G.chromaticVertexStability = 2 ∧ G.indepChromaticVertexStability = 3 := by
  let H := sqrtBoundGraph χ 2
  let iso := isoTransferToFin H
  refine ⟨Fintype.card (SqrtBoundV χ 2), transferToFin H, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · exact (cliqueNum_congr iso.symm).trans (cliqueNum_sqrtBoundGraph hχ)
  · exact (chromaticNumber_congr iso.symm).trans (chromaticNumber_sqrtBoundGraph hχ)
  · exact iso.symm.maxDegree_eq.trans (maxDegree_sqrtBoundGraph_two hχ)
  · exact iso.symm.chromaticVertexStability_eq.trans
      (chromaticVertexStability_sqrtBoundGraph_two hχ)
  · exact iso.symm.indepChromaticVertexStability_eq.trans
      (indepChromaticVertexStability_sqrtBoundGraph_two hχ)

/-- For every integer `4 ≤ χ`, there exists a finite simple graph `G` on `Fin n` with decidable
adjacency satisfying `G.cliqueNum = χ`, `G.chromaticNumber = χ`,
`G.maxDegree = χ + max 1 (⌈(χ : ℝ) / (⌈Real.sqrt (χ : ℝ)⌉₊ : ℝ)⌉₊ - 2)`, and
`G.chromaticVertexStability < G.indepChromaticVertexStability`. -/
theorem exists_graph_chi_add_sqrt_bound_fin {χ : ℕ} (hχ : 4 ≤ χ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.cliqueNum = χ ∧ G.chromaticNumber = (χ : ℕ) ∧
      G.maxDegree = χ + max 1 (⌈(χ : ℝ) / (⌈Real.sqrt (χ : ℝ)⌉₊ : ℝ)⌉₊ - 2) ∧
      G.chromaticVertexStability < G.indepChromaticVertexStability := by
  obtain ⟨n, G, instDec, hcl, hchi, hdeg, hvs, hivs⟩ := exists_graph_chi_add_sqrt_bound_fin_exact hχ
  exact ⟨n, G, instDec, hcl, hchi, hdeg, by rw [hvs, hivs]; decide⟩

/-- For every integer `4 ≤ χ`, there exists a finite simple graph `G` with `G.cliqueNum = χ`,
`G.chromaticNumber = χ`, `G.maxDegree = χ + max 1 (⌈(χ : ℝ) / (⌈Real.sqrt (χ : ℝ)⌉₊ : ℝ)⌉₊ - 2)`,
and `G.chromaticVertexStability < G.indepChromaticVertexStability`. -/
theorem exists_graph_chi_add_sqrt_bound {χ : ℕ} (hχ : 4 ≤ χ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.cliqueNum = χ ∧ G.chromaticNumber = (χ : ℕ) ∧
      G.maxDegree = χ + max 1 (⌈(χ : ℝ) / (⌈Real.sqrt (χ : ℝ)⌉₊ : ℝ)⌉₊ - 2) ∧
      G.chromaticVertexStability < G.indepChromaticVertexStability := by
  obtain ⟨n, G, instDec, hcl, hchi, hdeg, hlt⟩ := exists_graph_chi_add_sqrt_bound_fin hχ
  exact ⟨Fin n, inferInstance, inferInstance, G, instDec, hcl, hchi, hdeg, hlt⟩

/-- With `m_χ = ⌈(χ : ℝ) / (⌈Real.sqrt (χ : ℝ)⌉₊ : ℝ)⌉₊ - 1` copies, for every `4 ≤ χ` the graph
`sqrtBoundGraph χ m_χ` has chromatic vertex stability `2`. -/
theorem chromaticVertexStability_sqrtBoundGraph_ceil_sub_one {χ : ℕ} (hχ : 4 ≤ χ) :
    (sqrtBoundGraph χ (⌈(χ : ℝ) / (⌈Real.sqrt (χ : ℝ)⌉₊ : ℝ)⌉₊ - 1)).chromaticVertexStability =
      2 :=
  chromaticVertexStability_sqrtBoundGraph hχ
    (by have := (sqrtBoundParam_bounds_of_four_le hχ).2.2.1; omega)

/-- With `m_χ = ⌈(χ : ℝ) / (⌈Real.sqrt (χ : ℝ)⌉₊ : ℝ)⌉₊ - 1` copies, for every `4 ≤ χ` the graph
`sqrtBoundGraph χ m_χ` has independent chromatic vertex stability
`⌈(χ : ℝ) / (⌈Real.sqrt (χ : ℝ)⌉₊ : ℝ)⌉₊`. -/
theorem indepChromaticVertexStability_sqrtBoundGraph_ceil_sub_one {χ : ℕ} (hχ : 4 ≤ χ) :
    (sqrtBoundGraph χ
        (⌈(χ : ℝ) / (⌈Real.sqrt (χ : ℝ)⌉₊ : ℝ)⌉₊ - 1)).indepChromaticVertexStability =
      (⌈(χ : ℝ) / (⌈Real.sqrt (χ : ℝ)⌉₊ : ℝ)⌉₊ : ℕ) := by
  have hb2 := (sqrtBoundParam_bounds_of_four_le hχ).2.2.1
  rw [indepChromaticVertexStability_sqrtBoundGraph hχ]; exact congrArg Nat.cast (by omega)

/-- With `m_χ = ⌈(χ : ℝ) / (⌈Real.sqrt (χ : ℝ)⌉₊ : ℝ)⌉₊ - 1` copies, for every `7 ≤ χ` the graph
`sqrtBoundGraph χ m_χ` has maximum degree
`χ + max 1 (⌈(χ : ℝ) / (⌈Real.sqrt (χ : ℝ)⌉₊ : ℝ)⌉₊ - 2)`. -/
theorem maxDegree_sqrtBoundGraph_ceil_sub_one {χ : ℕ} (hχ : 7 ≤ χ) :
    (sqrtBoundGraph χ (⌈(χ : ℝ) / (⌈Real.sqrt (χ : ℝ)⌉₊ : ℝ)⌉₊ - 1)).maxDegree =
      χ + max 1 (⌈(χ : ℝ) / (⌈Real.sqrt (χ : ℝ)⌉₊ : ℝ)⌉₊ - 2) := by
  have hb3 := three_le_ceil_div_ceil_sqrt hχ
  rw [maxDegree_sqrtBoundGraph (by omega) (by omega)]; omega

/-- For every `7 ≤ χ`, taking `⌈(χ : ℝ) / (⌈Real.sqrt (χ : ℝ)⌉₊ : ℝ)⌉₊ - 1` copies attains the
exact same maximum degree as taking `2` copies. -/
theorem maxDegree_sqrtBoundGraph_ceil_sub_one_eq_two {χ : ℕ} (hχ : 7 ≤ χ) :
    (sqrtBoundGraph χ (⌈(χ : ℝ) / (⌈Real.sqrt (χ : ℝ)⌉₊ : ℝ)⌉₊ - 1)).maxDegree =
      (sqrtBoundGraph χ 2).maxDegree := by
  rw [maxDegree_sqrtBoundGraph_ceil_sub_one hχ, maxDegree_sqrtBoundGraph_two (by omega)]

/-- Sharpness of the hypothesis `7 ≤ χ` in `maxDegree_sqrtBoundGraph_ceil_sub_one_eq_two`: at
`χ = 4`, taking `⌈(4 : ℝ) / (⌈Real.sqrt (4 : ℝ)⌉₊ : ℝ)⌉₊ - 1 = 1` copy yields maximum degree `4`,
strictly smaller than the maximum degree `5` of `sqrtBoundGraph 4 2`. -/
theorem maxDegree_sqrtBoundGraph_four_ceil_sub_one_lt_two :
    (sqrtBoundGraph 4 (⌈(4 : ℝ) / (⌈Real.sqrt (4 : ℝ)⌉₊ : ℝ)⌉₊ - 1)).maxDegree = 4 ∧
      (sqrtBoundGraph 4 2).maxDegree = 5 := by
  have hceil_cast : ⌈((4 : ℕ) : ℝ) / (⌈Real.sqrt ((4 : ℕ) : ℝ)⌉₊ : ℝ)⌉₊ = 2 := by
    rw [ceil_div_ceil_sqrt_eq (by decide), ← sqrtBoundParam_eq_ceil_sqrt 4, sqrtBoundParam_four]
  have hceil : ⌈(4 : ℝ) / (⌈Real.sqrt (4 : ℝ)⌉₊ : ℝ)⌉₊ = 2 := by
    simpa using hceil_cast
  refine ⟨?_, ?_⟩
  · rw [maxDegree_sqrtBoundGraph (by decide) (by omega), hceil, hceil_cast]
    decide
  · rw [maxDegree_sqrtBoundGraph_two (by decide), hceil_cast]
    decide

/-- Unbounded additive separation between `indepChromaticVertexStability` and
`chromaticVertexStability` in the regime `Δ = χ + Θ(√χ)`: for every `M : ℕ`, there exist a finite
graph `G` on `Fin n` and `7 ≤ χ` such that `G.chromaticNumber = χ`,
`G.maxDegree = χ + max 1 (⌈(χ : ℝ) / (⌈Real.sqrt (χ : ℝ)⌉₊ : ℝ)⌉₊ - 2)`,
`G.chromaticVertexStability = 2`, and
`G.chromaticVertexStability + M ≤ G.indepChromaticVertexStability`. -/
theorem exists_unbounded_indep_sub_chromaticVertexStability (M : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (χ : ℕ),
      7 ≤ χ ∧ G.chromaticNumber = (χ : ℕ) ∧
      G.maxDegree = χ + max 1 (⌈(χ : ℝ) / (⌈Real.sqrt (χ : ℝ)⌉₊ : ℝ)⌉₊ - 2) ∧
      G.chromaticVertexStability = 2 ∧
      G.chromaticVertexStability + (M : ℕ∞) ≤ G.indepChromaticVertexStability := by
  set s := max 3 (M + 2)
  have hs3 : 3 ≤ s := le_max_left _ _
  have hsM : M + 2 ≤ s := le_max_right _ _
  set χ := s ^ 2
  have hχ7 : 7 ≤ χ := by dsimp [χ]; nlinarith
  have ha_eq : ⌈Real.sqrt (χ : ℝ)⌉₊ = s := by
    rw [show ((χ : ℕ) : ℝ) = (s : ℝ) ^ 2 by push_cast [χ]; ring,
      Real.sqrt_sq (by positivity), Nat.ceil_natCast]
  have hb_eq : ⌈(χ : ℝ) / (⌈Real.sqrt (χ : ℝ)⌉₊ : ℝ)⌉₊ = s := by
    have hs_ne : (s : ℝ) ≠ 0 := by positivity
    rw [ha_eq, show ((χ : ℕ) : ℝ) / (s : ℝ) = (s : ℝ) by push_cast [χ]; field_simp,
      Nat.ceil_natCast]
  let m := ⌈(χ : ℝ) / (⌈Real.sqrt (χ : ℝ)⌉₊ : ℝ)⌉₊ - 1
  let H := sqrtBoundGraph χ m
  let iso := isoTransferToFin H
  refine ⟨Fintype.card (SqrtBoundV χ m), transferToFin H, inferInstance, χ, hχ7, ?_, ?_, ?_, ?_⟩
  · exact (chromaticNumber_congr iso.symm).trans (chromaticNumber_sqrtBoundGraph (by omega))
  · exact iso.symm.maxDegree_eq.trans (maxDegree_sqrtBoundGraph_ceil_sub_one hχ7)
  · exact iso.symm.chromaticVertexStability_eq.trans
      (chromaticVertexStability_sqrtBoundGraph_ceil_sub_one (by omega))
  · rw [iso.symm.chromaticVertexStability_eq, iso.symm.indepChromaticVertexStability_eq,
      chromaticVertexStability_sqrtBoundGraph_ceil_sub_one (by omega),
      indepChromaticVertexStability_sqrtBoundGraph_ceil_sub_one (by omega), hb_eq]
    exact_mod_cast (by omega : 2 + M ≤ s)

end MainResults

section Fig5Benchmark

/-- Canonical computable bijection between `Fin 12` and the vertex type of `sqrtBoundGraph 4 2`. -/
def fig5Equiv : Fin 12 ≃ Fin 4 ⊕ (Fin 2 × (Fin (4 - 2) ⊕ Fin (sqrtBoundParam 4))) :=
  (finSumFinEquiv (m := 4) (n := 8)).symm.trans (Equiv.sumCongr (Equiv.refl (Fin 4))
    ((finProdFinEquiv (m := 2) (n := 4)).symm.trans (Equiv.prodCongr (Equiv.refl (Fin 2))
      ((finSumFinEquiv (m := 2) (n := 2)).symm.trans
        (Equiv.sumCongr (Equiv.refl (Fin 2)) (finCongr sqrtBoundParam_four.symm))))))

/-- Definitional expansion of `fig5Equiv`. -/
lemma fig5Equiv_def :
    fig5Equiv =
      (finSumFinEquiv (m := 4) (n := 8)).symm.trans (Equiv.sumCongr (Equiv.refl (Fin 4))
        ((finProdFinEquiv (m := 2) (n := 4)).symm.trans (Equiv.prodCongr (Equiv.refl (Fin 2))
          ((finSumFinEquiv (m := 2) (n := 2)).symm.trans
            (Equiv.sumCongr (Equiv.refl (Fin 2)) (finCongr sqrtBoundParam_four.symm)))))) := by rfl

/-- The `12`-vertex benchmark simple graph on `Fin 12` isomorphic to `sqrtBoundGraph 4 2`,
with `maxDegree = 5`, `cliqueNum = chromaticNumber = 4`, `chromaticVertexStability = 2`, and
`indepChromaticVertexStability = 3`. -/
def fig5Graph : SimpleGraph (Fin 12) where
  Adj u v := (sqrtBoundGraph 4 2).Adj (fig5Equiv u) (fig5Equiv v)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ (sqrtBoundGraph 4 2).loopless.irrefl _ h⟩

/-- Definitional expansion of `fig5Graph`. -/
lemma fig5Graph_def :
    fig5Graph.Adj = fun u v ↦ (sqrtBoundGraph 4 2).Adj (fig5Equiv u) (fig5Equiv v) := by rfl

@[simp, grind =]
theorem fig5Graph_adj {u v : Fin 12} :
    fig5Graph.Adj u v ↔ (sqrtBoundGraph 4 2).Adj (fig5Equiv u) (fig5Equiv v) := by rfl

/-- Computable decidable adjacency instance for `fig5Graph`. -/
scoped instance instDecidableRelFig5Graph : DecidableRel fig5Graph.Adj :=
  fun u v ↦ decidable_of_iff' ((sqrtBoundGraph 4 2).Adj (fig5Equiv u) (fig5Equiv v)) fig5Graph_adj

/-- Explicit computable graph isomorphism `fig5Graph ≃g sqrtBoundGraph 4 2`. -/
def fig5GraphIso : fig5Graph ≃g sqrtBoundGraph 4 2 :=
  { toEquiv := fig5Equiv, map_rel_iff' := by simp }

/-- `fig5Graph` has clique number `4`. -/
theorem cliqueNum_fig5Graph : fig5Graph.cliqueNum = 4 :=
  (cliqueNum_congr fig5GraphIso).trans (cliqueNum_sqrtBoundGraph (by decide))

/-- `fig5Graph` has maximum degree `5`. -/
theorem maxDegree_fig5Graph : fig5Graph.maxDegree = 5 := by
  rw [fig5GraphIso.maxDegree_eq, maxDegree_sqrtBoundGraph_two (by decide),
    ceil_div_ceil_sqrt_eq (by decide), ← sqrtBoundParam_eq_ceil_sqrt 4, sqrtBoundParam_four]
  decide

/-- `fig5Graph` has chromatic number `4`. -/
theorem chromaticNumber_fig5Graph : fig5Graph.chromaticNumber = 4 :=
  (chromaticNumber_congr fig5GraphIso).trans (chromaticNumber_sqrtBoundGraph (by decide))

/-- `fig5Graph` has chromatic vertex stability `2`. -/
theorem chromaticVertexStability_fig5Graph : fig5Graph.chromaticVertexStability = 2 :=
  fig5GraphIso.chromaticVertexStability_eq.trans
    (chromaticVertexStability_sqrtBoundGraph_two (by decide))

/-- `fig5Graph` has independent chromatic vertex stability `3`. -/
theorem indepChromaticVertexStability_fig5Graph : fig5Graph.indepChromaticVertexStability = 3 :=
  fig5GraphIso.indepChromaticVertexStability_eq.trans
    (indepChromaticVertexStability_sqrtBoundGraph_two (by decide))

end Fig5Benchmark

end Papers.arxiv_2203_13833
