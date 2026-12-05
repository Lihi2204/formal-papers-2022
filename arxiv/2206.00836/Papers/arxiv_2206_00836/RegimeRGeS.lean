module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Saeed Shaebani,
"Concerning Two Conjectures of Frick and Jafari", arXiv:2206.00836 (v1),
https://arxiv.org/abs/2206.00836v1. Original paper copyright (c) 2022 Saeed Shaebani,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2206_00836.NonStableGraph

/-!
# Stable Kneser Hypergraphs in the Regime `r ≥ s`

This module formalizes the `r ≥ s` results and proofs of Saeed Shaebani,
*"Concerning Two Conjectures of Frick and Jafari"* (`arXiv:2206.00836v1`),
under standard Lean axioms:

1. **Impossibility of ceiling colorability defect at least `2` when `χ(KG^r(H_{s-stable})) = 0`**
   (Theorem 2): every non-`s`-stable graph `ℱ_n^s` satisfies `cd^r(ℱ_n^s) ≤ s - 1` whenever
   `1 ≤ s ≤ r` (`Papers.arxiv_2206_00836.colorabilityDefect_nonSStableGraph_le_sub_one`) via
   modular `Fin s`-coloring after deleting at most `s - 1` tail vertices, whence
   `⌈cd^r(ℱ_n^s) / (r - 1)⌉₊ ≤ 1` for `2 ≤ s ≤ r`
   (`Papers.arxiv_2206_00836.ceil_colorabilityDefect_nonSStableGraph_le_one`) and no
   hypergraph `H` on `Fin n` can satisfy `χ(KG^r(H_{s-stable})) = 0` and
   `2 ≤ ⌈cd^r(H) / (r - 1)⌉₊`
   (`Papers.arxiv_2206_00836.ceil_colorabilityDefect_le_one_of_kneser_eq_zero`,
   `Papers.arxiv_2206_00836.not_exists_kneser_eq_zero_and_two_le_ceil_colorabilityDefect`,
   `Papers.arxiv_2206_00836.not_exists_any_kneser_eq_zero_and_two_le_ceil_colorabilityDefect`).
2. **Direct graph counterexamples on `n ≥ 2r + 1` vertices** (Theorem 3):
   for `4 ≤ s` and `s + 1 ≤ r ≤ s + ⌈(s - 3) / 2⌉₊`, the explicit graph `ℱ_{3s - 1}^s` on
   `Fin (3 * s - 1)` satisfies `2 * r + 1 ≤ 3 * s - 1`, `χ(KG^r(G_{s-stable})) = 0`, and
   `⌈cd^r(G) / (r - 1)⌉₊ = 1`
   (`Papers.arxiv_2206_00836.chromaticNumber_nonSStableGraph_three_mul_sub_one`,
   `Papers.arxiv_2206_00836.ceil_colorabilityDefect_nonSStableGraph_three_mul_sub_one_eq_one`,
   `Papers.arxiv_2206_00836.exists_ge_two_mul_add_one_and_kneser_eq_zero_and_ceil_cd_eq_one`).
3. **Converse parameter range when `n ≥ 2r` and `r ≥ s + 1`** (Theorem 4):
   conversely, whenever `4 ≤ s`, `2 * r ≤ n`, and `s + 1 ≤ r`, the existence of a hypergraph `H` on
   `Fin n` with `χ(KG^r(H_{s-stable})) = 0` and `⌈cd^r(H) / (r - 1)⌉₊ = 1` forces
   `r ∈ Set.Icc (s + 1) (s + ⌈(s - 3) / 2⌉₊)`
   (`Papers.arxiv_2206_00836.mem_Icc_add_ceil_of_ge_two_mul_and_ceil_cd_nonSStableGraph_pos`,
   `Papers.arxiv_2206_00836.mem_Icc_add_ceil_of_exists_kneser_eq_zero_and_ceil_cd_eq_one`,
   `Papers.arxiv_2206_00836.mem_Icc_add_ceil_of_exists_any_kneser_eq_zero_and_ceil_cd_eq_one`,
   `Papers.arxiv_2206_00836.exists_ge_two_mul_and_kneser_eq_zero_and_ceil_cd_eq_one_iff`).
4. **Finiteness of counterexample orders for fixed `4 ≤ s < r`** (Remark 2):
   every `n` with `⌈cd^r(ℱ_n^s) / (r - 1)⌉₊ = 1` for `3 ≤ s` and `s + 1 ≤ r` satisfies the strict
   bound `n < s * (s - 1)`
   (`Papers.arxiv_2206_00836.lt_mul_sub_one_of_ceil_cd_nonSStableGraph_eq_one`), so the set of
   orders `n ≥ 2 * r` realizing `χ = 0` and `⌈cd^r / (r - 1)⌉₊ = 1` is both finite and nonempty
   throughout `s + 1 ≤ r ≤ ⌈(3 * s - 3) / 2⌉₊`
   (`Papers.arxiv_2206_00836.mem_Ico_mul_sub_one_of_ge_two_mul_and_ceil_cd_eq_one`,
   `Papers.arxiv_2206_00836.finite_setOf_ge_two_mul_and_ceil_cd_nonSStableGraph_eq_one`,
   `Papers.arxiv_2206_00836.finite_and_nonempty_setOf_ge_two_mul_and_ceil_cd_eq_one`,
   `Papers.arxiv_2206_00836.finite_and_nonempty_setOf_exists_kneser_eq_zero_and_ceil_cd_eq_one`).
5. **Intended-domain non-vacuity and sharpness witnesses**:
   exact evaluation at `s = 4, r = 5, n = 11` (`cd^5(ℱ_{11}^4) = 1`) and `n = 12`
   (`cd^5(ℱ_{12}^4) = 0`) witnessing simultaneous inhabitation and boundary sharpness
   (`Papers.arxiv_2206_00836.colorabilityDefect_nonSStableGraph_eleven_four_five`,
   `Papers.arxiv_2206_00836.witness_nonSStableGraph_eleven_four_five`,
   `Papers.arxiv_2206_00836.colorabilityDefect_nonSStableGraph_twelve_four_five`).

## Main declarations

- `Papers.arxiv_2206_00836.colorabilityDefect_nonSStableGraph_le_sub_one`,
  `Papers.arxiv_2206_00836.ceil_colorabilityDefect_nonSStableGraph_le_one`,
  `Papers.arxiv_2206_00836.ceil_colorabilityDefect_le_one_of_kneser_eq_zero`,
  `Papers.arxiv_2206_00836.not_exists_kneser_eq_zero_and_two_le_ceil_colorabilityDefect`,
  `Papers.arxiv_2206_00836.not_exists_any_kneser_eq_zero_and_two_le_ceil_colorabilityDefect`.
- `Papers.arxiv_2206_00836.chromaticNumber_nonSStableGraph_three_mul_sub_one`,
  `Papers.arxiv_2206_00836.ceil_colorabilityDefect_nonSStableGraph_three_mul_sub_one_eq_one`,
  `Papers.arxiv_2206_00836.exists_ge_two_mul_add_one_and_kneser_eq_zero_and_ceil_cd_eq_one`.
- `Papers.arxiv_2206_00836.mem_Icc_add_ceil_of_ge_two_mul_and_ceil_cd_nonSStableGraph_pos`,
  `Papers.arxiv_2206_00836.mem_Icc_add_ceil_of_exists_kneser_eq_zero_and_ceil_cd_eq_one`,
  `Papers.arxiv_2206_00836.mem_Icc_add_ceil_of_exists_any_kneser_eq_zero_and_ceil_cd_eq_one`,
  `Papers.arxiv_2206_00836.exists_ge_two_mul_and_kneser_eq_zero_and_ceil_cd_eq_one_iff`.
- `Papers.arxiv_2206_00836.lt_mul_sub_one_of_ceil_cd_nonSStableGraph_eq_one`,
  `Papers.arxiv_2206_00836.mem_Ico_mul_sub_one_of_ge_two_mul_and_ceil_cd_eq_one`,
  `Papers.arxiv_2206_00836.finite_setOf_ge_two_mul_and_ceil_cd_nonSStableGraph_eq_one`,
  `Papers.arxiv_2206_00836.finite_and_nonempty_setOf_ge_two_mul_and_ceil_cd_eq_one`,
  `Papers.arxiv_2206_00836.finite_and_nonempty_setOf_exists_kneser_eq_zero_and_ceil_cd_eq_one`.
- `Papers.arxiv_2206_00836.colorabilityDefect_nonSStableGraph_eleven_four_five`,
  `Papers.arxiv_2206_00836.witness_nonSStableGraph_eleven_four_five`,
  `Papers.arxiv_2206_00836.colorabilityDefect_nonSStableGraph_twelve_four_five`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2206.00836v1`):
- Theorem 2 (`\label{Forrgeqs1}`, `main.tex:313–321`, proof `main.tex:504–516`):
  `Papers.arxiv_2206_00836.colorabilityDefect_nonSStableGraph_le_sub_one`,
  `Papers.arxiv_2206_00836.ceil_colorabilityDefect_nonSStableGraph_le_one`,
  `Papers.arxiv_2206_00836.ceil_colorabilityDefect_le_one_of_kneser_eq_zero`,
  `Papers.arxiv_2206_00836.not_exists_kneser_eq_zero_and_two_le_ceil_colorabilityDefect`,
  `Papers.arxiv_2206_00836.not_exists_any_kneser_eq_zero_and_two_le_ceil_colorabilityDefect`.
- Theorem 3 (`\label{directrs}`, `main.tex:324–332`, proof `main.tex:522–535`):
  `Papers.arxiv_2206_00836.chromaticNumber_nonSStableGraph_three_mul_sub_one`,
  `Papers.arxiv_2206_00836.ceil_colorabilityDefect_nonSStableGraph_three_mul_sub_one_eq_one`,
  `Papers.arxiv_2206_00836.exists_ge_two_mul_add_one_and_kneser_eq_zero_and_ceil_cd_eq_one`.
- Theorem 4 (`\label{inversers}`, `main.tex:335–345`, proof `main.tex:540–556`):
  `Papers.arxiv_2206_00836.mem_Icc_add_ceil_of_ge_two_mul_and_ceil_cd_nonSStableGraph_pos`,
  `Papers.arxiv_2206_00836.mem_Icc_add_ceil_of_exists_kneser_eq_zero_and_ceil_cd_eq_one`,
  `Papers.arxiv_2206_00836.mem_Icc_add_ceil_of_exists_any_kneser_eq_zero_and_ceil_cd_eq_one`,
  `Papers.arxiv_2206_00836.exists_ge_two_mul_and_kneser_eq_zero_and_ceil_cd_eq_one_iff`.
- Remark 2 (`main.tex:560–573`):
  `Papers.arxiv_2206_00836.lt_mul_sub_one_of_ceil_cd_nonSStableGraph_eq_one`,
  `Papers.arxiv_2206_00836.mem_Ico_mul_sub_one_of_ge_two_mul_and_ceil_cd_eq_one`,
  `Papers.arxiv_2206_00836.finite_setOf_ge_two_mul_and_ceil_cd_nonSStableGraph_eq_one`,
  `Papers.arxiv_2206_00836.finite_and_nonempty_setOf_ge_two_mul_and_ceil_cd_eq_one`,
  `Papers.arxiv_2206_00836.finite_and_nonempty_setOf_exists_kneser_eq_zero_and_ceil_cd_eq_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_00836

open Hypergraph SimpleGraph
open scoped Finset Function Hypergraph

/-! ### 1. Defect Bound on `ℱ_n^s` and Impossibility of Ceiling Defect at Least `2` -/

section DefectUpperBound

private lemma mod_ne_of_ne_of_abs_sub_lt {a b s : ℕ} (hne : a ≠ b)
    (hlt : |(a : ℤ) - (b : ℤ)| < (s : ℤ)) : a % s ≠ b % s := by
  intro hmod
  have hda := Nat.div_add_mod a s
  have hdb := Nat.div_add_mod b s
  have hdiv_ne : a / s ≠ b / s := fun hd ↦ hne (by rw [← hda, ← hdb, hd, hmod])
  have habs_lt := abs_lt.mp hlt
  rcases lt_or_gt_of_ne hdiv_ne with h1 | h2
  · have hle : s * (a / s + 1) ≤ s * (b / s) := Nat.mul_le_mul_left s h1
    have hmul : s * (a / s + 1) = s * (a / s) + s := by ring
    omega
  · have hle : s * (b / s + 1) ≤ s * (a / s) := Nat.mul_le_mul_left s h2
    have hmul : s * (b / s + 1) = s * (b / s) + s := by ring
    omega

/-- **Upper bound on the `r`-colorability defect of `nonSStableGraph n s` when `1 ≤ s ≤ r`.**
Deleting the tail `S = {x : Fin n | n - (s - 1) ≤ x.val}` of size at most `s - 1` leaves an
induced subgraph properly colored in `Fin r` by residue modulo `s`. -/
theorem colorabilityDefect_nonSStableGraph_le_sub_one {n r s : ℕ} (hs : 1 ≤ s) (hsr : s ≤ r) :
    (nonSStableGraph n s).toHypergraph.colorabilityDefect r ≤ s - 1 := by
  let S : Set (Fin n) := {x : Fin n | n - (s - 1) ≤ x.val}
  have hS_card : S.ncard ≤ s - 1 := by
    let φ : ↥S → Fin (s - 1) := fun x ↦ ⟨x.1.val - (n - (s - 1)), by
      have := x.1.isLt; have hxS : n - (s - 1) ≤ x.1.val := x.2; omega⟩
    have hφ_inj : Function.Injective φ := fun x y hEq ↦ by
      have hval := Fin.mk.inj hEq
      have hxS : n - (s - 1) ≤ x.1.val := x.2
      have hyS : n - (s - 1) ≤ y.1.val := y.2
      exact Subtype.ext (Fin.ext (by omega))
    let _ : Fintype ↥S := (Set.toFinite S).fintype
    have hle := Fintype.card_le_of_injective φ hφ_inj
    rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Fintype.card_fin] at hle
  have hcol_ind : ((nonSStableGraph n s).induce Sᶜ).Colorable r := by
    refine ⟨SimpleGraph.Coloring.mk
      (fun u ↦ Fin.castLE hsr ⟨u.1.val % s, Nat.mod_lt u.1.val hs⟩)
      fun {u v} hadj hEq ↦ ?_⟩
    obtain ⟨huv, hdist⟩ := nonSStableGraph_adj_iff_abs.mp hadj
    have hu_lt : u.1.val < n - (s - 1) := Nat.lt_of_not_ge u.2
    have hv_lt : v.1.val < n - (s - 1) := Nat.lt_of_not_ge v.2
    have habs_le : |(u.1.val : ℤ) - (v.1.val : ℤ)| ≤ (n : ℤ) - (s : ℤ) := by
      rw [abs_le]; omega
    have habs_lt : |(u.1.val : ℤ) - (v.1.val : ℤ)| < (s : ℤ) :=
      hdist.resolve_right (not_lt_of_ge habs_le)
    have hmod_eq : u.1.val % s = v.1.val % s := Fin.mk.inj (Fin.castLE_inj.mp hEq)
    exact mod_ne_of_ne_of_abs_sub_lt (fun h ↦ huv (Fin.ext h)) habs_lt hmod_eq
  have hcol_del : ((nonSStableGraph n s).toHypergraph.deleteVertices S).Colorable r :=
    (colorable_deleteVertices_toHypergraph_iff (nonSStableGraph n s) S r).mpr hcol_ind
  exact (Hypergraph.colorabilityDefect_le_ncard_of_colorable
    (Set.subset_univ S) hcol_del).trans hS_card

/-- For `2 ≤ r`, `2 ≤ s`, and `s ≤ r`, the normalized ceiling `r`-colorability defect of
`nonSStableGraph n s` is at most `1`. -/
theorem ceil_colorabilityDefect_nonSStableGraph_le_one {n r s : ℕ}
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hsr : s ≤ r) :
    ⌈((nonSStableGraph n s).toHypergraph.colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ ≤ 1 := by
  have hcd := colorabilityDefect_nonSStableGraph_le_sub_one (n := n) (Nat.le_of_succ_le hs) hsr
  have hr_pos : (0 : ℚ) < (r : ℚ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hr)
  rw [Nat.ceil_le, Nat.cast_one, div_le_one hr_pos]
  have hle : ((nonSStableGraph n s).toHypergraph.colorabilityDefect r : ℚ) ≤
      ((r - 1 : ℕ) : ℚ) := Nat.cast_le.mpr (hcd.trans (Nat.sub_le_sub_right hsr 1))
  rwa [Nat.cast_sub (Nat.le_of_succ_le hr), Nat.cast_one] at hle

/-- If `2 ≤ r`, `2 ≤ s`, `s ≤ r`, and `H : Hypergraph (Fin n)` satisfies
`((H.sStableSub s).kneserHypergraph r).chromaticNumber = 0`, then
`⌈cd^r(H) / (r - 1)⌉₊ ≤ 1`. -/
theorem ceil_colorabilityDefect_le_one_of_kneser_eq_zero {n r s : ℕ}
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hsr : s ≤ r) {H : Hypergraph (Fin n)}
    (hchi : ((H.sStableSub s).kneserHypergraph r).chromaticNumber = 0) :
    ⌈(H.colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ ≤ 1 := by
  have hE : E(H.sStableSub s) = ∅ :=
    (chromaticNumber_kneserHypergraph_eq_zero_iff (Nat.le_of_succ_le hr)).mp hchi
  have hcd := colorabilityDefect_le_nonSStableGraph_of_sStableSub_edgeSet_eq_empty hE r
  have hr_nn : (0 : ℚ) ≤ (r : ℚ) - 1 :=
    (sub_pos.mpr (Nat.one_lt_cast.mpr hr)).le
  exact (Nat.ceil_mono (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcd) hr_nn)).trans
    (ceil_colorabilityDefect_nonSStableGraph_le_one hr hs hsr)

/-- **Impossibility of ceiling colorability defect at least `2` in the regime `r ≥ s`
(spanning hypergraphs with nonempty hyperedges).** For all `n : ℕ` and `2 ≤ s ≤ r`, no spanning
hypergraph `H` on `Fin n` with nonempty hyperedges satisfies both `χ(KG^r(H_{s-stable})) = 0` and
`2 ≤ ⌈cd^r(H) / (r - 1)⌉₊`. -/
theorem not_exists_kneser_eq_zero_and_two_le_ceil_colorabilityDefect (n : ℕ) {r s : ℕ}
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hsr : s ≤ r) :
    ¬ ∃ H : Hypergraph (Fin n), V(H) = Set.univ ∧ H.HasNonemptyEdges ∧
      ((H.sStableSub s).kneserHypergraph r).chromaticNumber = 0 ∧
      2 ≤ ⌈(H.colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ := by
  intro h
  obtain ⟨-, hge⟩ := (exists_kneser_eq_zero_and_ceil_colorabilityDefect_ge_iff hr).mp h
  exact absurd (hge.trans (ceil_colorabilityDefect_nonSStableGraph_le_one hr hs hsr))
    (by decide)

/-- **Unrestricted impossibility of ceiling colorability defect at least `2` in the regime
`r ≥ s`.** For all `n : ℕ` and `2 ≤ s ≤ r`, no hypergraph `H : Hypergraph (Fin n)` satisfies both
`χ(KG^r(H_{s-stable})) = 0` and `2 ≤ ⌈cd^r(H) / (r - 1)⌉₊`. -/
theorem not_exists_any_kneser_eq_zero_and_two_le_ceil_colorabilityDefect (n : ℕ) {r s : ℕ}
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hsr : s ≤ r) :
    ¬ ∃ H : Hypergraph (Fin n),
      ((H.sStableSub s).kneserHypergraph r).chromaticNumber = 0 ∧
      2 ≤ ⌈(H.colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ := by
  intro h
  obtain ⟨-, hge⟩ := (exists_any_kneser_eq_zero_and_ceil_colorabilityDefect_ge_iff hr).mp h
  exact absurd (hge.trans (ceil_colorabilityDefect_nonSStableGraph_le_one hr hs hsr))
    (by decide)

end DefectUpperBound

/-! ### 2. Direct Graph Counterexamples for `s + 1 ≤ r ≤ s + ⌈(s - 3) / 2⌉₊` -/

section DirectCounterexamples

private lemma ceil_sub_three_div_two {s : ℕ} (hs : 3 ≤ s) :
    ⌈((s : ℚ) - 3) / 2⌉₊ = (s - 2) / 2 := by
  refine le_antisymm ?_ ?_
  · rw [Nat.ceil_le, div_le_iff₀ (by norm_num : (0 : ℚ) < 2)]
    have hnat : s - 3 ≤ 2 * ((s - 2) / 2) := by omega
    have hq : ((s - 3 : ℕ) : ℚ) ≤ (((2 * ((s - 2) / 2) : ℕ) : ℚ)) := Nat.cast_le.mpr hnat
    rw [Nat.cast_sub hs, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat, mul_comm] at hq
    exact hq
  · by_contra hlt
    have hle : ⌈((s : ℚ) - 3) / 2⌉₊ + 1 ≤ (s - 2) / 2 := by omega
    have hceil : ((s : ℚ) - 3) / 2 ≤ (⌈((s : ℚ) - 3) / 2⌉₊ : ℚ) := Nat.le_ceil _
    have h2nat : 2 * ⌈((s : ℚ) - 3) / 2⌉₊ + 3 < s := by omega
    have hq' : 2 * (⌈((s : ℚ) - 3) / 2⌉₊ : ℚ) + 3 < (s : ℚ) := by exact_mod_cast h2nat
    linarith

private lemma ceil_three_mul_sub_three_div_two {s : ℕ} (hs : 3 ≤ s) :
    ⌈(3 * (s : ℚ) - 3) / 2⌉₊ = s + ⌈((s : ℚ) - 3) / 2⌉₊ := by
  have hsplit : (3 * (s : ℚ) - 3) / 2 = ((s : ℚ) - 3) / 2 + (s : ℚ) := by ring
  refine le_antisymm ?_ ?_
  · rw [Nat.ceil_le, hsplit, Nat.cast_add]
    linarith [Nat.le_ceil (((s : ℚ) - 3) / 2)]
  · have hs_q : (3 : ℚ) ≤ (s : ℚ) := Nat.cast_le.mpr hs
    have hge_s : (s : ℚ) ≤ (⌈(3 * (s : ℚ) - 3) / 2⌉₊ : ℚ) := by
      linarith [Nat.le_ceil ((3 * (s : ℚ) - 3) / 2)]
    have hs_le : s ≤ ⌈(3 * (s : ℚ) - 3) / 2⌉₊ := Nat.cast_le.mp hge_s
    have hrem : ⌈((s : ℚ) - 3) / 2⌉₊ ≤ ⌈(3 * (s : ℚ) - 3) / 2⌉₊ - s := by
      rw [Nat.ceil_le, Nat.cast_sub hs_le]
      linarith [Nat.le_ceil ((3 * (s : ℚ) - 3) / 2)]
    omega

/-- For `2 ≤ s`, `(nonSStableGraph (3 * s - 1) s).chromaticNumber = ⌈(3 * s - 1) / 2⌉₊`. -/
theorem chromaticNumber_nonSStableGraph_three_mul_sub_one {s : ℕ} (hs : 2 ≤ s) :
    (nonSStableGraph (3 * s - 1) s).chromaticNumber =
      (⌈((3 * s - 1 : ℕ) : ℚ) / 2⌉₊ : ℕ∞) := by
  simpa using chromaticNumber_nonSStableGraph (n := 3 * s - 1) (a := 2) (s := s) (b := s - 1)
    le_rfl hs (by omega) le_rfl

/-- **Explicit witness ceiling defect equality on `Fin (3 * s - 1)`.** For `4 ≤ s` and
`s + 1 ≤ r ≤ s + ⌈(s - 3) / 2⌉₊`, the graph `nonSStableGraph (3 * s - 1) s` satisfies
`⌈cd^r(ℱ_{3s - 1}^s) / (r - 1)⌉₊ = 1`. -/
theorem ceil_colorabilityDefect_nonSStableGraph_three_mul_sub_one_eq_one {s r : ℕ}
    (hs : 4 ≤ s) (hr_lo : s + 1 ≤ r) (hr_hi : r ≤ s + ⌈((s : ℚ) - 3) / 2⌉₊) :
    ⌈((nonSStableGraph (3 * s - 1) s).toHypergraph.colorabilityDefect r : ℚ) /
      ((r : ℚ) - 1)⌉₊ = 1 := by
  have hs2 : 2 ≤ s := by omega
  have hsr : s ≤ r := Nat.le_of_succ_le hr_lo
  have hr2 : 2 ≤ r := hs2.trans hsr
  refine le_antisymm (ceil_colorabilityDefect_nonSStableGraph_le_one hr2 hs2 hsr) ?_
  have hceil_s := ceil_sub_three_div_two (show 3 ≤ s by omega)
  have h2r_lt : 2 * r < 3 * s - 1 := by omega
  have hnot_col : ¬ (nonSStableGraph (3 * s - 1) s).toHypergraph.Colorable r := by
    intro hcol
    have hchi_le : (nonSStableGraph (3 * s - 1) s).chromaticNumber ≤ (r : ℕ∞) := by
      rw [← chromaticNumber_toHypergraph]
      exact hcol.chromaticNumber_le
    rw [chromaticNumber_nonSStableGraph_three_mul_sub_one hs2, Nat.cast_le, Nat.ceil_le,
      div_le_iff₀ (by norm_num : (0 : ℚ) < 2)] at hchi_le
    have hnat : 3 * s - 1 ≤ r * 2 := by exact_mod_cast hchi_le
    omega
  have hcd_pos : 0 < (nonSStableGraph (3 * s - 1) s).toHypergraph.colorabilityDefect r :=
    (Hypergraph.pos_colorabilityDefect_iff_not_colorable (Set.toFinite _)
      (hasNonemptyEdges_toHypergraph _)).mpr hnot_col
  have hr_pos : (0 : ℚ) < (r : ℚ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hr2)
  have hcd_q : (0 : ℚ) < ((nonSStableGraph (3 * s - 1) s).toHypergraph.colorabilityDefect r : ℚ) :=
    Nat.cast_pos.mpr hcd_pos
  exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos hcd_q hr_pos)).ne'

/-- **Existence of graph counterexamples on `n ≥ 2 * r + 1` vertices for
`s + 1 ≤ r ≤ s + ⌈(s - 3) / 2⌉₊`.** Witnessed explicitly at `n = 3 * s - 1` by
`nonSStableGraph (3 * s - 1) s`. -/
theorem exists_ge_two_mul_add_one_and_kneser_eq_zero_and_ceil_cd_eq_one {s r : ℕ}
    (hs : 4 ≤ s) (hr_lo : s + 1 ≤ r) (hr_hi : r ≤ s + ⌈((s : ℚ) - 3) / 2⌉₊) :
    ∃ n : ℕ, 2 * r + 1 ≤ n ∧ ∃ G : SimpleGraph (Fin n),
      ((G.toHypergraph.sStableSub s).kneserHypergraph r).chromaticNumber = 0 ∧
      ⌈(G.toHypergraph.colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ = 1 := by
  have hceil_s := ceil_sub_three_div_two (show 3 ≤ s by omega)
  refine ⟨3 * s - 1, by omega, nonSStableGraph (3 * s - 1) s,
    chromaticNumber_kneserHypergraph_sStableSub_nonSStableGraph (by omega),
    ceil_colorabilityDefect_nonSStableGraph_three_mul_sub_one_eq_one hs hr_lo hr_hi⟩

end DirectCounterexamples

/-! ### 3. Converse Parameter Range When `n ≥ 2 * r` and `r ≥ s + 1` -/

section InverseRange

/-- If `4 ≤ s`, `2 * r ≤ n`, `s + 1 ≤ r`, and `nonSStableGraph n s` has positive normalized ceiling
`r`-colorability defect, then `r ∈ Set.Icc (s + 1) (s + ⌈(s - 3) / 2⌉₊)`. -/
theorem mem_Icc_add_ceil_of_ge_two_mul_and_ceil_cd_nonSStableGraph_pos {n r s : ℕ}
    (hs : 4 ≤ s) (hnr : 2 * r ≤ n) (hrs : s + 1 ≤ r)
    (hcd : 1 ≤ ⌈((nonSStableGraph n s).toHypergraph.colorabilityDefect r : ℚ) /
      ((r : ℚ) - 1)⌉₊) :
    r ∈ Set.Icc (s + 1) (s + ⌈((s : ℚ) - 3) / 2⌉₊) := by
  refine ⟨hrs, ?_⟩
  rw [ceil_sub_three_div_two (Nat.le_of_succ_le hs)]
  have hcd_ne : (nonSStableGraph n s).toHypergraph.colorabilityDefect r ≠ 0 := fun h0 ↦ by
    simp [h0] at hcd
  have hnot_col : ¬ (nonSStableGraph n s).toHypergraph.Colorable r := fun hc ↦
    hcd_ne hc.colorabilityDefect_eq_zero
  let a := n / s
  let b := n % s
  have ha : 2 ≤ a :=
    (Nat.le_div_iff_mul_le (by omega : 0 < s)).mpr (by omega)
  have hn_eq : n = a * s + b := by
    dsimp only [a, b]
    rw [mul_comm, Nat.div_add_mod]
  have hb : b ≤ s - 1 := by
    have hmod := Nat.mod_lt n (by omega : 0 < s)
    omega
  have hchi := chromaticNumber_nonSStableGraph ha (by omega : 2 ≤ s) hn_eq hb
  have hra_lt : r * a < n := by
    by_contra hge
    have hn_le : n ≤ r * a := Nat.le_of_not_lt hge
    have ha_pos : (0 : ℚ) < (a : ℚ) := Nat.cast_pos.mpr (by omega)
    have hceil_le : ⌈(n : ℚ) / (a : ℚ)⌉₊ ≤ r := by
      rw [Nat.ceil_le, div_le_iff₀ ha_pos]
      exact_mod_cast hn_le
    have hchi_le : (nonSStableGraph n s).toHypergraph.chromaticNumber ≤ (r : ℕ∞) := by
      rw [chromaticNumber_toHypergraph, hchi, Nat.cast_le]
      exact hceil_le
    exact hnot_col (Hypergraph.chromaticNumber_le_iff_colorable.mp hchi_le)
  have hdiff : a * (r - s) + a * s = r * a := by
    calc a * (r - s) + a * s = a * (r - s + s) := by ring
      _ = r * a := by rw [Nat.sub_add_cancel (Nat.le_of_succ_le hrs), mul_comm]
  have hai_lt : a * (r - s) < b := by omega
  have h2i_le : 2 * (r - s) ≤ a * (r - s) := Nat.mul_le_mul_right (r - s) ha
  omega

/-- **Converse parameter range for spanning hypergraphs with nonempty hyperedges.** If `4 ≤ s`,
`2 * r ≤ n`, `s + 1 ≤ r`, and there exists a spanning hypergraph `H` on `Fin n` with nonempty
hyperedges satisfying `χ(KG^r(H_{s-stable})) = 0` and `⌈cd^r(H) / (r - 1)⌉₊ = 1`, then
`r ∈ Set.Icc (s + 1) (s + ⌈(s - 3) / 2⌉₊)`. -/
theorem mem_Icc_add_ceil_of_exists_kneser_eq_zero_and_ceil_cd_eq_one {n r s : ℕ}
    (hs : 4 ≤ s) (hnr : 2 * r ≤ n) (hrs : s + 1 ≤ r)
    (hH : ∃ H : Hypergraph (Fin n), V(H) = Set.univ ∧ H.HasNonemptyEdges ∧
      ((H.sStableSub s).kneserHypergraph r).chromaticNumber = 0 ∧
      ⌈(H.colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ = 1) :
    r ∈ Set.Icc (s + 1) (s + ⌈((s : ℚ) - 3) / 2⌉₊) := by
  obtain ⟨H, hV, hne, hchi0, hcd1⟩ := hH
  obtain ⟨-, hge⟩ := (exists_kneser_eq_zero_and_ceil_colorabilityDefect_ge_iff (by omega)).mp
    ⟨H, hV, hne, hchi0, hcd1.symm.le⟩
  exact mem_Icc_add_ceil_of_ge_two_mul_and_ceil_cd_nonSStableGraph_pos hs hnr hrs hge

/-- **Unrestricted converse parameter range over all hypergraphs on `Fin n`.** If `4 ≤ s`,
`2 * r ≤ n`, `s + 1 ≤ r`, and there exists `H : Hypergraph (Fin n)` satisfying
`χ(KG^r(H_{s-stable})) = 0` and `⌈cd^r(H) / (r - 1)⌉₊ = 1`, then
`r ∈ Set.Icc (s + 1) (s + ⌈(s - 3) / 2⌉₊)`. -/
theorem mem_Icc_add_ceil_of_exists_any_kneser_eq_zero_and_ceil_cd_eq_one {n r s : ℕ}
    (hs : 4 ≤ s) (hnr : 2 * r ≤ n) (hrs : s + 1 ≤ r)
    (hH : ∃ H : Hypergraph (Fin n),
      ((H.sStableSub s).kneserHypergraph r).chromaticNumber = 0 ∧
      ⌈(H.colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ = 1) :
    r ∈ Set.Icc (s + 1) (s + ⌈((s : ℚ) - 3) / 2⌉₊) := by
  obtain ⟨H, hchi0, hcd1⟩ := hH
  obtain ⟨-, hge⟩ := (exists_any_kneser_eq_zero_and_ceil_colorabilityDefect_ge_iff (by omega)).mp
    ⟨H, hchi0, hcd1.symm.le⟩
  exact mem_Icc_add_ceil_of_ge_two_mul_and_ceil_cd_nonSStableGraph_pos hs hnr hrs hge

/-- **Exact characterization of the regime `s + 1 ≤ r` for `4 ≤ s` and `n ≥ 2 * r`.** There exists
`n ≥ 2 * r` and a spanning hypergraph `H` on `Fin n` with nonempty hyperedges satisfying
`χ(KG^r(H_{s-stable})) = 0` and `⌈cd^r(H) / (r - 1)⌉₊ = 1` if and only if
`r ∈ Set.Icc (s + 1) (s + ⌈(s - 3) / 2⌉₊)`. -/
theorem exists_ge_two_mul_and_kneser_eq_zero_and_ceil_cd_eq_one_iff {r s : ℕ}
    (hs : 4 ≤ s) (hrs : s + 1 ≤ r) :
    (∃ n : ℕ, 2 * r ≤ n ∧ ∃ H : Hypergraph (Fin n), V(H) = Set.univ ∧ H.HasNonemptyEdges ∧
        ((H.sStableSub s).kneserHypergraph r).chromaticNumber = 0 ∧
        ⌈(H.colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ = 1) ↔
      r ∈ Set.Icc (s + 1) (s + ⌈((s : ℚ) - 3) / 2⌉₊) := by
  constructor
  · rintro ⟨n, hnr, hH⟩
    exact mem_Icc_add_ceil_of_exists_kneser_eq_zero_and_ceil_cd_eq_one hs hnr hrs hH
  · rintro ⟨_, hr_hi⟩
    obtain ⟨n, hn, G, hchi0, hcd1⟩ :=
      exists_ge_two_mul_add_one_and_kneser_eq_zero_and_ceil_cd_eq_one hs hrs hr_hi
    exact ⟨n, Nat.le_of_succ_le hn, G.toHypergraph, SimpleGraph.toHypergraph_vertexSet G,
      SimpleGraph.hasNonemptyEdges_toHypergraph G, hchi0, hcd1⟩

end InverseRange

/-! ### 4. Finiteness of Counterexample Ground-Set Orders -/

section FinitenessRemark

/-- **Quadratic upper bound on counterexample ground-set orders.** If `3 ≤ s`, `s + 1 ≤ r`, and
`⌈cd^r(nonSStableGraph n s) / (r - 1)⌉₊ = 1`, then `n < s * (s - 1)`. -/
theorem lt_mul_sub_one_of_ceil_cd_nonSStableGraph_eq_one {n r s : ℕ}
    (hs : 3 ≤ s) (hr_lo : s + 1 ≤ r)
    (hcd : ⌈((nonSStableGraph n s).toHypergraph.colorabilityDefect r : ℚ) /
      ((r : ℚ) - 1)⌉₊ = 1) :
    n < s * (s - 1) := by
  by_contra hge
  have hn_ge : s * (s - 1) ≤ n := Nat.le_of_not_lt hge
  let a := n / s
  let b := n % s
  have ha_ge : s - 1 ≤ a :=
    (Nat.le_div_iff_mul_le (by omega : 0 < s)).mpr (by rw [mul_comm]; exact hn_ge)
  have ha2 : 2 ≤ a := (show 2 ≤ s - 1 by omega).trans ha_ge
  have hn_eq : n = a * s + b := by
    dsimp only [a, b]
    rw [mul_comm, Nat.div_add_mod]
  have hb : b ≤ s - 1 := by
    have hmod := Nat.mod_lt n (by omega : 0 < s)
    omega
  have hchi := chromaticNumber_nonSStableGraph ha2 (Nat.le_of_succ_le hs) hn_eq hb
  have hn_le_ra : n ≤ r * a := by
    have hb_le_a : b ≤ a := hb.trans ha_ge
    have h1 : a * s + b ≤ a * (s + 1) := by linarith
    have h2 : a * (s + 1) ≤ a * r := Nat.mul_le_mul_left a hr_lo
    linarith [mul_comm a r]
  have ha_pos : (0 : ℚ) < (a : ℚ) := Nat.cast_pos.mpr (by omega)
  have hceil_le : ⌈(n : ℚ) / (a : ℚ)⌉₊ ≤ r := by
    rw [Nat.ceil_le, div_le_iff₀ ha_pos]
    exact_mod_cast hn_le_ra
  have hchi_le : (nonSStableGraph n s).toHypergraph.chromaticNumber ≤ (r : ℕ∞) := by
    rw [chromaticNumber_toHypergraph, hchi, Nat.cast_le]
    exact hceil_le
  have hcol : (nonSStableGraph n s).toHypergraph.Colorable r :=
    Hypergraph.chromaticNumber_le_iff_colorable.mp hchi_le
  simp [hcol.colorabilityDefect_eq_zero] at hcd

/-- Two-sided interval localization `n ∈ Set.Ico (2 * r) (s * (s - 1))` for orders `n ≥ 2 * r`
satisfying `⌈cd^r(nonSStableGraph n s) / (r - 1)⌉₊ = 1`. -/
theorem mem_Ico_mul_sub_one_of_ge_two_mul_and_ceil_cd_eq_one {n r s : ℕ}
    (hs : 4 ≤ s) (hr_lo : s + 1 ≤ r) (hnr : 2 * r ≤ n)
    (hcd : ⌈((nonSStableGraph n s).toHypergraph.colorabilityDefect r : ℚ) /
      ((r : ℚ) - 1)⌉₊ = 1) :
    n ∈ Set.Ico (2 * r) (s * (s - 1)) :=
  ⟨hnr, lt_mul_sub_one_of_ceil_cd_nonSStableGraph_eq_one (Nat.le_of_succ_le hs) hr_lo hcd⟩

/-- **Finiteness of counterexample orders for `nonSStableGraph n s`.** For any fixed `4 ≤ s` and
`s + 1 ≤ r`, the set of orders `n ≥ 2 * r` for which `nonSStableGraph n s` has `s`-stable Kneser
chromatic number `0` and ceiling `r`-colorability defect `1` is finite. -/
theorem finite_setOf_ge_two_mul_and_ceil_cd_nonSStableGraph_eq_one {r s : ℕ}
    (hs : 4 ≤ s) (hr_lo : s + 1 ≤ r) :
    {n : ℕ | 2 * r ≤ n ∧
      (((nonSStableGraph n s).toHypergraph.sStableSub s).kneserHypergraph r).chromaticNumber = 0 ∧
      ⌈((nonSStableGraph n s).toHypergraph.colorabilityDefect r : ℚ) /
        ((r : ℚ) - 1)⌉₊ = 1}.Finite :=
  (Set.finite_Iio (s * (s - 1))).subset fun _ ⟨_, _, hcd⟩ ↦
    lt_mul_sub_one_of_ceil_cd_nonSStableGraph_eq_one (Nat.le_of_succ_le hs) hr_lo hcd

/-- **Finiteness and nonemptiness of counterexample orders for `nonSStableGraph n s` throughout
`s + 1 ≤ r ≤ ⌈(3 * s - 3) / 2⌉₊`.** -/
theorem finite_and_nonempty_setOf_ge_two_mul_and_ceil_cd_eq_one {r s : ℕ}
    (hs : 4 ≤ s) (hr_lo : s + 1 ≤ r) (hr_hi : r ≤ ⌈(3 * (s : ℚ) - 3) / 2⌉₊) :
    {n : ℕ | 2 * r ≤ n ∧
        (((nonSStableGraph n s).toHypergraph.sStableSub s).kneserHypergraph
          r).chromaticNumber = 0 ∧
        ⌈((nonSStableGraph n s).toHypergraph.colorabilityDefect r : ℚ) /
          ((r : ℚ) - 1)⌉₊ = 1}.Finite ∧
      {n : ℕ | 2 * r ≤ n ∧
        (((nonSStableGraph n s).toHypergraph.sStableSub s).kneserHypergraph
          r).chromaticNumber = 0 ∧
        ⌈((nonSStableGraph n s).toHypergraph.colorabilityDefect r : ℚ) /
          ((r : ℚ) - 1)⌉₊ = 1}.Nonempty := by
  refine ⟨finite_setOf_ge_two_mul_and_ceil_cd_nonSStableGraph_eq_one hs hr_lo, ?_⟩
  have hr_hi' : r ≤ s + ⌈((s : ℚ) - 3) / 2⌉₊ := by
    rwa [← ceil_three_mul_sub_three_div_two (Nat.le_of_succ_le hs)]
  have hceil_s := ceil_sub_three_div_two (Nat.le_of_succ_le hs)
  exact ⟨3 * s - 1, by omega,
    chromaticNumber_kneserHypergraph_sStableSub_nonSStableGraph (by omega),
    ceil_colorabilityDefect_nonSStableGraph_three_mul_sub_one_eq_one hs hr_lo hr_hi'⟩

/-- **Finiteness and nonemptiness of ground-set orders admitting hypergraph counterexamples.**
For `4 ≤ s` and `s + 1 ≤ r ≤ ⌈(3 * s - 3) / 2⌉₊`, the set of orders `n ≥ 2 * r` for which there
exists a spanning hypergraph `H` on `Fin n` with nonempty hyperedges satisfying
`χ(KG^r(H_{s-stable})) = 0` and `⌈cd^r(H) / (r - 1)⌉₊ = 1` is both finite and nonempty. -/
theorem finite_and_nonempty_setOf_exists_kneser_eq_zero_and_ceil_cd_eq_one {r s : ℕ}
    (hs : 4 ≤ s) (hr_lo : s + 1 ≤ r) (hr_hi : r ≤ ⌈(3 * (s : ℚ) - 3) / 2⌉₊) :
    {n : ℕ | 2 * r ≤ n ∧ ∃ H : Hypergraph (Fin n), V(H) = Set.univ ∧ H.HasNonemptyEdges ∧
        ((H.sStableSub s).kneserHypergraph r).chromaticNumber = 0 ∧
        ⌈(H.colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ = 1}.Finite ∧
      {n : ℕ | 2 * r ≤ n ∧ ∃ H : Hypergraph (Fin n), V(H) = Set.univ ∧ H.HasNonemptyEdges ∧
        ((H.sStableSub s).kneserHypergraph r).chromaticNumber = 0 ∧
        ⌈(H.colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ = 1}.Nonempty := by
  obtain ⟨hfin, n₀, hn₀_ge, hn₀_chi, hn₀_cd⟩ :=
    finite_and_nonempty_setOf_ge_two_mul_and_ceil_cd_eq_one hs hr_lo hr_hi
  refine ⟨hfin.subset ?_, ⟨n₀, hn₀_ge, (nonSStableGraph n₀ s).toHypergraph,
    SimpleGraph.toHypergraph_vertexSet _, SimpleGraph.hasNonemptyEdges_toHypergraph _,
    hn₀_chi, hn₀_cd⟩⟩
  rintro n ⟨hnr, H, hV, hne, hchi0, hcd1⟩
  have hr2 : 2 ≤ r := by omega
  have hs2 : 2 ≤ s := by omega
  have hsr : s ≤ r := Nat.le_of_succ_le hr_lo
  obtain ⟨hchiF, hgeF⟩ := (exists_kneser_eq_zero_and_ceil_colorabilityDefect_ge_iff hr2).mp
    ⟨H, hV, hne, hchi0, hcd1.symm.le⟩
  exact ⟨hnr, hchiF, le_antisymm
    (ceil_colorabilityDefect_nonSStableGraph_le_one hr2 hs2 hsr) hgeF⟩

end FinitenessRemark

/-! ### 5. Intended-Domain Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Exact evaluation `(nonSStableGraph 11 4).toHypergraph.colorabilityDefect 5 = 1` at the minimal
counterexample parameters `s = 4`, `r = 5`, `n = 11 = 3 * 4 - 1`. -/
theorem colorabilityDefect_nonSStableGraph_eleven_four_five :
    (nonSStableGraph 11 4).toHypergraph.colorabilityDefect 5 = 1 := by
  have hceil := ceil_colorabilityDefect_nonSStableGraph_three_mul_sub_one_eq_one
    (s := 4) (r := 5) (by decide) (by decide)
    (by rw [ceil_sub_three_div_two (by decide)])
  have hpos : 0 < (nonSStableGraph 11 4).toHypergraph.colorabilityDefect 5 := by
    by_contra h0
    have hEq0 : (nonSStableGraph 11 4).toHypergraph.colorabilityDefect 5 = 0 := by omega
    simp [hEq0] at hceil
  refine le_antisymm ?_ hpos
  let S : Set (Fin 11) := {(10 : Fin 11)}
  have hcol_ind : ((nonSStableGraph 11 4).induce Sᶜ).Colorable 5 := by
    refine ⟨SimpleGraph.Coloring.mk (fun u ↦ ⟨u.1.val % 5, Nat.mod_lt u.1.val (by decide)⟩)
      fun {u v} hadj hEq ↦ ?_⟩
    change (nonSStableGraph 11 4).Adj u.1 v.1 at hadj
    obtain ⟨huv, hdist⟩ := nonSStableGraph_adj_iff_abs.mp hadj
    have hu10 : u.1.val < 10 := by
      have hne10 : u.1 ≠ (10 : Fin 11) := u.2
      have := u.1.isLt
      have hval_ne : u.1.val ≠ 10 := fun h ↦ hne10 (Fin.ext h)
      omega
    have hv10 : v.1.val < 10 := by
      have hne10 : v.1 ≠ (10 : Fin 11) := v.2
      have := v.1.isLt
      have hval_ne : v.1.val ≠ 10 := fun h ↦ hne10 (Fin.ext h)
      omega
    have hmod : u.1.val % 5 = v.1.val % 5 := Fin.mk.inj hEq
    have huv_val : u.1.val ≠ v.1.val := fun h ↦ huv (Fin.ext h)
    have hdiff5 : |(u.1.val : ℤ) - (v.1.val : ℤ)| = 5 := by
      rcases lt_or_gt_of_ne huv_val with hlt | hgt
      · rw [abs_of_neg (by omega)]; omega
      · rw [abs_of_pos (by omega)]; omega
    rw [hdiff5] at hdist
    omega
  have hcol_del : ((nonSStableGraph 11 4).toHypergraph.deleteVertices S).Colorable 5 :=
    (colorable_deleteVertices_toHypergraph_iff (nonSStableGraph 11 4) S 5).mpr hcol_ind
  exact (Hypergraph.colorabilityDefect_le_ncard_of_colorable (Set.subset_univ S) hcol_del).trans_eq
    (Set.ncard_singleton (10 : Fin 11))

/-- **Joint intended-domain non-vacuity witness at `s = 4`, `r = 5`, `n = 11`.** Simultaneously
inhabits every hypothesis and conclusion of the direct counterexample theorem, the converse
parameter-range theorem, and the quadratic finiteness bound. -/
theorem witness_nonSStableGraph_eleven_four_five :
    4 ≤ (4 : ℕ) ∧ (5 : ℕ) ∈ Set.Icc (4 + 1) (4 + ⌈((4 : ℚ) - 3) / 2⌉₊) ∧
      2 * 5 + 1 ≤ 11 ∧ 11 < 4 * (4 - 1) ∧
      (((nonSStableGraph 11 4).toHypergraph.sStableSub 4).kneserHypergraph 5).chromaticNumber = 0 ∧
      ⌈((nonSStableGraph 11 4).toHypergraph.colorabilityDefect 5 : ℚ) / ((5 : ℚ) - 1)⌉₊ = 1 := by
  have hceil : ⌈((4 : ℚ) - 3) / 2⌉₊ = 1 := ceil_sub_three_div_two (by decide)
  refine ⟨by decide, by rw [hceil]; decide, by decide, by decide,
    chromaticNumber_kneserHypergraph_sStableSub_nonSStableGraph (by decide), ?_⟩
  rw [colorabilityDefect_nonSStableGraph_eleven_four_five]
  exact le_antisymm (Nat.ceil_le.mpr (by norm_num))
    (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by norm_num)).ne')

/-- **Boundary sharpness of `n < s * (s - 1)` at `s = 4`, `r = 5`, `n = 12 = 4 * 3`.**
At `n = 12`, `nonSStableGraph 12 4` is `4`-colorable (`χ = 4 ≤ 5`), so its `5`-colorability defect
vanishes, confirming that `n = 11` is the largest counterexample order for `(s, r) = (4, 5)`. -/
theorem colorabilityDefect_nonSStableGraph_twelve_four_five :
    (nonSStableGraph 12 4).toHypergraph.colorabilityDefect 5 = 0 := by
  have hchi := chromaticNumber_nonSStableGraph (n := 12) (a := 3) (s := 4) (b := 0)
    (by decide) (by decide) (by decide) (by decide)
  have hceil_le : ⌈((12 : ℕ) : ℚ) / ((3 : ℕ) : ℚ)⌉₊ ≤ 5 := Nat.ceil_le.mpr (by norm_num)
  have hle : (nonSStableGraph 12 4).toHypergraph.chromaticNumber ≤ (5 : ℕ∞) := by
    rw [chromaticNumber_toHypergraph, hchi]
    exact_mod_cast hceil_le
  exact (Hypergraph.chromaticNumber_le_iff_colorable.mp hle).colorabilityDefect_eq_zero

end Witnesses

end Papers.arxiv_2206_00836
