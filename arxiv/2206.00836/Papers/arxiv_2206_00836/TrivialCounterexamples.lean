module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Saeed Shaebani,
"Concerning Two Conjectures of Frick and Jafari", arXiv:2206.00836 (v1),
https://arxiv.org/abs/2206.00836v1. Original paper copyright (c) 2022 Saeed Shaebani,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Combinatorics.Hypergraph.StableKneser

/-!
# Refuted Stable Kneser Conjectures and Complete-Uniform Counterexamples

This module formalizes the introductory definitions, refuted conjectures, complete-uniform
counterexamples, and the `r ≥ s` erratum analysis of Saeed Shaebani, *"Concerning Two Conjectures
of Frick and Jafari"* (`arXiv:2206.00836v1`), proved under standard Lean axioms:

1. **Equitable colorability, equitable colorability defect, and the Abyazi Sani–Alishahi bound**:
   `EquitablyColorable`, `equitablyColorable_iff_exists_partition`, `equitableColorabilityDefect`,
   `colorabilityDefect_le_equitableColorabilityDefect`, and `abyaziSani_alishahi_bound`.
2. **Frick's and Jafari's conjectured inequalities**:
   `FrickStatement` and `JafariStatement` together with their definitional APIs.
3. **Complete-uniform counterexample family**:
   `trivialCounterexampleHypergraph` on `Fin (r * s - 1)`, proving that its `s`-stable
   subhypergraph is edgeless (`KG^r` chromatic number `0`) while both `cd^s` and `ecd^s` equal
   `s - 1`, matching `⌈ecd^s(G) / (r - 1)⌉ = ⌈cd^s(G) / (r - 1)⌉ = ⌈(s - 1) / (r - 1)⌉ ≥ 1`,
   diverging to `∞` as `s → ∞` for fixed `2 ≤ r`, and refuting both `FrickStatement` and
   `JafariStatement`.
4. **Refutation and sharp repair of the `r ≥ s` deficit identity on the complete-uniform family**:
   for `2 ≤ s < r`, `cd^r(trivialCounterexampleHypergraph r s) = 0` so
   `⌈cd^r(G) / (r - 1)⌉ - χ(KG^r(G_{s-stable})) = 0` rather than `1`, refuting the universal
   `s ≤ r` claim (`not_forall_ceil_cd_r_sub_chromaticNum_trivialCounterexample_eq_one`, witnessed at
   `r = 3, s = 2`); the identity holds with `cd^r` iff `r = s`
   (`ceil_cd_r_sub_chromaticNum_trivialCounterexample_eq_one_iff`), while replacing `cd^r` by `cd^s`
   restores equality to `1` for all `2 ≤ s ≤ r`
   (`ceil_cd_s_sub_chromaticNum_trivialCounterexample_eq_one`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2206.00836v1`):
- Conjecture 1 (`\label{FrickConjecture}`, `main.tex:218–223`): `FrickStatement`,
  `frickStatement_def`, `frickStatement_iff`.
- Definition 1 and comparison remark (`main.tex:225–240`): `EquitablyColorable`,
  `equitablyColorable_iff_exists_partition`, `equitableColorabilityDefect`,
  `colorabilityDefect_le_equitableColorabilityDefect`.
- Theorem 1 (`\cite{AbAl}`, `main.tex:243–247`): `abyaziSani_alishahi_bound`.
- Conjecture 2 (`\label{JafariConjecture}`, `main.tex:251–256`): `JafariStatement`,
  `jafariStatement_def`, `jafariStatement_iff`.
- Example 1 (`\label{Trivial}`, `main.tex:261–285`): `trivialCounterexampleHypergraph`,
  `sStableSub_trivialCounterexampleHypergraph_edgeSet_eq_empty`,
  `chromaticNumber_kneserHypergraph_trivialCounterexampleHypergraph`,
  `colorabilityDefect_trivialCounterexampleHypergraph`,
  `equitableColorabilityDefect_trivialCounterexampleHypergraph`,
  `ceil_equitableColorabilityDefect_eq_ceil_colorabilityDefect_trivialCounterexample`,
  `one_le_ceil_colorabilityDefect_trivialCounterexampleHypergraph`,
  `one_le_ceil_equitableColorabilityDefect_trivialCounterexampleHypergraph`,
  `tendsto_ceil_colorabilityDefect_trivialCounterexampleHypergraph`,
  `tendsto_ceil_equitableColorabilityDefect_trivialCounterexampleHypergraph`,
  `not_frickStatement`, `not_jafariStatement`.
- Problem 3 (`\label{GeneralProblem3}`, `main.tex:296–298`, erratum and repair):
  `colorabilityDefect_r_trivialCounterexampleHypergraph_eq_zero_of_lt`,
  `ceil_cd_r_sub_chromaticNum_trivialCounterexample_eq_zero_of_lt`,
  `exists_lt_witness_trivialCounterexample`,
  `not_forall_ceil_cd_r_sub_chromaticNum_trivialCounterexample_eq_one`,
  `ceil_cd_sub_chromaticNum_trivialCounterexample_self_eq_one`,
  `ceil_cd_r_sub_chromaticNum_trivialCounterexample_eq_one_iff`,
  `ceil_cd_s_sub_chromaticNum_trivialCounterexample_eq_one`.

## Formalization Notes

In `main.tex:296–298` (`arXiv:2206.00836v1`), the preamble to
Problem 3 states that for Example 1 with `r ≥ s` one has
`⌈cd^r(G) / (r - 1)⌉ - χ(KG^r(G_{s-stable})) = 1`. When `2 ≤ s < r`, however,
`n = r * s - 1 ≤ r * (r - 1)`, so `cd^r(G) = 0` and the difference equals `0`
(`not_forall_ceil_cd_r_sub_chromaticNum_trivialCounterexample_eq_one`). Equality to `1` holds with
`cd^r` iff `r = s` (`ceil_cd_r_sub_chromaticNum_trivialCounterexample_eq_one_iff`), and holds for
all `2 ≤ s ≤ r` with `cd^s` (`ceil_cd_s_sub_chromaticNum_trivialCounterexample_eq_one`).
-/

public section

namespace Papers.arxiv_2206_00836

open Hypergraph
open scoped Finset Function Hypergraph

/-! ### 1. Equitable Colorability, Equitable Colorability Defect, and Kneser Lower Bound -/

/-- A hypergraph `H` is equitably `k`-colorable if it admits a proper `k`-coloring whose color
classes differ in cardinality by at most `1`. -/
abbrev EquitablyColorable {V : Type*} (H : Hypergraph V) (k : ℕ) : Prop :=
  Hypergraph.EquitablyColorable H k

/-- Indexed partition characterization of equitable `k`-colorability on a finite-vertex hypergraph
for `1 ≤ k`. -/
theorem equitablyColorable_iff_exists_partition {V : Type*} {H : Hypergraph V} {k : ℕ}
    (hV : V(H).Finite) (hk : 1 ≤ k) :
    EquitablyColorable H k ↔
      ∃ X : Fin k → Set V,
        Pairwise (Disjoint on X) ∧ (⋃ i : Fin k, X i) = V(H) ∧
          (∀ i j : Fin k, |((X i).ncard : ℤ) - ((X j).ncard : ℤ)| ≤ 1) ∧
          (∀ e ∈ E(H), ∀ i : Fin k, ¬ e ⊆ X i) :=
  Hypergraph.equitablyColorable_iff_exists_partition hV hk

/-- The equitable `r`-colorability defect `ecd^r(H)` of a hypergraph `H`. -/
noncomputable abbrev equitableColorabilityDefect {V : Type*} (H : Hypergraph V) (r : ℕ) : ℕ :=
  Hypergraph.equitableColorabilityDefect H r

/-- For any hypergraph `H` with nonempty hyperedges, the ordinary `r`-colorability defect is at
most the equitable `r`-colorability defect. -/
theorem colorabilityDefect_le_equitableColorabilityDefect {V : Type*} {H : Hypergraph V}
    (hne : H.HasNonemptyEdges) (r : ℕ) :
    H.colorabilityDefect r ≤ equitableColorabilityDefect H r :=
  Hypergraph.colorabilityDefect_le_equitableColorabilityDefect hne r

/-- **Abyazi Sani–Alishahi lower bound.** For any finite-vertex hypergraph `H` with nonempty
hyperedges and `2 ≤ r`, `⌈ecd^r(H) / (r - 1)⌉ ≤ χ(KG^r(H))`. -/
theorem abyaziSani_alishahi_bound {V : Type*} {H : Hypergraph V} {r : ℕ}
    (hr : 2 ≤ r) (hV : V(H).Finite) (hne : H.HasNonemptyEdges) :
    (⌈(equitableColorabilityDefect H r : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) ≤
      (H.kneserHypergraph r).chromaticNumber :=
  Hypergraph.ceil_equitableColorabilityDefect_div_le_chromaticNumber hr hV hne

/-! ### 2. Frick's and Jafari's Conjectured Inequalities -/

/-- **Frick's statement on `r`-stable Kneser hypergraphs.** Asserts that for all `3 ≤ n` and
`3 ≤ r` and every spanning hypergraph `G` on `Fin n` with nonempty hyperedges,
`⌈cd^r(G) / (r - 1)⌉ ≤ χ(KG^r(G_{r-stable}))`. Refuted by `not_frickStatement`. -/
@[expose] def FrickStatement : Prop :=
  ∀ n r : ℕ, 3 ≤ n → 3 ≤ r → ∀ G : Hypergraph (Fin n), V(G) = Set.univ → G.HasNonemptyEdges →
    (⌈(G.colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) ≤
      ((G.sStableSub r).kneserHypergraph r).chromaticNumber

/-- Definitional unfolding of `FrickStatement`. -/
theorem frickStatement_def : FrickStatement =
    (∀ n r : ℕ, 3 ≤ n → 3 ≤ r → ∀ G : Hypergraph (Fin n), V(G) = Set.univ → G.HasNonemptyEdges →
      (⌈(G.colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) ≤
        ((G.sStableSub r).kneserHypergraph r).chromaticNumber) := rfl

/-- Characterization of `FrickStatement` as a universal inequality over spanning hypergraphs. -/
@[grind =] theorem frickStatement_iff : FrickStatement ↔
    ∀ n r : ℕ, 3 ≤ n → 3 ≤ r → ∀ G : Hypergraph (Fin n), V(G) = Set.univ → G.HasNonemptyEdges →
      (⌈(G.colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) ≤
        ((G.sStableSub r).kneserHypergraph r).chromaticNumber := Iff.rfl

/-- **Jafari's statement on `s`-stable Kneser hypergraphs and equitable colorability defects.**
Asserts that for all `2 ≤ n`, `2 ≤ r ≤ s`, and every spanning hypergraph `G` on `Fin n` with
nonempty hyperedges, `⌈ecd^s(G) / (r - 1)⌉ ≤ χ(KG^r(G_{s-stable}))`. Refuted by
`not_jafariStatement`. -/
@[expose] def JafariStatement : Prop :=
  ∀ n r s : ℕ, 2 ≤ n → 2 ≤ r → 2 ≤ s → r ≤ s →
    ∀ G : Hypergraph (Fin n), V(G) = Set.univ → G.HasNonemptyEdges →
      (⌈(G.equitableColorabilityDefect s : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) ≤
        ((G.sStableSub s).kneserHypergraph r).chromaticNumber

/-- Definitional unfolding of `JafariStatement`. -/
theorem jafariStatement_def : JafariStatement =
    (∀ n r s : ℕ, 2 ≤ n → 2 ≤ r → 2 ≤ s → r ≤ s →
      ∀ G : Hypergraph (Fin n), V(G) = Set.univ → G.HasNonemptyEdges →
        (⌈(G.equitableColorabilityDefect s : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) ≤
          ((G.sStableSub s).kneserHypergraph r).chromaticNumber) := rfl

/-- Characterization of `JafariStatement` as a universal inequality over spanning hypergraphs. -/
@[grind =] theorem jafariStatement_iff : JafariStatement ↔
    ∀ n r s : ℕ, 2 ≤ n → 2 ≤ r → 2 ≤ s → r ≤ s →
      ∀ G : Hypergraph (Fin n), V(G) = Set.univ → G.HasNonemptyEdges →
        (⌈(G.equitableColorabilityDefect s : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) ≤
          ((G.sStableSub s).kneserHypergraph r).chromaticNumber := Iff.rfl

/-! ### 3. Complete-Uniform Counterexamples and Refutations -/

/-- The complete `r`-uniform hypergraph on `Fin (r * s - 1)`, whose `s`-stable subhypergraph is
edgeless whenever `2 ≤ r` and `2 ≤ s` while its `s`-colorability defects equal `s - 1`. -/
@[expose] def trivialCounterexampleHypergraph (r s : ℕ) : Hypergraph (Fin (r * s - 1)) :=
  completeUniform (Fin (r * s - 1)) r

/-- Definitional unfolding of `trivialCounterexampleHypergraph`. -/
theorem trivialCounterexampleHypergraph_def (r s : ℕ) :
    trivialCounterexampleHypergraph r s = completeUniform (Fin (r * s - 1)) r := rfl

/-- The vertex set of `trivialCounterexampleHypergraph r s` is the full ground set `Set.univ`. -/
@[simp] theorem trivialCounterexampleHypergraph_vertexSet (r s : ℕ) :
    V(trivialCounterexampleHypergraph r s) = Set.univ := rfl

/-- A subset of `Fin (r * s - 1)` is a hyperedge of `trivialCounterexampleHypergraph r s` iff it is
finite of cardinality `r`. -/
@[simp, grind =] theorem mem_trivialCounterexampleHypergraph_edgeSet_iff {r s : ℕ}
    {e : Set (Fin (r * s - 1))} :
    e ∈ E(trivialCounterexampleHypergraph r s) ↔ e.Finite ∧ e.ncard = r := Iff.rfl

/-- For `1 ≤ r`, `trivialCounterexampleHypergraph r s` has nonempty hyperedges. -/
theorem hasNonemptyEdges_trivialCounterexampleHypergraph {r : ℕ} (hr : 1 ≤ r) (s : ℕ) :
    (trivialCounterexampleHypergraph r s).HasNonemptyEdges :=
  hasNonemptyEdges_completeUniform _ hr

/-- For `2 ≤ r` and `2 ≤ s`, the `s`-stable subhypergraph of `trivialCounterexampleHypergraph r s`
has no hyperedges because `r * s - 1 < r * s`. -/
theorem sStableSub_trivialCounterexampleHypergraph_edgeSet_eq_empty {r s : ℕ}
    (hr : 2 ≤ r) (hs : 2 ≤ s) :
    E((trivialCounterexampleHypergraph r s).sStableSub s) = ∅ := by
  have hpos : 1 ≤ r * s := by nlinarith
  exact sStableSub_completeUniform_edgeSet_eq_empty_of_lt_mul hr (by omega)

/-- For `2 ≤ r` and `2 ≤ s`, the general `r`-uniform Kneser hypergraph of
`(trivialCounterexampleHypergraph r s).sStableSub s` has chromatic number `0`. -/
theorem chromaticNumber_kneserHypergraph_trivialCounterexampleHypergraph {r s : ℕ}
    (hr : 2 ≤ r) (hs : 2 ≤ s) :
    (((trivialCounterexampleHypergraph r s).sStableSub s).kneserHypergraph r).chromaticNumber =
      0 := by
  have hpos : 1 ≤ r * s := by nlinarith
  exact chromaticNumber_kneserHypergraph_sStableSub_completeUniform_eq_zero hr (by omega)

private lemma mul_sub_one_sub_mul_sub_one {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    (r * s - 1) - s * (r - 1) = s - 1 := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hsub : r' + 2 - 1 = r' + 1 := by omega
  have hmul : (r' + 2) * s = s * (r' + 1) + s := by ring
  rw [hsub]; omega

/-- For `2 ≤ r` and `2 ≤ s`,
`(trivialCounterexampleHypergraph r s).colorabilityDefect s = s - 1`. -/
theorem colorabilityDefect_trivialCounterexampleHypergraph {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    (trivialCounterexampleHypergraph r s).colorabilityDefect s = s - 1 := by
  rw [trivialCounterexampleHypergraph_def, colorabilityDefect_completeUniform (by omega) (by omega),
    Fintype.card_fin, mul_sub_one_sub_mul_sub_one hr hs]

/-- For `2 ≤ r` and `2 ≤ s`,
`(trivialCounterexampleHypergraph r s).equitableColorabilityDefect s = s - 1`. -/
theorem equitableColorabilityDefect_trivialCounterexampleHypergraph {r s : ℕ}
    (hr : 2 ≤ r) (hs : 2 ≤ s) :
    (trivialCounterexampleHypergraph r s).equitableColorabilityDefect s = s - 1 := by
  rw [trivialCounterexampleHypergraph_def,
    equitableColorabilityDefect_completeUniform (by omega) (by omega), Fintype.card_fin,
    mul_sub_one_sub_mul_sub_one hr hs]

/-- For `2 ≤ r` and `2 ≤ s`, the ceilings of the equitable and ordinary `s`-colorability defects of
`trivialCounterexampleHypergraph r s` divided by `r - 1` both equal `⌈(s - 1) / (r - 1)⌉₊`. -/
theorem ceil_equitableColorabilityDefect_eq_ceil_colorabilityDefect_trivialCounterexample
    {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    ⌈((trivialCounterexampleHypergraph r s).equitableColorabilityDefect s : ℚ) /
        ((r : ℚ) - 1)⌉₊ =
      ⌈((trivialCounterexampleHypergraph r s).colorabilityDefect s : ℚ) / ((r : ℚ) - 1)⌉₊ ∧
    ⌈((trivialCounterexampleHypergraph r s).colorabilityDefect s : ℚ) / ((r : ℚ) - 1)⌉₊ =
      ⌈((s : ℚ) - 1) / ((r : ℚ) - 1)⌉₊ := by
  rw [equitableColorabilityDefect_trivialCounterexampleHypergraph hr hs,
    colorabilityDefect_trivialCounterexampleHypergraph hr hs,
    Nat.cast_sub (Nat.le_of_succ_le hs), Nat.cast_one]
  exact ⟨rfl, rfl⟩

/-- For `2 ≤ r` and `2 ≤ s`,
`1 ≤ ⌈((trivialCounterexampleHypergraph r s).colorabilityDefect s : ℚ) / (r - 1)⌉₊`. -/
theorem one_le_ceil_colorabilityDefect_trivialCounterexampleHypergraph {r s : ℕ}
    (hr : 2 ≤ r) (hs : 2 ≤ s) :
    1 ≤ ⌈((trivialCounterexampleHypergraph r s).colorabilityDefect s : ℚ) / ((r : ℚ) - 1)⌉₊ := by
  rw [colorabilityDefect_trivialCounterexampleHypergraph hr hs]
  have hs_pos : (0 : ℚ) < ((s - 1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < s - 1 by omega)
  have hr_pos : (0 : ℚ) < (r : ℚ) - 1 := by exact_mod_cast (show (0 : ℤ) < (r : ℤ) - 1 by omega)
  exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos hs_pos hr_pos)).ne'

/-- For `2 ≤ r` and `2 ≤ s`,
`1 ≤ ⌈((trivialCounterexampleHypergraph r s).equitableColorabilityDefect s : ℚ) / (r - 1)⌉₊`. -/
theorem one_le_ceil_equitableColorabilityDefect_trivialCounterexampleHypergraph {r s : ℕ}
    (hr : 2 ≤ r) (hs : 2 ≤ s) :
    1 ≤ ⌈((trivialCounterexampleHypergraph r s).equitableColorabilityDefect s : ℚ) /
      ((r : ℚ) - 1)⌉₊ := by
  rw [equitableColorabilityDefect_trivialCounterexampleHypergraph hr hs,
    ← colorabilityDefect_trivialCounterexampleHypergraph hr hs]
  exact one_le_ceil_colorabilityDefect_trivialCounterexampleHypergraph hr hs

/-- For any fixed `2 ≤ r`, `⌈cd^s(trivialCounterexampleHypergraph r s) / (r - 1)⌉₊ → ∞` as
`s → ∞`. -/
theorem tendsto_ceil_colorabilityDefect_trivialCounterexampleHypergraph {r : ℕ} (hr : 2 ≤ r) :
    Filter.Tendsto
      (fun s : ℕ ↦
        ⌈((trivialCounterexampleHypergraph r s).colorabilityDefect s : ℚ) / ((r : ℚ) - 1)⌉₊)
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨max 2 (b * (r - 1) + 1), fun s hs ↦ ?_⟩
  have hs2 : 2 ≤ s := (le_max_left 2 _).trans hs
  have hsb : b * (r - 1) ≤ s - 1 := by have := (le_max_right 2 (b * (r - 1) + 1)).trans hs; omega
  rw [colorabilityDefect_trivialCounterexampleHypergraph hr hs2]
  have hr_pos : (0 : ℚ) < (r : ℚ) - 1 := by exact_mod_cast (show (0 : ℤ) < (r : ℤ) - 1 by omega)
  have hcast : (b : ℚ) * ((r : ℚ) - 1) ≤ ((s - 1 : ℕ) : ℚ) := by
    have hq : (((b * (r - 1) : ℕ) : ℚ)) ≤ ((s - 1 : ℕ) : ℚ) := Nat.cast_le.mpr hsb
    rwa [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at hq
  have hdiv : (b : ℚ) ≤ ((s - 1 : ℕ) : ℚ) / ((r : ℚ) - 1) := (le_div_iff₀ hr_pos).mpr hcast
  exact Nat.cast_le.mp (hdiv.trans (Nat.le_ceil _))

/-- For any fixed `2 ≤ r`, `⌈ecd^s(trivialCounterexampleHypergraph r s) / (r - 1)⌉₊ → ∞` as
`s → ∞`. -/
theorem tendsto_ceil_equitableColorabilityDefect_trivialCounterexampleHypergraph {r : ℕ}
    (hr : 2 ≤ r) :
    Filter.Tendsto
      (fun s : ℕ ↦
        ⌈((trivialCounterexampleHypergraph r s).equitableColorabilityDefect s : ℚ) /
          ((r : ℚ) - 1)⌉₊)
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hN⟩ :=
    Filter.tendsto_atTop_atTop.mp
      (tendsto_ceil_colorabilityDefect_trivialCounterexampleHypergraph hr) b
  refine ⟨max 2 N, fun s hs ↦ ?_⟩
  have hs2 : 2 ≤ s := (le_max_left 2 N).trans hs
  rw [equitableColorabilityDefect_trivialCounterexampleHypergraph hr hs2,
    ← colorabilityDefect_trivialCounterexampleHypergraph hr hs2]
  exact hN s ((le_max_right 2 N).trans hs)

/-- **Refutation of `FrickStatement`.** Witnessed at `r = 3` and `n = 8` by
`trivialCounterexampleHypergraph 3 3`. -/
theorem not_frickStatement : ¬ FrickStatement := by
  intro h
  have hle := h 8 3 (by omega) (by omega) (trivialCounterexampleHypergraph 3 3)
    (trivialCounterexampleHypergraph_vertexSet 3 3)
    (hasNonemptyEdges_trivialCounterexampleHypergraph (by omega) 3)
  rw [chromaticNumber_kneserHypergraph_trivialCounterexampleHypergraph (by omega) (by omega)] at hle
  have h1 := one_le_ceil_colorabilityDefect_trivialCounterexampleHypergraph
    (r := 3) (s := 3) (by omega) (by omega)
  have h1_enat : (1 : ℕ∞) ≤ 0 := (Nat.cast_le (α := ℕ∞).mpr h1).trans hle
  exact absurd h1_enat (by decide)

/-- **Refutation of `JafariStatement`.** Witnessed at `r = 2`, `s = 2`, and `n = 3` by
`trivialCounterexampleHypergraph 2 2`. -/
theorem not_jafariStatement : ¬ JafariStatement := by
  intro h
  have hle := h 3 2 2 (by omega) (by omega) (by omega) (by omega)
    (trivialCounterexampleHypergraph 2 2) (trivialCounterexampleHypergraph_vertexSet 2 2)
    (hasNonemptyEdges_trivialCounterexampleHypergraph (by omega) 2)
  rw [chromaticNumber_kneserHypergraph_trivialCounterexampleHypergraph (by omega) (by omega)] at hle
  have h1 := one_le_ceil_equitableColorabilityDefect_trivialCounterexampleHypergraph
    (r := 2) (s := 2) (by omega) (by omega)
  have h1_enat : (1 : ℕ∞) ≤ 0 := (Nat.cast_le (α := ℕ∞).mpr h1).trans hle
  exact absurd h1_enat (by decide)

/-! ### 4. Complete-Uniform `r ≥ s` Deficit Analysis and Erratum Repair -/

/-- For `2 ≤ s < r`, the `r`-colorability defect of `trivialCounterexampleHypergraph r s` is `0`
because `r * s - 1 ≤ r * (r - 1)`. -/
theorem colorabilityDefect_r_trivialCounterexampleHypergraph_eq_zero_of_lt {r s : ℕ}
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hsr : s < r) :
    (trivialCounterexampleHypergraph r s).colorabilityDefect r = 0 := by
  rw [trivialCounterexampleHypergraph_def]
  refine colorabilityDefect_completeUniform_eq_zero (by omega) (by omega) ?_
  rw [Fintype.card_fin]
  have hpos : 1 ≤ r * s := Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_two hr)
    (Nat.lt_of_lt_of_le Nat.zero_lt_two hs)
  have hsr' : s ≤ r - 1 := by omega
  have hmul : r * s ≤ r * (r - 1) := Nat.mul_le_mul_left r hsr'
  omega

/-- For `2 ≤ s < r`, the integer deficit
`(⌈cd^r(G) / (r - 1)⌉ : ℤ) - χ(KG^r(G_{s-stable}))` on `trivialCounterexampleHypergraph r s`
equals `0` rather than `1`. -/
theorem ceil_cd_r_sub_chromaticNum_trivialCounterexample_eq_zero_of_lt {r s : ℕ}
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hsr : s < r) :
    (⌈((trivialCounterexampleHypergraph r s).colorabilityDefect r : ℚ) /
        ((r : ℚ) - 1)⌉ : ℤ) -
      ((((trivialCounterexampleHypergraph r s).sStableSub s).kneserHypergraph
        r).chromaticNum : ℤ) = 0 := by
  have hcd := colorabilityDefect_r_trivialCounterexampleHypergraph_eq_zero_of_lt hr hs hsr
  have hchi := chromaticNumber_kneserHypergraph_trivialCounterexampleHypergraph hr hs
  have hnum : (((trivialCounterexampleHypergraph r s).sStableSub s).kneserHypergraph
      r).chromaticNum = 0 := by
    rw [chromaticNum_def, hchi]
    rfl
  rw [hcd, hnum]
  norm_num

/-- Non-vacuity witness showing that the `2 ≤ s ≤ r` regime is inhabited by `r = 3, s = 2`, where
the `cd^r` deficit on `trivialCounterexampleHypergraph 3 2` vanishes. -/
theorem exists_lt_witness_trivialCounterexample :
    ∃ r s : ℕ, 2 ≤ r ∧ 2 ≤ s ∧ s ≤ r ∧
      (⌈((trivialCounterexampleHypergraph r s).colorabilityDefect r : ℚ) /
          ((r : ℚ) - 1)⌉ : ℤ) -
        ((((trivialCounterexampleHypergraph r s).sStableSub s).kneserHypergraph
          r).chromaticNum : ℤ) = 0 :=
  ⟨3, 2, by omega, by omega, by omega,
    ceil_cd_r_sub_chromaticNum_trivialCounterexample_eq_zero_of_lt (r := 3) (s := 2)
      (by omega) (by omega) (by omega)⟩

/-- **Refutation of the universal `r ≥ s` unit-deficit identity with `cd^r`.** Witnessed at
`r = 3, s = 2` (satisfying `2 ≤ 3 ∧ 2 ≤ 2 ∧ 2 ≤ 3`), where the deficit is `0 ≠ 1`. -/
theorem not_forall_ceil_cd_r_sub_chromaticNum_trivialCounterexample_eq_one :
    ¬ ∀ r s : ℕ, 2 ≤ r → 2 ≤ s → s ≤ r →
      (⌈((trivialCounterexampleHypergraph r s).colorabilityDefect r : ℚ) /
          ((r : ℚ) - 1)⌉ : ℤ) -
        ((((trivialCounterexampleHypergraph r s).sStableSub s).kneserHypergraph
          r).chromaticNum : ℤ) = 1 := by
  intro h
  obtain ⟨r, s, hr, hs, hsr, h0⟩ := exists_lt_witness_trivialCounterexample
  have h1 := h r s hr hs hsr
  omega

/-- **Unconditional sharpness of the unit deficit bound at `s = r`.** For every `2 ≤ r`, the
hypergraph `trivialCounterexampleHypergraph r r` on `Fin (r * r - 1)` achieves
`(⌈cd^r(G) / (r - 1)⌉ : ℤ) - χ(KG^r(G_{r-stable})) = 1` with equality. -/
theorem ceil_cd_sub_chromaticNum_trivialCounterexample_self_eq_one {r : ℕ} (hr : 2 ≤ r) :
    (⌈((trivialCounterexampleHypergraph r r).colorabilityDefect r : ℚ) /
        ((r : ℚ) - 1)⌉ : ℤ) -
      ((((trivialCounterexampleHypergraph r r).sStableSub r).kneserHypergraph
        r).chromaticNum : ℤ) = 1 := by
  have hcd := colorabilityDefect_trivialCounterexampleHypergraph hr hr
  have hchi := chromaticNumber_kneserHypergraph_trivialCounterexampleHypergraph hr hr
  have hnum : (((trivialCounterexampleHypergraph r r).sStableSub r).kneserHypergraph
      r).chromaticNum = 0 := by
    rw [chromaticNum_def, hchi]
    rfl
  have hr_ne : (r : ℚ) - 1 ≠ 0 := (sub_pos.mpr (Nat.one_lt_cast.mpr hr)).ne'
  have hdiv : (((r - 1 : ℕ) : ℚ)) / ((r : ℚ) - 1) = 1 := by
    rw [Nat.cast_sub (Nat.le_of_succ_le hr), Nat.cast_one, div_self hr_ne]
  rw [hcd, hdiv, hnum]
  norm_num

/-- **Exact characterization of the `cd^r` unit-deficit identity for `2 ≤ s ≤ r`.** On
`trivialCounterexampleHypergraph r s`, `(⌈cd^r(G) / (r - 1)⌉ : ℤ) - χ(KG^r(G_{s-stable})) = 1`
holds if and only if `r = s`. -/
theorem ceil_cd_r_sub_chromaticNum_trivialCounterexample_eq_one_iff {r s : ℕ}
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hsr : s ≤ r) :
    (⌈((trivialCounterexampleHypergraph r s).colorabilityDefect r : ℚ) /
        ((r : ℚ) - 1)⌉ : ℤ) -
      ((((trivialCounterexampleHypergraph r s).sStableSub s).kneserHypergraph
        r).chromaticNum : ℤ) = 1 ↔ r = s := by
  constructor
  · intro h1
    by_contra hne
    have hlt : s < r := lt_of_le_of_ne hsr (Ne.symm hne)
    have h0 := ceil_cd_r_sub_chromaticNum_trivialCounterexample_eq_zero_of_lt hr hs hlt
    omega
  · rintro rfl
    exact ceil_cd_sub_chromaticNum_trivialCounterexample_self_eq_one hr

/-- **Sharp repair of the `r ≥ s` unit-deficit identity using `cd^s`.** For all `2 ≤ s ≤ r`, the
hypergraph `trivialCounterexampleHypergraph r s` satisfies
`(⌈cd^s(G) / (r - 1)⌉ : ℤ) - χ(KG^r(G_{s-stable})) = 1`. -/
theorem ceil_cd_s_sub_chromaticNum_trivialCounterexample_eq_one {r s : ℕ}
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hsr : s ≤ r) :
    (⌈((trivialCounterexampleHypergraph r s).colorabilityDefect s : ℚ) /
        ((r : ℚ) - 1)⌉ : ℤ) -
      ((((trivialCounterexampleHypergraph r s).sStableSub s).kneserHypergraph
        r).chromaticNum : ℤ) = 1 := by
  have hcd := colorabilityDefect_trivialCounterexampleHypergraph hr hs
  have hchi := chromaticNumber_kneserHypergraph_trivialCounterexampleHypergraph hr hs
  have hnum : (((trivialCounterexampleHypergraph r s).sStableSub s).kneserHypergraph
      r).chromaticNum = 0 := by
    rw [chromaticNum_def, hchi]
    rfl
  have hr_pos : (0 : ℚ) < (r : ℚ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hr)
  have hs_pos : (0 : ℚ) < ((s - 1 : ℕ) : ℚ) := by
    exact_mod_cast (show 0 < s - 1 by omega)
  have hle_num : ((s - 1 : ℕ) : ℚ) ≤ (r : ℚ) - 1 := by
    rw [Nat.cast_sub (Nat.le_of_succ_le hs), Nat.cast_one]
    exact sub_le_sub_right (Nat.cast_le.mpr hsr) 1
  have hdiv_pos : (0 : ℚ) < ((s - 1 : ℕ) : ℚ) / ((r : ℚ) - 1) := div_pos hs_pos hr_pos
  have hdiv_le : ((s - 1 : ℕ) : ℚ) / ((r : ℚ) - 1) ≤ 1 := (div_le_one hr_pos).mpr hle_num
  have hceil : (⌈((s - 1 : ℕ) : ℚ) / ((r : ℚ) - 1)⌉ : ℤ) = 1 :=
    Int.ceil_eq_iff.mpr ⟨by norm_num; exact hdiv_pos, by norm_num; exact hdiv_le⟩
  rw [hcd, hceil, hnum]
  norm_num

end Papers.arxiv_2206_00836
