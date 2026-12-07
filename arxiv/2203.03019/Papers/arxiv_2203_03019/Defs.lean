module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Reza Daneshpajouh, "A counterexample
   to a conjecture on the chromatic number of r-stable Kneser hypergraphs", arXiv:2203.03019 (v2),
   https://arxiv.org/abs/2203.03019. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.ZieglerKneser

/-!
# Definitions, Conjectures, Closing Remark, and Counterexample Hypergraphs

This module formalizes the conjecture statements, closing remark, and counterexample hypergraph
families from Hamid Reza Daneshpajouh, *A counterexample to a conjecture on the chromatic number of
$r$-stable Kneser hypergraphs* (`arXiv:2203.03019v2`), stated on the canonical shared carriers
`Hypergraph (Fin n)`, `Hypergraph.completeUniform`, `Hypergraph.sStableSub`,
`Hypergraph.almostSStableSub`, `Hypergraph.kneserHypergraph`, `Hypergraph.colorabilityDefect`,
`Hypergraph.chromaticNumber`, and `Hypergraph.chromaticNum`.

Working on `Fin n` (the `0`-indexed ground set `{0, ..., n - 1}` corresponding to
`[n] = {1, ..., n}` via the distance-preserving shift `x ↦ x + 1`), we define and establish:
1. **Frick's `r`-stable Kneser conjecture and nonempty-`r`-stable variant**:
   `FrickStableKneserBound`, `FrickStableKneserConjecture` (proving equivalence between spanning
   set-system hypergraphs `V(G) = Set.univ` and arbitrary hypergraphs on `Fin n`, uniting the
   abstract and Section 1 formulations), `FrickNonemptyStableKneserConjecture`, and specialization
   of `FrickStableKneserBound` on `completeUniform (Fin n) k` to
   `Hypergraph.ZieglerStableKneserConjectureAt`.
2. **Daneshpajouh's almost-`r`-stable conjecture and closing remark**:
   `DaneshpajouhAlmostStableBound`, `DaneshpajouhAlmostStableConjecture` (defined directly via
   `Hypergraph.AlmostStableKneserConjectureAt n r r` and linked to
   `Hypergraph.AlmostStableKneserConjecture`), the unconditional one-color signed difference bound
   `0 ≤ χ_almost - χ_stable ≤ 1`, and the conditional defect-slack bound
   `⌈cd_r(G) / (r - 1)⌉ - χ(KG^r(G_{r-stab})) ≤ 1`.
3. **First and second counterexample hypergraph families and clique blocks**:
   `nonStableTwoHypergraph n r` (`\mathcal{F}(n, r) = \binom{[n]}{2} \setminus
   \binom{[n]}{2}_{r-\mathrm{stab}}`), `strideStepPairs`, `strideWrapPair`,
   `daneshpajouhHypergraph r` on `Fin (r * (2 * r - 1))`, the `(r + 1)`-element clique blocks
   `strideIntervalBlock` (`A_i`) and `strideWrapBlock` (`C`), and the clique hitting-set lemma
   `inter_nonempty_of_clique_subset`.

## Main declarations

- **Frick's conjecture and nonempty-`r`-stable variant**:
  `FrickStableKneserBound`, `frickStableKneserBound_iff_colorabilityDefect_le`,
  `frickStableKneserBound_iff_forall_colorable`,
  `FrickStableKneserBound.zieglerStableKneserConjectureAt`, `FrickStableKneserConjecture`,
  `frickStableKneserConjecture_iff_forall_hypergraph`, `FrickNonemptyStableKneserConjecture`,
  `FrickStableKneserConjecture.frickNonemptyStableKneserConjecture`.
- **Almost-`r`-stable conjecture and closing remark**:
  `DaneshpajouhAlmostStableBound`, `FrickStableKneserBound.daneshpajouhAlmostStableBound`,
  `DaneshpajouhAlmostStableConjecture`,
  `daneshpajouhAlmostStableConjecture_iff_forall_hypergraph`,
  `almostStableKneserConjecture_imp_daneshpajouhAlmostStableConjecture`,
  `chromaticNum_almostSStableSub_sub_sStableSub_le_one`,
  `DaneshpajouhAlmostStableConjecture.ceil_defect_sub_chromaticNum_le_one`.
- **Counterexample hypergraphs and clique vertex blocks**:
  `nonStableTwoHypergraph`, `pair_mem_nonStableTwoHypergraph_edgeSet_iff`,
  `sStableSub_nonStableTwoHypergraph_edgeSet`,
  `chromaticNumber_kneserHypergraph_sStableSub_nonStableTwoHypergraph`,
  `strideStepPairs`, `strideWrapPair`, `daneshpajouhHypergraph`,
  `strideIntervalBlock`, `strideWrapBlock`, `inter_nonempty_of_clique_subset`.

## Source correspondence

- `main.tex` (`arXiv:2203.03019v2`):
  - Abstract unnumbered conjecture (lines 91–94) and Section 1 Conjecture
    (lines 124–129): `FrickStableKneserBound`, `FrickStableKneserConjecture`,
    `frickStableKneserConjecture_iff_forall_hypergraph`,
    `FrickStableKneserBound.zieglerStableKneserConjectureAt`.
  - Section 2 nonempty-`r`-stable variant (lines 148–149):
    `FrickNonemptyStableKneserConjecture`,
    `FrickStableKneserConjecture.frickNonemptyStableKneserConjecture`.
  - Section 2 first counterexample family `\mathcal{F}(n, r)` and empty `r`-stable evaluation
    (lines 136 and 145): `nonStableTwoHypergraph`, `sStableSub_nonStableTwoHypergraph_edgeSet`,
    `chromaticNumber_kneserHypergraph_sStableSub_nonStableTwoHypergraph`.
  - Section 2 second counterexample family `\mathcal{F}` on `n = r(2r - 1)` and clique blocks
    `A_i`, `C` (lines 151–152, 164, and 172): `strideStepPairs`, `strideWrapPair`,
    `daneshpajouhHypergraph`, `strideIntervalBlock`, `strideWrapBlock`,
    `inter_nonempty_of_clique_subset`.
  - Section 2 almost-`r`-stable conjecture  (lines 180–183) and closing remark
    (lines 186–201): `DaneshpajouhAlmostStableBound`,
    `FrickStableKneserBound.daneshpajouhAlmostStableBound`, `DaneshpajouhAlmostStableConjecture`,
    `chromaticNum_almostSStableSub_sub_sStableSub_le_one`,
    `DaneshpajouhAlmostStableConjecture.ceil_defect_sub_chromaticNum_le_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_03019

open Hypergraph
open scoped Finset Hypergraph

private lemma nat_ceil_div_sub_one_le_iff {d r m : ℕ} (hr : 2 ≤ r) :
    ⌈(d : ℚ) / ((r : ℚ) - 1)⌉₊ ≤ m ↔ d ≤ (r - 1) * m := by
  have hr_pos : (0 : ℚ) < (r : ℚ) - 1 := by exact_mod_cast (show 0 < (r : ℤ) - 1 by omega)
  rw [Nat.ceil_le, div_le_iff₀ hr_pos]
  have hcast : (((r - 1) * m : ℕ) : ℚ) = (m : ℚ) * ((r : ℚ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one, mul_comm]
  rw [← hcast, Nat.cast_le]

private lemma int_ceil_eq_natCast_ceil_of_nonneg {q : ℚ} (hq : 0 ≤ q) :
    (⌈q⌉ : ℤ) = (⌈q⌉₊ : ℤ) := by
  refine le_antisymm (Int.ceil_le.mpr (by exact_mod_cast Nat.le_ceil q)) ?_
  by_contra! hlt
  have hge0 : 0 ≤ (⌈q⌉₊ : ℤ) - 1 := by
    rcases Nat.eq_zero_or_pos ⌈q⌉₊ with h0 | hpos
    · rw [h0] at hlt
      exact absurd (Int.ceil_nonneg hq) (by omega)
    · omega
  have hle_q : q ≤ (⌈q⌉ : ℚ) := Int.le_ceil q
  have hlt_q : (⌈q⌉ : ℚ) ≤ ((⌈q⌉₊ - 1 : ℕ) : ℚ) := by
    have : ⌈q⌉ ≤ ((⌈q⌉₊ - 1 : ℕ) : ℤ) := by omega
    exact_mod_cast this
  have hceil_le : ⌈q⌉₊ ≤ ⌈q⌉₊ - 1 := Nat.ceil_le.mpr (hle_q.trans hlt_q)
  have hpos : 0 < ⌈q⌉₊ := by omega
  omega

/-! ### 1. Frick's `r`-Stable Kneser Conjecture and Nonempty-`r`-Stable Variant -/

section FrickConjecture

/-- Pointwise hypergraph inequality for Frick's `r`-stable Kneser conjecture on `Fin n`:
`⌈cd_r(G) / (r - 1)⌉₊` does not exceed the extended chromatic number of
`(G.sStableSub r).kneserHypergraph r`. -/
def FrickStableKneserBound {n : ℕ} (r : ℕ) (G : Hypergraph (Fin n)) : Prop :=
  (⌈(G.colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) ≤
    ((G.sStableSub r).kneserHypergraph r).chromaticNumber

lemma frickStableKneserBound_def {n : ℕ} (r : ℕ) (G : Hypergraph (Fin n)) :
    FrickStableKneserBound r G =
      ((⌈(G.colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) ≤
        ((G.sStableSub r).kneserHypergraph r).chromaticNumber) := rfl

@[grind =] theorem frickStableKneserBound_iff {n r : ℕ} {G : Hypergraph (Fin n)} :
    FrickStableKneserBound r G ↔
      (⌈(G.colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) ≤
        ((G.sStableSub r).kneserHypergraph r).chromaticNumber := Iff.rfl

/-- Division-free `ℕ` characterization of `FrickStableKneserBound` when `2 ≤ r`. -/
theorem frickStableKneserBound_iff_colorabilityDefect_le {n r : ℕ} (hr : 2 ≤ r)
    {G : Hypergraph (Fin n)} :
    FrickStableKneserBound r G ↔
      G.colorabilityDefect r ≤ (r - 1) * ((G.sStableSub r).kneserHypergraph r).chromaticNum := by
  rw [frickStableKneserBound_iff, ← cast_chromaticNum_kneserHypergraph hr (Set.toFinite _),
    Nat.cast_le, nat_ceil_div_sub_one_le_iff hr]

/-- Colorability characterization of `FrickStableKneserBound` when `2 ≤ r`: every `m`-coloring of
`(G.sStableSub r).kneserHypergraph r` forces `G.colorabilityDefect r ≤ (r - 1) * m`. -/
theorem frickStableKneserBound_iff_forall_colorable {n r : ℕ} (hr : 2 ≤ r)
    {G : Hypergraph (Fin n)} :
    FrickStableKneserBound r G ↔
      ∀ m : ℕ, ((G.sStableSub r).kneserHypergraph r).Colorable m →
        G.colorabilityDefect r ≤ (r - 1) * m := by
  rw [frickStableKneserBound_iff, le_chromaticNumber_iff_colorable]
  refine forall_congr' fun m ↦ imp_congr_right fun _ ↦ ?_
  rw [Nat.cast_le, nat_ceil_div_sub_one_le_iff hr]

/-- Specializing `FrickStableKneserBound r` to `completeUniform (Fin n) k` for `2 ≤ r`, `1 ≤ k`,
and `r * k ≤ n` yields `ZieglerStableKneserConjectureAt n r k`. -/
theorem FrickStableKneserBound.zieglerStableKneserConjectureAt {n r k : ℕ}
    (hr : 2 ≤ r) (hk : 1 ≤ k) (hn : r * k ≤ n)
    (h : FrickStableKneserBound r (completeUniform (Fin n) k)) :
    ZieglerStableKneserConjectureAt n r k := by
  rw [zieglerStableKneserConjectureAt_iff_le hr hk hn]
  rw [frickStableKneserBound_iff,
    colorabilityDefect_completeUniform hk (by omega : 1 ≤ r), Fintype.card_fin] at h
  exact h

/-- **Frick's `r`-stable Kneser hypergraph conjecture (2020)**: for all `n, r : ℕ` with `3 ≤ r`
and every spanning hypergraph `G : Hypergraph (Fin n)` (`V(G) = Set.univ`) with nonempty
hyperedges, `FrickStableKneserBound r G` holds. -/
def FrickStableKneserConjecture : Prop :=
  ∀ (n r : ℕ), 3 ≤ r → ∀ G : Hypergraph (Fin n),
    V(G) = Set.univ → G.HasNonemptyEdges → FrickStableKneserBound r G

lemma frickStableKneserConjecture_def :
    FrickStableKneserConjecture =
      (∀ (n r : ℕ), 3 ≤ r → ∀ G : Hypergraph (Fin n),
        V(G) = Set.univ → G.HasNonemptyEdges → FrickStableKneserBound r G) := rfl

@[grind =] theorem frickStableKneserConjecture_iff :
    FrickStableKneserConjecture ↔
      ∀ (n r : ℕ), 3 ≤ r → ∀ G : Hypergraph (Fin n),
        V(G) = Set.univ → G.HasNonemptyEdges → FrickStableKneserBound r G := Iff.rfl

/-- Equivalence between the spanning ground-set formulation (`V(G) = Set.univ`) and the general
set-system / hypergraph formulation without `V(G) = Set.univ` on `Fin n`. -/
theorem frickStableKneserConjecture_iff_forall_hypergraph :
    FrickStableKneserConjecture ↔
      ∀ (n r : ℕ), 3 ≤ r → ∀ G : Hypergraph (Fin n),
        G.HasNonemptyEdges → FrickStableKneserBound r G := by
  rw [frickStableKneserConjecture_iff]
  refine ⟨fun h n r hr G hne ↦ ?_, fun h n r hr G _ hne ↦ h n r hr G hne⟩
  let G' : Hypergraph (Fin n) := ⟨Set.univ, E(G), fun _ _ ↦ Set.subset_univ _⟩
  have hsub : G.IsSubhypergraph G' := ⟨Set.subset_univ _, Set.Subset.rfl⟩
  have hne' : G'.HasNonemptyEdges := hne
  have hcd : G.colorabilityDefect r ≤ G'.colorabilityDefect r :=
    hsub.colorabilityDefect_le (Set.toFinite _) hne'
  have hr_nonneg : (0 : ℚ) ≤ (r : ℚ) - 1 := by exact_mod_cast (show (0 : ℤ) ≤ (r : ℤ) - 1 by omega)
  have hceil : ⌈(G.colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ ≤
      ⌈(G'.colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ :=
    Nat.ceil_mono (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcd) hr_nonneg)
  have hEeq : E(G'.sStableSub r) = E(G.sStableSub r) := by ext e; simp [G']
  have hKG : (G'.sStableSub r).kneserHypergraph r = (G.sStableSub r).kneserHypergraph r := by
    ext x <;> simp [hEeq]
  exact (Nat.cast_le.mpr hceil).trans (hKG ▸ h n r hr G' rfl hne')

/-- **Nonempty-`r`-stable variant of Frick's Kneser hypergraph conjecture**: for all `n, r : ℕ`
with `3 ≤ r` and every spanning hypergraph `G : Hypergraph (Fin n)` with nonempty hyperedges whose
`r`-stable subhypergraph has `E(G.sStableSub r).Nonempty`, `FrickStableKneserBound r G` holds. -/
def FrickNonemptyStableKneserConjecture : Prop :=
  ∀ (n r : ℕ), 3 ≤ r → ∀ G : Hypergraph (Fin n),
    V(G) = Set.univ → G.HasNonemptyEdges → E(G.sStableSub r).Nonempty →
      FrickStableKneserBound r G

lemma frickNonemptyStableKneserConjecture_def :
    FrickNonemptyStableKneserConjecture =
      (∀ (n r : ℕ), 3 ≤ r → ∀ G : Hypergraph (Fin n),
        V(G) = Set.univ → G.HasNonemptyEdges → E(G.sStableSub r).Nonempty →
          FrickStableKneserBound r G) := rfl

@[grind =] theorem frickNonemptyStableKneserConjecture_iff :
    FrickNonemptyStableKneserConjecture ↔
      ∀ (n r : ℕ), 3 ≤ r → ∀ G : Hypergraph (Fin n),
        V(G) = Set.univ → G.HasNonemptyEdges → E(G.sStableSub r).Nonempty →
          FrickStableKneserBound r G := Iff.rfl

/-- `FrickStableKneserConjecture` implies `FrickNonemptyStableKneserConjecture`. -/
theorem FrickStableKneserConjecture.frickNonemptyStableKneserConjecture
    (h : FrickStableKneserConjecture) : FrickNonemptyStableKneserConjecture :=
  fun n r hr G hV hne _ ↦ h n r hr G hV hne

end FrickConjecture

/-! ### 2. Almost-`r`-Stable Conjecture and Closing Remark -/

section AlmostStableAndRemark

/-- Pointwise hypergraph inequality for Daneshpajouh's almost-`r`-stable Kneser conjecture:
`⌈cd_r(G) / (r - 1)⌉₊ ≤ χ(KG^r(G.almostSStableSub r))`. -/
def DaneshpajouhAlmostStableBound {n : ℕ} (r : ℕ) (G : Hypergraph (Fin n)) : Prop :=
  (⌈(G.colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) ≤
    ((G.almostSStableSub r).kneserHypergraph r).chromaticNumber

lemma daneshpajouhAlmostStableBound_def {n : ℕ} (r : ℕ) (G : Hypergraph (Fin n)) :
    DaneshpajouhAlmostStableBound r G =
      ((⌈(G.colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) ≤
        ((G.almostSStableSub r).kneserHypergraph r).chromaticNumber) := rfl

@[grind =] theorem daneshpajouhAlmostStableBound_iff {n r : ℕ} {G : Hypergraph (Fin n)} :
    DaneshpajouhAlmostStableBound r G ↔
      (⌈(G.colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) ≤
        ((G.almostSStableSub r).kneserHypergraph r).chromaticNumber := Iff.rfl

/-- Division-free `ℕ` characterization of `DaneshpajouhAlmostStableBound` when `2 ≤ r`. -/
theorem daneshpajouhAlmostStableBound_iff_colorabilityDefect_le {n r : ℕ} (hr : 2 ≤ r)
    {G : Hypergraph (Fin n)} :
    DaneshpajouhAlmostStableBound r G ↔
      G.colorabilityDefect r ≤
        (r - 1) * ((G.almostSStableSub r).kneserHypergraph r).chromaticNum := by
  rw [daneshpajouhAlmostStableBound_iff, ← cast_chromaticNum_kneserHypergraph hr (Set.toFinite _),
    Nat.cast_le, nat_ceil_div_sub_one_le_iff hr]

/-- Every hypergraph satisfying `FrickStableKneserBound r G` also satisfies the weaker
`DaneshpajouhAlmostStableBound r G`. -/
theorem FrickStableKneserBound.daneshpajouhAlmostStableBound {n r : ℕ} {G : Hypergraph (Fin n)}
    (h : FrickStableKneserBound r G) : DaneshpajouhAlmostStableBound r G :=
  h.trans (chromaticNumber_kneserHypergraph_mono
    (sStableSub_isSubhypergraph_almostSStableSub G r).2)

/-- **Daneshpajouh's almost-`r`-stable Kneser conjecture (`arXiv:2203.03019v2`)**: for all
`n, r : ℕ` with `2 ≤ r`, `Hypergraph.AlmostStableKneserConjectureAt n r r` holds. -/
def DaneshpajouhAlmostStableConjecture : Prop :=
  ∀ n r : ℕ, 2 ≤ r → Hypergraph.AlmostStableKneserConjectureAt n r r

lemma daneshpajouhAlmostStableConjecture_def :
    DaneshpajouhAlmostStableConjecture =
      (∀ n r : ℕ, 2 ≤ r → Hypergraph.AlmostStableKneserConjectureAt n r r) := rfl

@[grind =] theorem daneshpajouhAlmostStableConjecture_iff :
    DaneshpajouhAlmostStableConjecture ↔
      ∀ n r : ℕ, 2 ≤ r → Hypergraph.AlmostStableKneserConjectureAt n r r := Iff.rfl

/-- Equivalence of `DaneshpajouhAlmostStableConjecture` with universal validity of
`DaneshpajouhAlmostStableBound r G` across all `G : Hypergraph (Fin n)` with nonempty hyperedges. -/
theorem daneshpajouhAlmostStableConjecture_iff_forall_hypergraph :
    DaneshpajouhAlmostStableConjecture ↔
      ∀ (n r : ℕ), 2 ≤ r → ∀ G : Hypergraph (Fin n),
        G.HasNonemptyEdges → DaneshpajouhAlmostStableBound r G := by
  rw [daneshpajouhAlmostStableConjecture_iff]
  refine ⟨fun h n r hr G hne ↦ (h n r hr).le_chromaticNumber hr G hne,
    fun h n r hr G _ hne ↦ h n r hr G hne⟩

/-- Shaebani's `2 ≤ s ≤ r` conjecture `Hypergraph.AlmostStableKneserConjecture` implies
`DaneshpajouhAlmostStableConjecture` (`s = r`). -/
theorem almostStableKneserConjecture_imp_daneshpajouhAlmostStableConjecture
    (h : Hypergraph.AlmostStableKneserConjecture) : DaneshpajouhAlmostStableConjecture := by
  intro n r hr
  rcases lt_or_ge n 2 with hlt | hn2
  · exact almostStableKneserConjectureAt_of_le hr (by omega)
  · exact h n r r hn2 hr hr le_rfl

/-- **Unconditional signed one-color difference bound (Closing Remark).** For `2 ≤ r` and any
`G : Hypergraph (Fin n)`, the signed `ℤ` difference
`χ(KG^r(G.almostSStableSub r)) - χ(KG^r(G.sStableSub r))` lies in `[0, 1]`. -/
theorem chromaticNum_almostSStableSub_sub_sStableSub_le_one {n r : ℕ} (hr : 2 ≤ r)
    (G : Hypergraph (Fin n)) :
    0 ≤ (((G.almostSStableSub r).kneserHypergraph r).chromaticNum : ℤ) -
        (((G.sStableSub r).kneserHypergraph r).chromaticNum : ℤ) ∧
      (((G.almostSStableSub r).kneserHypergraph r).chromaticNum : ℤ) -
        (((G.sStableSub r).kneserHypergraph r).chromaticNum : ℤ) ≤ 1 := by
  have hmono := chromaticNum_kneserHypergraph_mono hr (Set.toFinite _)
    (sStableSub_isSubhypergraph_almostSStableSub G r).2
  have hstep := chromaticNum_kneserHypergraph_almostSStableSub_le_add_one G hr (by omega) le_rfl
  omega

/-- **Conditional defect-slack bound (Closing Remark).** Under `DaneshpajouhAlmostStableConjecture`,
every `G : Hypergraph (Fin n)` with nonempty hyperedges and `2 ≤ r` satisfies
`⌈cd_r(G) / (r - 1)⌉ - χ(KG^r(G.sStableSub r)) ≤ 1` in `ℤ`. -/
theorem DaneshpajouhAlmostStableConjecture.ceil_defect_sub_chromaticNum_le_one
    (h : DaneshpajouhAlmostStableConjecture) {n r : ℕ} (hr : 2 ≤ r) (G : Hypergraph (Fin n))
    (hne : G.HasNonemptyEdges) :
    ⌈(G.colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉ -
      (((G.sStableSub r).kneserHypergraph r).chromaticNum : ℤ) ≤ 1 := by
  have hpos : (0 : ℚ) < (r : ℚ) - 1 := by exact_mod_cast (show 0 < (r : ℤ) - 1 by omega)
  have hq_nonneg : (0 : ℚ) ≤ (G.colorabilityDefect r : ℚ) / ((r : ℚ) - 1) :=
    div_nonneg (Nat.cast_nonneg _) hpos.le
  rw [int_ceil_eq_natCast_ceil_of_nonneg hq_nonneg]
  have hle := (h n r hr).ceil_colorabilityDefect_div_le_add_one hr (by omega) le_rfl G hne
  omega

end AlmostStableAndRemark

/-! ### 3. Counterexample Hypergraphs and Clique Vertex Blocks -/

section CounterexampleFamilies

/-- The first counterexample hypergraph `nonStableTwoHypergraph n r` (`\mathcal{F}(n, r)` on
`Fin n`), with vertex set `Set.univ` and hyperedges all `2`-element subsets of `Fin n` that are not
`r`-stable (`\binom{[n]}{2} \setminus \binom{[n]}{2}_{r-\mathrm{stab}}`). -/
def nonStableTwoHypergraph (n r : ℕ) : Hypergraph (Fin n) where
  vertexSet := Set.univ
  edgeSet := E(completeUniform (Fin n) 2) \ E((completeUniform (Fin n) 2).sStableSub r)
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma nonStableTwoHypergraph_def (n r : ℕ) :
    nonStableTwoHypergraph n r =
      ⟨Set.univ, E(completeUniform (Fin n) 2) \ E((completeUniform (Fin n) 2).sStableSub r),
        fun _ _ ↦ Set.subset_univ _⟩ := rfl

@[simp] theorem nonStableTwoHypergraph_vertexSet (n r : ℕ) :
    V(nonStableTwoHypergraph n r) = Set.univ := rfl

theorem nonStableTwoHypergraph_edgeSet (n r : ℕ) :
    E(nonStableTwoHypergraph n r) =
      E(completeUniform (Fin n) 2) \ E((completeUniform (Fin n) 2).sStableSub r) := rfl

@[simp, grind =] theorem mem_nonStableTwoHypergraph_edgeSet_iff {n r : ℕ} {e : Set (Fin n)} :
    e ∈ E(nonStableTwoHypergraph n r) ↔ e.ncard = 2 ∧ ¬ e.IsSStable r := by
  rw [nonStableTwoHypergraph_edgeSet, Set.mem_sdiff, mem_sStableSub_edgeSet_iff,
    mem_completeUniform_edgeSet_iff, not_and]
  exact ⟨fun ⟨⟨_, hcard⟩, hnot⟩ ↦ ⟨hcard, hnot ⟨Set.toFinite e, hcard⟩⟩,
    fun ⟨hcard, hnot⟩ ↦ ⟨⟨Set.toFinite e, hcard⟩, fun _ ↦ hnot⟩⟩

/-- `nonStableTwoHypergraph n r` is `2`-uniform. -/
theorem isUniform_nonStableTwoHypergraph (n r : ℕ) : (nonStableTwoHypergraph n r).IsUniform 2 :=
  fun e he ↦ ⟨Set.toFinite e, (mem_nonStableTwoHypergraph_edgeSet_iff.mp he).1⟩

/-- Every hyperedge of `nonStableTwoHypergraph n r` is nonempty. -/
theorem hasNonemptyEdges_nonStableTwoHypergraph (n r : ℕ) :
    (nonStableTwoHypergraph n r).HasNonemptyEdges :=
  (isUniform_nonStableTwoHypergraph n r).hasNonemptyEdges (by decide)

/-- For distinct `u ≠ v` in `Fin n`, `{u, v} ∈ E(nonStableTwoHypergraph n r)` if and only if
`|(u.val : ℤ) - (v.val : ℤ)| < r` or `n - r < |(u.val : ℤ) - (v.val : ℤ)|`. -/
theorem pair_mem_nonStableTwoHypergraph_edgeSet_iff {n r : ℕ} {u v : Fin n} (huv : u ≠ v) :
    ({u, v} : Set (Fin n)) ∈ E(nonStableTwoHypergraph n r) ↔
      |(u.val : ℤ) - (v.val : ℤ)| < (r : ℤ) ∨
        (n : ℤ) - (r : ℤ) < |(u.val : ℤ) - (v.val : ℤ)| := by
  rw [mem_nonStableTwoHypergraph_edgeSet_iff, Set.ncard_pair huv, Set.isSStable_pair_iff huv]
  omega

/-- By construction, the `r`-stable subhypergraph of `nonStableTwoHypergraph n r` has no
hyperedges. -/
@[simp] theorem sStableSub_nonStableTwoHypergraph_edgeSet (n r : ℕ) :
    E((nonStableTwoHypergraph n r).sStableSub r) = ∅ := by
  ext e
  simp

/-- For `1 ≤ r`, the `r`-uniform Kneser hypergraph on `(nonStableTwoHypergraph n r).sStableSub r`
has extended chromatic number `0`. -/
theorem chromaticNumber_kneserHypergraph_sStableSub_nonStableTwoHypergraph {n r : ℕ} (hr : 1 ≤ r) :
    (((nonStableTwoHypergraph n r).sStableSub r).kneserHypergraph r).chromaticNumber = 0 :=
  (chromaticNumber_kneserHypergraph_eq_zero_iff hr).mpr
    (sStableSub_nonStableTwoHypergraph_edgeSet n r)

/-- The chain of `2 * r - 2` consecutive stride-`r` pairs `{i * r, (i + 1) * r}` (`i + 2 < 2 * r`)
in `Fin (r * (2 * r - 1))`. -/
def strideStepPairs (r : ℕ) : Set (Set (Fin (r * (2 * r - 1)))) :=
  {s | ∃ (i : ℕ) (hi : i + 2 < 2 * r),
    s = ({⟨i * r, by rw [mul_comm]; gcongr <;> omega⟩,
      ⟨(i + 1) * r, by rw [mul_comm]; gcongr <;> omega⟩} : Set (Fin (r * (2 * r - 1))))}

lemma strideStepPairs_def (r : ℕ) :
    strideStepPairs r =
      {s | ∃ (i : ℕ) (hi : i + 2 < 2 * r),
        s = ({⟨i * r, by rw [mul_comm]; gcongr <;> omega⟩,
          ⟨(i + 1) * r, by rw [mul_comm]; gcongr <;> omega⟩} :
          Set (Fin (r * (2 * r - 1))))} := rfl

@[simp, grind =] theorem mem_strideStepPairs_iff {r : ℕ} {s : Set (Fin (r * (2 * r - 1)))} :
    s ∈ strideStepPairs r ↔
      ∃ (i : ℕ) (hi : i + 2 < 2 * r),
        s = ({⟨i * r, by rw [mul_comm]; gcongr <;> omega⟩,
          ⟨(i + 1) * r, by rw [mul_comm]; gcongr <;> omega⟩} :
          Set (Fin (r * (2 * r - 1)))) := Iff.rfl

/-- The singleton family containing the cyclic wrap-around pair `{(2 * r - 2) * r, 0}` in
`Fin (r * (2 * r - 1))` when `2 ≤ r` (and empty for `r < 2`). -/
def strideWrapPair (r : ℕ) : Set (Set (Fin (r * (2 * r - 1)))) :=
  {s | ∃ hr : 2 ≤ r,
    s = ({⟨(2 * r - 2) * r, by rw [mul_comm]; gcongr <;> omega⟩,
      ⟨0, Nat.mul_pos (by omega) (by omega)⟩} : Set (Fin (r * (2 * r - 1))))}

lemma strideWrapPair_def (r : ℕ) :
    strideWrapPair r =
      {s | ∃ hr : 2 ≤ r,
        s = ({⟨(2 * r - 2) * r, by rw [mul_comm]; gcongr <;> omega⟩,
          ⟨0, Nat.mul_pos (by omega) (by omega)⟩} : Set (Fin (r * (2 * r - 1))))} := rfl

@[grind =] theorem mem_strideWrapPair_iff {r : ℕ} {s : Set (Fin (r * (2 * r - 1)))} :
    s ∈ strideWrapPair r ↔
      ∃ hr : 2 ≤ r,
        s = ({⟨(2 * r - 2) * r, by rw [mul_comm]; gcongr <;> omega⟩,
          ⟨0, Nat.mul_pos (by omega) (by omega)⟩} : Set (Fin (r * (2 * r - 1)))) := Iff.rfl

@[simp, grind =] theorem mem_strideWrapPair_iff_of_two_le {r : ℕ} (hr : 2 ≤ r)
    {s : Set (Fin (r * (2 * r - 1)))} :
    s ∈ strideWrapPair r ↔
      s = ({⟨(2 * r - 2) * r, by rw [mul_comm]; gcongr <;> omega⟩,
        ⟨0, Nat.mul_pos (by omega) (by omega)⟩} : Set (Fin (r * (2 * r - 1)))) :=
  ⟨fun ⟨_, hs⟩ ↦ hs, fun hs ↦ ⟨hr, hs⟩⟩

/-- Daneshpajouh's augmented `2`-uniform counterexample hypergraph on `Fin (r * (2 * r - 1))`,
uniting `E(nonStableTwoHypergraph (r * (2 * r - 1)) r)`, `strideStepPairs r`, and
`strideWrapPair r`. -/
def daneshpajouhHypergraph (r : ℕ) : Hypergraph (Fin (r * (2 * r - 1))) where
  vertexSet := Set.univ
  edgeSet :=
    E(nonStableTwoHypergraph (r * (2 * r - 1)) r) ∪ strideStepPairs r ∪ strideWrapPair r
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma daneshpajouhHypergraph_def (r : ℕ) :
    daneshpajouhHypergraph r =
      ⟨Set.univ,
        E(nonStableTwoHypergraph (r * (2 * r - 1)) r) ∪ strideStepPairs r ∪ strideWrapPair r,
        fun _ _ ↦ Set.subset_univ _⟩ := rfl

@[simp] theorem daneshpajouhHypergraph_vertexSet (r : ℕ) :
    V(daneshpajouhHypergraph r) = Set.univ := rfl

theorem daneshpajouhHypergraph_edgeSet (r : ℕ) :
    E(daneshpajouhHypergraph r) =
      E(nonStableTwoHypergraph (r * (2 * r - 1)) r) ∪ strideStepPairs r ∪ strideWrapPair r := rfl

@[simp, grind =] theorem mem_daneshpajouhHypergraph_edgeSet_iff {r : ℕ}
    {e : Set (Fin (r * (2 * r - 1)))} :
    e ∈ E(daneshpajouhHypergraph r) ↔
      e ∈ E(nonStableTwoHypergraph (r * (2 * r - 1)) r) ∨
        e ∈ strideStepPairs r ∨
        e ∈ strideWrapPair r := by
  rw [daneshpajouhHypergraph_edgeSet, Set.mem_union, Set.mem_union, or_assoc]

/-- For `2 ≤ r`, `daneshpajouhHypergraph r` is `2`-uniform. -/
theorem isUniform_daneshpajouhHypergraph {r : ℕ} (hr : 2 ≤ r) :
    (daneshpajouhHypergraph r).IsUniform 2 := by
  intro e he
  refine ⟨Set.toFinite e, ?_⟩
  rcases mem_daneshpajouhHypergraph_edgeSet_iff.mp he with hnon | hstep | hwrap
  · exact (mem_nonStableTwoHypergraph_edgeSet_iff.mp hnon).1
  · obtain ⟨i, hi, rfl⟩ := mem_strideStepPairs_iff.mp hstep
    refine Set.ncard_pair (Fin.ne_of_val_ne ?_)
    dsimp
    rw [Nat.add_one_mul]
    omega
  · rw [mem_strideWrapPair_iff_of_two_le hr] at hwrap
    subst hwrap
    exact Set.ncard_pair (Fin.ne_of_val_ne (Nat.mul_pos (by omega) (by omega)).ne')

/-- For `2 ≤ r`, every hyperedge of `daneshpajouhHypergraph r` is nonempty. -/
theorem hasNonemptyEdges_daneshpajouhHypergraph {r : ℕ} (hr : 2 ≤ r) :
    (daneshpajouhHypergraph r).HasNonemptyEdges :=
  (isUniform_daneshpajouhHypergraph hr).hasNonemptyEdges (by decide)

/-- The `i`-th contiguous stride-`r` interval block
`{x : Fin (r * (2 * r - 1)) | i * r ≤ x.val ∧ x.val ≤ (i + 1) * r}`. -/
def strideIntervalBlock (r i : ℕ) : Set (Fin (r * (2 * r - 1))) :=
  {x | i * r ≤ x.val ∧ x.val ≤ (i + 1) * r}

lemma strideIntervalBlock_def (r i : ℕ) :
    strideIntervalBlock r i = {x | i * r ≤ x.val ∧ x.val ≤ (i + 1) * r} := rfl

@[simp, grind =] theorem mem_strideIntervalBlock_iff {r i : ℕ} {x : Fin (r * (2 * r - 1))} :
    x ∈ strideIntervalBlock r i ↔ i * r ≤ x.val ∧ x.val ≤ (i + 1) * r := Iff.rfl

/-- The cyclic wrap-around clique vertex block
`{x : Fin (r * (2 * r - 1)) | (2 * r - 2) * r ≤ x.val ∨ x.val = 0}`. -/
def strideWrapBlock (r : ℕ) : Set (Fin (r * (2 * r - 1))) :=
  {x | (2 * r - 2) * r ≤ x.val ∨ x.val = 0}

lemma strideWrapBlock_def (r : ℕ) :
    strideWrapBlock r = {x | (2 * r - 2) * r ≤ x.val ∨ x.val = 0} := rfl

@[simp, grind =] theorem mem_strideWrapBlock_iff {r : ℕ} {x : Fin (r * (2 * r - 1))} :
    x ∈ strideWrapBlock r ↔ (2 * r - 2) * r ≤ x.val ∨ x.val = 0 := Iff.rfl

/-- **Clique hitting-set principle**: if `A ⊆ V(G)` is finite of cardinality `r + 1` and every
`2`-element subset of `A` belongs to `E(G)`, then any vertex set `S` for which `G.deleteVertices S`
is `r`-colorable must intersect `A`. -/
theorem inter_nonempty_of_clique_subset {V : Type*} {G : Hypergraph V} {A S : Set V} {r : ℕ}
    (hAV : A ⊆ V(G)) (hAfin : A.Finite) (hAcard : A.ncard = r + 1)
    (hclique : ∀ e ⊆ A, e.ncard = 2 → e ∈ E(G)) (hcol : (G.deleteVertices S).Colorable r) :
    (A ∩ S).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  obtain ⟨c, hc⟩ := hcol
  have hsub_del : A ⊆ V(G.deleteVertices S) := fun x hxA ↦
    ⟨hAV hxA, fun hxS ↦ Set.eq_empty_iff_forall_notMem.mp hemp x ⟨hxA, hxS⟩⟩
  let f : ↥A → Fin r := fun x ↦ c ⟨x.1, hsub_del x.2⟩
  have hf_inj : Function.Injective f := fun x₁ x₂ hEq ↦ by
    by_contra hne
    have hne_val : (x₁ : V) ≠ (x₂ : V) := Subtype.coe_ne_coe.mpr hne
    let e : Set V := {(x₁ : V), (x₂ : V)}
    have he_sub : e ⊆ A := by
      rintro z (rfl | rfl)
      exacts [x₁.2, x₂.2]
    have he_del : e ∈ E(G.deleteVertices S) := by
      refine mem_deleteVertices_edgeSet_iff.mpr ⟨hclique e he_sub (Set.ncard_pair hne_val), ?_⟩
      refine Set.disjoint_left.mpr fun z hze hzS ↦
        Set.eq_empty_iff_forall_notMem.mp hemp z ⟨he_sub hze, hzS⟩
    obtain ⟨u, hue, v, hve, hne_c⟩ := hc e he_del
    rcases hue with hu1 | hu2 <;> rcases hve with hv1 | hv2
    · exact hne_c (congrArg c (Subtype.ext (hu1.trans hv1.symm)))
    · have hu' : u = ⟨x₁.1, hsub_del x₁.2⟩ := Subtype.ext hu1
      have hv' : v = ⟨x₂.1, hsub_del x₂.2⟩ := Subtype.ext (Set.mem_singleton_iff.mp hv2)
      exact hne_c (hu' ▸ hv' ▸ hEq)
    · have hu' : u = ⟨x₂.1, hsub_del x₂.2⟩ := Subtype.ext (Set.mem_singleton_iff.mp hu2)
      have hv' : v = ⟨x₁.1, hsub_del x₁.2⟩ := Subtype.ext hv1
      exact hne_c (hu' ▸ hv' ▸ hEq.symm)
    · exact hne_c (congrArg c (Subtype.ext
        ((Set.mem_singleton_iff.mp hu2).trans (Set.mem_singleton_iff.mp hv2).symm)))
  let _ : Finite ↥A := hAfin.to_subtype
  have hle := Nat.card_le_card_of_injective f hf_inj
  rw [Nat.card_coe_set_eq, hAcard, Nat.card_fin] at hle
  omega

end CounterexampleFamilies

end Papers.arxiv_2203_03019
