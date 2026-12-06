module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatih Yetgin, Uğur Odabaşı, Sibel Özkan,
   "On the Directed Hamilton-Waterloo Problem with Two Cycle Sizes", arXiv:2209.14588 (v1),
   https://arxiv.org/abs/2209.14588. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_14588.Defs
public import Papers.arxiv_2209_14588.CertCheckers

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Source Discrepancy Witnesses and Counterexamples for `arXiv:2209.14588v1`

This module proves explicit counterexamples and source-note witnesses under standard Lean axioms
for every statement and proof/appendix discrepancy in `arXiv:2209.14588v1` documented in
`README.md#formalization-notes`:

1. **Theorem 1.1 (, `main.tex:100–102`) — omitted `(m, k) = (4, 1)` exception**:
   `errata_thm_1_1_four_one` shows that `(m, k) = (4, 1)` satisfies all standing hypotheses of
   Theorem 1.1 (`1 ≤ k`, `2 ≤ m`, `Even m`) and `(4, 1) ≠ (6, 1)`, while `¬ HasDirectedOP 4 1`.
2. **Theorem 3.8 (`main.tex:250–253`), Theorem 4.3 (, `main.tex:298–300`), and
   Theorem 4.4 (`main.tex:317–324`) — `"only if"` necessity when `r = 0` or `s = 0`**:
   when one multiplicity vanishes (`s = 0` or `r = 0`), Lemma 1.2 (`lem_1_2_necessary`) only yields
   divisibility of `v` by the active cycle length rather than `Nat.lcm m n ∣ v`:
   - `errata_thm_3_8_necessity_zero_s`: even `v = 8`, `(m, n) = (4, 6) ∈ evenCyclePairs`,
     `r = 7, s = 0` satisfies `HasDirectedHWP 8 4 7 6 0` (via an explicit `OP*(4^2)` certificate),
     while `¬ (Nat.lcm 4 6 ∣ 8)`.
   - `errata_thm_4_3_necessity_zero_s`: odd `v = 27 > 15`, `(m, n) = (3, 5) ∈ oddCyclePairs`,
     `r = 26, s = 0` satisfies `HasDirectedHWP 27 3 26 5 0` (constructed unconditionally via
     parallel classes of affine directed `3`-cycles in `ZMod 3 × ZMod 3 × ZMod 3`), while
     `¬ (15 ∣ 27)`.
   - `errata_thm_4_4_necessity_zero_s`: combined even/odd witness for Theorem 4.4.
3. **Lemma 3.3 proof shift (`main.tex:210`) and Appendix Items 1, 3, 7 (`main.tex:406, 415,
   430–433`)**:
   - `errata_lem_3_3_shift_same_digraph`: on `ZMod 2 × ZMod m` (`2 ≤ m`), the spanning directed
     `(2 * m)`-cycle factor $F_3 = \overrightarrow{C}_{(3)}$ is invariant under translation by
     `+(1, 0)`, so $F_3$ and $\overrightarrow{C}_{(3)} + (1, 0)$ coincide and are not arc-disjoint.
   - `errata_appendix_item_1_printed_false` / `errata_appendix_item_1_printed_not_arcDecomposition`,
     `errata_appendix_item_3_printed_false` / `errata_appendix_item_3_printed_not_arcDecomposition`,
     `errata_appendix_item_7_printed_false` / `errata_appendix_item_7_printed_not_arcDecomposition`:
     verbatim printed Appendix certificates for Items 1, 3, and 7 fail both `checkDirectedTwoCycle`
     and `Digraph.IsArcDecomposition` on `completeSymmDigraph v`.

## Main declarations

- `Papers.arxiv_2209_14588.errata_thm_1_1_four_one`
- `Papers.arxiv_2209_14588.errata_thm_3_8_necessity_zero_s`
- `Papers.arxiv_2209_14588.errata_thm_4_3_necessity_zero_s`
- `Papers.arxiv_2209_14588.errata_thm_4_4_necessity_zero_s`
- `Papers.arxiv_2209_14588.lem33Cycle3Digraph`,
  `Papers.arxiv_2209_14588.errata_lem_3_3_shift_same_digraph`
- `Papers.arxiv_2209_14588.errata_appendix_item_1_printed_false`,
  `Papers.arxiv_2209_14588.errata_appendix_item_1_printed_not_arcDecomposition`,
  `Papers.arxiv_2209_14588.errata_appendix_item_3_printed_false`,
  `Papers.arxiv_2209_14588.errata_appendix_item_3_printed_not_arcDecomposition`,
  `Papers.arxiv_2209_14588.errata_appendix_item_7_printed_false`,
  `Papers.arxiv_2209_14588.errata_appendix_item_7_printed_not_arcDecomposition`

## Source correspondence

-  (`main.tex:100–102`): `errata_thm_1_1_four_one`.
- Theorem 3.8 (`main.tex:250–253`),  (`main.tex:298–300`), and Theorem 4.4
  (`main.tex:317–324`): `errata_thm_3_8_necessity_zero_s`, `errata_thm_4_3_necessity_zero_s`,
  `errata_thm_4_4_necessity_zero_s`.
-  (`main.tex:204–210`): `lem33Cycle3Digraph`, `errata_lem_3_3_shift_same_digraph`.
-  (`main.tex:405–407, 413–415, 429–433`): `appendixItem1PrintedFm`,
  `appendixItem1PrintedFn`, `errata_appendix_item_1_printed_false`,
  `errata_appendix_item_1_printed_not_arcDecomposition`, `appendixItem3PrintedFm`,
  `appendixItem3PrintedFn`, `errata_appendix_item_3_printed_false`,
  `errata_appendix_item_3_printed_not_arcDecomposition`, `appendixItem7PrintedFm`,
  `appendixItem7PrintedFn`, `errata_appendix_item_7_printed_false`,
  `errata_appendix_item_7_printed_not_arcDecomposition`.

## Formalization Notes

See `README.md#formalization-notes` for full collegial descriptions of all items verified in
this module.
-/

public section

open Finset Function

namespace Papers.arxiv_2209_14588

/-! ### 1. Item A: Omitted `(m, k) = (4, 1)` Exception in Theorem 1.1 (`main.tex:100–102`) -/

/-- Counterexample to the unamended biconditional in Theorem 1.1 (, `main.tex:100–102`):
`(m, k) = (4, 1)` satisfies `1 ≤ k`, `2 ≤ m` with `Even m`, and `(4, 1) ≠ (6, 1)`, yet
$\mathrm{OP}^*(4^1)$ has no solution (`¬ HasDirectedOP 4 1`). -/
theorem errata_thm_1_1_four_one :
    (1 ≤ (1 : ℕ)) ∧
      ((2 ≤ (4 : ℕ) ∧ Even 4) ∨ (3 ≤ (4 : ℕ) ∧ Odd 4 ∧ Odd 1)) ∧
      ¬ (HasDirectedOP 4 1 ↔ ((4 : ℕ), (1 : ℕ)) ≠ (6, 1)) := by
  refine ⟨by decide, Or.inl ⟨by decide, ⟨2, rfl⟩⟩, fun hiff ↦ ?_⟩
  exact not_hasDirectedOP_four_one (hiff.mpr (by decide))

/-! ### 2. Item B: Boundary `s = 0` Counterexamples for Theorems 3.8, 4.3, and 4.4 -/

private def errataFm8 : List (List (List (Fin 8))) :=
  [[[0, 1, 2, 3], [4, 5, 6, 7]],
   [[0, 2, 1, 4], [3, 5, 7, 6]],
   [[0, 3, 1, 7], [2, 5, 4, 6]],
   [[0, 4, 7, 1], [2, 6, 5, 3]],
   [[0, 5, 1, 6], [2, 4, 3, 7]],
   [[0, 6, 1, 5], [2, 7, 3, 4]],
   [[0, 7, 5, 2], [1, 3, 6, 4]]]

/-- Boundary `s = 0` counterexample to the unguarded `"only if"` divisibility `Nat.lcm m n ∣ v` in
Theorem 3.8 (`main.tex:250–253`) and Theorem 4.4(1) (`main.tex:317–324`): for even `v = 8`,
`(m, n) = (4, 6) ∈ evenCyclePairs`, and `(r, s) = (7, 0)`, $\mathrm{HWP}^*(8; 4^7, 6^0)$ has a
solution (`HasDirectedHWP 8 4 7 6 0`), whereas `¬ (Nat.lcm 4 6 ∣ 8)`. -/
theorem errata_thm_3_8_necessity_zero_s :
    Even 8 ∧ ((4 : ℕ), (6 : ℕ)) ∈ evenCyclePairs ∧ HasDirectedHWP 8 4 7 6 0 ∧
      ¬ (Nat.lcm 4 6 ∣ 8) := by
  have hcert : checkDirectedTwoCycle 8 4 7 6 0 errataFm8 [] = true := by decide
  obtain ⟨hv, hfac⟩ := hasTwoDirectedCycleFactorization_of_checkDirectedTwoCycle hcert
  rw [← completeSymmDigraph_def 8] at hfac
  exact ⟨⟨4, rfl⟩, by simp, hasDirectedHWP_iff.mpr ⟨hv, hfac⟩, by decide⟩

private abbrev AffineSpace3 := ZMod 3 × ZMod 3 × ZMod 3

private lemma zmod3_add_three (a : ZMod 3) : a + a + a = 0 := by
  fin_cases a <;> decide

private lemma affineSpace3_add_three (v : AffineSpace3) : v + v + v = 0 := by
  rcases v with ⟨a, b, c⟩
  exact Prod.ext (zmod3_add_three a) (Prod.ext (zmod3_add_three b) (zmod3_add_three c))

private def affineDirDigraph (d : { v : AffineSpace3 // v ≠ 0 }) : Digraph AffineSpace3 where
  Adj x y := y = x + d.1

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma isArcDecomposition_affineDirDigraph :
    ((⊤ : SimpleGraph AffineSpace3).toDigraph).IsArcDecomposition affineDirDigraph := by
  refine Digraph.isArcDecomposition_iff.mpr ⟨fun d₁ d₂ hne ↦ ?_, ?_⟩
  · dsimp only
    rw [disjoint_iff]
    ext x y
    simp only [Digraph.inf_adj, Digraph.bot_adj, iff_false]
    rintro ⟨h₁, h₂⟩
    exact hne (Subtype.ext (add_left_cancel (h₁.symm.trans h₂)))
  · ext x y
    simp only [Digraph.iSup_adj, SimpleGraph.toDigraph_adj, SimpleGraph.top_adj]
    refine ⟨fun ⟨d, hd⟩ hxy ↦ ?_, fun hxy ↦ ?_⟩
    · subst hxy
      exact d.2 (by simpa using hd.symm)
    · exact ⟨⟨y - x, sub_ne_zero.mpr hxy.symm⟩, (add_sub_cancel x y).symm⟩

private lemma isDirectedCycleFactor_affineDirDigraph (d : { v : AffineSpace3 // v ≠ 0 }) :
    ((⊤ : SimpleGraph AffineSpace3).toDigraph).IsDirectedCycleFactor 3 (affineDirDigraph d) := by
  rw [Digraph.isDirectedCycleFactor_iff_exists_perm (by decide : 2 ≤ 3)]
  let σ : Equiv.Perm AffineSpace3 := Equiv.addRight d.1
  refine ⟨σ, fun x hEq ↦ d.2 (by simpa [σ] using hEq.symm), fun x ↦ ?_, rfl⟩
  have hper3 : Function.IsPeriodicPt σ 3 x := by
    change x + d.1 + d.1 + d.1 = x
    rw [add_assoc, add_assoc, ← add_assoc d.1 d.1 d.1, affineSpace3_add_three d.1, add_zero]
  have hpos : 0 < Function.minimalPeriod σ x := hper3.minimalPeriod_pos (by decide : 0 < 3)
  have hdvd : Function.minimalPeriod σ x ∣ 3 := hper3.minimalPeriod_dvd
  have hle : Function.minimalPeriod σ x ≤ 3 := Nat.le_of_dvd (by decide) hdvd
  have hne1 : Function.minimalPeriod σ x ≠ 1 := fun h1 ↦ by
    have hfix : (σ^[Function.minimalPeriod σ x]) x = x := Function.isPeriodicPt_minimalPeriod σ x
    rw [h1] at hfix
    exact d.2 (by simpa [σ] using hfix)
  have hne2 : Function.minimalPeriod σ x ≠ 2 := fun h2 ↦ by
    rw [h2] at hdvd
    omega
  omega

private lemma hasDirectedHWP_27_3_26_5_0 : HasDirectedHWP 27 3 26 5 0 := by
  have hcardV : Fintype.card AffineSpace3 = 27 := by decide
  have hcardD : Fintype.card { v : AffineSpace3 // v ≠ 0 } = 26 := by decide
  let eV : AffineSpace3 ≃ Fin 27 := Fintype.equivFinOfCardEq hcardV
  let eD : Fin 26 ≃ { v : AffineSpace3 // v ≠ 0 } := (Fintype.equivFinOfCardEq hcardD).symm
  let Fm : Fin 26 → Digraph AffineSpace3 := affineDirDigraph ∘ eD
  let eSum : Fin 26 ⊕ Fin 0 ≃ Fin 26 :=
    { toFun := Sum.elim id Fin.elim0
      invFun := Sum.inl
      left_inv := fun z ↦ by
        cases z with
        | inl _ => rfl
        | inr j => exact j.elim0
      right_inv := fun _ ↦ rfl }
  have hSum : Sum.elim Fm (Fin.elim0 : Fin 0 → Digraph AffineSpace3) = Fm ∘ eSum := by
    funext z
    cases z with
    | inl _ => rfl
    | inr j => exact j.elim0
  have hdecompV :
      ((⊤ : SimpleGraph AffineSpace3).toDigraph).IsArcDecomposition
        (Sum.elim Fm (Fin.elim0 : Fin 0 → Digraph AffineSpace3)) := by
    rw [hSum]
    exact (isArcDecomposition_affineDirDigraph.comp_equiv eD).comp_equiv eSum
  have htwoV : ((⊤ : SimpleGraph AffineSpace3).toDigraph).HasTwoDirectedCycleFactorization
      3 26 5 0 :=
    Digraph.hasTwoDirectedCycleFactorization_iff.mpr
      ⟨by decide, by decide, Fm, Fin.elim0, hdecompV,
        fun i ↦ isDirectedCycleFactor_affineDirDigraph (eD i), fun j ↦ j.elim0⟩
  let isoV : ((⊤ : SimpleGraph AffineSpace3).toDigraph).Iso (completeSymmDigraph 27) :=
    { toEquiv := eV
      map_rel_iff' := by simp [eV.injective.eq_iff] }
  exact hasDirectedHWP_iff.mpr ⟨by decide, isoV.hasTwoDirectedCycleFactorization_iff.mp htwoV⟩

/-- Boundary `s = 0` counterexample to the unguarded `"only if"` divisibility `15 ∣ v` in Theorem
4.3 (, `main.tex:298–300`): for odd `v = 27 > 15`,
`(m, n) = (3, 5) ∈ oddCyclePairs`, and `(r, s) = (26, 0)`, $\mathrm{HWP}^*(27; 3^{26}, 5^0)$ has a
solution (`HasDirectedHWP 27 3 26 5 0`), whereas `¬ (15 ∣ 27)`. -/
theorem errata_thm_4_3_necessity_zero_s :
    Odd 27 ∧ 15 < 27 ∧ ((3 : ℕ), (5 : ℕ)) ∈ oddCyclePairs ∧ HasDirectedHWP 27 3 26 5 0 ∧
      ¬ (15 ∣ 27) :=
  ⟨⟨13, rfl⟩, by decide, by simp, hasDirectedHWP_27_3_26_5_0, by decide⟩

/-- Combined even-order and odd-order `s = 0` counterexamples to the unguarded `"only if"`
divisibility `Nat.lcm m n ∣ v` in Theorem 4.4 (`main.tex:317–324`). -/
theorem errata_thm_4_4_necessity_zero_s :
    (Even 8 ∧ ((4 : ℕ), (6 : ℕ)) ∈ evenCyclePairs ∧ HasDirectedHWP 8 4 7 6 0 ∧
      ¬ (Nat.lcm 4 6 ∣ 8)) ∧
      (Odd 27 ∧ ((3 : ℕ), (5 : ℕ)) ∈ oddCyclePairs ∧ HasDirectedHWP 27 3 26 5 0 ∧
        ¬ (Nat.lcm 3 5 ∣ 27)) :=
  ⟨errata_thm_3_8_necessity_zero_s,
    ⟨⟨13, rfl⟩, by simp, hasDirectedHWP_27_3_26_5_0, by decide⟩⟩

/-! ### 3. Item C: Lemma 3.3 Shift Invariance and Appendix Items 1, 3, and 7 -/

/-- The subdigraph $F_3 = \overrightarrow{C}_{(3)}$ on $\mathbb{Z}_2 \times \mathbb{Z}_m$ defined in
the proof of Lemma 3.3 (`main.tex:204–210`), tracing `(0, 0) → ... → (0, m - 1) → (1, 0) → ... →
(1, m - 1) → (0, 0)` (stepping straight for `j ≠ -1` and crossing fibers at `j = -1`). -/
def lem33Cycle3Digraph (m : ℕ) : Digraph (ZMod 2 × ZMod m) where
  Adj p q := q = (if p.2 = -1 then p.1 + 1 else p.1, p.2 + 1)

/-- Definitional unfolding of adjacency in `lem33Cycle3Digraph`. -/
lemma lem33Cycle3Digraph_def (m : ℕ) (p q : ZMod 2 × ZMod m) :
    (lem33Cycle3Digraph m).Adj p q = (q = (if p.2 = -1 then p.1 + 1 else p.1, p.2 + 1)) := by
  rfl

@[simp, grind =]
theorem lem33Cycle3Digraph_adj (m : ℕ) (p q : ZMod 2 × ZMod m) :
    (lem33Cycle3Digraph m).Adj p q ↔ q = (if p.2 = -1 then p.1 + 1 else p.1, p.2 + 1) := by
  rfl

private def lem33Cycle3Perm (m : ℕ) : Equiv.Perm (ZMod 2 × ZMod m) where
  toFun p := (if p.2 = -1 then p.1 + 1 else p.1, p.2 + 1)
  invFun p := (if p.2 - 1 = -1 then p.1 - 1 else p.1, p.2 - 1)
  left_inv := fun ⟨b, j⟩ ↦ by
    dsimp only
    rw [add_sub_cancel_right]
    split_ifs <;> simp
  right_inv := fun ⟨b, j⟩ ↦ by
    dsimp only
    split_ifs <;> simp

private lemma lem33Cycle3Perm_iterate {m : ℕ} (k : ℕ) (b : ZMod 2) (j : ZMod m) :
    ((lem33Cycle3Perm m)^[k]) (b, j) =
      (b + ∑ t ∈ Finset.range k, (if j + (t : ZMod m) = -1 then 1 else 0),
        j + (k : ZMod m)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Finset.sum_range_succ, Nat.cast_succ]
    dsimp only [lem33Cycle3Perm, Equiv.coe_fn_mk]
    rw [Prod.mk.injEq]
    refine ⟨?_, add_assoc j (k : ZMod m) 1⟩
    split_ifs <;> ring

private lemma lem33Cycle3Perm_iterate_mul {m : ℕ} [NeZero m] (q : ℕ) (b : ZMod 2) (j : ZMod m) :
    ((lem33Cycle3Perm m)^[m * q]) (b, j) = (b + (q : ZMod 2), j) := by
  let eFin : Fin m ≃ ZMod m :=
    { toFun := fun t ↦ (t.val : ZMod m)
      invFun := fun x ↦ ⟨x.val, ZMod.val_lt x⟩
      left_inv := fun t ↦ Fin.ext (by dsimp; rw [ZMod.val_natCast, Nat.mod_eq_of_lt t.isLt])
      right_inv := fun x ↦ ZMod.natCast_zmod_val x }
  have hsum_m : ∀ y : ZMod m,
      (∑ t ∈ Finset.range m, (if y + (t : ZMod m) = -1 then (1 : ZMod 2) else 0)) = 1 := by
    intro y
    rw [Finset.sum_range]
    have hcomp :
        (∑ t : Fin m, (if y + (t.val : ZMod m) = -1 then (1 : ZMod 2) else 0)) =
          ∑ x : ZMod m, (if x = -1 then (1 : ZMod 2) else 0) :=
      Equiv.sum_comp (eFin.trans (Equiv.addLeft y))
        (fun x : ZMod m ↦ if x = -1 then (1 : ZMod 2) else 0)
    rw [hcomp]
    simp
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show m * (q + 1) = m + m * q by ring, Function.iterate_add_apply, ih,
      lem33Cycle3Perm_iterate, hsum_m, ZMod.natCast_self, add_zero, Nat.cast_succ, add_assoc]

/-- **Proof discrepancy in Lemma 3.3 (, `main.tex:204–210`)**:
for every `m ≥ 2`, `lem33Cycle3Digraph m` ($F_3 = \overrightarrow{C}_{(3)}$) is a spanning directed
`(2 * m)`-cycle factor of
$\overrightarrow{X}(\mathbb{Z}_2 \times \mathbb{Z}_m; \{(0, 1), (1, 1)\})$, yet translating $F_3$
by `+(1, 0)` yields the exact same digraph (`F_3 + (1, 0) = F_3`), so $F_3$ and $F_3 + (1, 0)$ are
not arc-disjoint. -/
theorem errata_lem_3_3_shift_same_digraph {m : ℕ} (hm : 2 ≤ m) :
    (addCayleyDigraph (ZMod 2 × ZMod m) {(0, 1), (1, 1)}).IsDirectedCycleFactor (2 * m)
      (lem33Cycle3Digraph m) ∧
      (lem33Cycle3Digraph m).mapEquiv (Equiv.addRight ((1 : ZMod 2), (0 : ZMod m))) =
        lem33Cycle3Digraph m ∧
      ¬ Disjoint (lem33Cycle3Digraph m)
        ((lem33Cycle3Digraph m).mapEquiv (Equiv.addRight ((1 : ZMod 2), (0 : ZMod m)))) := by
  have : NeZero m := ⟨by omega⟩
  have hshift_eq :
      (lem33Cycle3Digraph m).mapEquiv (Equiv.addRight ((1 : ZMod 2), (0 : ZMod m))) =
        lem33Cycle3Digraph m := by
    ext ⟨b₁, j₁⟩ ⟨b₂, j₂⟩
    rw [Digraph.mapEquiv_adj, lem33Cycle3Digraph_adj, lem33Cycle3Digraph_adj]
    simp only [Equiv.addRight_symm, Equiv.coe_addRight, Prod.neg_mk, Prod.mk_add_mk, neg_zero,
      add_zero, Prod.mk.injEq]
    refine and_congr_left fun _ ↦ ?_
    rcases zmod2_eq_zero_or_one b₁ with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b₂ with rfl | rfl <;>
      split_ifs <;> decide
  refine ⟨?_, hshift_eq, ?_⟩
  · rw [Digraph.isDirectedCycleFactor_iff_exists_perm (by omega : 2 ≤ 2 * m)]
    refine ⟨lem33Cycle3Perm m, ?_, ?_, rfl⟩
    · rintro ⟨b, j⟩
      rw [addCayleyDigraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
      change ((if j = -1 then b + 1 else b), j + 1) - (b, j) = (0, 1) ∨
        ((if j = -1 then b + 1 else b), j + 1) - (b, j) = (1, 1)
      rw [Prod.mk_sub_mk, add_sub_cancel_left, Prod.mk.injEq, Prod.mk.injEq]
      split_ifs <;> simp
    · rintro ⟨b, j⟩
      have hper_2m : Function.IsPeriodicPt (lem33Cycle3Perm m) (2 * m) (b, j) := by
        change ((lem33Cycle3Perm m)^[2 * m]) (b, j) = (b, j)
        rw [Nat.mul_comm 2 m, lem33Cycle3Perm_iterate_mul,
          show ((2 : ℕ) : ZMod 2) = 0 by decide, add_zero]
      have hdvd1 : Function.minimalPeriod (lem33Cycle3Perm m) (b, j) ∣ 2 * m :=
        hper_2m.minimalPeriod_dvd
      have hdvd2 : 2 * m ∣ Function.minimalPeriod (lem33Cycle3Perm m) (b, j) := by
        have hfix :
            ((lem33Cycle3Perm m)^[Function.minimalPeriod (lem33Cycle3Perm m) (b, j)]) (b, j) =
              (b, j) :=
          Function.isPeriodicPt_minimalPeriod (lem33Cycle3Perm m) (b, j)
        have hfix' := hfix
        rw [lem33Cycle3Perm_iterate] at hfix'
        have hsnd0 : ((Function.minimalPeriod (lem33Cycle3Perm m) (b, j) : ℕ) : ZMod m) = 0 := by
          simpa using congrArg Prod.snd hfix'
        have hm_dvd : m ∣ Function.minimalPeriod (lem33Cycle3Perm m) (b, j) :=
          (ZMod.natCast_eq_zero_iff _ m).mp hsnd0
        obtain ⟨q, hq⟩ := hm_dvd
        rw [hq, lem33Cycle3Perm_iterate_mul] at hfix
        have hq0 : (q : ZMod 2) = 0 := by simpa using congrArg Prod.fst hfix
        obtain ⟨t, rfl⟩ := (ZMod.natCast_eq_zero_iff q 2).mp hq0
        exact ⟨t, by linear_combination hq⟩
      exact Nat.dvd_antisymm hdvd1 hdvd2
  · rw [hshift_eq, disjoint_self]
    intro hbot
    have hadj : (lem33Cycle3Digraph m).Adj (0, 0)
        (if (0 : ZMod m) = -1 then 1 else 0, 1) := by
      simp
    rw [hbot] at hadj
    exact hadj

/-- Spanning subdigraph of `Fin v` induced by a printed cycle-factor list `fac`. -/
def cycleFactorDigraph {v : ℕ} (fac : List (List (Fin v))) : Digraph (Fin v) where
  Adj u w := dirSucc fac u = some w

/-- Definitional unfolding of adjacency in `cycleFactorDigraph`. -/
lemma cycleFactorDigraph_def {v : ℕ} (fac : List (List (Fin v))) (u w : Fin v) :
    (cycleFactorDigraph fac).Adj u w = (dirSucc fac u = some w) := by
  rfl

@[simp, grind =]
theorem cycleFactorDigraph_adj {v : ℕ} (fac : List (List (Fin v))) (u w : Fin v) :
    (cycleFactorDigraph fac).Adj u w ↔ dirSucc fac u = some w := by
  rfl

/-- Verbatim printed `4`-cycle factor list in Appendix Item 1 for $\mathrm{HWP}^*(8; 4^1, 8^6)$
(`main.tex:406`). -/
def appendixItem1PrintedFm : List (List (List (Fin 8))) :=
  [[[0, 3, 2, 1], [4, 7, 6, 5]]]

/-- Verbatim printed `8`-cycle factor list in Appendix Item 1 for $\mathrm{HWP}^*(8; 4^1, 8^6)$
(`main.tex:406–407`). -/
def appendixItem1PrintedFn : List (List (List (Fin 8))) :=
  [[[0, 3, 2, 4, 6, 5, 7, 1]],
   [[0, 2, 1, 3, 5, 4, 7, 6]],
   [[0, 7, 5, 3, 6, 1, 4, 2]],
   [[0, 6, 4, 3, 1, 7, 2, 5]],
   [[0, 5, 1, 6, 2, 7, 3, 4]],
   [[0, 4, 1, 5, 2, 6, 3, 7]]]

/-- Verbatim printed Appendix Item 1 (`\mathrm{HWP}^*(8; 4^1, 8^6)`, `main.tex:405–407`) evaluates
`checkDirectedTwoCycle` to `false` because the first factor `[[0, 3, 2, 1], [4, 7, 6, 5]]` is
printed with reversed orientation. -/
theorem errata_appendix_item_1_printed_false :
    checkDirectedTwoCycle 8 4 1 8 6 appendixItem1PrintedFm appendixItem1PrintedFn = false := by
  decide

/-- On the `Digraph (Fin 8)` carrier, the 7 verbatim printed factors of Appendix Item 1
(`main.tex:405–407`) do not form an arc decomposition of `completeSymmDigraph 8` because factors
`0` and `1` both contain the directed arc `(0, 3)`. -/
theorem errata_appendix_item_1_printed_not_arcDecomposition :
    ¬ (completeSymmDigraph 8).IsArcDecomposition
      (fun i : Fin 7 ↦ cycleFactorDigraph
        ((appendixItem1PrintedFm ++ appendixItem1PrintedFn)[i.val]'(by
          simp [appendixItem1PrintedFm, appendixItem1PrintedFn]))) := by
  intro hdecomp
  have h0 : (cycleFactorDigraph
      ((appendixItem1PrintedFm ++ appendixItem1PrintedFn)[0]'(by decide))).Adj 0 3 := by
    rw [cycleFactorDigraph_adj]; decide
  have h1 : (cycleFactorDigraph
      ((appendixItem1PrintedFm ++ appendixItem1PrintedFn)[1]'(by decide))).Adj 0 3 := by
    rw [cycleFactorDigraph_adj]; decide
  have hEq : (0 : Fin 7) = 1 := hdecomp.adj_unique h0 h1
  exact absurd hEq (by decide)

/-- Verbatim printed `4`-cycle factor list in Appendix Item 3 for $\mathrm{HWP}^*(8; 4^3, 8^4)$
(`main.tex:414`). -/
def appendixItem3PrintedFm : List (List (List (Fin 8))) :=
  [[[0, 1, 2, 3], [4, 5, 6, 7]],
   [[0, 2, 4, 6], [1, 3, 5, 7]],
   [[0, 3, 2, 1], [4, 7, 6, 5]]]

/-- Verbatim printed `8`-cycle factor list in Appendix Item 3 for $\mathrm{HWP}^*(8; 4^3, 8^4)$
(`main.tex:414–415`). -/
def appendixItem3PrintedFn : List (List (List (Fin 8))) :=
  [[[0, 4, 1, 5, 2, 6, 3, 7]],
   [[0, 4, 2, 5, 7, 3, 6, 1]],
   [[0, 6, 4, 3, 1, 7, 2, 5]],
   [[0, 7, 5, 3, 6, 1, 4, 2]]]

/-- Verbatim printed Appendix Item 3 (`\mathrm{HWP}^*(8; 4^3, 8^4)`, `main.tex:413–415`) evaluates
`checkDirectedTwoCycle` to `false` because the fifth printed factor `[[0, 4, 2, 5, 7, 3, 6, 1]]`
repeats directed arcs from the other factors. -/
theorem errata_appendix_item_3_printed_false :
    checkDirectedTwoCycle 8 4 3 8 4 appendixItem3PrintedFm appendixItem3PrintedFn = false := by
  decide

/-- On the `Digraph (Fin 8)` carrier, the 7 verbatim printed factors of Appendix Item 3
(`main.tex:413–415`) do not form an arc decomposition of `completeSymmDigraph 8` because factors
`3` and `4` both contain the directed arc `(0, 4)`. -/
theorem errata_appendix_item_3_printed_not_arcDecomposition :
    ¬ (completeSymmDigraph 8).IsArcDecomposition
      (fun i : Fin 7 ↦ cycleFactorDigraph
        ((appendixItem3PrintedFm ++ appendixItem3PrintedFn)[i.val]'(by
          simp [appendixItem3PrintedFm, appendixItem3PrintedFn]))) := by
  intro hdecomp
  have h3 : (cycleFactorDigraph
      ((appendixItem3PrintedFm ++ appendixItem3PrintedFn)[3]'(by decide))).Adj 0 4 := by
    rw [cycleFactorDigraph_adj]; decide
  have h4 : (cycleFactorDigraph
      ((appendixItem3PrintedFm ++ appendixItem3PrintedFn)[4]'(by decide))).Adj 0 4 := by
    rw [cycleFactorDigraph_adj]; decide
  have hEq : (3 : Fin 7) = 4 := hdecomp.adj_unique h3 h4
  exact absurd hEq (by decide)

/-- Verbatim printed `4`-cycle factor list in Appendix Item 7 for $\mathrm{HWP}^*(12; 4^1, 6^{10})$
(`main.tex:433`). -/
def appendixItem7PrintedFm : List (List (List (Fin 12))) :=
  [[[0, 1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11]]]

/-- Verbatim printed `6`-cycle factor list in Appendix Item 7 for $\mathrm{HWP}^*(12; 4^1, 6^{10})$
(`main.tex:430–432`, containing `9` factors rather than `10`). -/
def appendixItem7PrintedFn : List (List (List (Fin 12))) :=
  [[[0, 2, 1, 3, 4, 6], [5, 7, 8, 10, 9, 11]],
   [[0, 3, 1, 4, 2, 5], [6, 8, 11, 9, 7, 10]],
   [[0, 4, 1, 5, 2, 7], [3, 9, 6, 11, 10, 8]],
   [[0, 6, 1, 7, 2, 9], [3, 8, 4, 10, 5, 11]],
   [[0, 7, 1, 8, 2, 10], [3, 11, 6, 5, 9, 4]],
   [[0, 8, 6, 3, 2, 4], [1, 9, 5, 10, 7, 11]],
   [[0, 9, 1, 10, 2, 11], [3, 7, 6, 4, 8, 5]],
   [[0, 10, 3, 6, 9, 2], [1, 11, 4, 7, 5, 8]],
   [[0, 11, 2, 6, 10, 1], [3, 5, 4, 9, 8, 7]]]

/-- Verbatim printed Appendix Item 7 (`\mathrm{HWP}^*(12; 4^1, 6^{10})`, `main.tex:429–433`)
evaluates `checkDirectedTwoCycle` to `false` because only `9` `6`-cycle factors (`10` factors in
total instead of `11`) are printed. -/
theorem errata_appendix_item_7_printed_false :
    checkDirectedTwoCycle 12 4 1 6 10 appendixItem7PrintedFm appendixItem7PrintedFn = false := by
  decide

/-- On the `Digraph (Fin 12)` carrier, the 10 verbatim printed factors of Appendix Item 7
(`main.tex:429–433`) have total count `1 + 9 = 10 ≠ 11` and do not form an arc decomposition of
`completeSymmDigraph 12` (missing, in particular, the directed arc `(0, 5)`). -/
theorem errata_appendix_item_7_printed_not_arcDecomposition :
    appendixItem7PrintedFm.length + appendixItem7PrintedFn.length = 10 ∧
      ¬ (completeSymmDigraph 12).IsArcDecomposition
        (fun i : Fin 10 ↦ cycleFactorDigraph
          ((appendixItem7PrintedFn ++ appendixItem7PrintedFm)[i.val]'(by
            simp [appendixItem7PrintedFn, appendixItem7PrintedFm]))) := by
  refine ⟨by decide, fun hdecomp ↦ ?_⟩
  have hadj : (completeSymmDigraph 12).Adj 0 5 := by
    rw [completeSymmDigraph_adj]; decide
  obtain ⟨i, hi⟩ := hdecomp.adj_iff.mp hadj
  rw [cycleFactorDigraph_adj] at hi
  have hno : ∀ k : Fin 10,
      dirSucc ((appendixItem7PrintedFn ++ appendixItem7PrintedFm)[k.val]'(by
        simp [appendixItem7PrintedFn, appendixItem7PrintedFm])) 0 ≠
        some 5 := by
    decide
  exact hno i hi

end Papers.arxiv_2209_14588

end
