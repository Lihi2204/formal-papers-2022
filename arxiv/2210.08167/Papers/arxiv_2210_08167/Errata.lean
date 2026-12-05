module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Allen, "Combinations without
   specified separations", arXiv:2210.08167 (v3), https://arxiv.org/abs/2210.08167, DOI:
   https://doi.org/10.22049/CCO.2024.29370.1959. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_08167.CombSetEquiv
public import Papers.arxiv_2210_08167.RestrictedTilings

/-!
# Errata Counterexamples (`arXiv:2210.08167v3`)

Explicit, genuine-carrier counterexamples proving each discrepancy in the compiled source
`Comb_R1.tex` (`arXiv:2210.08167v3`) while satisfying all
standing assumptions of the paper (`Q` nonempty positive integers, well-defined combs and
restricted-overlap tilings):

1. `Comb_R1.tex:131-135` (unguarded Kitaev characterization): `kitaev_unguarded_counterexample`.
2. `Comb_R1.tex:468-473` (Example `Q = {2}` printed `B_{n-2,k-1}` / `S_{n-2,k-1}` vs
   `B_{n-3,k-1}` / `S_{n-3,k-1}`): `example_two_printed_counterexample`.
3. `Comb_R1.tex:742-748` (Lemma 4, `L:1arc`, missing `q > 2r + 1` in part (b)):
   `lemma_1arc_unguarded_counterexample`.
4. `Comb_R1.tex:764-779` (Theorem 6, `T:min1arc`, bit-shift `p_i - 1` vs `p_i`):
   `theorem_min1arc_false_positive`, `theorem_min1arc_false_negative`.
5. `Comb_R1.tex:894-912` (Theorem 8, `T:p2`, `2l + 1`, `3l + 1` vs `q + 1`, `q + l + 1`):
   `theorem_p2_counterexample`.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2210_08167

open Finset

/-! ### Auxiliary Evaluation Lemmas -/

private lemma tilingKCount_eq_zero_of_lt_length {C : Comb} {n k : ℕ} (hn : n < C.length)
    (hk : 0 < k) : tilingKCount C n k = 0 := by
  rw [tilingKCount_ofNat, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro T hT
  rw [mem_tilingsOfBoardWithCombs] at hT
  rw [RestrictedOverlapTiling.eq_allSquares_of_lt_length hn T,
    RestrictedOverlapTiling.numCombs_allSquares] at hT
  omega

private lemma tilingKCount_of_add_maxSep {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) (n k : ℤ) (m kNat : ℕ)
    (hm : n = (m : ℤ) + maxSep Q) (hk : k = (kNat : ℤ)) :
    tilingKCount (combOfSet Q hQ hpos) n k = #(sepFreeKSubsets Q m kNat) := by
  rw [hm, hk, ← sepFreeKCount_eq_tilingKCount hQ hpos m kNat, sepFreeKCount_ofNat]

private lemma allowedDiffList_eq_of_toFinset_of_sorted {Q : Finset ℕ} {l : List ℕ}
    (hs : l.Pairwise (· < ·)) (hset : l.toFinset = allowedDiffs Q) :
    allowedDiffList Q = l := by
  have hnodup_l : l.Nodup := hs.imp (fun {a b} h ↦ ne_of_lt h)
  have hnodup_a : (allowedDiffList Q).Nodup :=
    (allowedDiffList_sorted Q).imp (fun {a b} h ↦ ne_of_lt h)
  have hperm : (allowedDiffList Q).Perm l :=
    (List.perm_ext_iff_of_nodup hnodup_a hnodup_l).mpr fun d ↦ by
      rw [mem_allowedDiffList, ← hset, List.mem_toFinset]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ (lt_irrefl _ (lt_trans h1 h2)).elim)
    (allowedDiffList_sorted Q) hs

private lemma combOfSet_two_eq :
    combOfSet ({2} : Finset ℕ) (by decide) (by decide) =
      Comb.cons 1 1 Nat.one_pos Nat.one_pos (Comb.omino 1 Nat.one_pos) := by
  apply Comb.cells_injective
  rw [cells_combOfSet, combCells_def, Comb.cells_cons, Comb.cells_omino]
  decide

/-! ### Erratum 1: Unguarded Kitaev Characterization (`Comb_R1.tex:131-135`) -/

section Erratum1

/-- The well-based set `{1, 2, 4}` satisfies `IsWellBased {1, 2, 4}`, yet `q = 4` and `Δ = 1`
satisfy `1 ≤ Δ ≤ q - 1` with `4 - 1 = 3 ∉ {1, 2, 4}`, refuting the unguarded Kitaev
characterization omitting the guard `Δ ∉ Q`. -/
theorem kitaev_unguarded_counterexample :
    IsWellBased ({1, 2, 4} : Finset ℕ) ∧
      ∃ q ∈ ({1, 2, 4} : Finset ℕ), 1 < q ∧
        ∃ d ∈ Finset.Icc 1 (q - 1), ¬ ∃ q' ∈ ({1, 2, 4} : Finset ℕ), q = q' + d := by
  decide

end Erratum1

/-! ### Erratum 2: Example `Q = {2}` Printed `n - 2` Shift (`Comb_R1.tex:468-473`) -/

section Erratum2

/-- Counterexample to the `Q = {2}` example after Theorem 3 (`Comb_R1.tex:468-473`): for
`Q = {2}`, the `(1, 1, 1)`-comb `C` satisfies `l = 1`, `r = 1`, `q = 2`, so Theorem 3 gives
`B_{n-3,k-1}` rather than `B_{n-2,k-1}`. At `(n, k) = (2, 1)`, `tilingKCount C 2 1 = 0` while
the printed `B_{n-2,k-1}` RHS gives `1` (and the repaired `B_{n-3,k-1}` RHS gives `0`). The
printed `S_{n,k}` recurrence likewise fails both at `(0, 1)` under the `B_{n+2,k}` convention
(`0 ≠ 1`) and at `(4, 2)` under `sepFreeKCount` (`4 ≠ 5`, while `S_{n-3,k-1}` gives `4`). -/
theorem example_two_printed_counterexample :
    let Q : Finset ℕ := {2}
    let C := combOfSet Q (by decide) (by decide)
    let printedB21 : ℤ :=
      (if (2 : ℤ) = 0 ∧ (1 : ℤ) = 0 then (1 : ℤ) else 0)
        + tilingKCount C (2 - 1) 1
        + tilingKCount C (2 - 2) (1 - 1)
        + tilingKCount C (2 - 4) (1 - 2)
    let repairedB21 : ℤ :=
      (if (2 : ℤ) = 0 ∧ (1 : ℤ) = 0 then (1 : ℤ) else 0)
        + tilingKCount C (2 - 1) 1
        + tilingKCount C (2 - 3) (1 - 1)
        + tilingKCount C (2 - 4) (1 - 2)
    let printedS01 : ℤ :=
      (if (0 : ℤ) = -2 ∧ (1 : ℤ) = 0 then (1 : ℤ) else 0)
        + tilingKCount C (0 - 1 + 2) 1
        + tilingKCount C (0 - 2 + 2) (1 - 1)
        + tilingKCount C (0 - 4 + 2) (1 - 2)
    let printedSep42 : ℤ :=
      (if (4 : ℤ) = -2 ∧ (2 : ℤ) = 0 then (1 : ℤ) else 0)
        + sepFreeKCount Q (4 - 1) 2
        + sepFreeKCount Q (4 - 2) (2 - 1)
        + sepFreeKCount Q (4 - 4) (2 - 2)
    let repairedSep42 : ℤ :=
      (if (4 : ℤ) = -2 ∧ (2 : ℤ) = 0 then (1 : ℤ) else 0)
        + sepFreeKCount Q (4 - 1) 2
        + sepFreeKCount Q (4 - 3) (2 - 1)
        + sepFreeKCount Q (4 - 4) (2 - 2)
    C.firstTooth = 1 ∧ C.lastTooth = 1 ∧ maxSep Q = 2 ∧
      (tilingKCount C 2 1 : ℤ) = 0 ∧ printedB21 = 1 ∧
      repairedB21 = (tilingKCount C 2 1 : ℤ) ∧
      (tilingKCount C 2 1 : ℤ) ≠ printedB21 ∧
      (tilingKCount C (0 + 2) 1 : ℤ) = 0 ∧ printedS01 = 1 ∧
      (tilingKCount C (0 + 2) 1 : ℤ) ≠ printedS01 ∧
      (sepFreeKCount Q 4 2 : ℤ) = 4 ∧ printedSep42 = 5 ∧
      repairedSep42 = (sepFreeKCount Q 4 2 : ℤ) ∧
      (sepFreeKCount Q 4 2 : ℤ) ≠ printedSep42 := by
  intro Q C printedB21 repairedB21 printedS01 printedSep42 repairedSep42
  have hQ : Q.Nonempty := by decide
  have hpos : ∀ x ∈ Q, 1 ≤ x := by decide
  have hC : C = Comb.cons 1 1 Nat.one_pos Nat.one_pos (Comb.omino 1 Nat.one_pos) :=
    combOfSet_two_eq
  have hfirst : C.firstTooth = 1 := by rw [hC, Comb.cons_firstTooth]
  have hlast : C.lastTooth = 1 := by rw [hC, Comb.cons_lastTooth, Comb.omino_lastTooth]
  have hmax : maxSep Q = 2 := by decide
  have hlen : C.length = 3 := by rw [length_combOfSet hQ hpos, hmax]
  have ht_2_1 : tilingKCount C 2 1 = 0 :=
    tilingKCount_eq_zero_of_lt_length (n := 2) (k := 1) (by rw [hlen]; omega) (by omega)
  have ht_1_1 : tilingKCount C 1 1 = 0 :=
    tilingKCount_eq_zero_of_lt_length (n := 1) (k := 1) (by rw [hlen]; omega) (by omega)
  have ht_0_0 : tilingKCount C 0 0 = 1 := tilingKCount_zero_zero C
  have ht_m1_0 : tilingKCount C (-1) 0 = 0 := tilingKCount_of_neg_left (by omega)
  have ht_m2_m1 : tilingKCount C (-2) (-1) = 0 := tilingKCount_of_neg_left (by omega)
  have ht_2_1Z : (tilingKCount C 2 1 : ℤ) = 0 := by exact_mod_cast ht_2_1
  have ht_02_1Z : (tilingKCount C (0 + 2) 1 : ℤ) = 0 := by
    rw [show (0 : ℤ) + 2 = 2 by norm_num]
    exact ht_2_1Z
  have hprB21 : printedB21 = 1 := by
    dsimp [printedB21]
    rw [ht_1_1, ht_0_0, ht_m2_m1]
    norm_num
  have hrepB21 : repairedB21 = (tilingKCount C 2 1 : ℤ) := by
    dsimp [repairedB21]
    rw [ht_1_1, ht_m1_0, ht_m2_m1, ht_2_1Z]
    norm_num
  have hprS01 : printedS01 = 1 := by
    dsimp [printedS01]
    rw [ht_1_1, ht_0_0, ht_m2_m1]
    norm_num
  have hs_4_2 : sepFreeKCount Q 4 2 = 4 := by
    rw [show (4 : ℤ) = (4 : ℕ) by rfl, show (2 : ℤ) = (2 : ℕ) by rfl,
      sepFreeKCount_ofNat, sepFreeKSubsets_def]
    decide
  have hs_3_2 : sepFreeKCount Q 3 2 = 2 := by
    rw [show (3 : ℤ) = (3 : ℕ) by rfl, show (2 : ℤ) = (2 : ℕ) by rfl,
      sepFreeKCount_ofNat, sepFreeKSubsets_def]
    decide
  have hs_2_1 : sepFreeKCount Q 2 1 = 2 := by
    rw [show (2 : ℤ) = (2 : ℕ) by rfl, show (1 : ℤ) = (1 : ℕ) by rfl,
      sepFreeKCount_ofNat, sepFreeKSubsets_def]
    decide
  have hs_1_1 : sepFreeKCount Q 1 1 = 1 := by
    rw [show (1 : ℤ) = (1 : ℕ) by rfl, sepFreeKCount_ofNat, sepFreeKSubsets_def]
    decide
  have hs_0_0 : sepFreeKCount Q 0 0 = 1 := sepFreeKCount_zero_zero Q
  have hs_4_2Z : (sepFreeKCount Q 4 2 : ℤ) = 4 := by exact_mod_cast hs_4_2
  have hprSep42 : printedSep42 = 5 := by
    dsimp [printedSep42]
    rw [hs_3_2, hs_2_1, hs_0_0]
    norm_num
  have hrepSep42 : repairedSep42 = (sepFreeKCount Q 4 2 : ℤ) := by
    dsimp [repairedSep42]
    rw [hs_3_2, hs_1_1, hs_0_0, hs_4_2Z]
    norm_num
  refine ⟨hfirst, hlast, hmax, ht_2_1Z, hprB21, hrepB21, by omega, ht_02_1Z, hprS01, by omega,
    hs_4_2Z, hprSep42, hrepSep42, by omega⟩

end Erratum2

/-! ### Erratum 3: Lemma 4(b) Omitting `q > 2r + 1` (`Comb_R1.tex:742-748`) -/

section Erratum3

/-- Counterexample to Lemma 4(b) (`L:1arc`) without `q > 2r + 1`: on `Q = {2}`, the
corresponding `(1, 1, 1)`-comb `C` has `C.gaps = [1]`, `C.lastTooth = 1`, `maxSep {2} = 2`,
`2 * C.lastTooth = maxSep {2}`, and satisfies `(1 : ℤ) ≥ (maxSep {2} : ℤ) - 2 * C.lastTooth - 1`,
yet placing a second comb at its unique gap cell `1` fills `{0, 1, 2, 3}` leaving zero empty
cells, every `2`-comb tiling of `{1, …, 4}` leaves zero squares (`T.squares = ∅`), and
`tilingKCount C 5 3 = 0`. -/
theorem lemma_1arc_unguarded_counterexample :
    let C := combOfSet ({2} : Finset ℕ) (by decide) (by decide)
    C.teeth = [1, 1] ∧ C.gaps = [1] ∧ C.lastTooth = 1 ∧ maxSep ({2} : Finset ℕ) = 2 ∧
      2 * C.lastTooth = maxSep ({2} : Finset ℕ) ∧
      (1 : ℤ) ≥ (maxSep ({2} : Finset ℕ) : ℤ) - 2 * (C.lastTooth : ℤ) - 1 ∧
      Finset.range C.length \ C.cells = {1} ∧
      C.cells ∪ C.cells.image (· + 1) = Finset.range (1 + C.length) ∧
      (∀ T : RestrictedOverlapTiling C 4, T.numCombs = 2 →
        T.combStarts = {1, 2} ∧ T.squares = ∅) ∧
      (∃ T : RestrictedOverlapTiling C 4, T.numCombs = 2) ∧
      tilingKCount C 5 3 = 0 := by
  intro C
  have hC : C = Comb.cons 1 1 Nat.one_pos Nat.one_pos (Comb.omino 1 Nat.one_pos) :=
    combOfSet_two_eq
  have hteeth : C.teeth = [1, 1] := by rw [hC, Comb.cons_teeth, Comb.omino_teeth]
  have hgaps : C.gaps = [1] := by rw [hC, Comb.cons_gaps, Comb.omino_gaps]
  have hlast : C.lastTooth = 1 := by rw [hC, Comb.cons_lastTooth, Comb.omino_lastTooth]
  have hmax : maxSep ({2} : Finset ℕ) = 2 := by decide
  have hlen : C.length = 3 := by rw [length_combOfSet, hmax]
  have hcells : C.cells = ({0, 2} : Finset ℕ) := by rw [cells_combOfSet, combCells_def]
  have hgapcell : Finset.range C.length \ C.cells = {1} := by rw [hlen, hcells]; decide
  have hfill : C.cells ∪ C.cells.image (· + 1) = Finset.range (1 + C.length) := by
    rw [hlen, hcells]; decide
  have hsep12 : IsSepFree (setOfComb C) {1, 2} := by
    rw [setOfComb_combOfSet]; decide
  have hT_unique : ∀ T : RestrictedOverlapTiling C 4, T.numCombs = 2 →
      T.combStarts = {1, 2} ∧ T.squares = ∅ := by
    intro T hnum
    have hsub : T.combStarts ⊆ Finset.Icc 1 2 := fun x hx ↦ by
      have ⟨hx1, hxn⟩ := T.combStarts_subset x hx
      rw [hlen] at hxn
      exact Finset.mem_Icc.mpr ⟨hx1, by omega⟩
    have hcard_eq : #T.combStarts = #(Finset.Icc 1 2) := by
      rw [← RestrictedOverlapTiling.numCombs_def, hnum]; decide
    have hstarts : T.combStarts = {1, 2} := by
      have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
      exact heq.trans (by decide)
    refine ⟨hstarts, ?_⟩
    rw [T.squares_eq_sdiff, hstarts, hcells]
    decide
  let T₀ : RestrictedOverlapTiling C 4 :=
    (restrictedOverlapTilingEquivValidCombStarts C 4).symm
      ⟨{1, 2}, mem_validCombStarts.mpr ⟨by decide, fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> omega, hsep12⟩⟩
  have hT₀ : T₀.numCombs = 2 := by
    simp [T₀, RestrictedOverlapTiling.numCombs_def]
  have hk53 : tilingKCount C 5 3 = 0 :=
    (tilingKCount_of_add_maxSep (Q := ({2} : Finset ℕ)) (by decide) (by decide) 5 3 3 3
      (by rw [hmax]; norm_num) (by norm_num)).trans (by rw [sepFreeKSubsets_def]; decide)
  refine ⟨hteeth, hgaps, hlast, hmax, by omega, by omega, hgapcell, hfill, hT_unique,
    ⟨T₀, hT₀⟩, hk53⟩

end Erratum3

/-! ### Erratum 4: Theorem 6 Bit-Shift `p_i - 1` vs `p_i` (`Comb_R1.tex:764-779`) -/

section Erratum4

/-- False positive for Theorem 6 (`T:min1arc`): `Q = {1, 3, 5, 6}` satisfies every stated
hypothesis including the printed `⌊θ / 2 ^ (p_i - 1)⌋` bitwise-OR condition (`a = 2`,
`p = [2, 4]`, `r = 2`, `q = 6 > 2r + 1`, `1 ≤ p_1 ≤ r`), yet `tilingKCount C 11 3 = 1` while the
printed Theorem 6 RHS evaluates to `0`, and the repaired `p_i` shift condition fails. -/
theorem theorem_min1arc_false_positive :
    let Q : Finset ℕ := {1, 3, 5, 6}
    let C := combOfSet Q (by decide) (by decide)
    let θ : ℕ := ∑ j ∈ Q, 2 ^ (j - 1)
    let printedRhs : ℤ :=
      (if (11 : ℤ) = 0 ∧ (3 : ℤ) = 0 then (1 : ℤ) else 0)
        - (if (11 : ℤ) = 6 - 2 ∧ (3 : ℤ) = 1 then 1 else 0)
        + tilingKCount C (11 - 1) 3
        + tilingKCount C (11 - 6 + 2) (3 - 1)
        - tilingKCount C (11 - 6 + 2 - 1) (3 - 1)
        + tilingKCount C (11 - 6 - 1) (3 - 1)
        + (tilingKCount C (11 - 6 - 1 - 2) (3 - 2)
          - tilingKCount C (11 - 2 * 6 + 2 - 1 - 2) (3 - 3))
    allowedDiffList Q = [2, 4] ∧ maxSep Q = 6 ∧ C.firstTooth = 2 ∧ C.lastTooth = 2 ∧
      (∀ d ∈ Finset.Icc 1 (maxSep Q), d ∈ Q ∨ (2 - 1) + d ∈ Q) ∧
      θ ||| (θ / 2 ^ (2 - 1)) = 2 ^ (maxSep Q) - 1 ∧
      ¬ (∀ d ∈ Finset.Icc 1 (maxSep Q), d ∈ Q ∨ 2 + d ∈ Q) ∧
      θ ||| (θ / 2 ^ 2) ≠ 2 ^ (maxSep Q) - 1 ∧
      (tilingKCount C 11 3 : ℤ) = 1 ∧ printedRhs = 0 ∧
      (tilingKCount C 11 3 : ℤ) ≠ printedRhs := by
  intro Q C θ printedRhs
  have hQ : Q.Nonempty := by decide
  have hpos : ∀ x ∈ Q, 1 ≤ x := by decide
  have hp : allowedDiffList Q = [2, 4] :=
    allowedDiffList_eq_of_toFinset_of_sorted (by decide) (by decide)
  have hmax : maxSep Q = 6 := by decide
  have hlen : C.length = 7 := by rw [length_combOfSet hQ hpos, hmax]
  have hfirst : C.firstTooth = 2 := by rw [firstTooth_combOfSet hQ hpos]; decide
  have hlast : C.lastTooth = 2 := by
    rw [lastTooth_combOfSet hQ hpos]; decide
  have hbit_printed_set : ∀ d ∈ Finset.Icc 1 (maxSep Q), d ∈ Q ∨ (2 - 1) + d ∈ Q := by decide
  have hbit_printed_nat : θ ||| (θ / 2 ^ (2 - 1)) = 2 ^ (maxSep Q) - 1 := by decide
  have hbit_repaired_set : ¬ ∀ d ∈ Finset.Icc 1 (maxSep Q), d ∈ Q ∨ 2 + d ∈ Q := by decide
  have hbit_repaired_nat : θ ||| (θ / 2 ^ 2) ≠ 2 ^ (maxSep Q) - 1 := by decide
  have hk_lhs : tilingKCount C 11 3 = 1 :=
    (tilingKCount_of_add_maxSep hQ hpos 11 3 5 3 (by rw [hmax]; norm_num) (by norm_num)).trans
      (by rw [sepFreeKSubsets_def]; decide)
  have hk_10_3 : tilingKCount C 10 3 = 0 :=
    (tilingKCount_of_add_maxSep hQ hpos 10 3 4 3 (by rw [hmax]; norm_num) (by norm_num)).trans
      (by rw [sepFreeKSubsets_def]; decide)
  have hk_7_2 : tilingKCount C 7 2 = 0 :=
    (tilingKCount_of_add_maxSep hQ hpos 7 2 1 2 (by rw [hmax]; norm_num) (by norm_num)).trans
      (by rw [sepFreeKSubsets_def]; decide)
  have hk_6_2 : tilingKCount C 6 2 = 0 :=
    (tilingKCount_of_add_maxSep hQ hpos 6 2 0 2 (by rw [hmax]; norm_num) (by norm_num)).trans
      (by rw [sepFreeKSubsets_def]; decide)
  have hk_4_2 : tilingKCount C 4 2 = 0 :=
    tilingKCount_eq_zero_of_lt_length (n := 4) (k := 2) (by rw [hlen]; omega) (by omega)
  have hk_2_1 : tilingKCount C 2 1 = 0 :=
    tilingKCount_eq_zero_of_lt_length (n := 2) (k := 1) (by rw [hlen]; omega) (by omega)
  have hk_neg : tilingKCount C (-2) 0 = 0 :=
    tilingKCount_of_neg_left (by omega)
  have hrhs : printedRhs = 0 := by
    dsimp [printedRhs]
    rw [hk_10_3, hk_7_2, hk_6_2, hk_4_2, hk_2_1, hk_neg]
    norm_num
  have hlhsZ : (tilingKCount C 11 3 : ℤ) = 1 := by exact_mod_cast hk_lhs
  refine ⟨hp, hmax, hfirst, hlast, hbit_printed_set, hbit_printed_nat, hbit_repaired_set,
    hbit_repaired_nat, hlhsZ, hrhs, by omega⟩

/-- False negative for Theorem 6 (`T:min1arc`): `Q = {2, 4, 5}` (Class (i) of Theorem 6)
fails the printed `⌊θ / 2 ^ (p_1 - 1)⌋` condition (`p_1 = 1`) while satisfying the repaired
`⌊θ / 2 ^ p_1⌋` condition. -/
theorem theorem_min1arc_false_negative :
    let Q : Finset ℕ := {2, 4, 5}
    let C := combOfSet Q (by decide) (by decide)
    let θ : ℕ := ∑ j ∈ Q, 2 ^ (j - 1)
    allowedDiffList Q = [1, 3] ∧ maxSep Q = 5 ∧ C.lastTooth = 2 ∧
      maxSep Q = 2 * C.lastTooth + 1 ∧
      ¬ (∀ d ∈ Finset.Icc 1 (maxSep Q), d ∈ Q ∨ (1 - 1) + d ∈ Q) ∧
      θ ||| (θ / 2 ^ (1 - 1)) ≠ 2 ^ (maxSep Q) - 1 ∧
      (∀ d ∈ Finset.Icc 1 (maxSep Q), d ∈ Q ∨ 1 + d ∈ Q) ∧
      θ ||| (θ / 2 ^ 1) = 2 ^ (maxSep Q) - 1 := by
  intro Q C θ
  have hQ : Q.Nonempty := by decide
  have hpos : ∀ x ∈ Q, 1 ≤ x := by decide
  have hp : allowedDiffList Q = [1, 3] :=
    allowedDiffList_eq_of_toFinset_of_sorted (by decide) (by decide)
  have hmax : maxSep Q = 5 := by decide
  have hlast : C.lastTooth = 2 := by
    rw [lastTooth_combOfSet hQ hpos]; decide
  refine ⟨hp, hmax, hlast, by omega, by decide, by decide, by decide, by decide⟩

end Erratum4

/-! ### Erratum 5: Theorem 8 `2l + 1`, `3l + 1` vs `q + 1`, `q + l + 1` (`Comb_R1.tex:894-912`) -/

section Erratum5

/-- Counterexample to Theorem 8 (`T:p2`) with `2l + 1` and `3l + 1` in place of `q + 1` and
`q + l + 1`: `Q = {1, 3, 4, 6}` satisfies case `(ii)` (`l = 2`, `r = 1`, `a = 2`, `p = [2, 5]`,
`q = 6 ≥ 2l`, `q ≠ 2l + r`), yet at `(n, k) = (5, 1)`, `tilingKCount C 5 1 = 0` whereas the
printed `2l + 1` RHS evaluates to `1` (and the repaired `q + 1`, `q + l + 1` RHS evaluates to
`0`). -/
theorem theorem_p2_counterexample :
    let Q : Finset ℕ := {1, 3, 4, 6}
    let C := combOfSet Q (by decide) (by decide)
    let printedRhs : ℤ :=
      (if (5 : ℤ) = 0 ∧ (1 : ℤ) = 0 then (1 : ℤ) else 0)
        + tilingKCount C (5 - 1) 1
        + tilingKCount C (5 - 2 * 2 - 1) (1 - 1)
        + tilingKCount C (5 - 3 * 2 - 1) (1 - 2)
        + (tilingKCount C (5 - 5) (1 - 1)
          - tilingKCount C (5 - 5 - 1) (1 - 1)
          + tilingKCount C (5 - 2 - 5) (1 - 2)
          - tilingKCount C (5 - 2 - 5 - 1) (1 - 2)
          - (if (5 : ℤ) = 5 ∧ (1 : ℤ) = 1 then 1 else 0)
          - (if (5 : ℤ) = 2 + 5 ∧ (1 : ℤ) = 2 then 1 else 0))
    let repairedRhs : ℤ :=
      (if (5 : ℤ) = 0 ∧ (1 : ℤ) = 0 then (1 : ℤ) else 0)
        + tilingKCount C (5 - 1) 1
        + tilingKCount C (5 - 6 - 1) (1 - 1)
        + tilingKCount C (5 - 6 - 2 - 1) (1 - 2)
        + (tilingKCount C (5 - 5) (1 - 1)
          - tilingKCount C (5 - 5 - 1) (1 - 1)
          + tilingKCount C (5 - 2 - 5) (1 - 2)
          - tilingKCount C (5 - 2 - 5 - 1) (1 - 2)
          - (if (5 : ℤ) = 5 ∧ (1 : ℤ) = 1 then 1 else 0)
          - (if (5 : ℤ) = 2 + 5 ∧ (1 : ℤ) = 2 then 1 else 0))
    allowedDiffList Q = [2, 5] ∧ C.firstTooth = 2 ∧ C.lastTooth = 1 ∧ maxSep Q = 6 ∧
      C.lastTooth < C.firstTooth ∧ 2 * C.firstTooth ≤ maxSep Q ∧
      maxSep Q ≠ 2 * C.firstTooth + C.lastTooth ∧
      (tilingKCount C 5 1 : ℤ) = 0 ∧ printedRhs = 1 ∧
      repairedRhs = (tilingKCount C 5 1 : ℤ) ∧
      (tilingKCount C 5 1 : ℤ) ≠ printedRhs := by
  intro Q C printedRhs repairedRhs
  have hQ : Q.Nonempty := by decide
  have hpos : ∀ x ∈ Q, 1 ≤ x := by decide
  have hp : allowedDiffList Q = [2, 5] :=
    allowedDiffList_eq_of_toFinset_of_sorted (by decide) (by decide)
  have hfirst : C.firstTooth = 2 := by rw [firstTooth_combOfSet hQ hpos]; decide
  have hlast : C.lastTooth = 1 := by rw [lastTooth_combOfSet hQ hpos]; decide
  have hmax : maxSep Q = 6 := by decide
  have hlen : C.length = 7 := by rw [length_combOfSet hQ hpos, hmax]
  have hk_5_1 : tilingKCount C 5 1 = 0 :=
    tilingKCount_eq_zero_of_lt_length (n := 5) (k := 1) (by rw [hlen]; omega) (by omega)
  have hk_4_1 : tilingKCount C 4 1 = 0 :=
    tilingKCount_eq_zero_of_lt_length (n := 4) (k := 1) (by rw [hlen]; omega) (by omega)
  have hk_0_0 : tilingKCount C 0 0 = 1 := tilingKCount_zero_right C (by norm_num)
  have hk_m2_m1 : tilingKCount C (-2) (-1) = 0 := tilingKCount_of_neg_left (by omega)
  have hk_m1_0 : tilingKCount C (-1) 0 = 0 := tilingKCount_of_neg_left (by omega)
  have hk_m3_m1 : tilingKCount C (-3) (-1) = 0 := tilingKCount_of_neg_left (by omega)
  have hr_m2_0 : tilingKCount C (-2) 0 = 0 := tilingKCount_of_neg_left (by omega)
  have hr_m4_m1 : tilingKCount C (-4) (-1) = 0 := tilingKCount_of_neg_left (by omega)
  have hlhsZ : (tilingKCount C 5 1 : ℤ) = 0 := by exact_mod_cast hk_5_1
  have hpr : printedRhs = 1 := by
    dsimp [printedRhs]
    rw [hk_4_1, hk_0_0, hk_m2_m1, hk_m1_0, hk_m3_m1]
    norm_num
  have hrep : repairedRhs = (tilingKCount C 5 1 : ℤ) := by
    dsimp [repairedRhs]
    rw [hk_4_1, hr_m2_0, hr_m4_m1, hk_0_0, hk_m1_0, hk_m2_m1, hk_m3_m1, hlhsZ]
    norm_num
  refine ⟨hp, hfirst, hlast, hmax, by omega, by omega, by omega, hlhsZ, hpr, hrep, by omega⟩

end Erratum5

end Papers.arxiv_2210_08167
