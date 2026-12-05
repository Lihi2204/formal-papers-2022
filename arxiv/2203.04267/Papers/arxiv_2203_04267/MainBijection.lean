module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Konan, "A Bijective Proof of a
   Generalization of the Non-Negative Crank-Odd Mex Identity", arXiv:2203.04267,
   https://arxiv.org/abs/2203.04267, DOI: https://doi.org/10.37236/11472. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_04267.StepBijection

import PaperLib.Combinatorics.Young.RowLens

/-!
# Finite Termination and the Main Bijection `Φ_j / Ψ_j`

This module formalizes finite termination of the step maps `φ_j` and `ψ_j`, the inverse
bijections `Φ_j` and `Ψ_j` between odd-`j`-mex partitions `ℳ_j` and Frobenius-avoiding
partitions `ℱ_j`, and the empty-diagram and concrete partition orbit evaluations for Isaac Konan,
*A Bijective Proof of a Generalization of the Non-Negative Crank-Odd Mex Identity*
(`arXiv:2203.04267`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `prop_phifinite_base`, `prop_phifinite_part1`, `phiStep_eq_self_iff_of_active`,
  `prop_phifinite_part2`, `exists_unique_min_phiStep_stopping`, `phiIterCount`, `phiPairMap`,
  `phiIterCount_eq_sum_levels`: fixed-point characterization, `u`-step escape, finite
  termination, level-sum formula, and forward map `Φ_j`.
- `prop_psifinite_base`, `prop_psifinite_part1`, `psiStep_eq_self_iff_of_active`,
  `prop_psifinite_part2a`, `prop_psifinite_part2b`, `exists_unique_min_psiStep_stopping`,
  `psiIterCount`, `psiPairMap`: fixed-point characterization, `u`- and `v`-step escape, finite
  termination, and backward map `Ψ_j`.
- `phiPairEquiv`, `phiDiagramEquiv`, `phiPartEquiv`, `phiPartHasPartEquiv`, `thm_mainbis`:
  mutual invertibility of `Φ_j` and `Ψ_j`, conservation laws, graded partition equivalences, and
  equinumerosity `|ℳ_j(n)| = |ℱ_j(n)|`.
- `phiStep_iter_bot_of_le_one`, `phiPairMap_bot_of_le_one`, `ex_bot_counterexample`,
  `ex_main_j0`, `ex_main_j1`, `ex_main_j3`, `ex_main_j5`, `ex_main_decomp_all`:
  empty-diagram evaluations and explicit orbits on `(11, 8, 7, 7, 5, 5, 4, 3, 2, 2)`.

## Source correspondence

Source file: `main.tex` (lines 198–200, 271–337, 356–361,
445–582):
-  (lines 198–200): `thm_mainbis`.
- Lines 271–278 &  (lines 280–337, 360–361): `phiIterCount`, `phiPairMap`,
  `phiStep_iter_bot_of_le_one`, `phiPairMap_bot_of_le_one`, `ex_bot_counterexample`,
  `ex_main_j0`, `ex_main_j1`, `ex_main_j3`, `ex_main_j5`, `ex_main_decomp_all`.
- Lines 356–358: `psiIterCount`, `psiPairMap`.
-  (lines 445–496): `prop_phifinite_base`, `prop_phifinite_part1`,
  `phiStep_eq_self_iff_of_active`, `prop_phifinite_part2`,
  `exists_unique_min_phiStep_stopping`, `phiIterCount_eq_sum_levels`.
-  (lines 498–573): `prop_psifinite_base`, `prop_psifinite_part1`,
  `psiStep_eq_self_iff_of_active`, `prop_psifinite_part2a`, `prop_psifinite_part2b`,
  `exists_unique_min_psiStep_stopping`.
- Section 4.4 (lines 576–582): `psiPairMap_phiPairMap`, `phiPairMap_psiPairMap`, `phiPairEquiv`,
  `phiDiagramEquiv`, `phiPartEquiv`, `phiPartHasPartEquiv`, `card_isOddMexPart_and_hasPart_eq`.

## Formalization Notes

In the unnumbered example preceding  (`main.tex`, lines 274–278), the paper
states `φ_j^u((Δ_{j, 2k}, ∅)) = (Δ_{j, 2k - 2u}, Δ_{j + 2k - 2u, 2u})` for `0 ≤ u ≤ k` and
`Φ_j((Δ_{j, 2k}, ∅)) = (Δ_{j, 0}, Δ_{j, 2k})`. Since `d_s^{Δ_{s, 2u}} = u` rather than `2u`,
this holds for `u ∈ {0, 1}` and `k ≤ 1` (`phiStep_iter_bot_of_le_one`,
`phiPairMap_bot_of_le_one`), whereas for `j = 0, k = 2`, `φ_0^2((Δ_{0, 4}, ∅)) =
(Δ_{0, 0}, (3, 3, 3, 1)) ≠ (Δ_{0, 0}, Δ_{0, 4})` and `Φ_0((Δ_{0, 4}, ∅)) =
φ_0^3((Δ_{0, 4}, ∅)) = (Δ_{0, 0}, (4, 4, 1, 1)) ≠ (Δ_{0, 0}, Δ_{0, 4})`
(`ex_bot_counterexample`).
-/

public section

namespace Papers.arxiv_2203_04267

open YoungDiagram Nat.Partition
open scoped BigOperators Finset

/-! ### Multi-Step Conservation Helpers -/

private theorem pairWeight_phiStep_iter (j n : ℕ) (p : ℕ × YoungDiagram) :
    pairWeight j ((phiStep j)^[n] p) = pairWeight j p := by
  induction n generalizing p with | zero => rfl | succ _ ih =>
    rw [Function.iterate_succ_apply, ih, pairWeight_phiStep]
private theorem pairLen_phiStep_iter (j n : ℕ) (p : ℕ × YoungDiagram) :
    pairLen ((phiStep j)^[n] p) = pairLen p := by
  induction n generalizing p with | zero => rfl | succ _ ih =>
    rw [Function.iterate_succ_apply, ih, pairLen_phiStep]
private theorem rowMult_phiStep_iter_of_le (j n : ℕ) (p : ℕ × YoungDiagram) {r : ℕ} (hr : r ≤ j) :
    ((phiStep j)^[n] p).2.rowMult r = p.2.rowMult r := by
  induction n generalizing p with | zero => rfl | succ _ ih =>
    rw [Function.iterate_succ_apply, ih, rowMult_phiStep_of_le j p hr]
private theorem pairWeight_psiStep_iter (j n : ℕ) (p : ℕ × YoungDiagram) :
    pairWeight j ((psiStep j)^[n] p) = pairWeight j p := by
  induction n generalizing p with | zero => rfl | succ _ ih =>
    rw [Function.iterate_succ_apply, ih, pairWeight_psiStep]
private theorem pairLen_psiStep_iter (j n : ℕ) (p : ℕ × YoungDiagram) :
    pairLen ((psiStep j)^[n] p) = pairLen p := by
  induction n generalizing p with | zero => rfl | succ _ ih =>
    rw [Function.iterate_succ_apply, ih, pairLen_psiStep]
private theorem rowMult_psiStep_iter_of_le (j n : ℕ) (p : ℕ × YoungDiagram) {r : ℕ} (hr : r ≤ j) :
    ((psiStep j)^[n] p).2.rowMult r = p.2.rowMult r := by
  induction n generalizing p with | zero => rfl | succ _ ih =>
    rw [Function.iterate_succ_apply, ih, rowMult_psiStep_of_le j p hr]

/-! ### Finite Escape and Termination of `phiStep` -/

/-- Critical-row identity and top-row lower bound when `¬ la.AvoidsFrobeniusTop (j + 2 * k)`. -/
theorem prop_phifinite_base (j k : ℕ) {la : YoungDiagram}
    (hla : ¬ la.AvoidsFrobeniusTop (j + 2 * k)) :
    la.rowLen (la.frobeniusCritIdx (j + 2 * k) - 1) =
        la.frobeniusCritIdx (j + 2 * k) + j + 2 * k ∧ 1 + j + 2 * k ≤ la.rowLen 0 := by
  obtain ⟨hd_pos, hd_eq⟩ := (not_avoidsFrobeniusTop_iff la (j + 2 * k)).mp hla
  have := la.rowLen_anti 0 (la.frobeniusCritIdx (j + 2 * k) - 1) (Nat.zero_le _); omega

/-- Fixed-point behavior when `¬ la.AvoidsFrobeniusTop (j + 2 * k)` and
`la.rowLen 0 = 1 + j + 2 * k`. -/
theorem prop_phifinite_part1 (j k : ℕ) {la : YoungDiagram}
    (hla : ¬ la.AvoidsFrobeniusTop (j + 2 * k)) (h0 : la.rowLen 0 = 1 + j + 2 * k) :
    la.frobeniusCritIdx (j + 2 * k) = 1 ∧ phiStep j (k, la) = (k, la) := by
  obtain ⟨hd_pos, hd_eq⟩ := (not_avoidsFrobeniusTop_iff la (j + 2 * k)).mp hla
  have := la.rowLen_anti 0 (la.frobeniusCritIdx (j + 2 * k) - 1) (Nat.zero_le _)
  have hd1 : la.frobeniusCritIdx (j + 2 * k) = 1 := by omega
  refine ⟨hd1, Prod.ext (by rw [phiStep_of_not_avoidsFrobeniusTop j k hla])
    (rowLen_injective (funext fun i ↦ ?_))⟩
  rw [rowLen_phiStep_case1 j k hla i, hd1]
  have hrow_eq : ∀ u < la.colLen (j + 2 * k), la.rowLen u = 1 + j + 2 * k := fun u hu ↦ by
    have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hu)
    have := la.rowLen_anti 0 u (Nat.zero_le _); omega
  have := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega : j + 2 * k < la.rowLen 0))
  split_ifs with _ _ h3
  · omega
  · rw [hrow_eq (i + 1) (by omega), hrow_eq i (by omega)]
  · subst h3; exact (hrow_eq _ (by omega)).symm
  · rfl

/-- Characterization of active fixed points of `phiStep j`. -/
theorem phiStep_eq_self_iff_of_active (j : ℕ) {p : ℕ × YoungDiagram}
    (hp : ¬ (p.1 = 0 ∧ p.2.AvoidsFrobeniusTop j)) :
    phiStep j p = p ↔
      ¬ p.2.AvoidsFrobeniusTop (j + 2 * p.1) ∧ p.2.rowLen 0 = 1 + j + 2 * p.1 := by
  rcases p with ⟨k, la⟩; dsimp only
  refine ⟨fun hfix ↦ ?_, fun ⟨hla, h0⟩ ↦ (prop_phifinite_part1 j k hla h0).2⟩
  by_cases hla : ¬ la.AvoidsFrobeniusTop (j + 2 * k)
  · obtain ⟨hd_eq, _⟩ := prop_phifinite_base j k hla
    obtain ⟨hd_pos, _⟩ := (not_avoidsFrobeniusTop_iff la (j + 2 * k)).mp hla
    refine ⟨hla, Decidable.byContradiction fun hne ↦ ?_⟩
    have hd2 : 2 ≤ la.frobeniusCritIdx (j + 2 * k) := by
      by_contra! hlt; rw [show la.frobeniusCritIdx (j + 2 * k) = 1 by omega, Nat.sub_self] at hd_eq
      omega
    have hr0 := congrArg (fun q : ℕ × YoungDiagram ↦ q.2.rowLen 0) hfix; dsimp only at hr0
    rw [rowLen_phiStep_case1 j k hla 0, ite_eq_left_iff.mpr fun h ↦ by omega] at hr0; omega
  · push Not at hla; rcases k with _ | k
    · exact absurd ⟨rfl, by simpa using hla⟩ hp
    · have hfst := congrArg Prod.fst hfix
      rw [phiStep_of_pos_of_avoidsFrobeniusTop j (Nat.succ_pos k) hla] at hfst
      dsimp only at hfst; omega

private def phiCritMult (s : ℕ) (la : YoungDiagram) : ℕ :=
  #{i ∈ Finset.Ico (la.frobeniusCritIdx s - 1) (la.colLen 0) |
    la.rowLen i = la.frobeniusCritIdx s + s}

private theorem phiCritMult_pos_and_crit_ge_two {s : ℕ} {la : YoungDiagram}
    (hla : ¬ la.AvoidsFrobeniusTop s) (hgt : 1 + s < la.rowLen 0) :
    2 ≤ la.frobeniusCritIdx s ∧ 1 ≤ phiCritMult s la ∧
      (2 + s) * (phiCritMult s la + 1) ≤ la.card := by
  obtain ⟨hd_pos, hd_eq⟩ := (not_avoidsFrobeniusTop_iff la s).mp hla
  have hd_le := frobeniusCritIdx_le_colLen_zero la s
  have hd2 : 2 ≤ la.frobeniusCritIdx s := by
    by_contra! hlt; rw [show la.frobeniusCritIdx s = 1 by omega, Nat.sub_self] at hd_eq; omega
  set S := (Finset.Ico (la.frobeniusCritIdx s - 1) (la.colLen 0)).filter
    fun i ↦ la.rowLen i = la.frobeniusCritIdx s + s
  have hmem : la.frobeniusCritIdx s - 1 ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, hd_eq⟩
  have hnot : la.frobeniusCritIdx s - 2 ∉ S := fun hm ↦ by
    have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1; omega
  have hsum : (2 + s) * (S.card + 1) ≤ la.card := by
    calc (2 + s) * (S.card + 1)
        = ∑ _x ∈ insert (la.frobeniusCritIdx s - 2) S, (2 + s) := by
          rw [Finset.sum_const, Finset.card_insert_of_notMem hnot, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ insert (la.frobeniusCritIdx s - 2) S, la.rowLen x := Finset.sum_le_sum fun x hx ↦
          (Finset.mem_insert.mp hx).elim
            (fun h ↦ by
              subst h
              have := la.rowLen_anti (la.frobeniusCritIdx s - 2) (la.frobeniusCritIdx s - 1)
                (by omega)
              omega)
            (fun h ↦ by have := (Finset.mem_filter.mp h).2; omega)
      _ ≤ ∑ x ∈ Finset.range (la.colLen 0), la.rowLen x := Finset.sum_le_sum_of_subset fun y hy ↦
          (Finset.mem_insert.mp hy).elim (fun h ↦ Finset.mem_range.mpr (by omega))
            fun hS ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp hS).1).2
      _ = la.card := (card_eq_sum_range_rowLen la le_rfl).symm
  exact ⟨hd2, Finset.card_pos.mpr ⟨_, hmem⟩, hsum⟩

private theorem phiCritMult_case1_step {s : ℕ} {la : YoungDiagram}
    (hla : ¬ la.AvoidsFrobeniusTop s) (hgt : 1 + s < la.rowLen 0) :
    (phiCritMult s la = 1 → (phiCase1Diag s la).AvoidsFrobeniusTop s) ∧
      (2 ≤ phiCritMult s la → ¬ (phiCase1Diag s la).AvoidsFrobeniusTop s ∧
        1 + s < (phiCase1Diag s la).rowLen 0 ∧
        (phiCase1Diag s la).frobeniusCritIdx s = la.frobeniusCritIdx s ∧
        phiCritMult s (phiCase1Diag s la) = phiCritMult s la - 1) := by
  obtain ⟨hd2, _, _⟩ := phiCritMult_pos_and_crit_ge_two hla hgt
  obtain ⟨hd_pos, hd_eq⟩ := (not_avoidsFrobeniusTop_iff la s).mp hla
  have hd_le := frobeniusCritIdx_le_colLen_zero la s
  have hup := (frobeniusCritIdx_bounds la s).2
  set d := la.frobeniusCritIdx s; set μ := phiCase1Diag s la
  have hd_col := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega : s < la.rowLen (d - 1)))
  have hcol0 : μ.colLen 0 = la.colLen 0 := by
    have hlen := pairLen_phiStep s (0, la)
    rw [phiStep_of_not_avoidsFrobeniusTop s 0 (by simpa using hla)] at hlen
    simpa [pairLen_mk, μ] using hlen
  have hshift : ∀ i, d - 1 ≤ i → (μ.rowLen i = d + s ↔ la.rowLen (i + 1) = d + s) := fun i hi ↦ by
    rw [rowLen_phiCase1Diag hla i, ite_eq_right_iff.mpr fun h ↦ by omega]
    refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
    · by_cases hlt : i < la.colLen s - 1
      · rwa [ite_eq_left_iff.mpr fun h ↦ absurd hlt h] at hr
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt] at hr; split_ifs at hr <;> try omega
        have : la.rowLen i ≤ s := by
          by_contra! hg; have := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hg); omega
        omega
    · have := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega : s < la.rowLen (i + 1)))
      rw [ite_eq_left_iff.mpr fun h ↦ by omega]; exact hr
  refine ⟨fun hu1 ↦ ?_, fun hu2 ↦ ?_⟩
  · have hrd_lt : la.rowLen d < d + s := by
      by_contra! hge
      have hd_lt0 := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega : 0 < la.rowLen d))
      have hcard : 1 < phiCritMult s la := Finset.one_lt_card.mpr
        ⟨d - 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, hd_eq⟩,
         d, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hd_lt0⟩, by omega⟩, by omega⟩
      omega
    have hμ_dm1 : μ.rowLen (d - 1) < d + s := by
      rw [rowLen_phiCase1Diag hla, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _),
        show d - 1 + 1 = d by omega]; split_ifs <;> omega
    have hμ_dm2 : d + s + 1 ≤ μ.rowLen (d - 2) := by
      rw [rowLen_phiCase1Diag hla, ite_eq_left_iff.mpr fun h ↦ by omega]
      have := la.rowLen_anti (d - 2) (d - 1) (by omega); omega
    have hle : μ.frobeniusCritIdx s ≤ d - 1 := by
      by_contra! hlt; have := lt_frobeniusCritIdx_iff_le_rowLen.mp hlt; omega
    have := lt_frobeniusCritIdx_iff_le_rowLen.mpr (by omega : d - 2 + 1 + s ≤ μ.rowLen (d - 2))
    rw [avoidsFrobeniusTop_iff_strict, show μ.frobeniusCritIdx s = d - 1 by omega]
    intro _; rw [show d - 1 - 1 = d - 2 by omega]; omega
  · have hrd_eq : la.rowLen d = d + s := by
      by_contra hne
      have hsub : (Finset.Ico (d - 1) (la.colLen 0)).filter
          (fun i ↦ la.rowLen i = d + s) ⊆ {d - 1} := fun i hi ↦ by
        rw [Finset.mem_filter, Finset.mem_Ico] at hi; rw [Finset.mem_singleton]
        by_contra hne'; have := la.rowLen_anti d i (by omega); omega
      have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
      change 2 ≤ #((Finset.Ico (d - 1) (la.colLen 0)).filter fun i ↦ la.rowLen i = d + s) at hu2
      omega
    have hμ_dm1 := (hshift (d - 1) le_rfl).mpr (by rwa [Nat.sub_add_cancel hd_pos])
    have hμ_d : μ.rowLen d < d + 1 + s := by
      rw [rowLen_phiCase1Diag hla, ite_eq_right_iff.mpr fun h ↦ by omega]; split_ifs
      · have := la.rowLen_anti d (d + 1) (Nat.le_succ _); omega
      · omega
      · omega
    have hcrit_eq : μ.frobeniusCritIdx s = d := le_antisymm
      (by by_contra! hlt; have := lt_frobeniusCritIdx_iff_le_rowLen.mp hlt; omega)
      (by have := lt_frobeniusCritIdx_iff_le_rowLen.mpr
            (by omega : d - 1 + 1 + s ≤ μ.rowLen (d - 1)); omega)
    refine ⟨(not_avoidsFrobeniusTop_iff _ s).mpr ⟨by omega, by rw [hcrit_eq]; exact hμ_dm1⟩,
      by rw [rowLen_phiCase1Diag hla 0, ite_eq_left_iff.mpr fun h ↦ by omega]; omega, hcrit_eq, ?_⟩
    dsimp only [phiCritMult]; rw [hcrit_eq, hcol0]
    set S := (Finset.Ico (d - 1) (la.colLen 0)).filter fun i ↦ la.rowLen i = d + s
    have hm0 : d - 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, hd_eq⟩
    rw [← Finset.card_erase_of_mem hm0]
    refine Finset.card_bij (fun i _ ↦ i + 1) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ by omega)
      fun m hm ↦ ?_
    · simp only [Finset.mem_filter, Finset.mem_Ico] at hi
      have := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr
        (by have := (hshift i hi.1.1).mp hi.2; omega : 0 < la.rowLen (i + 1)))
      exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨by omega, this⟩, (hshift i hi.1.1).mp hi.2⟩⟩
    · simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_Ico] at hm
      exact ⟨m - 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
        (hshift (m - 1) (by omega)).mpr (by rw [Nat.sub_add_cancel (by omega)]; exact hm.2.2)⟩,
        by omega⟩

/-- Finite `u`-step escape of `phiStep j` from `{k} × ℱ̄_{j + 2k}` to `{k} × ℱ_{j + 2k}`. -/
theorem prop_phifinite_part2 (j k : ℕ) {la : YoungDiagram}
    (hla : ¬ la.AvoidsFrobeniusTop (j + 2 * k)) (hgt : 1 + j + 2 * k < la.rowLen 0) :
    let d := la.frobeniusCritIdx (j + 2 * k)
    let u := #{i ∈ Finset.Ico (d - 1) (la.colLen 0) | la.rowLen i = d + j + 2 * k}
    2 ≤ d ∧ 1 ≤ u ∧
      (∀ w < u, ((phiStep j)^[w] (k, la)).1 = k ∧
        ¬ ((phiStep j)^[w] (k, la)).2.AvoidsFrobeniusTop (j + 2 * k)) ∧
      ((phiStep j)^[u] (k, la)).1 = k ∧
        ((phiStep j)^[u] (k, la)).2.AvoidsFrobeniusTop (j + 2 * k) := by
  have hgt' : 1 + (j + 2 * k) < la.rowLen 0 := by omega
  obtain ⟨hd2, hu_pos, _⟩ := phiCritMult_pos_and_crit_ge_two hla hgt'
  have hmain : ∀ n : ℕ, ∀ γ : YoungDiagram, ¬ γ.AvoidsFrobeniusTop (j + 2 * k) →
      1 + (j + 2 * k) < γ.rowLen 0 → phiCritMult (j + 2 * k) γ = n → 1 ≤ n →
      (∀ w < n, ((phiStep j)^[w] (k, γ)).1 = k ∧
        ¬ ((phiStep j)^[w] (k, γ)).2.AvoidsFrobeniusTop (j + 2 * k)) ∧
      ((phiStep j)^[n] (k, γ)).1 = k ∧
        ((phiStep j)^[n] (k, γ)).2.AvoidsFrobeniusTop (j + 2 * k) := by
    intro n; induction n with
    | zero => intro _ _ _ _ h; omega
    | succ m ih =>
      intro γ hγ hγ0 _ _; obtain ⟨h1, h2⟩ := phiCritMult_case1_step hγ hγ0
      have hstep := phiStep_of_not_avoidsFrobeniusTop j k hγ
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · refine ⟨fun w hw ↦ ?_, by rw [Function.iterate_one, hstep]; exact ⟨rfl, h1 (by omega)⟩⟩
        rw [show w = 0 by omega]; exact ⟨rfl, hγ⟩
      · obtain ⟨hnot_μ, hμ0, _, _⟩ := h2 (by omega)
        obtain ⟨ih_lt, ih_eq⟩ := ih _ hnot_μ hμ0 (by omega) hm_pos
        refine ⟨fun w hw ↦ ?_, by rw [Function.iterate_succ_apply, hstep]; exact ih_eq⟩
        cases w with
        | zero => exact ⟨rfl, hγ⟩
        | succ w => rw [Function.iterate_succ_apply, hstep]; exact ih_lt w (by omega)
  obtain ⟨hlt, heq⟩ := hmain (phiCritMult (j + 2 * k) la) la hla hgt' rfl hu_pos
  have hu_eq : #{i ∈ Finset.Ico (la.frobeniusCritIdx (j + 2 * k) - 1) (la.colLen 0) |
      la.rowLen i = la.frobeniusCritIdx (j + 2 * k) + j + 2 * k} = phiCritMult (j + 2 * k) la := by
    simp only [phiCritMult, Nat.add_assoc]
  dsimp only; rw [hu_eq]; exact ⟨hd2, hu_pos, hlt, heq⟩

private theorem not_active_fixed_phiStep_iter (j k : ℕ) {la : YoungDiagram}
    (hnot : ¬ hasPartDiagram la (1 + j + 2 * k)) (n : ℕ) :
    ¬ (¬ (((phiStep j)^[n] (k, la)).1 = 0 ∧ ((phiStep j)^[n] (k, la)).2.AvoidsFrobeniusTop j) ∧
        phiStep j ((phiStep j)^[n] (k, la)) = (phiStep j)^[n] (k, la)) := by
  induction n with
  | zero =>
    rintro ⟨hp_act, hfix⟩; have hpart := hasPartDiagram_phiStep_active j (p := (k, la)) hp_act
    dsimp only [Function.iterate_zero, id_eq] at hfix; rw [hfix] at hpart; exact hnot hpart
  | succ m ih =>
    rw [Function.iterate_succ_apply']; set q := (phiStep j)^[m] (k, la); rintro ⟨hp_act, hfix⟩
    have hq_act : ¬ (q.1 = 0 ∧ q.2.AvoidsFrobeniusTop j) := fun hstop ↦ by
      rw [phiStep_of_stopping j hstop] at hp_act; exact hp_act hstop
    have h1 := psiStep_phiStep_of_active j hq_act; have h2 := psiStep_phiStep_of_active j hp_act
    rw [hfix] at h2; exact ih ⟨hq_act, (h1.symm.trans h2).symm⟩

private theorem phiStep_stage (j l : ℕ) (ν : YoungDiagram)
    (hnf0 : ¬ (¬ (l = 0 ∧ ν.AvoidsFrobeniusTop j) ∧ phiStep j (l, ν) = (l, ν))) :
    ∃ ul : ℕ, (2 + j + 2 * l) * ul ≤ pairWeight j (l, ν) ∧
      (ul = 0 ∨ (2 + j + 2 * l) * (ul + 1) ≤ pairWeight j (l, ν)) ∧
      (∀ w < ul, ((phiStep j)^[w] (l, ν)).1 = l ∧
        ¬ ((phiStep j)^[w] (l, ν)).2.AvoidsFrobeniusTop (j + 2 * l)) ∧
      ((phiStep j)^[ul] (l, ν)).1 = l ∧
      ((phiStep j)^[ul] (l, ν)).2.AvoidsFrobeniusTop (j + 2 * l) := by
  by_cases hν : ν.AvoidsFrobeniusTop (j + 2 * l)
  · exact ⟨0, by simp, Or.inl rfl, fun _ hw ↦ by omega, rfl, hν⟩
  · have hgt : 1 + j + 2 * l < ν.rowLen 0 := by
      obtain ⟨_, hle⟩ := prop_phifinite_base j l hν; by_contra! hle'
      exact hnf0 ⟨fun ⟨h0, hj⟩ ↦ hν (by subst h0; simpa using hj),
        (prop_phifinite_part1 j l hν (by omega)).2⟩
    obtain ⟨_, _, hcard⟩ := phiCritMult_pos_and_crit_ge_two hν (by omega : 1 + (j + 2 * l) < _)
    obtain ⟨_, _, hlt, heq⟩ := prop_phifinite_part2 j l hν hgt
    set ul := phiCritMult (j + 2 * l) ν
    have hul_eq : #{i ∈ Finset.Ico (ν.frobeniusCritIdx (j + 2 * l) - 1) (ν.colLen 0) |
        ν.rowLen i = ν.frobeniusCritIdx (j + 2 * l) + j + 2 * l} = ul := by
      simp only [ul, phiCritMult, Nat.add_assoc]
    rw [hul_eq] at hlt heq; have hw_le : ν.card ≤ pairWeight j (l, ν) := by simp [pairWeight_mk]
    have hbd2 : (2 + j + 2 * l) * (ul + 1) ≤ pairWeight j (l, ν) := by
      rw [show 2 + j + 2 * l = 2 + (j + 2 * l) by omega]; omega
    exact ⟨ul, (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans hbd2, Or.inr hbd2, hlt, heq⟩

private theorem phiStep_orbit_from_nonfixed (j : ℕ) :
    ∀ (k : ℕ) (ν : YoungDiagram),
      (∀ n : ℕ, ¬ (¬ (((phiStep j)^[n] (k, ν)).1 = 0 ∧
          ((phiStep j)^[n] (k, ν)).2.AvoidsFrobeniusTop j) ∧
        phiStep j ((phiStep j)^[n] (k, ν)) = (phiStep j)^[n] (k, ν))) →
      ∃ u : ℕ → ℕ,
        (∀ l ≤ k, (2 + j + 2 * l) * u l ≤ pairWeight j (k, ν) ∧
          (u l = 0 ∨ (2 + j + 2 * l) * (u l + 1) ≤ pairWeight j (k, ν))) ∧
        (((phiStep j)^[k + ∑ l ∈ Finset.range (k + 1), u l] (k, ν)).1 = 0 ∧
          ((phiStep j)^[k + ∑ l ∈ Finset.range (k + 1), u l] (k, ν)).2.AvoidsFrobeniusTop j) ∧
        ∀ m < k + ∑ l ∈ Finset.range (k + 1), u l,
          ¬ (((phiStep j)^[m] (k, ν)).1 = 0 ∧
            ((phiStep j)^[m] (k, ν)).2.AvoidsFrobeniusTop j) := by
  intro k; induction k with
  | zero =>
    intro ν hnf; obtain ⟨u0, hbd1, hbd2, hlt, heq1, heq2⟩ := phiStep_stage j 0 ν (hnf 0)
    refine ⟨fun _ ↦ u0, fun l hl ↦ ?_, ?_⟩
    · obtain rfl : l = 0 := by omega
      exact ⟨hbd1, hbd2⟩
    · simp only [Finset.range_one, Finset.sum_singleton, zero_add]
      exact ⟨⟨heq1, by simpa using heq2⟩, fun m hm ⟨_, hav⟩ ↦ (hlt m hm).2 (by simpa using hav)⟩
  | succ k ih =>
    intro ν hnf; obtain ⟨uk, hbd1, hbd2, hlt, heq1, heq2⟩ := phiStep_stage j (k + 1) ν (hnf 0)
    set ν1 := ((phiStep j)^[uk] (k + 1, ν)).2
    have hiter_uk : (phiStep j)^[uk] (k + 1, ν) = (k + 1, ν1) := Prod.ext heq1 rfl
    have hav_uk' : ν1.AvoidsFrobeniusTop (j + 2 * k + 2) := by
      simpa [show j + 2 * (k + 1) = j + 2 * k + 2 by omega] using heq2
    set ν2 := phiCase2Diag (j + 2 * k) ν1
    have hiter_succ : (phiStep j)^[uk + 1] (k + 1, ν) = (k, ν2) := by
      rw [Function.iterate_succ_apply', hiter_uk, phiStep_succ_of_avoidsFrobeniusTop j k hav_uk']
    have hpw_eq : pairWeight j (k, ν2) = pairWeight j (k + 1, ν) := by
      rw [← hiter_succ, pairWeight_phiStep_iter]
    obtain ⟨u', hu'_bd, hstop', hmin'⟩ := ih ν2 fun n ↦ by
      have heq_iter : (phiStep j)^[n] (k, ν2) = (phiStep j)^[n + (uk + 1)] (k + 1, ν) := by
        rw [Function.iterate_add_apply, hiter_succ]
      simpa only [heq_iter] using hnf (n + (uk + 1))
    set u : ℕ → ℕ := fun l ↦ if l = k + 1 then uk else u' l
    have hN_eq : k + 1 + ∑ l ∈ Finset.range (k + 1 + 1), u l =
        (k + ∑ l ∈ Finset.range (k + 1), u' l) + (uk + 1) := by
      change k + 1 + ∑ l ∈ Finset.range (k + 2), u l = _; rw [Finset.sum_range_succ]
      have hcongr : ∑ l ∈ Finset.range (k + 1), u l = ∑ l ∈ Finset.range (k + 1), u' l :=
        Finset.sum_congr rfl fun l hl ↦ by
          rw [Finset.mem_range] at hl; dsimp only [u]; rw [ite_eq_right_iff.mpr fun h ↦ by omega]
      rw [hcongr]; dsimp only [u]; simp; omega
    refine ⟨u, fun l hl ↦ ?_, ?_⟩
    · dsimp only [u]; split_ifs with hlk
      · subst hlk; exact ⟨hbd1, hbd2⟩
      · rw [← hpw_eq]; exact hu'_bd l (by omega)
    · rw [hN_eq, Function.iterate_add_apply, hiter_succ]; refine ⟨hstop', fun m hm ↦ ?_⟩
      by_cases hm_le : m ≤ uk
      · rintro ⟨h0, _⟩
        rcases eq_or_lt_of_le hm_le with rfl | hmlt
        · omega
        · have := (hlt m hmlt).1; omega
      · rw [show m = (m - (uk + 1)) + (uk + 1) by omega, Function.iterate_add_apply, hiter_succ]
        exact hmin' (m - (uk + 1)) (by omega)

/-- Unique minimal stopping iterate of `phiStep j` when `¬ hasPartDiagram la (1 + j + 2 * k)`. -/
theorem exists_unique_min_phiStep_stopping (j k : ℕ) {la : YoungDiagram}
    (hnot : ¬ hasPartDiagram la (1 + j + 2 * k)) :
    ∃! N : ℕ,
      (((phiStep j)^[N] (k, la)).1 = 0 ∧ ((phiStep j)^[N] (k, la)).2.AvoidsFrobeniusTop j) ∧
      ∀ m < N, ¬ (((phiStep j)^[m] (k, la)).1 = 0 ∧
        ((phiStep j)^[m] (k, la)).2.AvoidsFrobeniusTop j) := by
  obtain ⟨u, _, hstop, hmin⟩ :=
    phiStep_orbit_from_nonfixed j k la (not_active_fixed_phiStep_iter j k hnot)
  refine ⟨k + ∑ l ∈ Finset.range (k + 1), u l, ⟨hstop, hmin⟩, fun M ⟨hM_stop, hM_min⟩ ↦ ?_⟩
  by_contra hne
  exact (lt_or_gt_of_ne hne).elim (fun hlt ↦ hmin M hlt hM_stop) (fun hgt ↦ hM_min _ hgt hstop)

/-- Existence of a `phiStep j` stopping iterate when `¬ hasPartDiagram la (1 + j + 2 * k)`. -/
theorem exists_phiStep_stopping (j k : ℕ) {la : YoungDiagram}
    (hnot : ¬ hasPartDiagram la (1 + j + 2 * k)) :
    ∃ N : ℕ, ((phiStep j)^[N] (k, la)).1 = 0 ∧
      ((phiStep j)^[N] (k, la)).2.AvoidsFrobeniusTop j :=
  let ⟨N, ⟨hstop, _⟩, _⟩ := exists_unique_min_phiStep_stopping j k hnot; ⟨N, hstop⟩

/-- Minimal `phiStep j` iteration count for `(k, la)` to reach `{0} × ℱ_j`. -/
def phiIterCount (j k : ℕ) (la : YoungDiagram) : ℕ :=
  if h : ¬ hasPartDiagram la (1 + j + 2 * k) then Nat.find (exists_phiStep_stopping j k h) else 0
/-- Definitional unfolding of `phiIterCount`. -/
theorem phiIterCount_def (j k : ℕ) (la : YoungDiagram) :
    phiIterCount j k la =
      if h : ¬ hasPartDiagram la (1 + j + 2 * k) then Nat.find (exists_phiStep_stopping j k h)
      else 0 := by rfl

/-- Forward bijection map `Φ_j` sending `(k, la)` to the stopping diagram in `ℱ_j`. -/
def phiPairMap (j k : ℕ) (la : YoungDiagram) : YoungDiagram :=
  ((phiStep j)^[phiIterCount j k la] (k, la)).2
/-- Definitional unfolding of `phiPairMap`. -/
theorem phiPairMap_def (j k : ℕ) (la : YoungDiagram) :
    phiPairMap j k la = ((phiStep j)^[phiIterCount j k la] (k, la)).2 := by rfl

/-- Stopping-state characterization of `phiIterCount` and `phiPairMap`. -/
theorem phiIterCount_spec (j k : ℕ) {la : YoungDiagram}
    (hnot : ¬ hasPartDiagram la (1 + j + 2 * k)) :
    (phiStep j)^[phiIterCount j k la] (k, la) = (0, phiPairMap j k la) ∧
      (phiPairMap j k la).AvoidsFrobeniusTop j ∧
      ∀ m < phiIterCount j k la,
        ¬ (((phiStep j)^[m] (k, la)).1 = 0 ∧
          ((phiStep j)^[m] (k, la)).2.AvoidsFrobeniusTop j) := by
  have hfind_eq : phiIterCount j k la = Nat.find (exists_phiStep_stopping j k hnot) := by
    rw [phiIterCount_def]; split_ifs; rfl
  obtain ⟨hfst, hav⟩ := Nat.find_spec (exists_phiStep_stopping j k hnot)
  rw [← hfind_eq] at hfst hav
  exact ⟨Prod.ext hfst rfl, hav, fun m hm ↦
    Nat.find_min (exists_phiStep_stopping j k hnot) (by rwa [← hfind_eq])⟩

/-- Uniqueness criterion identifying `phiIterCount j k la` and `phiPairMap j k la`. -/
theorem phiIterCount_eq_of_stopping (j k : ℕ) {la μ : YoungDiagram} {N : ℕ}
    (hnot : ¬ hasPartDiagram la (1 + j + 2 * k)) (hN : (phiStep j)^[N] (k, la) = (0, μ))
    (hμ : μ.AvoidsFrobeniusTop j)
    (hmin : ∀ m < N, ¬ (((phiStep j)^[m] (k, la)).1 = 0 ∧
      ((phiStep j)^[m] (k, la)).2.AvoidsFrobeniusTop j)) :
    phiIterCount j k la = N ∧ phiPairMap j k la = μ := by
  obtain ⟨hiter, hav, hmin0⟩ := phiIterCount_spec j k hnot
  obtain ⟨_, _, huniq⟩ := exists_unique_min_phiStep_stopping j k hnot
  have h1 := (huniq _ ⟨by rw [hiter]; exact ⟨rfl, hav⟩, hmin0⟩).trans
    (huniq N ⟨by rw [hN]; exact ⟨rfl, hμ⟩, hmin⟩).symm
  exact ⟨h1, by rw [phiPairMap_def, h1, hN]⟩

/-- Level-sum decomposition `phiIterCount j k la = k + ∑ l ∈ range (k + 1), u l`. -/
theorem phiIterCount_eq_sum_levels (j k : ℕ) {la : YoungDiagram}
    (hnot : ¬ hasPartDiagram la (1 + j + 2 * k)) :
    ∃ u : ℕ → ℕ,
      (∀ l ≤ k, (2 + j + 2 * l) * u l ≤ pairWeight j (k, la) ∧
        (u l = 0 ∨ (2 + j + 2 * l) * (u l + 1) ≤ pairWeight j (k, la))) ∧
      phiIterCount j k la = k + ∑ l ∈ Finset.range (k + 1), u l := by
  obtain ⟨u, hbd, hstop, hmin⟩ :=
    phiStep_orbit_from_nonfixed j k la (not_active_fixed_phiStep_iter j k hnot)
  exact ⟨u, hbd, (phiIterCount_eq_of_stopping j k hnot (Prod.ext hstop.1 rfl) hstop.2 hmin).1⟩

/-! ### Finite Escape and Termination of `psiStep` -/

/-- Row-length bounds for `d = μ.frobeniusCritIdx (1 + j + 2 * k)` on `ℱ_{1 + j + 2k}`. -/
theorem prop_psifinite_base (j k : ℕ) {μ : YoungDiagram}
    (hμ : μ.AvoidsFrobeniusTop (1 + j + 2 * k)) :
    let d := μ.frobeniusCritIdx (1 + j + 2 * k)
    (0 < d → d + 1 + j + 2 * k < μ.rowLen (d - 1)) ∧ μ.rowLen d ≤ d + 1 + j + 2 * k := by
  have hstrict := (avoidsFrobeniusTop_iff_strict μ (1 + j + 2 * k)).mp hμ
  have := (frobeniusCritIdx_bounds μ (1 + j + 2 * k)).2
  exact ⟨fun hpos ↦ by have := hstrict hpos; omega, by omega⟩

/-- Fixed-point behavior of `psiStep j` when `μ.frobeniusCritIdx (1 + j + 2 * k) = 0`. -/
theorem prop_psifinite_part1 (j k : ℕ) {μ : YoungDiagram}
    (hμ : μ.AvoidsFrobeniusTop (1 + j + 2 * k)) (hpart : hasPartDiagram μ (1 + j + 2 * k))
    (hd0 : μ.frobeniusCritIdx (1 + j + 2 * k) = 0) :
    μ.rowLen 0 = 1 + j + 2 * k ∧ psiStep j (k, μ) = (k, μ) := by
  have hup := (prop_psifinite_base j k hμ).2; rw [hd0, zero_add] at hup
  have hrm : 0 < μ.rowMult (1 + j + 2 * k) := (hasPartDiagram_of_pos (by omega)).mp hpart
  obtain ⟨idx, hidx⟩ := Finset.card_pos.mp (by rwa [rowMult_def] at hrm)
  have hge0 : 1 + j + 2 * k ≤ μ.rowLen 0 :=
    (Finset.mem_filter.mp hidx).2 ▸ μ.rowLen_anti 0 idx (Nat.zero_le _)
  have hr0 : μ.rowLen 0 = 1 + j + 2 * k := by omega
  refine ⟨hr0, Prod.ext (by rw [psiStep_of_avoidsFrobeniusTop j k hμ hpart])
    (rowLen_injective (funext fun i ↦ ?_))⟩
  rw [rowLen_psiStep_case2 j k hμ hpart i, hd0]
  have hrow_eq : ∀ u < μ.colLen (j + 2 * k), μ.rowLen u = 1 + j + 2 * k := fun u hu ↦ by
    have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hu)
    have := μ.rowLen_anti 0 u (Nat.zero_le _); omega
  split_ifs with _ h2 h3
  · omega
  · subst h2; simpa using hr0.symm
  · rw [hrow_eq (i - 1) (by omega), hrow_eq i h3]
  · rfl

/-- Characterization of active fixed points of `psiStep j`. -/
theorem psiStep_eq_self_iff_of_active (j : ℕ) {p : ℕ × YoungDiagram}
    (hp : hasPartDiagram p.2 (1 + j + 2 * p.1)) :
    psiStep j p = p ↔
      p.2.AvoidsFrobeniusTop (1 + j + 2 * p.1) ∧ p.2.rowLen 0 = 1 + j + 2 * p.1 := by
  rcases p with ⟨k, μ⟩
  have hd0_of_r0 : μ.rowLen 0 = 1 + j + 2 * k → μ.frobeniusCritIdx (1 + j + 2 * k) = 0 :=
    fun hr0 ↦ by
      by_contra hpos
      have := lt_frobeniusCritIdx_iff_le_rowLen.mp
        (by omega : 0 < μ.frobeniusCritIdx (1 + j + 2 * k)); omega
  refine ⟨fun hfix ↦ ?_, fun ⟨hμ, hr0⟩ ↦ ?_⟩
  · have hp_phi_act : ¬ (k = 0 ∧ μ.AvoidsFrobeniusTop j) := by
      have hact := not_stopping_psiStep_active j (q := (k, μ)) hp; rwa [hfix] at hact
    have hphi_fix : phiStep j (k, μ) = (k, μ) := by
      have hinv := phiStep_psiStep_of_active j (q := (k, μ)) hp; rwa [hfix] at hinv
    obtain ⟨_, hr0⟩ := (phiStep_eq_self_iff_of_active j (p := (k, μ)) hp_phi_act).mp hphi_fix
    dsimp only at hr0 ⊢
    exact ⟨by rw [avoidsFrobeniusTop_iff_strict, hd0_of_r0 hr0]; intro h; omega, hr0⟩
  · dsimp only at hμ hr0 hp ⊢; exact (prop_psifinite_part1 j k hμ hp (hd0_of_r0 hr0)).2

private theorem psiCase2Diag_pos_step {s : ℕ} {μ : YoungDiagram}
    (hμ : μ.AvoidsFrobeniusTop (1 + s)) (hpart : hasPartDiagram μ (1 + s))
    (hd : 1 ≤ μ.frobeniusCritIdx (1 + s)) :
    1 ≤ μ.rowLen (μ.frobeniusCritIdx (1 + s) - 1) - μ.frobeniusCritIdx (1 + s) - (1 + s) ∧
      1 ≤ μ.rowMult (1 + s) ∧
      (psiCase2Diag s μ).frobeniusCritIdx (1 + s) = μ.frobeniusCritIdx (1 + s) ∧
      (psiCase2Diag s μ).rowMult (1 + s) = μ.rowMult (1 + s) - 1 ∧
      (psiCase2Diag s μ).rowLen (μ.frobeniusCritIdx (1 + s) - 1) =
        μ.rowLen (μ.frobeniusCritIdx (1 + s) - 1) - 1 ∧
      (hasPartDiagram (psiCase2Diag s μ) (1 + s) ↔ 2 ≤ μ.rowMult (1 + s)) ∧
      ((psiCase2Diag s μ).AvoidsFrobeniusTop (1 + s) ↔
        2 ≤ μ.rowLen (μ.frobeniusCritIdx (1 + s) - 1) - μ.frobeniusCritIdx (1 + s) - (1 + s)) := by
  have hgt := (avoidsFrobeniusTop_iff_strict μ (1 + s)).mp hμ hd
  have hv_pos : 1 ≤ μ.rowMult (1 + s) := (hasPartDiagram_of_pos (by omega)).mp hpart
  have hmult := rowMult_psiCase2Diag_target_of_pos hμ hpart hd
  have hla_dm1 : (psiCase2Diag s μ).rowLen (μ.frobeniusCritIdx (1 + s) - 1) =
      μ.rowLen (μ.frobeniusCritIdx (1 + s) - 1) - 1 := by
    rw [rowLen_psiCase2Diag hμ hpart, ite_eq_left_iff.mpr fun h ↦ by omega]
  have hla_d : (psiCase2Diag s μ).rowLen (μ.frobeniusCritIdx (1 + s)) =
      μ.frobeniusCritIdx (1 + s) + 1 + s := by
    rw [rowLen_psiCase2Diag hμ hpart, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hcrit : (psiCase2Diag s μ).frobeniusCritIdx (1 + s) = μ.frobeniusCritIdx (1 + s) :=
    le_antisymm (by by_contra! hlt; have := lt_frobeniusCritIdx_iff_le_rowLen.mp hlt; omega)
      (by have := lt_frobeniusCritIdx_iff_le_rowLen.mpr
            (by omega : μ.frobeniusCritIdx (1 + s) - 1 + 1 + (1 + s) ≤
              (psiCase2Diag s μ).rowLen (μ.frobeniusCritIdx (1 + s) - 1)); omega)
  refine ⟨by omega, hv_pos, hcrit, hmult, hla_dm1,
    by rw [hasPartDiagram_of_pos (by omega), hmult]; omega, ?_⟩
  rw [avoidsFrobeniusTop_iff_strict, hcrit]
  exact ⟨fun h ↦ by have := h hd; omega, fun h _ ↦ by omega⟩

private theorem psiCase2Diag_iter (j k : ℕ) :
    ∀ (w : ℕ) (ν : YoungDiagram),
      ν.AvoidsFrobeniusTop (1 + j + 2 * k) → hasPartDiagram ν (1 + j + 2 * k) →
      1 ≤ ν.frobeniusCritIdx (1 + j + 2 * k) →
      w < ν.rowLen (ν.frobeniusCritIdx (1 + j + 2 * k) - 1) -
          ν.frobeniusCritIdx (1 + j + 2 * k) - (1 + j + 2 * k) →
      w < ν.rowMult (1 + j + 2 * k) →
      ((psiStep j)^[w] (k, ν)).1 = k ∧
        ((psiStep j)^[w] (k, ν)).2.AvoidsFrobeniusTop (1 + j + 2 * k) ∧
        hasPartDiagram ((psiStep j)^[w] (k, ν)).2 (1 + j + 2 * k) ∧
        ((psiStep j)^[w] (k, ν)).2.frobeniusCritIdx (1 + j + 2 * k) =
          ν.frobeniusCritIdx (1 + j + 2 * k) ∧
        ((psiStep j)^[w] (k, ν)).2.rowLen (ν.frobeniusCritIdx (1 + j + 2 * k) - 1) =
          ν.rowLen (ν.frobeniusCritIdx (1 + j + 2 * k) - 1) - w ∧
        ((psiStep j)^[w] (k, ν)).2.rowMult (1 + j + 2 * k) =
          ν.rowMult (1 + j + 2 * k) - w := by
  have hs : 1 + j + 2 * k = 1 + (j + 2 * k) := by omega
  intro w; induction w with
  | zero => intro ν hν hp _ _ _; exact ⟨rfl, hν, hp, rfl, by simp, by simp⟩
  | succ w ih =>
    intro ν hν hp hdn hwu hwv; have hstep := psiStep_of_avoidsFrobeniusTop j k hν hp
    rw [hs] at hν hp hdn hwu hwv ⊢
    obtain ⟨_, _, hcrit, hmult, hrow, hp_la, hav_la⟩ := psiCase2Diag_pos_step hν hp hdn
    rw [Function.iterate_succ_apply, hstep]
    obtain ⟨hfst', hav', hp', hcrit', hrow', hmult'⟩ := ih (psiCase2Diag (j + 2 * k) ν)
      (by rw [hs]; exact hav_la.mpr (by omega)) (by rw [hs]; exact hp_la.mpr (by omega))
      (by rw [hs]; omega) (by rw [hs, hcrit, hrow]; omega) (by rw [hs, hmult]; omega)
    rw [hs] at hav' hp' hcrit' hrow' hmult'; rw [hcrit] at hcrit' hrow'
    exact ⟨hfst', hav', hp', hcrit', by rw [hrow', hrow]; omega, by rw [hmult', hmult]; omega⟩

/-- Escape branch (a) of `psiStep j` when `1 ≤ d` and `u < v`. -/
theorem prop_psifinite_part2a (j k : ℕ) {μ : YoungDiagram}
    (hμ : μ.AvoidsFrobeniusTop (1 + j + 2 * k)) (hpart : hasPartDiagram μ (1 + j + 2 * k))
    (hd : 1 ≤ μ.frobeniusCritIdx (1 + j + 2 * k))
    (huv : μ.rowLen (μ.frobeniusCritIdx (1 + j + 2 * k) - 1) -
        μ.frobeniusCritIdx (1 + j + 2 * k) - (1 + j + 2 * k) < μ.rowMult (1 + j + 2 * k)) :
    let d := μ.frobeniusCritIdx (1 + j + 2 * k)
    let u := μ.rowLen (d - 1) - d - (1 + j + 2 * k)
    1 ≤ u ∧
      (∀ w < u, ((psiStep j)^[w] (k, μ)).1 = k ∧
        ((psiStep j)^[w] (k, μ)).2.AvoidsFrobeniusTop (1 + j + 2 * k) ∧
        hasPartDiagram ((psiStep j)^[w] (k, μ)).2 (1 + j + 2 * k)) ∧
      ((psiStep j)^[u] (k, μ)).1 = k ∧
        ¬ ((psiStep j)^[u] (k, μ)).2.AvoidsFrobeniusTop (1 + j + 2 * k) ∧
        hasPartDiagram ((psiStep j)^[u] (k, μ)).2 (1 + j + 2 * k) := by
  have hs : 1 + j + 2 * k = 1 + (j + 2 * k) := by omega
  have hu_pos : 1 ≤ μ.rowLen (μ.frobeniusCritIdx (1 + j + 2 * k) - 1) -
      μ.frobeniusCritIdx (1 + j + 2 * k) - (1 + j + 2 * k) := by
    have := (avoidsFrobeniusTop_iff_strict μ (1 + j + 2 * k)).mp hμ hd; omega
  dsimp only; refine ⟨hu_pos, fun w hw ↦ ?_, ?_⟩
  · have := psiCase2Diag_iter j k w μ hμ hpart hd hw (by omega)
    exact ⟨this.1, this.2.1, this.2.2.1⟩
  · set u := μ.rowLen (μ.frobeniusCritIdx (1 + j + 2 * k) - 1) -
      μ.frobeniusCritIdx (1 + j + 2 * k) - (1 + j + 2 * k)
    obtain ⟨hfst, hav1, hp1, hcrit1, hrow1, hmult1⟩ :=
      psiCase2Diag_iter j k (u - 1) μ hμ hpart hd (by omega) (by omega)
    set ν := ((psiStep j)^[u - 1] (k, μ)).2
    have hiter : (psiStep j)^[u - 1] (k, μ) = (k, ν) := Prod.ext hfst rfl
    obtain ⟨_, _, _, _, _, hp_la, hav_la⟩ := psiCase2Diag_pos_step (s := j + 2 * k)
      (by rwa [← hs]) (by rwa [← hs]) (by rw [← hs, hcrit1]; exact hd)
    rw [show u = (u - 1) + 1 by omega, Function.iterate_succ_apply', hiter,
      psiStep_of_avoidsFrobeniusTop j k hav1 hp1]
    exact ⟨rfl, fun h ↦ by rw [hs] at h; have := hav_la.mp h; rw [← hs, hcrit1, hrow1] at this
                           omega,
      by rw [hs]; exact hp_la.mpr (by rw [← hs, hmult1]; omega)⟩

/-- Escape branch (b) of `psiStep j` when `1 ≤ d` and `v ≤ u`. -/
theorem prop_psifinite_part2b (j k : ℕ) {μ : YoungDiagram}
    (hμ : μ.AvoidsFrobeniusTop (1 + j + 2 * k)) (hpart : hasPartDiagram μ (1 + j + 2 * k))
    (hd : 1 ≤ μ.frobeniusCritIdx (1 + j + 2 * k))
    (hvu : μ.rowMult (1 + j + 2 * k) ≤ μ.rowLen (μ.frobeniusCritIdx (1 + j + 2 * k) - 1) -
        μ.frobeniusCritIdx (1 + j + 2 * k) - (1 + j + 2 * k)) :
    let v := μ.rowMult (1 + j + 2 * k)
    1 ≤ v ∧
      (∀ w < v, ((psiStep j)^[w] (k, μ)).1 = k ∧
        ((psiStep j)^[w] (k, μ)).2.AvoidsFrobeniusTop (1 + j + 2 * k) ∧
        hasPartDiagram ((psiStep j)^[w] (k, μ)).2 (1 + j + 2 * k)) ∧
      ((psiStep j)^[v] (k, μ)).1 = k ∧
        ¬ hasPartDiagram ((psiStep j)^[v] (k, μ)).2 (1 + j + 2 * k) := by
  have hs : 1 + j + 2 * k = 1 + (j + 2 * k) := by omega
  have hv_pos : 1 ≤ μ.rowMult (1 + j + 2 * k) := (hasPartDiagram_of_pos (by omega)).mp hpart
  dsimp only; refine ⟨hv_pos, fun w hw ↦ ?_, ?_⟩
  · have := psiCase2Diag_iter j k w μ hμ hpart hd (by omega) hw
    exact ⟨this.1, this.2.1, this.2.2.1⟩
  · set v := μ.rowMult (1 + j + 2 * k)
    obtain ⟨hfst, hav1, hp1, hcrit1, _, hmult1⟩ :=
      psiCase2Diag_iter j k (v - 1) μ hμ hpart hd (by omega) (by omega)
    set ν := ((psiStep j)^[v - 1] (k, μ)).2
    have hiter : (psiStep j)^[v - 1] (k, μ) = (k, ν) := Prod.ext hfst rfl
    obtain ⟨_, _, _, _, _, hp_la, _⟩ := psiCase2Diag_pos_step (s := j + 2 * k)
      (by rwa [← hs]) (by rwa [← hs]) (by rw [← hs, hcrit1]; exact hd)
    rw [show v = (v - 1) + 1 by omega, Function.iterate_succ_apply', hiter,
      psiStep_of_avoidsFrobeniusTop j k hav1 hp1]
    exact ⟨rfl, fun h ↦ by rw [hs] at h; have := hp_la.mp h; rw [← hs, hmult1] at this; omega⟩

private theorem not_active_fixed_psiStep_iter (j : ℕ) {μ : YoungDiagram}
    (hμ : μ.AvoidsFrobeniusTop j) (n : ℕ) :
    ¬ (hasPartDiagram ((psiStep j)^[n] (0, μ)).2 (1 + j + 2 * ((psiStep j)^[n] (0, μ)).1) ∧
        psiStep j ((psiStep j)^[n] (0, μ)) = (psiStep j)^[n] (0, μ)) := by
  induction n with
  | zero =>
    dsimp only [Function.iterate_zero, id_eq]; rintro ⟨hp, hfix⟩
    obtain ⟨_, hr0⟩ := (psiStep_eq_self_iff_of_active j (p := (0, μ)) hp).mp hfix
    dsimp only at hr0
    have hd_pos : 0 < μ.frobeniusCritIdx j := lt_frobeniusCritIdx_iff_le_rowLen.mpr (by omega)
    have hd_le : μ.frobeniusCritIdx j ≤ 1 := by
      by_contra! hgt
      have := lt_frobeniusCritIdx_iff_le_rowLen.mp (by omega : 1 < μ.frobeniusCritIdx j)
      have := μ.rowLen_anti 0 1 (Nat.zero_le _); omega
    exact ((not_avoidsFrobeniusTop_iff μ j).mpr
      ⟨by omega, by rw [show μ.frobeniusCritIdx j = 1 by omega]; omega⟩) hμ
  | succ m ih =>
    rw [Function.iterate_succ_apply']; set r := (psiStep j)^[m] (0, μ); rintro ⟨hq_act, hfix⟩
    have hr_act : hasPartDiagram r.2 (1 + j + 2 * r.1) := by
      by_contra hstop; rw [psiStep_of_stopping j hstop] at hq_act; exact hstop hq_act
    have h1 := phiStep_psiStep_of_active j hr_act; have h2 := phiStep_psiStep_of_active j hq_act
    rw [hfix] at h2; exact ih ⟨hr_act, (h1.symm.trans h2).symm⟩

private theorem psiStep_level_step (j k : ℕ) (ν : YoungDiagram)
    (hnf : ∀ n : ℕ, ¬ (hasPartDiagram ((psiStep j)^[n] (k, ν)).2
          (1 + j + 2 * ((psiStep j)^[n] (k, ν)).1) ∧
        psiStep j ((psiStep j)^[n] (k, ν)) = (psiStep j)^[n] (k, ν))) :
    (∃ N : ℕ, ¬ hasPartDiagram ((psiStep j)^[N] (k, ν)).2
        (1 + j + 2 * ((psiStep j)^[N] (k, ν)).1) ∧
      ∀ m < N, hasPartDiagram ((psiStep j)^[m] (k, ν)).2
        (1 + j + 2 * ((psiStep j)^[m] (k, ν)).1)) ∨
    (∃ S : ℕ, 1 ≤ S ∧ ∃ ν' : YoungDiagram, (psiStep j)^[S] (k, ν) = (k + 1, ν') ∧
      ∀ m < S, hasPartDiagram ((psiStep j)^[m] (k, ν)).2
        (1 + j + 2 * ((psiStep j)^[m] (k, ν)).1)) := by
  by_cases hp : hasPartDiagram ν (1 + j + 2 * k)
  · by_cases hav : ¬ ν.AvoidsFrobeniusTop (1 + j + 2 * k)
    · exact Or.inr ⟨1, le_rfl, psiCase1Diag (j + 2 * k) ν,
        by simpa only [Function.iterate_one] using psiStep_of_not_avoidsFrobeniusTop j k hav hp,
        fun m hm ↦ by rw [show m = 0 by omega]; exact hp⟩
    · push Not at hav
      have hd : 1 ≤ ν.frobeniusCritIdx (1 + j + 2 * k) := by
        by_contra! hd0; exact hnf 0 ⟨hp, (prop_psifinite_part1 j k hav hp (by omega)).2⟩
      by_cases hvu : ν.rowMult (1 + j + 2 * k) ≤
          ν.rowLen (ν.frobeniusCritIdx (1 + j + 2 * k) - 1) -
            ν.frobeniusCritIdx (1 + j + 2 * k) - (1 + j + 2 * k)
      · obtain ⟨_, hlt, heq1, heq2⟩ := prop_psifinite_part2b j k hav hp hd hvu
        exact Or.inl ⟨_, by rwa [heq1], fun m hm ↦ by obtain ⟨hm1, _, _⟩ := hlt m hm; rwa [hm1]⟩
      · push Not at hvu
        obtain ⟨_, hlt, heq1, hnot_u, hp_u⟩ := prop_psifinite_part2a j k hav hp hd hvu
        set u := ν.rowLen (ν.frobeniusCritIdx (1 + j + 2 * k) - 1) -
          ν.frobeniusCritIdx (1 + j + 2 * k) - (1 + j + 2 * k)
        set ν_u := ((psiStep j)^[u] (k, ν)).2
        have hiter_u : (psiStep j)^[u] (k, ν) = (k, ν_u) := Prod.ext heq1 rfl
        refine Or.inr ⟨u + 1, by omega, psiCase1Diag (j + 2 * k) ν_u, ?_, fun m hm ↦ ?_⟩
        · rw [Function.iterate_succ_apply', hiter_u]
          exact psiStep_of_not_avoidsFrobeniusTop j k hnot_u hp_u
        · rcases eq_or_lt_of_le (by omega : m ≤ u) with rfl | hm_lt
          · rwa [heq1]
          · obtain ⟨hm1, _, _⟩ := hlt m hm_lt; rwa [hm1]
  · exact Or.inl ⟨0, hp, fun _ hm ↦ by omega⟩

private theorem le_card_shiftedStaircase_two_mul (j l : ℕ) :
    l ≤ (shiftedStaircase j (2 * l)).card := by
  rw [card_shiftedStaircase_eq]
  have := Nat.le_mul_of_pos_right (2 * l) (by omega : 0 < 2 * l + 1); omega

private theorem psiStep_orbit_from_nonfixed (j M : ℕ) :
    ∀ (B k : ℕ) (ν : YoungDiagram), M - k ≤ B → pairWeight j (k, ν) = M →
      (∀ n : ℕ, ¬ (hasPartDiagram ((psiStep j)^[n] (k, ν)).2
            (1 + j + 2 * ((psiStep j)^[n] (k, ν)).1) ∧
          psiStep j ((psiStep j)^[n] (k, ν)) = (psiStep j)^[n] (k, ν))) →
      ∃ N : ℕ, ¬ hasPartDiagram ((psiStep j)^[N] (k, ν)).2
          (1 + j + 2 * ((psiStep j)^[N] (k, ν)).1) ∧
        ∀ m < N, hasPartDiagram ((psiStep j)^[m] (k, ν)).2
          (1 + j + 2 * ((psiStep j)^[m] (k, ν)).1) := by
  intro B; induction B with
  | zero =>
    intro k ν hB hpw hnf; rcases psiStep_level_step j k ν hnf with hdone | ⟨S, _, ν', hS, _⟩
    · exact hdone
    · exfalso; have hw := pairWeight_psiStep_iter j S (k, ν); rw [hS, hpw, pairWeight_mk] at hw
      have := le_card_shiftedStaircase_two_mul j (k + 1); omega
  | succ B ih =>
    intro k ν hB hpw hnf; rcases psiStep_level_step j k ν hnf with hdone | ⟨S, _, ν', hS, hactS⟩
    · exact hdone
    · have hw : pairWeight j (k + 1, ν') = M := by rw [← hS, pairWeight_psiStep_iter, hpw]
      have hk1 : k + 1 ≤ M := by
        rw [← hw, pairWeight_mk]; have := le_card_shiftedStaircase_two_mul j (k + 1); omega
      obtain ⟨N', hstop', hmin'⟩ := ih (k + 1) ν' (by omega) hw fun n ↦ by
        have heq_iter : (psiStep j)^[n] (k + 1, ν') = (psiStep j)^[n + S] (k, ν) := by
          rw [Function.iterate_add_apply, hS]
        simpa only [heq_iter] using hnf (n + S)
      refine ⟨N' + S, by rwa [Function.iterate_add_apply, hS], fun m hm ↦ ?_⟩
      by_cases hmS : m < S
      · exact hactS m hmS
      · rw [show m = (m - S) + S by omega, Function.iterate_add_apply, hS]
        exact hmin' (m - S) (by omega)

/-- Weight bound `(shiftedStaircase j (2 * q.1)).card ≤ μ.card` along `psiStep j` iterates. -/
theorem card_shiftedStaircase_psiStep_iter_le (j n : ℕ) (μ : YoungDiagram) :
    let q := (psiStep j)^[n] (0, μ)
    (shiftedStaircase j (2 * q.1)).card ≤ μ.card := by
  have hw := pairWeight_psiStep_iter j n (0, μ)
  rw [pairWeight_def, pairWeight_mk, mul_zero, shiftedStaircase_zero] at hw
  have hbot : (⊥ : YoungDiagram).card = 0 := rfl; rw [hbot, zero_add] at hw; omega

/-- Unique minimal stopping iterate of `psiStep j` starting from `(0, μ)` on `ℱ_j`. -/
theorem exists_unique_min_psiStep_stopping (j : ℕ) {μ : YoungDiagram}
    (hμ : μ.AvoidsFrobeniusTop j) :
    ∃! N : ℕ,
      ¬ hasPartDiagram ((psiStep j)^[N] (0, μ)).2 (1 + j + 2 * ((psiStep j)^[N] (0, μ)).1) ∧
      ∀ m < N, hasPartDiagram ((psiStep j)^[m] (0, μ)).2
        (1 + j + 2 * ((psiStep j)^[m] (0, μ)).1) := by
  obtain ⟨N, hstop, hmin⟩ := psiStep_orbit_from_nonfixed j (pairWeight j (0, μ))
    (pairWeight j (0, μ)) 0 μ le_rfl rfl (not_active_fixed_psiStep_iter j hμ)
  refine ⟨N, ⟨hstop, hmin⟩, fun M ⟨hM_stop, hM_min⟩ ↦ ?_⟩
  by_contra hne
  exact (lt_or_gt_of_ne hne).elim (fun hlt ↦ hM_stop (hmin M hlt)) (fun hgt ↦ hstop (hM_min N hgt))

/-- Existence of a `psiStep j` stopping iterate when `μ.AvoidsFrobeniusTop j`. -/
theorem exists_psiStep_stopping (j : ℕ) {μ : YoungDiagram} (hμ : μ.AvoidsFrobeniusTop j) :
    ∃ N : ℕ, ¬ hasPartDiagram ((psiStep j)^[N] (0, μ)).2
      (1 + j + 2 * ((psiStep j)^[N] (0, μ)).1) :=
  let ⟨N, ⟨hstop, _⟩, _⟩ := exists_unique_min_psiStep_stopping j hμ; ⟨N, hstop⟩

/-- Minimal `psiStep j` iteration count starting from `(0, μ)`. -/
def psiIterCount (j : ℕ) (μ : YoungDiagram) : ℕ :=
  if h : μ.AvoidsFrobeniusTop j then Nat.find (exists_psiStep_stopping j h) else 0
/-- Definitional unfolding of `psiIterCount`. -/
theorem psiIterCount_def (j : ℕ) (μ : YoungDiagram) :
    psiIterCount j μ =
      if h : μ.AvoidsFrobeniusTop j then Nat.find (exists_psiStep_stopping j h) else 0 := by
  rfl

/-- Backward bijection map `Ψ_j` sending `μ ∈ ℱ_j` to its stopping pair `(k, la)`. -/
def psiPairMap (j : ℕ) (μ : YoungDiagram) : ℕ × YoungDiagram :=
  (psiStep j)^[psiIterCount j μ] (0, μ)
/-- Definitional unfolding of `psiPairMap`. -/
theorem psiPairMap_def (j : ℕ) (μ : YoungDiagram) :
    psiPairMap j μ = (psiStep j)^[psiIterCount j μ] (0, μ) := by rfl

/-- Stopping-state characterization of `psiIterCount` and `psiPairMap`. -/
theorem psiIterCount_spec (j : ℕ) {μ : YoungDiagram} (hμ : μ.AvoidsFrobeniusTop j) :
    ¬ hasPartDiagram (psiPairMap j μ).2 (1 + j + 2 * (psiPairMap j μ).1) ∧
      ∀ m < psiIterCount j μ,
        hasPartDiagram ((psiStep j)^[m] (0, μ)).2 (1 + j + 2 * ((psiStep j)^[m] (0, μ)).1) := by
  have hfind_eq : psiIterCount j μ = Nat.find (exists_psiStep_stopping j hμ) := by
    rw [psiIterCount_def]; split_ifs; rfl
  have hstop := Nat.find_spec (exists_psiStep_stopping j hμ)
  rw [← hfind_eq, ← psiPairMap_def] at hstop
  exact ⟨hstop, fun m hm ↦ Decidable.byContradiction fun hnot ↦
    Nat.find_min (exists_psiStep_stopping j hμ) (by rwa [← hfind_eq]) hnot⟩

/-- Uniqueness criterion identifying `psiIterCount j μ` and `psiPairMap j μ`. -/
theorem psiIterCount_eq_of_stopping (j : ℕ) {μ : YoungDiagram} {q : ℕ × YoungDiagram} {N : ℕ}
    (hμ : μ.AvoidsFrobeniusTop j) (hN : (psiStep j)^[N] (0, μ) = q)
    (hq : ¬ hasPartDiagram q.2 (1 + j + 2 * q.1))
    (hmin : ∀ m < N, hasPartDiagram ((psiStep j)^[m] (0, μ)).2
      (1 + j + 2 * ((psiStep j)^[m] (0, μ)).1)) :
    psiIterCount j μ = N ∧ psiPairMap j μ = q := by
  obtain ⟨hstop0, hmin0⟩ := psiIterCount_spec j hμ
  obtain ⟨_, _, huniq⟩ := exists_unique_min_psiStep_stopping j hμ
  have h1 := (huniq _ ⟨by rwa [← psiPairMap_def], hmin0⟩).trans (huniq N ⟨by rwa [hN], hmin⟩).symm
  exact ⟨h1, by rw [psiPairMap_def, h1, hN]⟩

/-! ### Mutual Invertibility of `phiPairMap` and `psiPairMap` and Graded Equivalences -/

/-- Left-inverse identity `psiPairMap j (phiPairMap j k la) = (k, la)`. -/
theorem psiPairMap_phiPairMap (j k : ℕ) {la : YoungDiagram}
    (hnot : ¬ hasPartDiagram la (1 + j + 2 * k)) :
    psiIterCount j (phiPairMap j k la) = phiIterCount j k la ∧
      psiPairMap j (phiPairMap j k la) = (k, la) := by
  obtain ⟨hiter, hμ, hmin⟩ := phiIterCount_spec j k hnot
  set N := phiIterCount j k la; set μ := phiPairMap j k la
  have hstep : ∀ n, (phiStep j)^[n + 1] (k, la) = phiStep j ((phiStep j)^[n] (k, la)) :=
    fun n ↦ Function.iterate_succ_apply' (phiStep j) n (k, la)
  have hrev : ∀ w ≤ N, (psiStep j)^[w] (0, μ) = (phiStep j)^[N - w] (k, la) := fun w ↦ by
    induction w with
    | zero => intro _; exact hiter.symm
    | succ w ih =>
      intro hw; have hsub : N - w = (N - w - 1) + 1 := by omega
      rw [Function.iterate_succ_apply', ih (by omega), hsub, hstep,
        psiStep_phiStep_of_active j (hmin (N - w - 1) (by omega)),
        show N - (w + 1) = N - w - 1 by omega]
  refine psiIterCount_eq_of_stopping j hμ (by simpa using hrev N le_rfl) hnot fun m hm ↦ ?_
  have hsub : N - m = (N - m - 1) + 1 := by omega
  rw [hrev m (by omega), hsub, hstep]
  exact hasPartDiagram_phiStep_active j (hmin (N - m - 1) (by omega))

/-- Right-inverse identity `phiPairMap j (psiPairMap j μ).1 (psiPairMap j μ).2 = μ`. -/
theorem phiPairMap_psiPairMap (j : ℕ) {μ : YoungDiagram} (hμ : μ.AvoidsFrobeniusTop j) :
    phiIterCount j (psiPairMap j μ).1 (psiPairMap j μ).2 = psiIterCount j μ ∧
      phiPairMap j (psiPairMap j μ).1 (psiPairMap j μ).2 = μ := by
  obtain ⟨hnot, hmin⟩ := psiIterCount_spec j hμ; set N := psiIterCount j μ
  have hstep : ∀ n, (psiStep j)^[n + 1] (0, μ) = psiStep j ((psiStep j)^[n] (0, μ)) :=
    fun n ↦ Function.iterate_succ_apply' (psiStep j) n (0, μ)
  have hrev : ∀ w ≤ N, (phiStep j)^[w] (psiPairMap j μ) = (psiStep j)^[N - w] (0, μ) := fun w ↦ by
    induction w with
    | zero => intro _; exact psiPairMap_def j μ
    | succ w ih =>
      intro hw; have hsub : N - w = (N - w - 1) + 1 := by omega
      rw [Function.iterate_succ_apply', ih (by omega), hsub, hstep,
        phiStep_psiStep_of_active j (hmin (N - w - 1) (by omega)),
        show N - (w + 1) = N - w - 1 by omega]
  have hN : (phiStep j)^[N] ((psiPairMap j μ).1, (psiPairMap j μ).2) = (0, μ) := by
    rw [Prod.eta, hrev N le_rfl, Nat.sub_self]; rfl
  refine phiIterCount_eq_of_stopping j (psiPairMap j μ).1 hnot hN hμ fun m hm ↦ ?_
  have hsub : N - m = (N - m - 1) + 1 := by omega
  rw [Prod.eta, hrev m (by omega), hsub, hstep]
  exact not_stopping_psiStep_active j (hmin (N - m - 1) (by omega))

/-- Weight conservation `(phiPairMap j k la).card = (shiftedStaircase j (2 * k)).card + la.card`. -/
theorem card_phiPairMap (j k : ℕ) {la : YoungDiagram}
    (hnot : ¬ hasPartDiagram la (1 + j + 2 * k)) :
    (phiPairMap j k la).card = (shiftedStaircase j (2 * k)).card + la.card := by
  have hw := pairWeight_phiStep_iter j (phiIterCount j k la) (k, la)
  rw [(phiIterCount_spec j k hnot).1, pairWeight_mk, pairWeight_mk, mul_zero,
    shiftedStaircase_zero] at hw
  have hbot : (⊥ : YoungDiagram).card = 0 := rfl; rw [hbot, zero_add] at hw; exact hw

/-- Length conservation `(phiPairMap j k la).colLen 0 = 2 * k + la.colLen 0`. -/
theorem colLen_zero_phiPairMap (j k : ℕ) {la : YoungDiagram}
    (hnot : ¬ hasPartDiagram la (1 + j + 2 * k)) :
    (phiPairMap j k la).colLen 0 = 2 * k + la.colLen 0 := by
  have hl := pairLen_phiStep_iter j (phiIterCount j k la) (k, la)
  rw [(phiIterCount_spec j k hnot).1, pairLen_mk, pairLen_mk, mul_zero, zero_add] at hl; exact hl

/-- Small-part multiplicity conservation under `phiPairMap` (`r ≤ j`). -/
theorem rowMult_phiPairMap_of_le (j k : ℕ) (la : YoungDiagram) {r : ℕ} (hr : r ≤ j) :
    (phiPairMap j k la).rowMult r = la.rowMult r := by
  rw [phiPairMap_def]; exact rowMult_phiStep_iter_of_le j (phiIterCount j k la) (k, la) hr

/-- Part-`j` containment conservation under `phiPairMap`. -/
theorem hasPartDiagram_phiPairMap_iff (j k : ℕ) (la : YoungDiagram) :
    hasPartDiagram (phiPairMap j k la) j ↔ hasPartDiagram la j := by
  rw [hasPartDiagram_iff, hasPartDiagram_iff, rowMult_phiPairMap_of_le j k la le_rfl]

/-- Weight conservation `pairWeight j (psiPairMap j μ) = μ.card`. -/
theorem pairWeight_psiPairMap (j : ℕ) (μ : YoungDiagram) :
    (shiftedStaircase j (2 * (psiPairMap j μ).1)).card + (psiPairMap j μ).2.card = μ.card := by
  have hw := pairWeight_psiStep_iter j (psiIterCount j μ) (0, μ)
  rw [← psiPairMap_def, pairWeight_def, pairWeight_mk, mul_zero, shiftedStaircase_zero] at hw
  have hbot : (⊥ : YoungDiagram).card = 0 := rfl; rw [hbot, zero_add] at hw; exact hw

/-- Length conservation `2 * (psiPairMap j μ).1 + (psiPairMap j μ).2.colLen 0 = μ.colLen 0`. -/
theorem pairLen_psiPairMap (j : ℕ) (μ : YoungDiagram) :
    2 * (psiPairMap j μ).1 + (psiPairMap j μ).2.colLen 0 = μ.colLen 0 := by
  have hl := pairLen_psiStep_iter j (psiIterCount j μ) (0, μ)
  rw [← psiPairMap_def, pairLen_def, pairLen_mk, mul_zero, zero_add] at hl; exact hl

/-- Small-part multiplicity conservation under `psiPairMap` (`r ≤ j`). -/
theorem rowMult_psiPairMap_of_le (j : ℕ) (μ : YoungDiagram) {r : ℕ} (hr : r ≤ j) :
    (psiPairMap j μ).2.rowMult r = μ.rowMult r := by
  rw [psiPairMap_def]; exact rowMult_psiStep_iter_of_le j (psiIterCount j μ) (0, μ) hr

private theorem sigma_diagram_ext' {P : ℕ → YoungDiagram → Prop}
    {x y : Σ k : ℕ, {γ : YoungDiagram // P k γ}} (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1) : x = y := by
  rcases x with ⟨k1, γ1, _⟩; rcases y with ⟨k2, γ2, _⟩; dsimp only at h1 h2; subst h1; subst h2; rfl

/-- Bijection between pairs `(k, la)` with `¬ hasPartDiagram la (1 + j + 2 * k)` and `ℱ_j`. -/
def phiPairEquiv (j : ℕ) :
    (Σ k : ℕ, {la : YoungDiagram // ¬ hasPartDiagram la (1 + j + 2 * k)}) ≃
      {μ : YoungDiagram // μ.AvoidsFrobeniusTop j} where
  toFun x := ⟨phiPairMap j x.1 x.2.1, (phiIterCount_spec j x.1 x.2.2).2.1⟩
  invFun μ := ⟨(psiPairMap j μ.1).1, ⟨(psiPairMap j μ.1).2, (psiIterCount_spec j μ.2).1⟩⟩
  left_inv := fun ⟨k, _, hla⟩ ↦
    let h := (psiPairMap_phiPairMap j k hla).2
    sigma_diagram_ext' (congrArg Prod.fst h) (congrArg Prod.snd h)
  right_inv μ := Subtype.ext (phiPairMap_psiPairMap j μ.2).2

/-- Forward evaluation of `phiPairEquiv`. -/
@[simp] theorem phiPairEquiv_apply_coe (j : ℕ)
    (x : Σ k : ℕ, {la : YoungDiagram // ¬ hasPartDiagram la (1 + j + 2 * k)}) :
    (phiPairEquiv j x : YoungDiagram) = phiPairMap j x.1 x.2.1 := by rfl
/-- First component of `(phiPairEquiv j).symm μ`. -/
@[simp] theorem phiPairEquiv_symm_fst (j : ℕ) (μ : {μ : YoungDiagram // μ.AvoidsFrobeniusTop j}) :
    ((phiPairEquiv j).symm μ).1 = (psiPairMap j μ.1).1 := by rfl
/-- Second component of `(phiPairEquiv j).symm μ`. -/
@[simp] theorem phiPairEquiv_symm_snd_coe (j : ℕ)
    (μ : {μ : YoungDiagram // μ.AvoidsFrobeniusTop j}) :
    (((phiPairEquiv j).symm μ).2 : YoungDiagram) = (psiPairMap j μ.1).2 := by rfl

private def pairIndexShiftEquiv (j : ℕ) :
    (Σ k : ℕ, {γ : YoungDiagram // ¬ hasPartDiagram γ (j + 2 * k + 1)}) ≃
      (Σ k : ℕ, {la : YoungDiagram // ¬ hasPartDiagram la (1 + j + 2 * k)}) where
  toFun x := ⟨x.1, ⟨x.2.1, by rw [show 1 + j + 2 * x.1 = j + 2 * x.1 + 1 by omega]; exact x.2.2⟩⟩
  invFun x := ⟨x.1, ⟨x.2.1, by rw [show j + 2 * x.1 + 1 = 1 + j + 2 * x.1 by omega]; exact x.2.2⟩⟩
  left_inv _ := sigma_diagram_ext' rfl rfl
  right_inv _ := sigma_diagram_ext' rfl rfl

/-- Weight-, length-, and small-part-preserving bijection `Φ_j` between `ℳ_j` and `ℱ_j`. -/
noncomputable def phiDiagramEquiv (j : ℕ) :
    {la : YoungDiagram // la.IsOddMexFrom j} ≃ {μ : YoungDiagram // μ.AvoidsFrobeniusTop j} :=
  ((oddMexDiagramEquiv j).trans (pairIndexShiftEquiv j)).trans (phiPairEquiv j)

/-- Underlying diagram of `phiDiagramEquiv j la`. -/
@[simp] theorem phiDiagramEquiv_apply_coe (j : ℕ) (la : {la : YoungDiagram // la.IsOddMexFrom j}) :
    (phiDiagramEquiv j la : YoungDiagram) =
      phiPairMap j (oddMexDiagramEquiv j la).1 (oddMexDiagramEquiv j la).2.1 := by rfl
/-- Underlying diagram of `(phiDiagramEquiv j).symm μ`. -/
@[simp] theorem phiDiagramEquiv_symm_apply_coe (j : ℕ)
    (μ : {μ : YoungDiagram // μ.AvoidsFrobeniusTop j}) :
    ((phiDiagramEquiv j).symm μ : YoungDiagram) =
      joinParts (shiftedStaircase j (2 * (psiPairMap j μ.1).1)) (psiPairMap j μ.1).2 := by
  simp [phiDiagramEquiv, pairIndexShiftEquiv]

/-- Weight preservation `(phiDiagramEquiv j la).1.card = la.1.card`. -/
theorem card_phiDiagramEquiv (j : ℕ) (la : {la : YoungDiagram // la.IsOddMexFrom j}) :
    (phiDiagramEquiv j la).1.card = la.1.card := by
  have hnot : ¬ hasPartDiagram (oddMexDiagramEquiv j la).2.1
      (1 + j + 2 * (oddMexDiagramEquiv j la).1) := by
    rw [show 1 + j + 2 * (oddMexDiagramEquiv j la).1 =
      j + 2 * (oddMexDiagramEquiv j la).1 + 1 by omega]; exact (oddMexDiagramEquiv j la).2.2
  rw [phiDiagramEquiv_apply_coe, card_phiPairMap j _ hnot, ← card_oddMexDiagramEquiv j la]

/-- Length preservation `(phiDiagramEquiv j la).1.colLen 0 = la.1.colLen 0`. -/
theorem colLen_zero_phiDiagramEquiv (j : ℕ) (la : {la : YoungDiagram // la.IsOddMexFrom j}) :
    (phiDiagramEquiv j la).1.colLen 0 = la.1.colLen 0 := by
  have hnot : ¬ hasPartDiagram (oddMexDiagramEquiv j la).2.1
      (1 + j + 2 * (oddMexDiagramEquiv j la).1) := by
    rw [show 1 + j + 2 * (oddMexDiagramEquiv j la).1 =
      j + 2 * (oddMexDiagramEquiv j la).1 + 1 by omega]; exact (oddMexDiagramEquiv j la).2.2
  rw [phiDiagramEquiv_apply_coe, colLen_zero_phiPairMap j _ hnot,
    ← colLen_zero_oddMexDiagramEquiv j la]

/-- Small-part multiplicity preservation under `phiDiagramEquiv` (`r ≤ j`). -/
theorem rowMult_phiDiagramEquiv_of_le (j : ℕ) (la : {la : YoungDiagram // la.IsOddMexFrom j})
    {r : ℕ} (hr : r ≤ j) : (phiDiagramEquiv j la).1.rowMult r = la.1.rowMult r := by
  rw [phiDiagramEquiv_apply_coe, rowMult_phiPairMap_of_le j _ _ hr,
    rowMult_oddMexDiagramEquiv_of_le j la hr]

/-- Part-`j` containment preservation under `phiDiagramEquiv`. -/
theorem hasPartDiagram_phiDiagramEquiv_iff (j : ℕ) (la : {la : YoungDiagram // la.IsOddMexFrom j}) :
    hasPartDiagram (phiDiagramEquiv j la).1 j ↔ hasPartDiagram la.1 j := by
  rw [hasPartDiagram_iff, hasPartDiagram_iff, rowMult_phiDiagramEquiv_of_le j la le_rfl]

/-- Graded bijection between odd-`j`-mex and Frobenius-avoiding partitions of `n`. -/
noncomputable def phiPartEquiv (j n : ℕ) :
    {p : n.Partition // IsOddMexPart p j} ≃ {p : n.Partition // AvoidsFrobPart p j} where
  toFun p :=
    let la : {la : YoungDiagram // la.IsOddMexFrom j} :=
      ⟨ofPartition p.1, (isOddMexPart_ofPartition p.1 j).mpr p.2⟩
    let μ := phiDiagramEquiv j la
    have hc : μ.1.card = n := (card_phiDiagramEquiv j la).trans (card_ofPartition p.1)
    ⟨μ.1.toPartition hc, (avoidsFrobPart_toPartition μ.1 hc j).mpr μ.2⟩
  invFun q :=
    let μ : {μ : YoungDiagram // μ.AvoidsFrobeniusTop j} :=
      ⟨ofPartition q.1, (avoidsFrobPart_ofPartition q.1 j).mpr q.2⟩
    let la := (phiDiagramEquiv j).symm μ
    have hc : la.1.card = n := by
      have h := card_phiDiagramEquiv j la; rw [(phiDiagramEquiv j).apply_symm_apply] at h
      exact h.symm.trans (card_ofPartition q.1)
    ⟨la.1.toPartition hc, (isOddMexPart_toPartition la.1 hc j).mpr la.2⟩
  left_inv _ := Subtype.ext <| ofPartition_injective <| by
    dsimp only; simp only [ofPartition_toPartition, Subtype.eta, Equiv.symm_apply_apply]
  right_inv _ := Subtype.ext <| ofPartition_injective <| by
    dsimp only; simp only [ofPartition_toPartition, Subtype.eta, Equiv.apply_symm_apply]

/-- Young diagram of `phiPartEquiv j n p`. -/
@[simp] theorem ofPartition_phiPartEquiv_apply (j n : ℕ)
    (p : {p : n.Partition // IsOddMexPart p j}) :
    ofPartition (phiPartEquiv j n p : n.Partition) =
      (phiDiagramEquiv j ⟨ofPartition p.1, (isOddMexPart_ofPartition p.1 j).mpr p.2⟩).1 := by
  simp only [phiPartEquiv, Equiv.coe_fn_mk, ofPartition_toPartition]
/-- Young diagram of `(phiPartEquiv j n).symm q`. -/
@[simp] theorem ofPartition_phiPartEquiv_symm_apply (j n : ℕ)
    (q : {p : n.Partition // AvoidsFrobPart p j}) :
    ofPartition ((phiPartEquiv j n).symm q : n.Partition) =
      ((phiDiagramEquiv j).symm ⟨ofPartition q.1, (avoidsFrobPart_ofPartition q.1 j).mpr q.2⟩).1 :=
  by simp only [phiPartEquiv, Equiv.coe_fn_symm_mk, ofPartition_toPartition]

/-- Part-`j` containment preservation under `phiPartEquiv j n`. -/
theorem hasPart_phiPartEquiv_iff (j n : ℕ) (p : {p : n.Partition // IsOddMexPart p j}) :
    hasPart (phiPartEquiv j n p : n.Partition) j ↔ hasPart p.1 j := by
  rw [← hasPartDiagram_ofPartition, ofPartition_phiPartEquiv_apply,
    hasPartDiagram_phiDiagramEquiv_iff, hasPartDiagram_ofPartition]

/-- Graded bijection between `ℳ_j ∩ 𝒫̄_j` and `ℱ_j ∩ 𝒫̄_j` on partitions of `n`. -/
noncomputable def phiPartHasPartEquiv (j n : ℕ) :
    {p : n.Partition // IsOddMexPart p j ∧ hasPart p j} ≃
      {p : n.Partition // AvoidsFrobPart p j ∧ hasPart p j} where
  toFun p :=
    let q := phiPartEquiv j n ⟨p.1, p.2.1⟩
    ⟨q.1, q.2, (hasPart_phiPartEquiv_iff j n ⟨p.1, p.2.1⟩).mpr p.2.2⟩
  invFun q :=
    let p := (phiPartEquiv j n).symm ⟨q.1, q.2.1⟩
    ⟨p.1, p.2, by
      have h := hasPart_phiPartEquiv_iff j n p; rw [(phiPartEquiv j n).apply_symm_apply] at h
      exact h.mp q.2.2⟩
  left_inv p := by
    ext1; dsimp only; exact congrArg Subtype.val ((phiPartEquiv j n).symm_apply_apply ⟨p.1, p.2.1⟩)
  right_inv q := by
    ext1; dsimp only; exact congrArg Subtype.val ((phiPartEquiv j n).apply_symm_apply ⟨q.1, q.2.1⟩)

/-- Underlying partition of `phiPartHasPartEquiv j n p`. -/
@[simp] theorem phiPartHasPartEquiv_apply_coe (j n : ℕ)
    (p : {p : n.Partition // IsOddMexPart p j ∧ hasPart p j}) :
    (phiPartHasPartEquiv j n p : n.Partition) =
      (phiPartEquiv j n ⟨p.1, p.2.1⟩ : n.Partition) := by rfl
/-- Underlying partition of `(phiPartHasPartEquiv j n).symm q`. -/
@[simp] theorem phiPartHasPartEquiv_symm_apply_coe (j n : ℕ)
    (q : {p : n.Partition // AvoidsFrobPart p j ∧ hasPart p j}) :
    ((phiPartHasPartEquiv j n).symm q : n.Partition) =
      ((phiPartEquiv j n).symm ⟨q.1, q.2.1⟩ : n.Partition) := by rfl

/-- Equinumerosity between partitions of `n` in `ℳ_j` and partitions of `n` in `ℱ_j`. -/
theorem thm_mainbis (j n : ℕ) :
    #{p : n.Partition | IsOddMexPart p j} = #{p : n.Partition | AvoidsFrobPart p j} := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]; exact Fintype.card_congr (phiPartEquiv j n)

/-- Equinumerosity between partitions of `n` in `ℳ_j ∩ 𝒫̄_j` and `ℱ_j ∩ 𝒫̄_j`. -/
theorem card_isOddMexPart_and_hasPart_eq (j n : ℕ) :
    #{p : n.Partition | IsOddMexPart p j ∧ hasPart p j} =
      #{p : n.Partition | AvoidsFrobPart p j ∧ hasPart p j} := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (phiPartHasPartEquiv j n)

/-! ### Empty-Diagram Staircase Orbit and Concrete Partition Orbit Evaluations -/

private theorem frobeniusCritIdx_shiftedStaircase_two_mul (s u : ℕ) :
    (shiftedStaircase s (2 * u)).frobeniusCritIdx s = u ∧
      (shiftedStaircase s (2 * u)).AvoidsFrobeniusTop s := by
  have hcrit : (shiftedStaircase s (2 * u)).frobeniusCritIdx s = u := le_antisymm
    (by by_contra! hlt; have hrow := lt_frobeniusCritIdx_iff_le_rowLen.mp hlt
        rw [rowLen_shiftedStaircase] at hrow; split_ifs at hrow <;> omega)
    (by rcases Nat.eq_zero_or_pos u with rfl | hu
        · omega
        · have hlt : u - 1 < (shiftedStaircase s (2 * u)).frobeniusCritIdx s := by
            rw [lt_frobeniusCritIdx_iff_le_rowLen, rowLen_shiftedStaircase,
              ite_eq_left_iff.mpr fun h ↦ by omega]; omega
          omega)
  refine ⟨hcrit, ?_⟩; rw [avoidsFrobeniusTop_iff_strict, hcrit]; intro hu
  rw [rowLen_shiftedStaircase, ite_eq_left_iff.mpr fun h ↦ by omega]; omega

/-- Single `phiStep j` transition on `(k, ⊥)` for `1 ≤ k`. -/
theorem phiStep_bot_of_pos (j : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    phiStep j (k, ⊥) = (k - 1, shiftedStaircase (j + 2 * (k - 1)) 2) := by
  obtain ⟨hcrit0, hav0⟩ := frobeniusCritIdx_shiftedStaircase_two_mul (j + 2 * (k - 1) + 2) 0
  rw [mul_zero, shiftedStaircase_zero] at hcrit0 hav0
  have hav_bot : (⊥ : YoungDiagram).AvoidsFrobeniusTop (j + 2 * k) := by
    rwa [show j + 2 * (k - 1) + 2 = j + 2 * k by omega] at hav0
  rw [phiStep_of_pos_of_avoidsFrobeniusTop j hk hav_bot, Prod.mk.injEq]
  refine ⟨rfl, rowLen_injective (funext fun i ↦ ?_)⟩
  have hcol0 : (⊥ : YoungDiagram).colLen (j + 2 * (k - 1)) = 0 := by simp
  have hrb : ∀ m, (⊥ : YoungDiagram).rowLen m = 0 := fun _ ↦ by simp
  rw [rowLen_phiCase2Diag hav0 i, hcrit0, hcol0, rowLen_shiftedStaircase]
  simp only [hrb]; split_ifs <;> omega

/-- For `u ≤ 1` and `u ≤ k`, `(phiStep j)^[u] (k, ⊥)` equals
`(k - u, shiftedStaircase (j + 2 * (k - u)) (2 * u))`. -/
theorem phiStep_iter_bot_of_le_one (j k : ℕ) {u : ℕ} (hu1 : u ≤ 1) (huk : u ≤ k) :
    (phiStep j)^[u] (k, ⊥) = (k - u, shiftedStaircase (j + 2 * (k - u)) (2 * u)) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl
  · simp [shiftedStaircase_zero]
  · simpa using phiStep_bot_of_pos j huk

/-- For `k ≤ 1`, `phiIterCount j k ⊥ = k` and `phiPairMap j k ⊥ = shiftedStaircase j (2 * k)`. -/
theorem phiPairMap_bot_of_le_one (j : ℕ) {k : ℕ} (hk : k ≤ 1) :
    phiIterCount j k ⊥ = k ∧ phiPairMap j k ⊥ = shiftedStaircase j (2 * k) := by
  have hnot : ¬ hasPartDiagram ⊥ (1 + j + 2 * k) := by rw [hasPartDiagram_bot]; omega
  have hN : (phiStep j)^[k] (k, ⊥) = (0, shiftedStaircase j (2 * k)) := by
    simpa using phiStep_iter_bot_of_le_one j k hk le_rfl
  obtain ⟨_, hav⟩ := frobeniusCritIdx_shiftedStaircase_two_mul j k
  refine phiIterCount_eq_of_stopping j k hnot hN hav fun m hm ↦ ?_; have hm0 : m = 0 := by omega
  subst hm0; rintro ⟨h0, _⟩; dsimp only [Function.iterate_zero, id_eq] at h0; omega

private def vecAt {m : ℕ} (f : Fin m → ℕ) (i : ℕ) : ℕ := if hi : i < m then f ⟨i, hi⟩ else 0
private theorem rowLen_ofRowLensFin_eq_vecAt {m : ℕ} (f : Fin m → ℕ) (hf : Antitone f) (i : ℕ) :
    (ofRowLensFin f hf).rowLen i = vecAt f i := by
  dsimp only [vecAt]; split_ifs with hi
  · exact rowLen_ofRowLensFin f hf ⟨i, hi⟩
  · exact rowLen_ofRowLensFin_eq_zero_of_le f hf (by omega)

private theorem crit_of_vecAt {m : ℕ} (f : Fin m → ℕ) (hf : Antitone f) (s d : ℕ)
    (hd : 0 < d) (hge : d + s ≤ vecAt f (d - 1)) (hlt : vecAt f d < d + 1 + s) :
    (ofRowLensFin f hf).frobeniusCritIdx s = d := by
  rw [← rowLen_ofRowLensFin_eq_vecAt f hf] at hge hlt
  refine le_antisymm (by by_contra! h; have := lt_frobeniusCritIdx_iff_le_rowLen.mp h; omega) ?_
  have hge' : d - 1 + 1 + s ≤ (ofRowLensFin f hf).rowLen (d - 1) := by omega
  have := lt_frobeniusCritIdx_iff_le_rowLen.mpr hge'; omega

private theorem avoidsFrob_of_vecAt {m : ℕ} (f : Fin m → ℕ) (hf : Antitone f) (s d : ℕ)
    (h : 0 < d ∧ d + s < vecAt f (d - 1) ∧ vecAt f d < d + 1 + s) :
    (ofRowLensFin f hf).frobeniusCritIdx s = d ∧ (ofRowLensFin f hf).AvoidsFrobeniusTop s := by
  have hc := crit_of_vecAt f hf s d h.1 (by omega) h.2.2
  exact ⟨hc, by rw [avoidsFrobeniusTop_iff_strict, hc]; intro _
                rw [rowLen_ofRowLensFin_eq_vecAt]; exact h.2.1⟩

private theorem colLen_of_vecAt {m : ℕ} (f : Fin m → ℕ) (hf : Antitone f) (s t : ℕ)
    (ht : 0 < t) (hgt : s < vecAt f (t - 1)) (hle : vecAt f t ≤ s) :
    (ofRowLensFin f hf).colLen s = t := by
  rw [← rowLen_ofRowLensFin_eq_vecAt f hf] at hgt hle
  refine le_antisymm ?_ (by have := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hgt); omega)
  by_contra! h; have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr h)
  have := (ofRowLensFin f hf).rowLen_anti t ((ofRowLensFin f hf).colLen s - 1) (by omega); omega

private theorem ex_step_case1 {m : ℕ} {f g : Fin m → ℕ} {hf : Antitone f} {hg : Antitone g}
    (j k d t : ℕ)
    (h : 0 < d ∧ vecAt f (d - 1) = d + j + 2 * k ∧ vecAt f d < d + 1 + (j + 2 * k) ∧ 0 < t ∧
      j + 2 * k < vecAt f (t - 1) ∧ vecAt f t ≤ j + 2 * k ∧ ∀ i : Fin m,
        (if (i : ℕ) < d - 1 then vecAt f i + 1 else if (i : ℕ) < t - 1 then vecAt f ((i : ℕ) + 1)
         else if (i : ℕ) = t - 1 then 1 + j + 2 * k else vecAt f i) = vecAt g i) :
    ¬ (ofRowLensFin f hf).AvoidsFrobeniusTop (j + 2 * k) ∧
      phiStep j (k, ofRowLensFin f hf) = (k, ofRowLensFin g hg) := by
  obtain ⟨hd, hd_eq, hd_lt, ht, ht_gt, ht_le, hrows⟩ := h
  set A := ofRowLensFin f hf
  have hcrit : A.frobeniusCritIdx (j + 2 * k) = d :=
    crit_of_vecAt f hf (j + 2 * k) d hd (by omega) hd_lt
  have hnot : ¬ A.AvoidsFrobeniusTop (j + 2 * k) := (not_avoidsFrobeniusTop_iff A _).mpr
    ⟨by omega, by rw [hcrit, rowLen_ofRowLensFin_eq_vecAt]; omega⟩
  have hcol : A.colLen (j + 2 * k) = t := colLen_of_vecAt f hf (j + 2 * k) t ht ht_gt ht_le
  have hfst : (phiStep j (k, A)).1 = k := by rw [phiStep_of_not_avoidsFrobeniusTop j k hnot]
  have hA0 : A.colLen 0 ≤ m := colLen_zero_ofRowLensFin_le f hf
  have hcol0 : (phiStep j (k, A)).2.colLen 0 ≤ m := by
    have hlen := pairLen_phiStep j (k, A); rw [pairLen_def, hfst, pairLen_mk] at hlen; omega
  refine ⟨hnot, Prod.ext hfst (rowLen_injective (funext fun i ↦ ?_))⟩
  by_cases hi : i < m
  · rw [rowLen_phiStep_case1 j k hnot i, hcrit, hcol]
    simp only [A, rowLen_ofRowLensFin_eq_vecAt]; exact hrows ⟨i, hi⟩
  · rw [rowLen_eq_zero_of_colLen_le (by omega), rowLen_ofRowLensFin_eq_zero_of_le g hg (by omega)]

private theorem ex_step_case2 {m : ℕ} {f : Fin m → ℕ} {g : Fin (m + 2) → ℕ} {hf : Antitone f}
    {hg : Antitone g} (j k d t : ℕ)
    (h : 0 < d ∧ d + (j + 2 * k + 2) < vecAt f (d - 1) ∧ vecAt f d < d + 1 + (j + 2 * k + 2) ∧
      0 < t ∧ j + 2 * k < vecAt f (t - 1) ∧ vecAt f t ≤ j + 2 * k ∧ ∀ i : Fin (m + 2),
        (if (i : ℕ) < d then vecAt f i - 1 else if (i : ℕ) = d then d + j + 2 * k + 2
         else if (i : ℕ) < t + 1 then vecAt f ((i : ℕ) - 1)
         else if (i : ℕ) = t + 1 then 1 + j + 2 * k else vecAt f ((i : ℕ) - 2)) = vecAt g i) :
    phiStep j (k + 1, ofRowLensFin f hf) = (k, ofRowLensFin g hg) := by
  obtain ⟨hd, hd_gt, hd_lt, ht, ht_gt, ht_le, hrows⟩ := h
  set A := ofRowLensFin f hf
  have hcrit : A.frobeniusCritIdx (j + 2 * k + 2) = d :=
    crit_of_vecAt f hf (j + 2 * k + 2) d hd (by omega) hd_lt
  have hav : A.AvoidsFrobeniusTop (j + 2 * k + 2) := by
    rw [avoidsFrobeniusTop_iff_strict, hcrit]; intro _; rw [rowLen_ofRowLensFin_eq_vecAt]
    exact hd_gt
  have hcol : A.colLen (j + 2 * k) = t := colLen_of_vecAt f hf (j + 2 * k) t ht ht_gt ht_le
  have hfst : (phiStep j (k + 1, A)).1 = k := by rw [phiStep_succ_of_avoidsFrobeniusTop j k hav]
  have hA0 : A.colLen 0 ≤ m := colLen_zero_ofRowLensFin_le f hf
  have hcol0 : (phiStep j (k + 1, A)).2.colLen 0 ≤ m + 2 := by
    have hlen := pairLen_phiStep j (k + 1, A); rw [pairLen_def, hfst, pairLen_mk] at hlen; omega
  refine Prod.ext hfst (rowLen_injective (funext fun i ↦ ?_))
  by_cases hi : i < m + 2
  · rw [rowLen_phiStep_case2 j k hav i, hcrit, hcol]
    simp only [A, rowLen_ofRowLensFin_eq_vecAt]; exact hrows ⟨i, hi⟩
  · rw [rowLen_eq_zero_of_colLen_le (by omega), rowLen_ofRowLensFin_eq_zero_of_le g hg (by omega)]

private theorem not_hasPartDiagram_ofRowLensFin {n m : ℕ} (f : Fin n → ℕ) (hf : Antitone f)
    (h : 0 < m ∧ ∀ i : Fin n, f i ≠ m) : ¬ hasPartDiagram (ofRowLensFin f hf) m := by
  rw [not_hasPartDiagram_of_pos h.1, rowMult_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ hrow; rw [rowLen_ofRowLensFin_eq_vecAt, vecAt] at hrow
  split_ifs at hrow with hi
  · exact h.2 ⟨i, hi⟩ hrow
  · omega

/-- Counterexample at `j = 0, k = 2` showing `(phiStep 0)^[2] (2, ⊥) = (0, (3, 3, 3, 1)) ≠
(0, shiftedStaircase 0 4)` and `phiPairMap 0 2 ⊥ = (4, 4, 1, 1) ≠ shiftedStaircase 0 4`. -/
theorem ex_bot_counterexample :
    let s1 := ofRowLensFin ![4, 3] (Fin.antitone_iff_succ_le.mpr (by decide))
    let s2 := ofRowLensFin ![3, 3, 3, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
    let μ := ofRowLensFin ![4, 4, 1, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
    phiStep 0 (2, ⊥) = (1, s1) ∧ (phiStep 0)^[2] (2, ⊥) = (0, s2) ∧
      (phiStep 0)^[2] (2, ⊥) ≠ (0, shiftedStaircase 0 4) ∧
      phiIterCount 0 2 ⊥ = 3 ∧ phiPairMap 0 2 ⊥ = μ ∧
      phiPairMap 0 2 ⊥ ≠ shiftedStaircase 0 4 := by
  intro s1 s2 μ
  have hs1 : shiftedStaircase 2 2 = s1 := rowLen_injective (funext fun i ↦ by
    rw [rowLen_shiftedStaircase, rowLen_ofRowLensFin_eq_vecAt, vecAt]
    split_ifs <;> first | omega | (rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl))
  have hstep1 : phiStep 0 (2, ⊥) = (1, s1) := by
    simpa [hs1] using phiStep_bot_of_pos 0 (k := 2) (by decide)
  have hstep2 : phiStep 0 (1, s1) = (0, s2) := ex_step_case2 0 0 1 2 (by decide)
  have ⟨hnot2, hstep3⟩ : ¬ s2.AvoidsFrobeniusTop (0 + 2 * 0) ∧ phiStep 0 (0, s2) = (0, μ) :=
    ex_step_case1 0 0 3 4 (by decide)
  have hi2 : (phiStep 0)^[2] (2, ⊥) = (0, s2) := by
    change phiStep 0 (phiStep 0 _) = _; rw [hstep1, hstep2]
  have hi3 : (phiStep 0)^[3] (2, ⊥) = (0, μ) := by
    change phiStep 0 ((phiStep 0)^[2] _) = _; rw [hi2, hstep3]
  have hav3 : μ.AvoidsFrobeniusTop 0 := (avoidsFrob_of_vecAt _ _ 0 2 (by decide)).2
  have hnot_bot : ¬ hasPartDiagram ⊥ (1 + 0 + 2 * 2) := by rw [hasPartDiagram_bot]; decide
  obtain ⟨hc, hp⟩ := phiIterCount_eq_of_stopping 0 2 hnot_bot hi3 hav3 fun m hm ↦ by
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
    · rintro ⟨h0, _⟩; nomatch h0
    · rw [Function.iterate_one, hstep1]; rintro ⟨h0, _⟩; nomatch h0
    · rw [hi2]; exact fun ⟨_, h⟩ ↦ hnot2 h
  have hne2 : (0, s2) ≠ (0, shiftedStaircase 0 4) := fun h ↦ by
    have hr := congrArg (fun q : ℕ × YoungDiagram ↦ q.2.rowLen 0) h; dsimp only at hr
    rw [rowLen_ofRowLensFin_eq_vecAt, rowLen_shiftedStaircase] at hr; revert hr; decide
  have hne3 : μ ≠ shiftedStaircase 0 4 := fun h ↦ by
    have hr := congrArg (fun ν : YoungDiagram ↦ ν.rowLen 1) h
    rw [rowLen_ofRowLensFin_eq_vecAt, rowLen_shiftedStaircase] at hr; revert hr; decide
  exact ⟨hstep1, hi2, by rwa [hi2], hc, hp, by rwa [hp]⟩

/-- Concrete `j = 0` orbit evaluation on `(11, 8, 7, 7, 5, 5, 4, 3, 2, 2)`. -/
theorem ex_main_j0 :
    let la := ofRowLensFin ![11, 8, 7, 7, 5, 5, 4, 3, 2, 2]
      (Fin.antitone_iff_succ_le.mpr (by decide))
    let μ1 := ofRowLensFin ![12, 9, 8, 8, 5, 4, 3, 2, 2, 1]
      (Fin.antitone_iff_succ_le.mpr (by decide))
    let μ := ofRowLensFin ![13, 10, 9, 9, 4, 3, 2, 2, 1, 1]
      (Fin.antitone_iff_succ_le.mpr (by decide))
    phiStep 0 (0, la) = (0, μ1) ∧ phiStep 0 (0, μ1) = (0, μ) ∧
      phiIterCount 0 0 la = 2 ∧ phiPairMap 0 0 la = μ ∧ psiPairMap 0 μ = (0, la) := by
  intro la μ1 μ
  have ⟨hnot0, hstep1⟩ : ¬ la.AvoidsFrobeniusTop (0 + 2 * 0) ∧ phiStep 0 (0, la) = (0, μ1) :=
    ex_step_case1 0 0 5 10 (by decide)
  have ⟨hnot1, hstep2⟩ : ¬ μ1.AvoidsFrobeniusTop (0 + 2 * 0) ∧ phiStep 0 (0, μ1) = (0, μ) :=
    ex_step_case1 0 0 5 10 (by decide)
  have hav2 : μ.AvoidsFrobeniusTop 0 := (avoidsFrob_of_vecAt _ _ 0 4 (by decide)).2
  have hnot : ¬ hasPartDiagram la 1 := not_hasPartDiagram_ofRowLensFin _ _ (by decide)
  have hi2 : (phiStep 0)^[2] (0, la) = (0, μ) := by
    change phiStep 0 (phiStep 0 _) = _; rw [hstep1, hstep2]
  obtain ⟨hc, hp⟩ := phiIterCount_eq_of_stopping 0 0 hnot hi2 hav2 fun m hm ↦ by
    rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
    · exact fun ⟨_, h⟩ ↦ hnot0 h
    · rw [Function.iterate_one, hstep1]; exact fun ⟨_, h⟩ ↦ hnot1 h
  exact ⟨hstep1, hstep2, hc, hp, by rw [← hp]; exact (psiPairMap_phiPairMap 0 0 hnot).2⟩

/-- Concrete `j = 1` orbit evaluation on `(Δ_{1, 4}, (11, 8, 7, 7, 5, 2))`. -/
theorem ex_main_j1 :
    let la := ofRowLensFin ![11, 8, 7, 7, 5, 2] (Fin.antitone_iff_succ_le.mpr (by decide))
    let s1 := ofRowLensFin ![10, 7, 7, 7, 7, 5, 4, 2] (Fin.antitone_iff_succ_le.mpr (by decide))
    let s2 := ofRowLensFin ![11, 8, 8, 7, 5, 4, 4, 2] (Fin.antitone_iff_succ_le.mpr (by decide))
    let s3 := ofRowLensFin ![12, 9, 9, 5, 4, 4, 4, 2] (Fin.antitone_iff_succ_le.mpr (by decide))
    let μ := ofRowLensFin ![11, 8, 8, 6, 5, 4, 4, 4, 2, 2]
      (Fin.antitone_iff_succ_le.mpr (by decide))
    phiStep 1 (2, la) = (1, s1) ∧ phiStep 1 (1, s1) = (1, s2) ∧
      phiStep 1 (1, s2) = (1, s3) ∧ phiStep 1 (1, s3) = (0, μ) ∧
      phiIterCount 1 2 la = 4 ∧ phiPairMap 1 2 la = μ ∧ psiPairMap 1 μ = (2, la) := by
  intro la s1 s2 s3 μ
  have hstep1 : phiStep 1 (2, la) = (1, s1) := ex_step_case2 1 1 2 5 (by decide)
  have ⟨_, hstep2⟩ : ¬ s1.AvoidsFrobeniusTop (1 + 2 * 1) ∧ phiStep 1 (1, s1) = (1, s2) :=
    ex_step_case1 1 1 4 7 (by decide)
  have ⟨_, hstep3⟩ : ¬ s2.AvoidsFrobeniusTop (1 + 2 * 1) ∧ phiStep 1 (1, s2) = (1, s3) :=
    ex_step_case1 1 1 4 7 (by decide)
  have hstep4 : phiStep 1 (1, s3) = (0, μ) := ex_step_case2 1 0 3 8 (by decide)
  have hav4 : μ.AvoidsFrobeniusTop 1 := (avoidsFrob_of_vecAt _ _ 1 4 (by decide)).2
  have hnot : ¬ hasPartDiagram la 6 := not_hasPartDiagram_ofRowLensFin _ _ (by decide)
  have hi2 : (phiStep 1)^[2] (2, la) = (1, s2) := by
    change phiStep 1 (phiStep 1 _) = _; rw [hstep1, hstep2]
  have hi3 : (phiStep 1)^[3] (2, la) = (1, s3) := by
    change phiStep 1 ((phiStep 1)^[2] _) = _; rw [hi2, hstep3]
  have hi4 : (phiStep 1)^[4] (2, la) = (0, μ) := by
    change phiStep 1 ((phiStep 1)^[3] _) = _; rw [hi3, hstep4]
  obtain ⟨hc, hp⟩ := phiIterCount_eq_of_stopping 1 2 hnot hi4 hav4 fun m hm ↦ by
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl
    · rintro ⟨h0, _⟩; nomatch h0
    · rw [Function.iterate_one, hstep1]; rintro ⟨h0, _⟩; nomatch h0
    · rw [hi2]; rintro ⟨h0, _⟩; nomatch h0
    · rw [hi3]; rintro ⟨h0, _⟩; nomatch h0
  exact ⟨hstep1, hstep2, hstep3, hstep4, hc, hp,
    by rw [← hp]; exact (psiPairMap_phiPairMap 1 2 hnot).2⟩

/-- Concrete `j = 3` orbit evaluation on `(Δ_{3, 2}, (11, 8, 7, 7, 5, 3, 2, 2))`. -/
theorem ex_main_j3 :
    let la := ofRowLensFin ![11, 8, 7, 7, 5, 3, 2, 2] (Fin.antitone_iff_succ_le.mpr (by decide))
    let s1 := ofRowLensFin ![10, 7, 7, 7, 7, 5, 4, 3, 2, 2]
      (Fin.antitone_iff_succ_le.mpr (by decide))
    let s2 := ofRowLensFin ![11, 8, 8, 7, 5, 4, 4, 3, 2, 2]
      (Fin.antitone_iff_succ_le.mpr (by decide))
    let μ := ofRowLensFin ![12, 9, 9, 5, 4, 4, 4, 3, 2, 2]
      (Fin.antitone_iff_succ_le.mpr (by decide))
    phiStep 3 (1, la) = (0, s1) ∧ phiStep 3 (0, s1) = (0, s2) ∧
      phiStep 3 (0, s2) = (0, μ) ∧ phiIterCount 3 1 la = 3 ∧
      phiPairMap 3 1 la = μ ∧ psiPairMap 3 μ = (1, la) := by
  intro la s1 s2 μ; have hstep1 : phiStep 3 (1, la) = (0, s1) := ex_step_case2 3 0 2 5 (by decide)
  have ⟨hnot1, hstep2⟩ : ¬ s1.AvoidsFrobeniusTop (3 + 2 * 0) ∧ phiStep 3 (0, s1) = (0, s2) :=
    ex_step_case1 3 0 4 7 (by decide)
  have ⟨hnot2, hstep3⟩ : ¬ s2.AvoidsFrobeniusTop (3 + 2 * 0) ∧ phiStep 3 (0, s2) = (0, μ) :=
    ex_step_case1 3 0 4 7 (by decide)
  have hav3 : μ.AvoidsFrobeniusTop 3 := (avoidsFrob_of_vecAt _ _ 3 3 (by decide)).2
  have hnot : ¬ hasPartDiagram la 6 := not_hasPartDiagram_ofRowLensFin _ _ (by decide)
  have hi2 : (phiStep 3)^[2] (1, la) = (0, s2) := by
    change phiStep 3 (phiStep 3 _) = _; rw [hstep1, hstep2]
  have hi3 : (phiStep 3)^[3] (1, la) = (0, μ) := by
    change phiStep 3 ((phiStep 3)^[2] _) = _; rw [hi2, hstep3]
  obtain ⟨hc, hp⟩ := phiIterCount_eq_of_stopping 3 1 hnot hi3 hav3 fun m hm ↦ by
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
    · rintro ⟨h0, _⟩; nomatch h0
    · rw [Function.iterate_one, hstep1]; exact fun ⟨_, h⟩ ↦ hnot1 h
    · rw [hi2]; exact fun ⟨_, h⟩ ↦ hnot2 h
  exact ⟨hstep1, hstep2, hstep3, hc, hp, by rw [← hp]; exact (psiPairMap_phiPairMap 3 1 hnot).2⟩

/-- Concrete `j = 5` orbit evaluation on `(Δ_{5, 0}, (11, 8, 7, 7, 5, 5, 4, 3, 2, 2))`. -/
theorem ex_main_j5 :
    let la := ofRowLensFin ![11, 8, 7, 7, 5, 5, 4, 3, 2, 2]
      (Fin.antitone_iff_succ_le.mpr (by decide))
    la.frobeniusCritIdx 5 = 2 ∧ la.AvoidsFrobeniusTop 5 ∧
      phiIterCount 5 0 la = 0 ∧ phiPairMap 5 0 la = la ∧ psiPairMap 5 la = (0, la) := by
  intro la
  have ⟨hd, hav⟩ : la.frobeniusCritIdx 5 = 2 ∧ la.AvoidsFrobeniusTop 5 :=
    avoidsFrob_of_vecAt _ _ 5 2 (by decide)
  have hnot : ¬ hasPartDiagram la 6 := not_hasPartDiagram_ofRowLensFin _ _ (by decide)
  obtain ⟨hc, hp⟩ := phiIterCount_eq_of_stopping 5 0 (N := 0) hnot rfl hav fun _ hm ↦ by omega
  have hpsi := (psiPairMap_phiPairMap 5 0 hnot).2; rw [hp] at hpsi
  exact ⟨hd, hav, hc, hp, hpsi⟩

private theorem rowMult_ofRowLensFin_eq' {n k : ℕ} (f : Fin n → ℕ) (hf : Antitone f)
    (hk : 0 < k) : (ofRowLensFin f hf).rowMult k = #{i : Fin n | f i = k} := by
  rw [rowMult_def]
  refine Finset.card_bij (fun i hi ↦ ⟨i, (Finset.mem_range.mp
      (Finset.mem_filter.mp hi).1).trans_le (colLen_zero_ofRowLensFin_le f hf)⟩)
    (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ by injection h) (fun i hi ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hi ⊢
    rw [← rowLen_ofRowLensFin f hf ⟨i, _⟩]; exact hi.2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hrow : (ofRowLensFin f hf).rowLen i = k := by rw [rowLen_ofRowLensFin f hf i]; exact hi
    have hlt : (i : ℕ) < (ofRowLensFin f hf).colLen 0 :=
      mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega))
    exact ⟨i.val, ⟨Finset.mem_range.mpr hlt, hrow⟩, Fin.ext rfl⟩

/-- Complete odd-`j`-mex classification for `la = (11, 8, 7, 7, 5, 5, 4, 3, 2, 2)`:
`la ∈ ℳ_j` iff `j ∉ {2, 4, 7, 10}`, with the shifted-staircase decompositions for `j = 6` and
`j ≥ 8, j ≠ 10`. -/
theorem ex_main_decomp_all :
    let la := ofRowLensFin ![11, 8, 7, 7, 5, 5, 4, 3, 2, 2]
      (Fin.antitone_iff_succ_le.mpr (by decide))
    let rem6 := ofRowLensFin ![11, 7, 5, 5, 4, 3, 2, 2]
      (Fin.antitone_iff_succ_le.mpr (by decide))
    (∀ j : ℕ, la.IsOddMexFrom j ↔ j ≠ 2 ∧ j ≠ 4 ∧ j ≠ 7 ∧ j ≠ 10) ∧
      (∃ h6 : la.IsOddMexFrom 6,
        (oddMexDiagramEquiv 6 ⟨la, h6⟩).1 = 1 ∧
        ((oddMexDiagramEquiv 6 ⟨la, h6⟩).2 : YoungDiagram) = rem6) ∧
      (∀ j ≥ 8, j ≠ 10 → ∃ hj : la.IsOddMexFrom j,
        (oddMexDiagramEquiv j ⟨la, hj⟩).1 = 0 ∧
        ((oddMexDiagramEquiv j ⟨la, hj⟩).2 : YoungDiagram) = la) := by
  intro la rem6
  have hlt12 : ∀ {j}, 11 ≤ j → la.mexFrom j = j + 1 := fun {j} hj ↦ by
    rw [YoungDiagram.mexFrom_eq_iff]
    refine ⟨by omega, ?_, fun _ _ _ ↦ by omega⟩
    rw [rowMult_ofRowLensFin_eq' _ _ (by omega), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _; fin_cases i <;> dsimp <;> omega
  have hm_small : ∀ {j : ℕ} (hj : j ≤ 10),
      la.mexFrom j = [1, 6, 6, 6, 6, 6, 9, 9, 9, 10, 12].getD j 0 := fun {j} hj ↦ by
    rw [YoungDiagram.mexFrom_eq_iff]
    have hgt : (j : ℕ) < [1, 6, 6, 6, 6, 6, 9, 9, 9, 10, 12].getD j 0 :=
      (by decide : ∀ a : Fin 11, (a : ℕ) < [1, 6, 6, 6, 6, 6, 9, 9, 9, 10, 12].getD a 0)
        ⟨j, by omega⟩
    have hzero : la.rowMult ([1, 6, 6, 6, 6, 6, 9, 9, 9, 10, 12].getD j 0) = 0 := by
      rw [rowMult_ofRowLensFin_eq' _ _ (by omega)]
      exact (by decide : ∀ a : Fin 11,
        #{i : Fin 10 | ![11, 8, 7, 7, 5, 5, 4, 3, 2, 2] i =
          [1, 6, 6, 6, 6, 6, 9, 9, 9, 10, 12].getD a 0} = 0) ⟨j, by omega⟩
    refine ⟨hgt, hzero, fun t ht1 ht2 ↦ ?_⟩
    have hle12 : [1, 6, 6, 6, 6, 6, 9, 9, 9, 10, 12].getD j 0 ≤ 12 :=
      (by decide : ∀ a : Fin 11, [1, 6, 6, 6, 6, 6, 9, 9, 9, 10, 12].getD a 0 ≤ 12) ⟨j, by omega⟩
    have ht12 : t < 12 := by omega
    rw [rowMult_ofRowLensFin_eq' _ _ (by omega), Finset.card_pos]
    have hdec : ∀ (a : Fin 11) (b : Fin 12),
        (a : ℕ) < b → (b : ℕ) < [1, 6, 6, 6, 6, 6, 9, 9, 9, 10, 12].getD a 0 →
          (Finset.univ.filter fun i : Fin 10 ↦
            ![11, 8, 7, 7, 5, 5, 4, 3, 2, 2] i = (b : ℕ)).Nonempty := by decide
    exact hdec ⟨j, by omega⟩ ⟨t, ht12⟩ ht1 ht2
  have hiff : ∀ j : ℕ, la.IsOddMexFrom j ↔ j ≠ 2 ∧ j ≠ 4 ∧ j ≠ 7 ∧ j ≠ 10 := fun j ↦ by
    rw [isOddMexFrom_parity_iff]
    by_cases hj : j ≤ 10
    · rw [hm_small hj]
      have hpar : ∀ a : Fin 11,
          ([1, 6, 6, 6, 6, 6, 9, 9, 9, 10, 12].getD a 0 % 2 ≠ (a : ℕ) % 2 ↔
            (a : ℕ) ≠ 2 ∧ (a : ℕ) ≠ 4 ∧ (a : ℕ) ≠ 7 ∧ (a : ℕ) ≠ 10) := by decide
      exact hpar ⟨j, by omega⟩
    · rw [hlt12 (by omega)]; omega
  have h6 : la.IsOddMexFrom 6 := (hiff 6).mpr (by decide)
  have hk6 : (oddMexDiagramEquiv 6 ⟨la, h6⟩).1 = 1 := by
    rw [oddMexDiagramEquiv_fst, hm_small (by decide)]; decide
  have hrem6 : ((oddMexDiagramEquiv 6 ⟨la, h6⟩).2 : YoungDiagram) = rem6 := by
    rw [oddMexDiagramEquiv_snd_coe, hk6]; refine eq_iff_forall_rowMult.mpr fun r ↦ ?_
    rw [rowMult_sdiffParts]; rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · by_cases hr11 : r ≤ 11
      · interval_cases r <;> (rw [rowMult_ofRowLensFin_eq' _ _ (by decide),
          rowMult_ofRowLensFin_eq' _ _ (by decide), rowMult_shiftedStaircase]; decide)
      · rw [rowMult_ofRowLensFin_eq' _ _ hr, rowMult_ofRowLensFin_eq' _ _ hr]
        have hc0 : ∀ {m : ℕ} (g : Fin m → ℕ), (∀ i, g i < r) → #{i : Fin m | g i = r} = 0 :=
          fun g hg ↦ Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ ↦ (hg i).ne)
        rw [hc0 _ (fun i ↦ by fin_cases i <;> dsimp <;> omega),
          hc0 _ (fun i ↦ by fin_cases i <;> dsimp <;> omega), Nat.zero_sub]
  refine ⟨hiff, ⟨h6, hk6, hrem6⟩, fun j hj8 hj10 ↦ ?_⟩
  have hj : la.IsOddMexFrom j := (hiff j).mpr (by omega)
  have hmj : la.mexFrom j = j + 1 := by
    rcases (by omega : j = 8 ∨ j = 9 ∨ 11 ≤ j) with rfl | rfl | hj11
    · exact hm_small (by decide)
    · exact hm_small (by decide)
    · exact hlt12 hj11
  have hkj : (oddMexDiagramEquiv j ⟨la, hj⟩).1 = 0 := by
    rw [oddMexDiagramEquiv_fst, hmj]; omega
  refine ⟨hj, hkj, ?_⟩
  rw [oddMexDiagramEquiv_snd_coe, hkj, mul_zero, shiftedStaircase_zero]
  exact eq_iff_forall_rowMult.mpr fun _ ↦ by simp [rowMult_sdiffParts]

end Papers.arxiv_2203_04267
