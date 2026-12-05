module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Alderson, Benjamin Morine, "MWS and FWS
   Codes for Coordinate-Wise Weight Functions", arXiv:2207.08031 (v3),
   https://arxiv.org/abs/2207.08031. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08031.Defs
public import Papers.arxiv_2207_08031.GeneralBounds
public import Papers.arxiv_2207_08031.LeeWeight
public import Papers.arxiv_2207_08031.LeeExistence

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import TauCeti.InformationTheory.Coding.Elementary.Basic

/-!
# Table 4 Small-Parameter Lee Values, Section 2 Bounds, and Hamming Specializations

This module formalizes concrete Table 4 Lee weight-spectrum values and corresponding Section 2
length bounds of Alderson–Morine (`arXiv:2207.08031v3`) under standard Lean axioms, covering:
* dimension-1 Lee-MWS codes `M(L, 1, q) = 1` via the repetition code;
* the ternary `[32, 3]_3` $\mathcal{L}$-MWS code ($L_{\mathcal{L}}(32, 3, 3) = 13$);
* all six dimension-2 Lee-MWS codes for $q \in \{7, 11, 13, 17, 19, 23\}$ of lengths
  $16, 34, 46, 76, 86, 126$, establishing both their Table 4 $L_{\mathcal{L}}(n, 2, q)$
  values and the Section 2 Table 3 upper bounds $M(\mathcal{L}, 2, q) \le n$; and
* the Section 2 Table 1 Hamming specializations $N(H, k, q) = 2^k - 1$, $M(H, k, 2) = 2^k - 1$,
  and $M(H, 3, 3) \le 32$.

See `Papers/arxiv_2207_08031/LeeTableQuinary.lean` for the six quinary dimension-2 Table 4
values $L_{\mathcal{L}}(n, 2, 5) = 4, 6, 8, 8, 9, 9$ ($2 \le n \le 7$).

## Source correspondence

* `CoordinatewiseRevisedSept23Arxiv.tex`: Section 2 Hamming/Lee tables
  (`tab:1`, lines 263–281; `tab:3`, lines 303–331), Subsection 4.2 observations on $k = 1$
  (line 578), and Subsection 4.2 Table 4 (`table: optimap bounds for Lee Metric`, lines 580–607).

## Formalization Notes

None in this module; the false Table 4 claim $L_{\mathcal{L}}(2, 3) = 6$ (line 589) is disproved
in `Papers/arxiv_2207_08031/Errata.lean` (`table1_lee_dim_two_three_counterexample`).
-/

public section

open Finset Function Matrix Set TauCeti InformationTheory.Coding

namespace Papers.arxiv_2207_08031

local instance instFactPrimeThreeLeeTable : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
local instance instFactPrimeFiveLeeTable : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
local instance instFactPrimeSevenLeeTable : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
local instance instFactPrimeElevenLeeTable : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance instFactPrimeThirteenLeeTable : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance instFactPrimeSeventeenLeeTable : Fact (Nat.Prime 17) := ⟨by decide⟩
local instance instFactPrimeNineteenLeeTable : Fact (Nat.Prime 19) := ⟨by decide⟩
local instance instFactPrimeTwentyThreeLeeTable : Fact (Nat.Prime 23) := ⟨by decide⟩

/-! ### 1. Grid verification helpers and small-prime MWS witnesses (Table 4 & Section 2) -/

section WitnessGrids

private def natStep {α : Type*} (P : α → Bool) (f : α → ℕ) (lo : ℕ) (x : α) : Option ℕ :=
  if P x && decide (lo ≤ f x) then some (f x + 1) else none

private lemma foldlM_natStep_eq {α : Type*} (P : α → Bool) (f : α → ℕ) :
    ∀ (row : List α) (lo hi : ℕ),
      row.foldlM (natStep P f) lo = some hi →
      lo ≤ hi ∧
        (∀ x ∈ row, P x = true ∧ lo ≤ f x ∧ f x < hi) ∧
        (row.map f).Pairwise (· < ·)
  | [], lo, hi, h => by
    simp only [List.foldlM_nil, pure, Option.some.injEq] at h
    subst h
    exact ⟨le_rfl, (fun _ hx ↦ by cases hx), List.Pairwise.nil⟩
  | a :: rest, lo, hi, h => by
    rw [List.foldlM_cons] at h
    dsimp only [natStep] at h
    split_ifs at h with hcond
    · rw [Bool.and_eq_true, decide_eq_true_iff] at hcond
      obtain ⟨hPa, hloa⟩ := hcond
      obtain ⟨hlo', hrest_mem, hrest_pw⟩ := foldlM_natStep_eq P f rest (f a + 1) hi h
      refine ⟨by omega, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx_rest
        · exact ⟨hPa, hloa, by omega⟩
        · obtain ⟨hPx, hfax, hxhi⟩ := hrest_mem x hx_rest
          exact ⟨hPx, by omega, hxhi⟩
      · rw [List.map_cons, List.pairwise_cons]
        refine ⟨fun y hy ↦ ?_, hrest_pw⟩
        obtain ⟨x, hx_rest, rfl⟩ := List.mem_map.mp hy
        have := (hrest_mem x hx_rest).2.1
        omega
    · simp at h

private lemma foldlM_rows_eq {α : Type*} (P : α → Bool) (f : α → ℕ) :
    ∀ (rows : List (List α)) (lo hi : ℕ),
      rows.foldlM (fun acc row ↦ List.foldlM (natStep P f) acc row) lo = some hi →
      lo ≤ hi ∧
        (∀ row ∈ rows, ∀ x ∈ row, P x = true ∧ lo ≤ f x ∧ f x < hi) ∧
        (rows.flatten.map f).Pairwise (· < ·)
  | [], lo, hi, h => by
    simp only [List.foldlM_nil, pure, Option.some.injEq] at h
    subst h
    exact ⟨le_rfl, (fun _ hr ↦ by cases hr), List.Pairwise.nil⟩
  | r :: rs, lo, hi, h => by
    rw [List.foldlM_cons] at h
    rcases hbind : r.foldlM (natStep P f) lo with _ | mid
    · rw [hbind] at h; simp at h
    · rw [hbind] at h
      obtain ⟨hmid1, hr_mem, hr_pw⟩ := foldlM_natStep_eq P f r lo mid hbind
      obtain ⟨hmid2, hrs_mem, hrs_pw⟩ := foldlM_rows_eq P f rs mid hi h
      refine ⟨hmid1.trans hmid2, ?_, ?_⟩
      · intro row hrow x hx
        rcases List.mem_cons.mp hrow with rfl | hrow_rs
        · obtain ⟨hPx, hlox, hxmid⟩ := hr_mem x hx
          exact ⟨hPx, hlox, hxmid.trans_le hmid2⟩
        · obtain ⟨hPx, hmidx, hxhi⟩ := hrs_mem row hrow_rs x hx
          exact ⟨hPx, hmid1.trans hmidx, hxhi⟩
      · simp only [List.flatten_cons, List.map_append, List.pairwise_append]
        refine ⟨hr_pw, hrs_pw, fun y hy z hz ↦ ?_⟩
        obtain ⟨x1, hx1, rfl⟩ := List.mem_map.mp hy
        obtain ⟨x2, hx2, rfl⟩ := List.mem_map.mp hz
        obtain ⟨row, hrow, hx2r⟩ := List.mem_flatten.mp hx2
        have h1 := (hr_mem x1 hx1).2.2
        have h2 := (hrs_mem row hrow x2 hx2r).2.1
        omega

private lemma card_image_ge_of_foldlM_rows {α : Type*} (P : α → Bool) (f : α → ℕ)
    (rows : List (List α)) {S : Set ℕ} (hS : S.Finite)
    (hrows : (rows.foldlM (fun acc row ↦ List.foldlM (natStep P f) acc row) 0).isSome = true)
    (hmap : ∀ x, P x = true → f x ∈ S) :
    (rows.map List.length).sum ≤ S.ncard := by
  classical
  obtain ⟨hi, hhi⟩ := Option.isSome_iff_exists.mp hrows
  obtain ⟨_, hmem, hpw⟩ := foldlM_rows_eq P f rows 0 hi hhi
  let L : List ℕ := rows.flatten.map f
  have hnodup : L.Nodup := hpw.imp fun h ↦ Nat.ne_of_lt h
  have hsub : (L.toFinset : Set ℕ) ⊆ S := by
    intro d hd
    rw [Finset.mem_coe, List.mem_toFinset] at hd
    obtain ⟨x, hx_flat, rfl⟩ := List.mem_map.mp hd
    obtain ⟨row, hrow, hx_row⟩ := List.mem_flatten.mp hx_flat
    exact hmap x (hmem row hrow x hx_row).1
  have hcard : L.toFinset.card = (rows.map List.length).sum := by
    rw [List.toFinset_card_of_nodup hnodup]
    simp [L, List.length_flatten, Function.comp_def]
  rw [← hcard, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard hsub hS

private def leeNat (q x : ℕ) : ℕ := min (x % q) (q - x % q)

private lemma leeNat_eq_leeWeight {q : ℕ} (a : ℕ) :
    leeNat q a = ZMod.leeWeight (a : ZMod q) := by
  rw [ZMod.leeWeight_def, ZMod.val_natCast]; rfl

private lemma maxWeightSetCardAtLen_leeWeight_eq_of_witness {q n k : ℕ} [Fact q.Prime]
    (hq : 2 < q)
    (hwit : ∃ C : LinearCode (ZMod q) (Fin n),
      C.IsFullLength ∧ Module.finrank (ZMod q) C = k ∧
        (weightSet ZMod.leeWeight (C : Set (Fin n → ZMod q))).ncard = (q ^ k - 1) / 2) :
    maxWeightSetCardAtLen (ZMod q) ZMod.leeWeight n k = (q ^ k - 1) / 2 := by
  have hub : maxWeightSetCardAtLen (ZMod q) ZMod.leeWeight n k ≤ (q ^ k - 1) / 2 := by
    have h1 := maxWeightSetCardAtLen_le_maxWeightSetCard (ZMod q) ZMod.leeWeight n k
    rwa [maxWeightSetCard_leeWeight_of_two_lt hq] at h1
  obtain ⟨C, hfull, hdim, hcard⟩ := hwit
  have hbdd : BddAbove {d : ℕ | ∃ D : LinearCode (ZMod q) (Fin n),
      D.IsFullLength ∧ Module.finrank (ZMod q) D = k ∧
        (weightSet ZMod.leeWeight (D : Set (Fin n → ZMod q))).ncard = d} := by
    refine ⟨(q ^ k - 1) / 2, ?_⟩
    rintro d ⟨D, hf, hd, rfl⟩
    have hle := le_csSup (bddAbove_weightSetCard (ZMod q) ZMod.leeWeight k) ⟨n, D, hf, hd, rfl⟩
    rwa [← maxWeightSetCard_def, maxWeightSetCard_leeWeight_of_two_lt hq] at hle
  have hlb : (q ^ k - 1) / 2 ≤ maxWeightSetCardAtLen (ZMod q) ZMod.leeWeight n k := by
    rw [maxWeightSetCardAtLen_def]
    exact le_csSup hbdd ⟨C, hfull, hdim, hcard⟩
  exact le_antisymm hub hlb

private lemma leeMWS_three_col_of_grid {q a b c n : ℕ} [Fact q.Prime] (hq : 2 < q)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (_hc : 1 ≤ c) (habc : a + b + c = n)
    (rows : List (List (ℕ × ℕ)))
    (hgrid : (rows.foldlM (fun acc row ↦ List.foldlM
      (natStep (fun p : ℕ × ℕ ↦ decide (p ≠ (0, 0) ∧ p.1 < q ∧ p.2 < q))
        (fun p ↦ a * leeNat q p.1 + b * leeNat q p.2 + c * leeNat q (p.1 + 2 * p.2))) acc row)
      0).isSome = true)
    (hlen : (rows.map List.length).sum = (q ^ 2 - 1) / 2) :
    ∃ C : LinearCode (ZMod q) (Fin n),
      C.IsFullLength ∧ Module.finrank (ZMod q) C = 2 ∧ IsMWS ZMod.leeWeight C ∧
        (weightSet ZMod.leeWeight (C : Set (Fin n → ZMod q))).ncard = (q ^ 2 - 1) / 2 := by
  have hprime : q.Prime := Fact.out
  have : NeZero q := ⟨hprime.ne_zero⟩
  let cols : Fin 3 → Fin 2 → ZMod q := ![![1, 0], ![0, 1], ![1, 2]]
  let mult : Fin 3 → ℕ := ![a, b, c]
  have hsum : ∑ j : Fin 3, mult j = n := by simpa [Fin.sum_univ_three, mult] using habc
  let C0 := repeatColCode cols mult
  have hcols_ne : ∀ j : Fin 3, mult j ≠ 0 → cols j ≠ 0 := by
    intro j _ h0
    have h1 : (1 : ZMod q) ≠ 0 := one_ne_zero
    fin_cases j <;> apply h1
    · simpa [cols] using congrFun h0 0
    · simpa [cols] using congrFun h0 1
    · simpa [cols] using congrFun h0 0
  have hfull0 : C0.IsFullLength := isFullLength_repeatColCode hcols_ne
  have hinj : ∀ u : Fin 2 → ZMod q,
      (∀ j : Fin 3, mult j ≠ 0 → dotProduct u (cols j) = 0) → u = 0 := by
    intro u hu
    ext i
    fin_cases i
    · simpa [cols, dotProduct, Fin.sum_univ_two] using hu 0 (by dsimp [mult]; omega)
    · simpa [cols, dotProduct, Fin.sum_univ_two] using hu 1 (by dsimp [mult]; omega)
  have hdim0 : Module.finrank (ZMod q) C0 = 2 := finrank_repeatColCode_of_inj hinj
  let C : LinearCode (ZMod q) (Fin n) := TauCeti.reindex C0 (finCongr hsum.symm)
  have hfull : C.IsFullLength := (LinearCode.isFullLength_reindex_iff _).mpr hfull0
  have hdim : Module.finrank (ZMod q) C = 2 := by rw [TauCeti.finrank_reindex]; exact hdim0
  have hub : (weightSet ZMod.leeWeight (C : Set (Fin n → ZMod q))).ncard ≤ (q ^ 2 - 1) / 2 := by
    have hsub :=
      le_csSup (bddAbove_weightSetCard (ZMod q) ZMod.leeWeight 2) ⟨n, C, hfull, hdim, rfl⟩
    rw [← maxWeightSetCard_def, maxWeightSetCard_leeWeight_of_two_lt hq] at hsub
    exact hsub
  let P : ℕ × ℕ → Bool := fun p ↦ decide (p ≠ (0, 0) ∧ p.1 < q ∧ p.2 < q)
  let f : ℕ × ℕ → ℕ :=
    fun p ↦ a * leeNat q p.1 + b * leeNat q p.2 + c * leeNat q (p.1 + 2 * p.2)
  have hmap : ∀ p : ℕ × ℕ, P p = true →
      f p ∈ weightSet ZMod.leeWeight (C : Set (Fin n → ZMod q)) := by
    intro p hp
    rw [decide_eq_true_iff] at hp
    rcases hp with ⟨hp0, hp1, hp2⟩
    let u : Fin 2 → ZMod q := ![(p.1 : ZMod q), (p.2 : ZMod q)]
    have hu0 : u ≠ 0 := by
      intro h0
      apply hp0
      have h1 : (p.1 : ZMod q) = 0 := by simpa [u] using congrFun h0 0
      have h2 : (p.2 : ZMod q) = 0 := by simpa [u] using congrFun h0 1
      have hv1 : p.1 = 0 := by simpa [ZMod.val_natCast_of_lt hp1] using congrArg ZMod.val h1
      have hv2 : p.2 = 0 := by simpa [ZMod.val_natCast_of_lt hp2] using congrArg ZMod.val h2
      exact Prod.ext hv1 hv2
    have hmem0 : (∑ j : Fin 3, mult j * ZMod.leeWeight (dotProduct u (cols j))) ∈
        weightSet ZMod.leeWeight (C0 : Set (Fin (∑ j : Fin 3, mult j) → ZMod q)) := by
      rw [weightSet_repeatColCode_eq_of_inj ZMod.leeWeight hinj]
      exact ⟨u, hu0, rfl⟩
    have hmem : (∑ j : Fin 3, mult j * ZMod.leeWeight (dotProduct u (cols j))) ∈
        weightSet ZMod.leeWeight (C : Set (Fin n → ZMod q)) := by
      simpa [C, weightSet_reindex] using hmem0
    have hfeq : ∑ j : Fin 3, mult j * ZMod.leeWeight (dotProduct u (cols j)) = f p := by
      rw [Fin.sum_univ_three]
      have hd0 : dotProduct u (cols 0) = (p.1 : ZMod q) := by
        simp [u, cols, dotProduct, Fin.sum_univ_two]
      have hd1 : dotProduct u (cols 1) = (p.2 : ZMod q) := by
        simp [u, cols, dotProduct, Fin.sum_univ_two]
      have hd2 : dotProduct u (cols 2) = ((p.1 + 2 * p.2 : ℕ) : ZMod q) := by
        rw [dotProduct, Fin.sum_univ_two]
        change (p.1 : ZMod q) * 1 + (p.2 : ZMod q) * 2 = ((p.1 + 2 * p.2 : ℕ) : ZMod q)
        push_cast; ring
      change a * ZMod.leeWeight (dotProduct u (cols 0)) +
        b * ZMod.leeWeight (dotProduct u (cols 1)) +
        c * ZMod.leeWeight (dotProduct u (cols 2)) = f p
      rw [hd0, hd1, hd2, ← leeNat_eq_leeWeight, ← leeNat_eq_leeWeight, ← leeNat_eq_leeWeight]
    rwa [hfeq] at hmem
  have hlb := card_image_ge_of_foldlM_rows P f rows
    (weightSet_finite isCoordWeight_leeWeight _) hgrid hmap
  rw [hlen] at hlb
  have hcard : (weightSet ZMod.leeWeight (C : Set (Fin n → ZMod q))).ncard = (q ^ 2 - 1) / 2 :=
    le_antisymm hub hlb
  have hmws : IsMWS ZMod.leeWeight C := by
    rw [isMWS_leeWeight_iff hq C, hdim, hcard]
  exact ⟨C, hfull, hdim, hmws, hcard⟩

/-! ### 2. Concrete Table 4 Lee-MWS codes for `q = 3` and `q ∈ {7, 11, 13, 17, 19, 23}` -/

private def rows_three_32 : List (List (ℕ × ℕ × ℕ)) :=
  [[(1, 1, 0), (1, 1, 2), (0, 0, 1), (1, 1, 1), (1, 2, 0), (0, 1, 1), (0, 1, 0),
    (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 2, 1), (0, 1, 2), (1, 2, 2)]]

/-- Constructive `[32, 3]_3` Lee-MWS code witnessing `L_L(32, 3, 3) = 13`. -/
theorem exists_leeMWS_thirtytwo_three_three :
    ∃ C : LinearCode (ZMod 3) (Fin 32),
      C.IsFullLength ∧ Module.finrank (ZMod 3) C = 3 ∧ IsMWS ZMod.leeWeight C ∧
        (weightSet ZMod.leeWeight (C : Set (Fin 32 → ZMod 3))).ncard = 13 := by
  let cols : Fin 6 → Fin 3 → ZMod 3 :=
    ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 2, 1], ![1, 2, 0], ![1, 1, 2]]
  let mult : Fin 6 → ℕ := ![2, 1, 6, 3, 16, 4]
  have hsum : ∑ j : Fin 6, mult j = 32 := by decide
  let C0 := repeatColCode cols mult
  have hcols_ne : ∀ j : Fin 6, mult j ≠ 0 → cols j ≠ 0 := by
    intro j _ h0
    have h1 : (1 : ZMod 3) ≠ 0 := by decide
    fin_cases j <;> apply h1
    · simpa [cols] using congrFun h0 0
    · simpa [cols] using congrFun h0 1
    · simpa [cols] using congrFun h0 2
    · simpa [cols] using congrFun h0 0
    · simpa [cols] using congrFun h0 0
    · simpa [cols] using congrFun h0 0
  have hinj : ∀ u : Fin 3 → ZMod 3,
      (∀ j : Fin 6, mult j ≠ 0 → dotProduct u (cols j) = 0) → u = 0 := by
    intro u hu; ext i; fin_cases i
    · simpa [cols, dotProduct, Fin.sum_univ_three] using hu 0 (by decide)
    · simpa [cols, dotProduct, Fin.sum_univ_three] using hu 1 (by decide)
    · simpa [cols, dotProduct, Fin.sum_univ_three] using hu 2 (by decide)
  let C : LinearCode (ZMod 3) (Fin 32) := TauCeti.reindex C0 (finCongr hsum.symm)
  have hfull : C.IsFullLength :=
    (LinearCode.isFullLength_reindex_iff _).mpr (isFullLength_repeatColCode hcols_ne)
  have hdim : Module.finrank (ZMod 3) C = 3 := by
    rw [TauCeti.finrank_reindex]; exact finrank_repeatColCode_of_inj hinj
  have hub : (weightSet ZMod.leeWeight (C : Set (Fin 32 → ZMod 3))).ncard ≤ 13 := by
    have hsub :=
      le_csSup (bddAbove_weightSetCard (ZMod 3) ZMod.leeWeight 3) ⟨32, C, hfull, hdim, rfl⟩
    rw [← maxWeightSetCard_def, maxWeightSetCard_leeWeight_of_two_lt (by decide : 2 < 3)] at hsub
    exact hsub.trans (by decide)
  let P : ℕ × ℕ × ℕ → Bool := fun p ↦ decide (p ≠ (0, 0, 0) ∧ p.1 < 3 ∧ p.2.1 < 3 ∧ p.2.2 < 3)
  let f : ℕ × ℕ × ℕ → ℕ := fun p ↦
    2 * leeNat 3 p.1 + 1 * leeNat 3 p.2.1 + 6 * leeNat 3 p.2.2 +
      3 * leeNat 3 (p.1 + 2 * p.2.1 + p.2.2) + 16 * leeNat 3 (p.1 + 2 * p.2.1) +
      4 * leeNat 3 (p.1 + p.2.1 + 2 * p.2.2)
  have hgrid : (rows_three_32.foldlM
      (fun acc row ↦ List.foldlM (natStep P f) acc row) 0).isSome = true := by decide
  have hmap : ∀ p : ℕ × ℕ × ℕ, P p = true →
      f p ∈ weightSet ZMod.leeWeight (C : Set (Fin 32 → ZMod 3)) := by
    intro p hp
    rw [decide_eq_true_iff] at hp
    rcases hp with ⟨hp0, hp1, hp2, hp3⟩
    let u : Fin 3 → ZMod 3 := ![(p.1 : ZMod 3), (p.2.1 : ZMod 3), (p.2.2 : ZMod 3)]
    have hu0 : u ≠ 0 := by
      intro h0; apply hp0
      have hv1 : p.1 = 0 := by
        simpa [u, ZMod.val_natCast_of_lt hp1] using congrArg ZMod.val (congrFun h0 0)
      have hv2 : p.2.1 = 0 := by
        simpa [u, ZMod.val_natCast_of_lt hp2] using congrArg ZMod.val (congrFun h0 1)
      have hv3 : p.2.2 = 0 := by
        simpa [u, ZMod.val_natCast_of_lt hp3] using congrArg ZMod.val (congrFun h0 2)
      exact Prod.ext hv1 (Prod.ext hv2 hv3)
    have hmem0 : (∑ j : Fin 6, mult j * ZMod.leeWeight (dotProduct u (cols j))) ∈
        weightSet ZMod.leeWeight (C0 : Set (Fin (∑ j : Fin 6, mult j) → ZMod 3)) := by
      rw [weightSet_repeatColCode_eq_of_inj ZMod.leeWeight hinj]
      exact ⟨u, hu0, rfl⟩
    have hmem : (∑ j : Fin 6, mult j * ZMod.leeWeight (dotProduct u (cols j))) ∈
        weightSet ZMod.leeWeight (C : Set (Fin 32 → ZMod 3)) := by
      simpa [C, weightSet_reindex] using hmem0
    have hfeq : ∑ j : Fin 6, mult j * ZMod.leeWeight (dotProduct u (cols j)) = f p := by
      rw [Fin.sum_univ_six]
      have d0 : dotProduct u (cols 0) = (p.1 : ZMod 3) := by
        rw [dotProduct, Fin.sum_univ_three]
        change (p.1 : ZMod 3) * 1 + (p.2.1 : ZMod 3) * 0 + (p.2.2 : ZMod 3) * 0 = _
        ring
      have d1 : dotProduct u (cols 1) = (p.2.1 : ZMod 3) := by
        rw [dotProduct, Fin.sum_univ_three]
        change (p.1 : ZMod 3) * 0 + (p.2.1 : ZMod 3) * 1 + (p.2.2 : ZMod 3) * 0 = _
        ring
      have d2 : dotProduct u (cols 2) = (p.2.2 : ZMod 3) := by
        rw [dotProduct, Fin.sum_univ_three]
        change (p.1 : ZMod 3) * 0 + (p.2.1 : ZMod 3) * 0 + (p.2.2 : ZMod 3) * 1 = _
        ring
      have d3 : dotProduct u (cols 3) = ((p.1 + 2 * p.2.1 + p.2.2 : ℕ) : ZMod 3) := by
        rw [dotProduct, Fin.sum_univ_three]
        change (p.1 : ZMod 3) * 1 + (p.2.1 : ZMod 3) * 2 + (p.2.2 : ZMod 3) * 1 = _
        push_cast; ring
      have d4 : dotProduct u (cols 4) = ((p.1 + 2 * p.2.1 : ℕ) : ZMod 3) := by
        rw [dotProduct, Fin.sum_univ_three]
        change (p.1 : ZMod 3) * 1 + (p.2.1 : ZMod 3) * 2 + (p.2.2 : ZMod 3) * 0 = _
        push_cast; ring
      have d5 : dotProduct u (cols 5) = ((p.1 + p.2.1 + 2 * p.2.2 : ℕ) : ZMod 3) := by
        rw [dotProduct, Fin.sum_univ_three]
        change (p.1 : ZMod 3) * 1 + (p.2.1 : ZMod 3) * 1 + (p.2.2 : ZMod 3) * 2 = _
        push_cast; ring
      change 2 * ZMod.leeWeight (dotProduct u (cols 0)) +
        1 * ZMod.leeWeight (dotProduct u (cols 1)) +
        6 * ZMod.leeWeight (dotProduct u (cols 2)) +
        3 * ZMod.leeWeight (dotProduct u (cols 3)) +
        16 * ZMod.leeWeight (dotProduct u (cols 4)) +
        4 * ZMod.leeWeight (dotProduct u (cols 5)) = f p
      rw [d0, d1, d2, d3, d4, d5]
      simp only [← leeNat_eq_leeWeight]
      rfl
    rwa [hfeq] at hmem
  have hlb := card_image_ge_of_foldlM_rows P f rows_three_32
    (weightSet_finite isCoordWeight_leeWeight _) hgrid hmap
  have hlen : (rows_three_32.map List.length).sum = 13 := by decide
  rw [hlen] at hlb
  have hcard : (weightSet ZMod.leeWeight (C : Set (Fin 32 → ZMod 3))).ncard = 13 :=
    le_antisymm hub hlb
  have hmws : IsMWS ZMod.leeWeight C := by
    rw [isMWS_leeWeight_iff (by decide : 2 < 3) C, hdim, hcard]; decide
  exact ⟨C, hfull, hdim, hmws, hcard⟩

/-- Table 4 entry: `maxWeightSetCardAtLen (ZMod 3) ZMod.leeWeight 32 3 = 13`. -/
theorem maxWeightSetCardAtLen_leeWeight_thirtytwo_three_three :
    maxWeightSetCardAtLen (ZMod 3) ZMod.leeWeight 32 3 = 13 := by
  obtain ⟨C, hfull, hdim, _, hcard⟩ := exists_leeMWS_thirtytwo_three_three
  exact maxWeightSetCardAtLen_leeWeight_eq_of_witness (by decide : 2 < 3)
    ⟨C, hfull, hdim, hcard⟩

/-- Upper bound `M(L, 3, 3) ≤ 32` from the `[32, 3]_3` Lee-MWS code. -/
theorem minMWSLength_leeWeight_three_three_le :
    minMWSLength (ZMod 3) ZMod.leeWeight 3 ≤ 32 := by
  obtain ⟨C, hfull, hdim, hmws, _⟩ := exists_leeMWS_thirtytwo_three_three
  exact minMWSLength_le hfull hdim hmws

private def rows_seven : List (List (ℕ × ℕ)) :=
  [
    [(2, 6), (3, 2), (1, 0), (1, 3), (1, 6), (3, 6), (2, 2), (3, 5), (0, 3), (2, 0), (2, 3),
     (0, 1), (3, 1), (1, 2), (2, 5), (1, 4), (3, 0), (3, 3), (1, 1), (2, 1), (0, 2), (1, 5),
     (2, 4), (3, 4)]
  ]

/-- Constructive `[16, 2]_7` Lee-MWS code witnessing `L_L(16, 2, 7) = 24`. -/
theorem exists_leeMWS_sixteen_two_seven :
    ∃ C : LinearCode (ZMod 7) (Fin 16),
      C.IsFullLength ∧ Module.finrank (ZMod 7) C = 2 ∧ IsMWS ZMod.leeWeight C ∧
        (weightSet ZMod.leeWeight (C : Set (Fin 16 → ZMod 7))).ncard = 24 :=
  leeMWS_three_col_of_grid (q := 7) (a := 1) (b := 4) (c := 11) (n := 16)
    (by decide) (by decide) (by decide) (by decide) (by decide) rows_seven (by decide) (by decide)

/-- Table 4 entry: `maxWeightSetCardAtLen (ZMod 7) ZMod.leeWeight 16 2 = 24`. -/
theorem maxWeightSetCardAtLen_leeWeight_sixteen_two_seven :
    maxWeightSetCardAtLen (ZMod 7) ZMod.leeWeight 16 2 = 24 := by
  obtain ⟨C, hfull, hdim, _, hcard⟩ := exists_leeMWS_sixteen_two_seven
  exact maxWeightSetCardAtLen_leeWeight_eq_of_witness (by decide : 2 < 7)
    ⟨C, hfull, hdim, hcard⟩

/-- Section 2 Table 3 bound: `minMWSLength (ZMod 7) ZMod.leeWeight 2 ≤ 16`. -/
theorem minMWSLength_leeWeight_two_seven_le :
    minMWSLength (ZMod 7) ZMod.leeWeight 2 ≤ 16 := by
  obtain ⟨C, hfull, hdim, hmws, _⟩ := exists_leeMWS_sixteen_two_seven
  exact minMWSLength_le hfull hdim hmws

private def rows_eleven : List (List (ℕ × ℕ)) :=
  [
    [(2, 10), (4, 9), (5, 3), (3, 4), (1, 0), (1, 5), (1, 10), (3, 10), (3, 9), (5, 9), (4, 3),
     (5, 8), (2, 4), (4, 4), (2, 0), (0, 5), (2, 5), (0, 1), (4, 10), (2, 9), (5, 2), (3, 3),
     (4, 8), (1, 4), (5, 4), (3, 0), (1, 6), (3, 5), (1, 1), (5, 10), (1, 9), (4, 2), (2, 3)],
    [(3, 8), (0, 4), (5, 7), (4, 0), (2, 6), (4, 5), (2, 1), (5, 1), (0, 2), (3, 2), (1, 3),
     (2, 8), (1, 7), (4, 7), (5, 0), (3, 6), (5, 5), (3, 1), (4, 1), (1, 2), (2, 2), (0, 3),
     (1, 8), (2, 7), (3, 7), (4, 6), (5, 6)]
  ]

/-- Constructive `[34, 2]_11` Lee-MWS code witnessing `L_L(34, 2, 11) = 60`. -/
theorem exists_leeMWS_thirtyfour_two_eleven :
    ∃ C : LinearCode (ZMod 11) (Fin 34),
      C.IsFullLength ∧ Module.finrank (ZMod 11) C = 2 ∧ IsMWS ZMod.leeWeight C ∧
        (weightSet ZMod.leeWeight (C : Set (Fin 34 → ZMod 11))).ncard = 60 :=
  leeMWS_three_col_of_grid (q := 11) (a := 1) (b := 6) (c := 27) (n := 34)
    (by decide) (by decide) (by decide) (by decide) (by decide) rows_eleven (by decide) (by decide)

/-- Table 4 entry: `maxWeightSetCardAtLen (ZMod 11) ZMod.leeWeight 34 2 = 60`. -/
theorem maxWeightSetCardAtLen_leeWeight_thirtyfour_two_eleven :
    maxWeightSetCardAtLen (ZMod 11) ZMod.leeWeight 34 2 = 60 := by
  obtain ⟨C, hfull, hdim, _, hcard⟩ := exists_leeMWS_thirtyfour_two_eleven
  exact maxWeightSetCardAtLen_leeWeight_eq_of_witness (by decide : 2 < 11)
    ⟨C, hfull, hdim, hcard⟩

/-- Section 2 Table 3 bound: `minMWSLength (ZMod 11) ZMod.leeWeight 2 ≤ 34`. -/
theorem minMWSLength_leeWeight_two_eleven_le :
    minMWSLength (ZMod 11) ZMod.leeWeight 2 ≤ 34 := by
  obtain ⟨C, hfull, hdim, hmws, _⟩ := exists_leeMWS_thirtyfour_two_eleven
  exact minMWSLength_le hfull hdim hmws

private def rows_thirteen : List (List (ℕ × ℕ)) :=
  [
    [(2, 12), (4, 11), (6, 10), (5, 4), (3, 5), (1, 0), (1, 6), (1, 12), (3, 12), (3, 11),
     (5, 11), (5, 10), (6, 3), (4, 4), (6, 4), (2, 5), (4, 5), (2, 0), (0, 6), (2, 6), (0, 1),
     (4, 12), (2, 11), (6, 11), (4, 10), (5, 3), (3, 4), (6, 9), (1, 5), (5, 5), (3, 0), (1, 7),
     (3, 6)],
    [(1, 1), (5, 12), (1, 11), (6, 2), (3, 10), (4, 3), (2, 4), (5, 9), (0, 5), (6, 5), (4, 0),
     (2, 7), (4, 6), (2, 1), (6, 12), (0, 2), (5, 2), (2, 10), (3, 3), (1, 4), (4, 9), (1, 8),
     (6, 8), (5, 0), (3, 7), (5, 6), (3, 1), (6, 1), (1, 2), (4, 2), (1, 10), (2, 3), (0, 4)],
    [(3, 9), (2, 8), (5, 8), (6, 0), (4, 7), (6, 6), (4, 1), (5, 1), (2, 2), (3, 2), (0, 3),
     (1, 3), (1, 9), (2, 9), (3, 8), (4, 8), (5, 7), (6, 7)]
  ]

/-- Constructive `[46, 2]_13` Lee-MWS code witnessing `L_L(46, 2, 13) = 84`. -/
theorem exists_leeMWS_fortysix_two_thirteen :
    ∃ C : LinearCode (ZMod 13) (Fin 46),
      C.IsFullLength ∧ Module.finrank (ZMod 13) C = 2 ∧ IsMWS ZMod.leeWeight C ∧
        (weightSet ZMod.leeWeight (C : Set (Fin 46 → ZMod 13))).ncard = 84 :=
  leeMWS_three_col_of_grid (q := 13) (a := 1) (b := 7) (c := 38) (n := 46)
    (by decide) (by decide) (by decide) (by decide) (by decide) rows_thirteen
    (by decide) (by decide)

/-- Table 4 entry: `maxWeightSetCardAtLen (ZMod 13) ZMod.leeWeight 46 2 = 84`. -/
theorem maxWeightSetCardAtLen_leeWeight_fortysix_two_thirteen :
    maxWeightSetCardAtLen (ZMod 13) ZMod.leeWeight 46 2 = 84 := by
  obtain ⟨C, hfull, hdim, _, hcard⟩ := exists_leeMWS_fortysix_two_thirteen
  exact maxWeightSetCardAtLen_leeWeight_eq_of_witness (by decide : 2 < 13)
    ⟨C, hfull, hdim, hcard⟩

/-- Section 2 Table 3 bound: `minMWSLength (ZMod 13) ZMod.leeWeight 2 ≤ 46`. -/
theorem minMWSLength_leeWeight_two_thirteen_le :
    minMWSLength (ZMod 13) ZMod.leeWeight 2 ≤ 46 := by
  obtain ⟨C, hfull, hdim, hmws, _⟩ := exists_leeMWS_fortysix_two_thirteen
  exact minMWSLength_le hfull hdim hmws

private def rows_seventeen : List (List (ℕ × ℕ)) :=
  [
    [(2, 16), (4, 15), (6, 14), (8, 13), (7, 5), (5, 6), (3, 7), (1, 0), (1, 8), (1, 16),
     (3, 16), (3, 15), (5, 15), (5, 14), (7, 14), (7, 13), (8, 4), (6, 5), (8, 5), (4, 6),
     (6, 6), (2, 7), (4, 7), (2, 0), (0, 8), (2, 8), (0, 1), (4, 16), (2, 15), (6, 15), (4, 14),
     (8, 14), (6, 13)],
    [(7, 4), (5, 5), (8, 12), (3, 6), (7, 6), (1, 7), (5, 7), (3, 0), (1, 9), (3, 8), (1, 1),
     (5, 16), (1, 15), (7, 15), (3, 14), (8, 3), (5, 13), (6, 4), (4, 5), (7, 12), (2, 6),
     (8, 6), (0, 7), (6, 7), (4, 0), (2, 9), (4, 8), (2, 1), (6, 16), (0, 2), (8, 15), (2, 14),
     (7, 3)],
    [(4, 13), (5, 4), (3, 5), (6, 12), (1, 6), (8, 11), (1, 10), (7, 7), (5, 0), (3, 9), (5, 8),
     (3, 1), (7, 16), (1, 2), (8, 2), (1, 14), (6, 3), (3, 13), (4, 4), (2, 5), (5, 12), (0, 6),
     (7, 11), (2, 10), (8, 7), (6, 0), (4, 9), (6, 8), (4, 1), (8, 16), (2, 2), (7, 2), (0, 3)],
    [(5, 3), (2, 13), (3, 4), (1, 5), (4, 12), (1, 11), (6, 11), (3, 10), (8, 10), (7, 0),
     (5, 9), (7, 8), (5, 1), (8, 1), (3, 2), (6, 2), (1, 3), (4, 3), (1, 13), (2, 4), (0, 5),
     (3, 12), (2, 11), (5, 11), (4, 10), (7, 10), (8, 0), (6, 9), (8, 8), (6, 1), (7, 1), (4, 2),
     (5, 2)],
    [(2, 3), (3, 3), (0, 4), (1, 4), (1, 12), (2, 12), (3, 11), (4, 11), (5, 10), (6, 10),
     (7, 9), (8, 9)]
  ]

/-- Constructive `[76, 2]_17` Lee-MWS code witnessing `L_L(76, 2, 17) = 144`. -/
theorem exists_leeMWS_seventysix_two_seventeen :
    ∃ C : LinearCode (ZMod 17) (Fin 76),
      C.IsFullLength ∧ Module.finrank (ZMod 17) C = 2 ∧ IsMWS ZMod.leeWeight C ∧
        (weightSet ZMod.leeWeight (C : Set (Fin 76 → ZMod 17))).ncard = 144 :=
  leeMWS_three_col_of_grid (q := 17) (a := 1) (b := 9) (c := 66) (n := 76)
    (by decide) (by decide) (by decide) (by decide) (by decide) rows_seventeen
    (by decide) (by decide)

/-- Table 4 entry: `maxWeightSetCardAtLen (ZMod 17) ZMod.leeWeight 76 2 = 144`. -/
theorem maxWeightSetCardAtLen_leeWeight_seventysix_two_seventeen :
    maxWeightSetCardAtLen (ZMod 17) ZMod.leeWeight 76 2 = 144 := by
  obtain ⟨C, hfull, hdim, _, hcard⟩ := exists_leeMWS_seventysix_two_seventeen
  exact maxWeightSetCardAtLen_leeWeight_eq_of_witness (by decide : 2 < 17)
    ⟨C, hfull, hdim, hcard⟩

/-- Section 2 Table 3 bound: `minMWSLength (ZMod 17) ZMod.leeWeight 2 ≤ 76`. -/
theorem minMWSLength_leeWeight_two_seventeen_le :
    minMWSLength (ZMod 17) ZMod.leeWeight 2 ≤ 76 := by
  obtain ⟨C, hfull, hdim, hmws, _⟩ := exists_leeMWS_seventysix_two_seventeen
  exact minMWSLength_le hfull hdim hmws

private def rows_nineteen : List (List (ℕ × ℕ)) :=
  [
    [(2, 18), (4, 17), (6, 16), (8, 15), (9, 5), (7, 6), (5, 7), (1, 0), (3, 8), (1, 18),
     (3, 18), (1, 9), (3, 17), (5, 17), (5, 16), (7, 16), (7, 15), (9, 15), (8, 5), (9, 14),
     (6, 6), (8, 6), (4, 7), (6, 7), (2, 0), (2, 8), (4, 8), (0, 1), (4, 18), (0, 9), (2, 9),
     (2, 17), (6, 17)],
    [(4, 16), (8, 16), (6, 15), (9, 4), (7, 5), (8, 14), (5, 6), (9, 6), (3, 7), (7, 7), (3, 0),
     (1, 8), (5, 8), (1, 1), (5, 18), (1, 10), (3, 9), (1, 17), (7, 17), (3, 16), (9, 16),
     (5, 15), (8, 4), (6, 5), (7, 14), (4, 6), (9, 13), (2, 7), (8, 7), (4, 0), (0, 8), (6, 8),
     (2, 1)],
    [(6, 18), (2, 10), (4, 9), (0, 2), (8, 17), (2, 16), (9, 3), (4, 15), (7, 4), (5, 5),
     (6, 14), (3, 6), (8, 13), (1, 7), (9, 7), (5, 0), (1, 11), (7, 8), (3, 1), (7, 18), (3, 10),
     (5, 9), (1, 2), (9, 17), (1, 16), (8, 3), (3, 15), (6, 4), (4, 5), (5, 14), (2, 6), (7, 13),
     (0, 7)],
    [(9, 12), (6, 0), (2, 11), (8, 8), (4, 1), (8, 18), (4, 10), (6, 9), (2, 2), (9, 2), (0, 3),
     (7, 3), (2, 15), (5, 4), (3, 5), (4, 14), (1, 6), (6, 13), (1, 12), (8, 12), (7, 0),
     (3, 11), (9, 8), (5, 1), (9, 18), (5, 10), (7, 9), (3, 2), (8, 2), (1, 3), (6, 3), (1, 15),
     (4, 4)],
    [(2, 5), (3, 14), (0, 6), (5, 13), (2, 12), (7, 12), (8, 0), (4, 11), (9, 11), (6, 1),
     (9, 1), (6, 10), (8, 9), (4, 2), (7, 2), (2, 3), (5, 3), (0, 4), (3, 4), (1, 5), (2, 14),
     (1, 13), (4, 13), (3, 12), (6, 12), (9, 0), (5, 11), (8, 11), (7, 1), (8, 1), (7, 10),
     (9, 9), (5, 2)],
    [(6, 2), (3, 3), (4, 3), (1, 4), (2, 4), (0, 5), (1, 14), (2, 13), (3, 13), (4, 12), (5, 12),
     (6, 11), (7, 11), (8, 10), (9, 10)]
  ]

/-- Constructive `[86, 2]_19` Lee-MWS code witnessing `L_L(86, 2, 19) = 180`. -/
theorem exists_leeMWS_eightysix_two_nineteen :
    ∃ C : LinearCode (ZMod 19) (Fin 86),
      C.IsFullLength ∧ Module.finrank (ZMod 19) C = 2 ∧ IsMWS ZMod.leeWeight C ∧
        (weightSet ZMod.leeWeight (C : Set (Fin 86 → ZMod 19))).ncard = 180 :=
  leeMWS_three_col_of_grid (q := 19) (a := 1) (b := 10) (c := 75) (n := 86)
    (by decide) (by decide) (by decide) (by decide) (by decide) rows_nineteen
    (by decide) (by decide)

/-- Table 4 entry: `maxWeightSetCardAtLen (ZMod 19) ZMod.leeWeight 86 2 = 180`. -/
theorem maxWeightSetCardAtLen_leeWeight_eightysix_two_nineteen :
    maxWeightSetCardAtLen (ZMod 19) ZMod.leeWeight 86 2 = 180 := by
  obtain ⟨C, hfull, hdim, _, hcard⟩ := exists_leeMWS_eightysix_two_nineteen
  exact maxWeightSetCardAtLen_leeWeight_eq_of_witness (by decide : 2 < 19)
    ⟨C, hfull, hdim, hcard⟩

/-- Section 2 Table 3 bound: `minMWSLength (ZMod 19) ZMod.leeWeight 2 ≤ 86`. -/
theorem minMWSLength_leeWeight_two_nineteen_le :
    minMWSLength (ZMod 19) ZMod.leeWeight 2 ≤ 86 := by
  obtain ⟨C, hfull, hdim, hmws, _⟩ := exists_leeMWS_eightysix_two_nineteen
  exact minMWSLength_le hfull hdim hmws

private def rows_twentythree_a : List (List (ℕ × ℕ)) :=
  [
    [(2, 22), (4, 21), (6, 20), (8, 19), (10, 18), (11, 6), (9, 7), (7, 8), (5, 9), (1, 0),
     (3, 10), (1, 22), (3, 22), (1, 11), (3, 21), (5, 21), (5, 20), (7, 20), (7, 19), (9, 19),
     (9, 18), (11, 18), (10, 6), (11, 17), (8, 7), (10, 7), (6, 8), (8, 8), (4, 9), (6, 9),
     (2, 0), (2, 10), (4, 10)],
    [(0, 1), (4, 22), (0, 11), (2, 11), (2, 21), (6, 21), (4, 20), (8, 20), (6, 19), (10, 19),
     (8, 18), (11, 5), (9, 6), (10, 17), (7, 7), (11, 7), (5, 8), (9, 8), (3, 9), (7, 9), (3, 0),
     (1, 10), (5, 10), (1, 1), (5, 22), (1, 12), (3, 11), (1, 21), (7, 21), (3, 20), (9, 20),
     (5, 19), (11, 19)],
    [(7, 18), (10, 5), (8, 6), (9, 17), (6, 7), (11, 16), (4, 8), (10, 8), (2, 9), (8, 9),
     (4, 0), (0, 10), (6, 10), (2, 1), (6, 22), (2, 12), (4, 11), (0, 2), (8, 21), (2, 20),
     (10, 20), (4, 19), (11, 4), (6, 18), (9, 5), (7, 6), (8, 17), (5, 7), (10, 16), (3, 8),
     (11, 8), (1, 9), (9, 9)],
    [(5, 0), (1, 13), (7, 10), (3, 1), (7, 22), (3, 12), (5, 11), (1, 2), (9, 21), (1, 20),
     (11, 20), (3, 19), (10, 4), (5, 18), (8, 5), (6, 6), (7, 17), (4, 7), (9, 16), (2, 8),
     (11, 15), (0, 9), (10, 9), (6, 0), (2, 13), (8, 10), (4, 1), (8, 22), (4, 12), (6, 11),
     (2, 2), (10, 21), (0, 3)]
  ]

private def rows_twentythree_b : List (List (ℕ × ℕ)) :=
  [
    [(11, 3), (2, 19), (9, 4), (4, 18), (7, 5), (5, 6), (6, 17), (3, 7), (8, 16), (1, 8),
     (10, 15), (1, 14), (11, 9), (7, 0), (3, 13), (9, 10), (5, 1), (9, 22), (5, 12), (7, 11),
     (3, 2), (11, 21), (1, 3), (10, 3), (1, 19), (8, 4), (3, 18), (6, 5), (4, 6), (5, 17),
     (2, 7), (7, 16), (0, 8)],
    [(9, 15), (2, 14), (11, 14), (8, 0), (4, 13), (10, 10), (6, 1), (10, 22), (6, 12), (8, 11),
     (4, 2), (11, 2), (2, 3), (9, 3), (0, 4), (7, 4), (2, 18), (5, 5), (3, 6), (4, 17), (1, 7),
     (6, 16), (1, 15), (8, 15), (3, 14), (10, 14), (9, 0), (5, 13), (11, 10), (7, 1), (11, 22),
     (7, 12), (9, 11)],
    [(5, 2), (10, 2), (3, 3), (8, 3), (1, 4), (6, 4), (1, 18), (4, 5), (2, 6), (3, 17), (0, 7),
     (5, 16), (2, 15), (7, 15), (4, 14), (9, 14), (10, 0), (6, 13), (11, 13), (8, 1), (11, 1),
     (8, 12), (10, 11), (6, 2), (9, 2), (4, 3), (7, 3), (2, 4), (5, 4), (0, 5), (3, 5), (1, 6),
     (2, 17)],
    [(1, 16), (4, 16), (3, 15), (6, 15), (5, 14), (8, 14), (11, 0), (7, 13), (10, 13), (9, 1),
     (10, 1), (9, 12), (11, 11), (7, 2), (8, 2), (5, 3), (6, 3), (3, 4), (4, 4), (1, 5), (2, 5),
     (0, 6), (1, 17), (2, 16), (3, 16), (4, 15), (5, 15), (6, 14), (7, 14), (8, 13), (9, 13),
     (10, 12), (11, 12)]
  ]

/-- Constructive `[126, 2]_23` Lee-MWS code witnessing `L_L(126, 2, 23) = 264`. -/
theorem exists_leeMWS_onetwentysix_two_twentythree :
    ∃ C : LinearCode (ZMod 23) (Fin 126),
      C.IsFullLength ∧ Module.finrank (ZMod 23) C = 2 ∧ IsMWS ZMod.leeWeight C ∧
        (weightSet ZMod.leeWeight (C : Set (Fin 126 → ZMod 23))).ncard = 264 := by
  let P : ℕ × ℕ → Bool := fun p ↦ decide (p ≠ (0, 0) ∧ p.1 < 23 ∧ p.2 < 23)
  let f : ℕ × ℕ → ℕ :=
    fun p ↦ 1 * leeNat 23 p.1 + 12 * leeNat 23 p.2 + 113 * leeNat 23 (p.1 + 2 * p.2)
  have ha : rows_twentythree_a.foldlM
      (fun acc row ↦ List.foldlM (natStep P f) acc row) 0 = some 715 := by decide
  have hb : rows_twentythree_b.foldlM
      (fun acc row ↦ List.foldlM (natStep P f) acc row) 715 = some 1387 := by decide
  have hgrid : ((rows_twentythree_a ++ rows_twentythree_b).foldlM
      (fun acc row ↦ List.foldlM (natStep P f) acc row) 0).isSome = true := by
    rw [List.foldlM_append, ha]; simp [hb]
  have hlen : ((rows_twentythree_a ++ rows_twentythree_b).map List.length).sum =
      (23 ^ 2 - 1) / 2 := by
    have h1 : (rows_twentythree_a.map List.length).sum = 132 := by decide
    have h2 : (rows_twentythree_b.map List.length).sum = 132 := by decide
    rw [List.map_append, List.sum_append, h1, h2]
    decide
  exact leeMWS_three_col_of_grid (q := 23) (a := 1) (b := 12) (c := 113) (n := 126)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (rows_twentythree_a ++ rows_twentythree_b) hgrid hlen

/-- Table 4 entry: `maxWeightSetCardAtLen (ZMod 23) ZMod.leeWeight 126 2 = 264`. -/
theorem maxWeightSetCardAtLen_leeWeight_onetwentysix_two_twentythree :
    maxWeightSetCardAtLen (ZMod 23) ZMod.leeWeight 126 2 = 264 := by
  obtain ⟨C, hfull, hdim, _, hcard⟩ := exists_leeMWS_onetwentysix_two_twentythree
  exact maxWeightSetCardAtLen_leeWeight_eq_of_witness (by decide : 2 < 23)
    ⟨C, hfull, hdim, hcard⟩

/-- Section 2 Table 3 bound: `minMWSLength (ZMod 23) ZMod.leeWeight 2 ≤ 126`. -/
theorem minMWSLength_leeWeight_two_twentythree_le :
    minMWSLength (ZMod 23) ZMod.leeWeight 2 ≤ 126 := by
  obtain ⟨C, hfull, hdim, hmws, _⟩ := exists_leeMWS_onetwentysix_two_twentythree
  exact minMWSLength_le hfull hdim hmws

end WitnessGrids

/-! ### 3. Section 2 Hamming table specializations -/

section HammingSpecializations

/-- General Hamming FWS maximum length `N(H, k, q) = 2 ^ k - 1` over any field `F`. -/
theorem maxFWSLength_hamming_eq (F : Type*) [Field F] [DecidableEq F] (k : ℕ) :
    maxFWSLength F (fun a : F ↦ if a = 0 then 0 else 1) k = 2 ^ k - 1 := by
  have hw : IsCoordWeight (fun a : F ↦ if a = 0 then 0 else 1) := isCoordWeight_hamming
  have helem : elemWeightSet (fun a : F ↦ if a = 0 then 0 else 1) = Set.Icc 1 1 := by
    ext d
    rw [mem_elemWeightSet, Set.mem_Icc]
    constructor
    · rintro ⟨a, ha, rfl⟩; simp [ha]
    · rintro ⟨h1, h2⟩; exact ⟨1, one_ne_zero, by simp only [one_ne_zero, ↓reduceIte]; omega⟩
  have h := maxFWSLength_eq_div F hw helem k
  simpa using h

/-- Binary Hamming MWS minimum length `M(H, k, 2) = 2 ^ k - 1`. -/
theorem minMWSLength_hamming_two (k : ℕ) :
    minMWSLength (ZMod 2) (fun a : ZMod 2 ↦ if a = 0 then 0 else 1) k = 2 ^ k - 1 := by
  have heq : (fun a : ZMod 2 ↦ if a = 0 then 0 else 1) = ZMod.leeWeight := by
    ext a; fin_cases a <;> decide
  rw [heq]
  exact minMWSLength_leeWeight_two k

/-- Ternary `[32, 3]_3` Hamming MWS bound `M(H, 3, 3) ≤ 32`. -/
theorem minMWSLength_hamming_three_three_le :
    minMWSLength (ZMod 3) (fun a : ZMod 3 ↦ if a = 0 then 0 else 1) 3 ≤ 32 := by
  have heq : (fun a : ZMod 3 ↦ if a = 0 then 0 else 1) = ZMod.leeWeight := by
    ext a; fin_cases a <;> decide
  rw [heq]
  exact minMWSLength_leeWeight_three_three_le

end HammingSpecializations

/-! ### 4. Dimension-1 Lee-MWS codes and `M(L, 1, q) = 1` (Subsection 4.2) -/

section DimOneLeeMWS

/-- For any prime `q` and length `n ≥ 1`, the `n`-repetition code over `ZMod q` is a full-length
1-dimensional `L`-MWS code whose Lee weight set has cardinality `1` if `q = 2` and `(q - 1) / 2`
if `q` is odd. -/
theorem exists_leeMWS_dim_one (q : ℕ) [Fact q.Prime] {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : LinearCode (ZMod q) (Fin n),
      C.IsFullLength ∧ Module.finrank (ZMod q) C = 1 ∧ IsMWS ZMod.leeWeight C ∧
        (weightSet ZMod.leeWeight (C : Set (Fin n → ZMod q))).ncard =
          if q = 2 then 1 else (q - 1) / 2 := by
  have hprime : q.Prime := Fact.out
  have : NeZero q := ⟨hprime.ne_zero⟩
  have : Fact (1 < q) := ⟨hprime.one_lt⟩
  let C : LinearCode (ZMod q) (Fin n) := TauCeti.repetitionCode (ZMod q) (Fin n)
  let e0 : Fin n → ZMod q := Function.const (Fin n) 1
  have he0_ne : e0 ≠ 0 := fun h0 ↦
    (one_ne_zero : (1 : ZMod q) ≠ 0) (by simpa [e0] using congrFun h0 ⟨0, hn⟩)
  have hC_span : C = Submodule.span (ZMod q) {e0} := by
    ext x
    dsimp only [C]
    rw [TauCeti.mem_repetitionCode, Submodule.mem_span_singleton]
    constructor <;> · rintro ⟨a, rfl⟩; exact ⟨a, funext fun _ ↦ by simp [e0]⟩
  have hfull : C.IsFullLength := by
    rw [LinearCode.isFullLength_iff]
    intro _
    refine ⟨e0, ?_, by simp [e0]⟩
    dsimp only [C]
    rw [TauCeti.mem_repetitionCode]
    exact ⟨1, rfl⟩
  have hdim : Module.finrank (ZMod q) C = 1 := by
    rw [hC_span, finrank_span_singleton he0_ne]
  have hws : weightSet ZMod.leeWeight (C : Set (Fin n → ZMod q)) =
      (fun d ↦ n * d) '' elemWeightSet (ZMod.leeWeight (q := q)) := by
    ext m
    dsimp only [C]
    simp only [mem_weightSet, SetLike.mem_coe, TauCeti.mem_repetitionCode, Set.mem_image,
      mem_elemWeightSet]
    constructor
    · rintro ⟨c, ⟨a, rfl⟩, hc0, rfl⟩
      have ha0 : a ≠ 0 := by rintro rfl; exact hc0 rfl
      exact ⟨ZMod.leeWeight a, ⟨a, ha0, rfl⟩, by simp [coordWeight_apply]⟩
    · rintro ⟨d, ⟨a, ha0, rfl⟩, rfl⟩
      exact ⟨Function.const (Fin n) a, ⟨a, rfl⟩,
        fun h0 ↦ ha0 (congrFun h0 ⟨0, hn⟩), by simp [coordWeight_apply]⟩
  have hcard_half : (weightSet ZMod.leeWeight (C : Set (Fin n → ZMod q))).ncard = q / 2 := by
    have hinj : Function.Injective (fun d : ℕ ↦ n * d) := fun _ _ h ↦
      Nat.eq_of_mul_eq_mul_left hn h
    rw [hws, Set.ncard_image_of_injective _ hinj, elemWeightSet_leeWeight q,
      ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
    omega
  have hcard : (weightSet ZMod.leeWeight (C : Set (Fin n → ZMod q))).ncard =
      if q = 2 then 1 else (q - 1) / 2 := by
    rw [hcard_half]
    rcases hprime.eq_two_or_odd with rfl | hodd
    · simp
    · rw [ite_eq_right_iff.mpr (by omega)]
      omega
  have hmws : IsMWS ZMod.leeWeight C := by
    rcases hprime.eq_two_or_odd with rfl | hodd
    · rw [isMWS_leeWeight_two_iff, hdim, hcard]
      decide
    · have hq : 2 < q := by have := hprime.two_le; omega
      rw [isMWS_leeWeight_iff hq C, hdim, hcard, ite_eq_right_iff.mpr (by omega), pow_one]
  exact ⟨C, hfull, hdim, hmws, hcard⟩

/-- For any prime `q`, `minMWSLength (ZMod q) ZMod.leeWeight 1 = 1`. -/
theorem minMWSLength_leeWeight_one (q : ℕ) [Fact q.Prime] :
    minMWSLength (ZMod q) ZMod.leeWeight 1 = 1 := by
  obtain ⟨C, hfull, hdim, hmws, _⟩ := exists_leeMWS_dim_one q (le_refl 1)
  have hle : minMWSLength (ZMod q) ZMod.leeWeight 1 ≤ 1 := minMWSLength_le hfull hdim hmws
  have hge : 1 ≤ minMWSLength (ZMod q) ZMod.leeWeight 1 := by
    refine le_minMWSLength ⟨1, C, hfull, hdim, hmws⟩ fun n D _ hDdim _ ↦ ?_
    have hsub := Submodule.finrank_le D
    rw [hDdim, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hsub
    exact hsub
  exact le_antisymm hle hge

end DimOneLeeMWS

end Papers.arxiv_2207_08031

end
