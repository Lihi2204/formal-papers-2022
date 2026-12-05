module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel W. Cranston, Hudson LaFayette, "The
   $t$-Tone Chromatic Number of Classes of Sparse Graphs", arXiv:2212.00610v1,
   https://arxiv.org/abs/2212.00610. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00610.PathBlocks

import Mathlib.Tactic

/-!
# Cycle Concatenation, Path Lower Bounds, and Small Cycles (`Section 4`)

Concatenation lemmas for constructing $t$-tone $k$-colorings of long cycles from colored cycle
blocks satisfying $P_{2t}$-seam or $C_{2t}$-seam compatibility, path-subgraph lower bounds
$K_t(m) \le \tau_t(C_n)$, computable list-based cycle and seam verifiers, and exact $t$-tone
chromatic numbers of small cycles $C_3, C_4, C_5, C_6, C_7$ needed in Section 4 of
`arXiv:2212.00610v1`.

## Main declarations

- `Papers.arxiv_2212_00610.pathSeam_cycle_concat`: concatenates cycle blocks of lengths
  `ls i ≥ t` into a $t$-tone $k$-coloring of `cycleGraph (∑ i, ls i)` under $P_{2t}$-seam
  compatibility.
- `Papers.arxiv_2212_00610.cycle_concat_of_cycleSeam`: $C_{2t}$-seam cycle concatenation.
- `Papers.arxiv_2212_00610.exists_nat_combo_of_base`: linear-combination decomposition helper.
- `Papers.arxiv_2212_00610.pathBound_le_tToneChromaticNumber_pathGraph` and
  `Papers.arxiv_2212_00610.le_tToneChromaticNumber_cycleGraph_of_path`: path-sum lower bounds.
- `Papers.arxiv_2212_00610.tToneChromaticNumber_cycleGraph_three_eq`,
  `Papers.arxiv_2212_00610.tToneChromaticNumber_cycleGraph_four_eq`,
  `Papers.arxiv_2212_00610.tToneChromaticNumber_cycleGraph_five_eq`,
  `Papers.arxiv_2212_00610.tToneChromaticNumber_cycleGraph_six_five`,
  `Papers.arxiv_2212_00610.tToneChromaticNumber_cycleGraph_seven_three`,
  `Papers.arxiv_2212_00610.tToneChromaticNumber_cycleGraph_seven_four`,
  `Papers.arxiv_2212_00610.tToneChromaticNumber_cycleGraph_seven_five`: exact small-cycle values.

## Source correspondence

Corresponds to `main.tex`:
- `\label{lem: concatenating colored small cycles to color cycles}`:
  `Papers.arxiv_2212_00610.cycle_concat_of_cycleSeam` (and sharpened $P_{2t}$-seam version
  `Papers.arxiv_2212_00610.pathSeam_cycle_concat`).
- `\label{prop: t-tone lower bound from subgraphs}`,
  `\label{prop: t-tone coloring paths}` (lower bound):
  `Papers.arxiv_2212_00610.pathBound_le_tToneChromaticNumber_pathGraph`,
  `Papers.arxiv_2212_00610.le_tToneChromaticNumber_cycleGraph_of_path`,
  `Papers.arxiv_2212_00610.tToneChromaticNumber_cycleGraph_four_eq`.
- Small cycles cited from Wu (`\cite{w}` in `main.tex:1005-1006, 1063-1064, 1099`):
  `tToneChromaticNumber_cycleGraph_three_eq`, `tToneChromaticNumber_cycleGraph_four_eq`,
  `tToneChromaticNumber_cycleGraph_five_eq`, `tToneChromaticNumber_cycleGraph_six_five`,
  `tToneChromaticNumber_cycleGraph_seven_three`, `tToneChromaticNumber_cycleGraph_seven_four`,
  `tToneChromaticNumber_cycleGraph_seven_five`.

## Formalization Notes

None. The sharper $P_{2t}$-seam lemma `pathSeam_cycle_concat` is used alongside Lemma 4.1 when
block lengths `< 2 * t` satisfy $P_{2t}$-seam compatibility without $C_{2t}$-seam wraparound.
-/

public section

open scoped Finset

namespace Papers.arxiv_2212_00610

open SimpleGraph

/-! ### 1. Cycle Concatenation and Linear-Combination Helpers -/

private def blockPref {m : ℕ} (ls : Fin m → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => blockPref ls i + if h : i < m then ls ⟨i, h⟩ else 0

private lemma blockPref_succ_of_lt {m : ℕ} (ls : Fin m → ℕ) {i : ℕ} (hi : i < m) :
    blockPref ls (i + 1) = blockPref ls i + ls ⟨i, hi⟩ := by
  simp [blockPref, hi]

private lemma blockPref_mono {m : ℕ} (ls : Fin m → ℕ) {i j : ℕ} (hij : i ≤ j) :
    blockPref ls i ≤ blockPref ls j := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (Nat.le_add_right _ _)

private lemma blockPref_eq_sum_lt {m : ℕ} (ls : Fin m → ℕ) :
    ∀ (k : ℕ) (hk : k ≤ m), blockPref ls k = ∑ i : Fin k, ls ⟨i.val, i.isLt.trans_le hk⟩
  | 0, _ => by simp [blockPref]
  | k + 1, hk => by
    rw [blockPref_succ_of_lt ls (by omega), blockPref_eq_sum_lt ls k (by omega),
      Fin.sum_univ_castSucc]
    rfl

private lemma blockPref_m_eq_sum {m : ℕ} (ls : Fin m → ℕ) :
    blockPref ls m = ∑ i : Fin m, ls i :=
  blockPref_eq_sum_lt ls m le_rfl

private def findBlockAux {m : ℕ} (ls : Fin m → ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if x < blockPref ls k then findBlockAux ls x k else k

private lemma findBlockAux_spec {m : ℕ} (ls : Fin m → ℕ) (x : ℕ) :
    ∀ k : ℕ, 1 ≤ k → x < blockPref ls k →
      findBlockAux ls x k < k ∧
        blockPref ls (findBlockAux ls x k) ≤ x ∧
        x < blockPref ls (findBlockAux ls x k + 1)
  | 0, hk, _ => by omega
  | k + 1, _, hx => by
    dsimp only [findBlockAux]
    split_ifs with hlt
    · by_cases hk0 : k = 0
      · subst hk0; simp [blockPref] at hlt
      · obtain ⟨hi, hlo, hhi⟩ := findBlockAux_spec ls x k (by omega) hlt
        exact ⟨by omega, hlo, hhi⟩
    · exact ⟨by omega, by omega, hx⟩

private lemma block_decomp_unique {m : ℕ} (ls : Fin m → ℕ) {i j : Fin m} {x : ℕ}
    (hi1 : blockPref ls i.val ≤ x) (hi2 : x < blockPref ls (i.val + 1))
    (hj1 : blockPref ls j.val ≤ x) (hj2 : x < blockPref ls (j.val + 1)) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hle : blockPref ls (i.val + 1) ≤ blockPref ls j.val := blockPref_mono ls hlt
    omega
  · have hle : blockPref ls (j.val + 1) ≤ blockPref ls i.val := blockPref_mono ls hgt
    omega

private lemma cycDist_le_sub_val {n : ℕ} (u v : Fin n) : cycDist u v ≤ (v - u).val :=
  min_le_right _ _

private def cycleGraphCongr {a b : ℕ} (h : a = b) : cycleGraph a ≃g cycleGraph b := by
  subst h
  exact SimpleGraph.Iso.refl

/-- Concatenating colored cycle blocks of lengths `ls i ≥ t` yields a $t$-tone $k$-coloring of
`cycleGraph (∑ i, ls i)` whenever every consecutive seam `(ℓ₁, ℓ₂)` induces a valid $t$-tone
$k$-coloring of `pathGraph (2 * t)`. -/
theorem pathSeam_cycle_concat {t k : ℕ} (ht : 1 ≤ t) (C : Finset ℕ) (hC_ge : ∀ ℓ ∈ C, t ≤ ℓ)
    (φ : ∀ ℓ ∈ C, Fin ℓ → Finset (Fin k))
    (hφ : ∀ (ℓ : ℕ) (hℓ : ℓ ∈ C), (cycleGraph ℓ).IsTToneColoring t (φ ℓ hℓ))
    (hseam : ∀ (ℓ₁ : ℕ) (h₁ : ℓ₁ ∈ C) (ℓ₂ : ℕ) (h₂ : ℓ₂ ∈ C),
      (pathGraph (2 * t)).IsTToneColoring t (fun i : Fin (2 * t) ↦
        if hi : i.val < t then
          φ ℓ₁ h₁ ⟨ℓ₁ - t + i.val, by have := hC_ge ℓ₁ h₁; omega⟩
        else φ ℓ₂ h₂ ⟨i.val - t, by have := hC_ge ℓ₂ h₂; omega⟩))
    {m : ℕ} (ls : Fin m → ℕ) (hm : 1 ≤ m) (hls : ∀ i, ls i ∈ C) :
    (cycleGraph (∑ i : Fin m, ls i)).IsTToneColorable t k := by
  by_cases hm1 : m = 1
  · subst hm1
    have hN : ∑ i : Fin 1, ls i = ls 0 := by simp
    exact ((cycleGraphCongr hN).isTToneColorable_iff).mpr ⟨φ (ls 0) (hls 0), hφ (ls 0) (hls 0)⟩
  · have hm2 : 2 ≤ m := by omega
    have : NeZero m := ⟨by omega⟩
    set N := ∑ i : Fin m, ls i
    have hls_ge : ∀ i : Fin m, t ≤ ls i := fun i ↦ hC_ge (ls i) (hls i)
    have hN_ge : 2 ≤ N := by
      have h1 : m ≤ ∑ i : Fin m, ls i := by
        simpa using Finset.sum_le_sum (s := Finset.univ) fun (i : Fin m) _ ↦ ht.trans (hls_ge i)
      exact hm2.trans h1
    have : NeZero N := ⟨by omega⟩
    let idx : Fin N → Fin m := fun v ↦
      ⟨findBlockAux ls v.val m,
        (findBlockAux_spec ls v.val m hm (v.isLt.trans_eq (blockPref_m_eq_sum ls).symm)).1⟩
    have hidx_lo : ∀ v : Fin N, blockPref ls (idx v).val ≤ v.val := fun v ↦
      (findBlockAux_spec ls v.val m hm (v.isLt.trans_eq (blockPref_m_eq_sum ls).symm)).2.1
    have hidx_hi : ∀ v : Fin N, v.val < blockPref ls ((idx v).val + 1) := fun v ↦
      (findBlockAux_spec ls v.val m hm (v.isLt.trans_eq (blockPref_m_eq_sum ls).symm)).2.2
    let off : ∀ v : Fin N, Fin (ls (idx v)) := fun v ↦
      ⟨v.val - blockPref ls (idx v).val, by
        have hsucc := blockPref_succ_of_lt ls (idx v).isLt
        simp only [Fin.eta] at hsucc
        have := hidx_lo v
        have := hidx_hi v
        omega⟩
    let evalBlock : ∀ (j : Fin m) (x : ℕ), x < ls j → Finset (Fin k) :=
      fun j x hx ↦ φ (ls j) (hls j) ⟨x, hx⟩
    have evalBlock_congr : ∀ {j₁ j₂ : Fin m} {x₁ x₂ : ℕ} {h₁ : x₁ < ls j₁} {h₂ : x₂ < ls j₂},
        j₁ = j₂ → x₁ = x₂ → evalBlock j₁ x₁ h₁ = evalBlock j₂ x₂ h₂ := by
      rintro j₁ j₂ x₁ x₂ h₁ h₂ rfl rfl; rfl
    let col : Fin N → Finset (Fin k) := fun v ↦ evalBlock (idx v) (off v).val (off v).isLt
    have col_eq_of_decomp : ∀ (v : Fin N) (j : Fin m) (x : ℕ) (hx : x < ls j),
        v.val = blockPref ls j.val + x → col v = evalBlock j x hx := by
      intro v j x hx hv
      have hj_lo : blockPref ls j.val ≤ v.val := by omega
      have hj_hi : v.val < blockPref ls (j.val + 1) := by
        have hsucc := blockPref_succ_of_lt ls j.isLt
        simp only [Fin.eta] at hsucc
        omega
      have hjeq : idx v = j := block_decomp_unique ls (hidx_lo v) (hidx_hi v) hj_lo hj_hi
      have hxeq : (off v).val = x := by
        change v.val - blockPref ls (idx v).val = x
        rw [hjeq, hv]
        omega
      exact evalBlock_congr hjeq hxeq
    refine ⟨col, fun v ↦ (hφ (ls (idx v)) (hls (idx v))).1 (off v), fun u v huv ↦ ?_⟩
    rw [cycleGraph_edist hN_ge u v]
    suffices hlt : (col u ∩ col v).card < cycDist u v by exact_mod_cast hlt
    have horient : ∀ (p q : Fin N), p ≠ q → (q - p).val ≤ (p - q).val →
        (col p ∩ col q).card < cycDist p q := by
      intro p q hpq hle
      set d := (q - p).val
      have hd_eq : cycDist p q = d := by rw [cycDist_def, min_eq_right hle]
      have hd_pos : 1 ≤ d := by
        by_contra hd0
        have hz : (q - p).val = 0 := by omega
        exact hpq (sub_eq_zero.mp (Fin.ext (by simpa using hz))).symm
      rw [hd_eq]
      by_cases hdt : t < d
      · calc
          (col p ∩ col q).card ≤ (col p).card := Finset.card_le_card Finset.inter_subset_left
          _ = t := (hφ (ls (idx p)) (hls (idx p))).1 (off p)
          _ < d := hdt
      · have hd_le_t : d ≤ t := by omega
        set i := idx p
        set a := (off p).val
        have ha_lt : a < ls i := (off p).isLt
        have hp_eq : p.val = blockPref ls i.val + a := by
          change p.val = blockPref ls (idx p).val + (p.val - blockPref ls (idx p).val)
          have := hidx_lo p
          omega
        have hq_mod : (p.val + d) % N = q.val := by
          have hadd : p + (q - p) = q := add_sub_cancel p q
          rw [← hadd, Fin.val_add]
        by_cases had : a + d < ls i
        · have hpd_lt : p.val + d < N := by
            have hle_m : blockPref ls (i.val + 1) ≤ blockPref ls m := blockPref_mono ls i.isLt
            have hsucc := blockPref_succ_of_lt ls i.isLt
            simp only [Fin.eta] at hsucc
            rw [hsucc, blockPref_m_eq_sum] at hle_m
            omega
          have hq_eq : q.val = blockPref ls i.val + (a + d) := by
            rw [← hq_mod, Nat.mod_eq_of_lt hpd_lt, hp_eq]
            omega
          have hcu : col p = evalBlock i a ha_lt := rfl
          have hcv : col q = evalBlock i (a + d) had := col_eq_of_decomp q i (a + d) had hq_eq
          let p' : Fin (ls i) := ⟨a, ha_lt⟩
          let q' : Fin (ls i) := ⟨a + d, had⟩
          have hpq' : p' ≠ q' := fun h ↦ by
            have := congrArg Fin.val h
            dsimp [p', q'] at this
            omega
          have hls_i2 : 2 ≤ ls i := by omega
          have hdist_i := (hφ (ls i) (hls i)).2 hpq'
          rw [cycleGraph_edist hls_i2 p' q'] at hdist_i
          have hdist_nat :
              (evalBlock i a ha_lt ∩ evalBlock i (a + d) had).card < cycDist p' q' := by
            exact_mod_cast hdist_i
          have hcyc_le : cycDist p' q' ≤ d := by
            refine (cycDist_le_sub_val p' q').trans_eq ?_
            rw [Fin.sub_val_of_le (show p' ≤ q' by change a ≤ a + d; omega)]
            simp [p', q']
          rw [hcu, hcv]
          exact hdist_nat.trans_le hcyc_le
        · have had_ge : ls i ≤ a + d := by omega
          set j : Fin m := i + 1
          set b := a + d - ls i
          have hls_i_ge : t ≤ ls i := hls_ge i
          have hls_j_ge : t ≤ ls j := hls_ge j
          have hb_lt_d : b < d := by omega
          have hb_lt_j : b < ls j := by omega
          have hq_eq : q.val = blockPref ls j.val + b := by
            have h1_val : (1 : Fin m).val = 1 := by
              rw [Fin.val_one']
              exact Nat.mod_eq_of_lt (by omega)
            by_cases him : i.val + 1 < m
            · have hj_val : j.val = i.val + 1 := by
                change (i + 1).val = i.val + 1
                rw [Fin.val_add, h1_val, Nat.mod_eq_of_lt him]
              have hpd_lt : p.val + d < N := by
                have hle_m : blockPref ls (j.val + 1) ≤ blockPref ls m := blockPref_mono ls j.isLt
                have hsuccj := blockPref_succ_of_lt ls j.isLt
                have hsucci := blockPref_succ_of_lt ls i.isLt
                simp only [Fin.eta] at hsuccj hsucci
                rw [hsuccj, blockPref_m_eq_sum] at hle_m
                have hj_pref : blockPref ls j.val = blockPref ls i.val + ls i := by
                  rw [hj_val, hsucci]
                omega
              have hsucci := blockPref_succ_of_lt ls i.isLt
              simp only [Fin.eta] at hsucci
              rw [← hq_mod, Nat.mod_eq_of_lt hpd_lt, hp_eq, hj_val, hsucci]
              omega
            · have him_eq : i.val + 1 = m := by omega
              have hj0 : j = ⟨0, hm⟩ := Fin.ext (by
                change (i + 1).val = 0
                rw [Fin.val_add, h1_val, him_eq, Nat.mod_self])
              have hpref_m : blockPref ls (i.val + 1) = N := by
                rw [him_eq, blockPref_m_eq_sum]
              have hls_j_lt_N : ls j < N := by
                have hother : ∃ r : Fin m, r ≠ j := ⟨i, by
                  intro hij
                  have := congrArg Fin.val hij
                  simp only [hj0] at this
                  omega⟩
                obtain ⟨r, hrj⟩ := hother
                have hle_sum : ls j + ls r ≤ ∑ x : Fin m, ls x := by
                  have hsub : ({j, r} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
                  have hsum_sub := Finset.sum_le_sum_of_subset (f := ls) hsub
                  rw [Finset.sum_pair hrj.symm] at hsum_sub
                  exact hsum_sub
                have hr_pos : 1 ≤ ls r := ht.trans (hls_ge r)
                omega
              have hsucci := blockPref_succ_of_lt ls i.isLt
              simp only [Fin.eta] at hsucci
              have hpd_eq : p.val + d = N + b := by
                calc
                  p.val + d = blockPref ls i.val + a + d := by rw [hp_eq]
                  _ = blockPref ls i.val + ls i + b := by omega
                  _ = blockPref ls (i.val + 1) + b := by rw [hsucci]
                  _ = N + b := by rw [hpref_m]
              have hmod_b : (N + b) % N = b := by
                rw [Nat.add_mod_left]
                exact Nat.mod_eq_of_lt (hb_lt_j.trans hls_j_lt_N)
              rw [← hq_mod, hpd_eq, hmod_b, hj0]
              simp [blockPref]
          have hcu : col p = evalBlock i a ha_lt := rfl
          have hcv : col q = evalBlock j b hb_lt_j := col_eq_of_decomp q j b hb_lt_j hq_eq
          let s := hseam (ls i) (hls i) (ls j) (hls j)
          let p' : Fin (2 * t) := ⟨a - (ls i - t), by omega⟩
          let q' : Fin (2 * t) := ⟨t + b, by omega⟩
          have hpq' : p' ≠ q' := fun h ↦ by
            have := congrArg Fin.val h
            dsimp [p', q'] at this
            omega
          have hs_p : (if hi : p'.val < t then
              φ (ls i) (hls i) ⟨ls i - t + p'.val, by omega⟩
              else φ (ls j) (hls j) ⟨p'.val - t, by omega⟩) = col p := by
            have hp'_lt : p'.val < t := by dsimp [p']; omega
            rw [dite_eq_left_of_eq_true (eq_true hp'_lt), hcu]
            refine evalBlock_congr rfl ?_
            dsimp [p']
            omega
          have hs_q : (if hi : q'.val < t then
              φ (ls i) (hls i) ⟨ls i - t + q'.val, by omega⟩
              else φ (ls j) (hls j) ⟨q'.val - t, by omega⟩) = col q := by
            have hq'_ge : ¬ q'.val < t := by dsimp [q']; omega
            rw [dite_eq_right_of_eq_false (eq_false hq'_ge), hcv]
            refine evalBlock_congr rfl ?_
            dsimp [q']
            omega
          have hs_dist := s.2 hpq'
          dsimp only at hs_dist
          rw [hs_p, hs_q, pathGraph_edist p' q'] at hs_dist
          have hdiff : ((p'.val : ℤ) - q'.val).natAbs = d := by
            dsimp [p', q']
            omega
          rw [hdiff] at hs_dist
          exact_mod_cast hs_dist
    rcases le_total (v - u).val (u - v).val with hle | hle
    · exact horient u v huv hle
    · rw [Finset.inter_comm, cycDist_comm]
      exact horient v u huv.symm hle

private lemma list_sum_flatMap {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map (fun x ↦ (f x).sum)).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- Cycle concatenation under $C_{2t}$-seam compatibility: if `n ≥ 1` is a nonnegative integer
linear combination of lengths `ℓ ∈ C` (with `ℓ ≥ t ≥ 1`) whose $t$-tone $k$-colorings form
valid $t$-tone $k$-colorings of `cycleGraph (2 * t)` across every ordered seam `(ℓ₁, ℓ₂)`, then
`(cycleGraph n).tToneChromaticNumber t ≤ k`. -/
theorem cycle_concat_of_cycleSeam {t k n : ℕ} (ht : 1 ≤ t) (hn : 1 ≤ n)
    (C : Finset ℕ) (hC_ge : ∀ ℓ ∈ C, t ≤ ℓ)
    (φ : ∀ ℓ ∈ C, Fin ℓ → Finset (Fin k))
    (hφ : ∀ (ℓ : ℕ) (hℓ : ℓ ∈ C), (cycleGraph ℓ).IsTToneColoring t (φ ℓ hℓ))
    (hseam : ∀ (ℓ₁ : ℕ) (h₁ : ℓ₁ ∈ C) (ℓ₂ : ℕ) (h₂ : ℓ₂ ∈ C),
      (cycleGraph (2 * t)).IsTToneColoring t (fun i : Fin (2 * t) ↦
        if hi : i.val < t then
          φ ℓ₁ h₁ ⟨ℓ₁ - t + i.val, by have := hC_ge ℓ₁ h₁; omega⟩
        else φ ℓ₂ h₂ ⟨i.val - t, by have := hC_ge ℓ₂ h₂; omega⟩))
    (c : ℕ → ℕ) (hcomb : n = ∑ ℓ ∈ C, c ℓ * ℓ) :
    (cycleGraph n).tToneChromaticNumber t ≤ k := by
  let L : List ℕ := C.toList.flatMap (fun ℓ ↦ List.replicate (c ℓ) ℓ)
  have hL_sum : L.sum = n := by
    rw [hcomb]
    dsimp [L]
    rw [list_sum_flatMap]
    simp only [List.sum_replicate, smul_eq_mul]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  have hL_ne : L ≠ [] := by
    intro hnil
    rw [hnil, List.sum_nil] at hL_sum
    omega
  have hm : 1 ≤ L.length := List.length_pos_of_ne_nil hL_ne
  let ls : Fin L.length → ℕ := fun i ↦ L[i.val]
  have hls : ∀ i, ls i ∈ C := by
    intro i
    have hmem : L[i.val] ∈ L := List.getElem_mem _
    dsimp [L] at hmem
    rw [List.mem_flatMap] at hmem
    rcases hmem with ⟨ℓ, hℓC, hrep⟩
    rw [List.mem_replicate] at hrep
    change L[i.val] ∈ C
    dsimp [L]
    rw [hrep.2]
    exact Finset.mem_toList.mp hℓC
  have hsum : ∑ i : Fin L.length, ls i = n := by
    dsimp only [ls]
    rw [Fin.sum_univ_getElem, hL_sum]
  have hseam_path : ∀ (ℓ₁ : ℕ) (h₁ : ℓ₁ ∈ C) (ℓ₂ : ℕ) (h₂ : ℓ₂ ∈ C),
      (pathGraph (2 * t)).IsTToneColoring t (fun i : Fin (2 * t) ↦
        if hi : i.val < t then
          φ ℓ₁ h₁ ⟨ℓ₁ - t + i.val, by have := hC_ge ℓ₁ h₁; omega⟩
        else φ ℓ₂ h₂ ⟨i.val - t, by have := hC_ge ℓ₂ h₂; omega⟩) :=
    fun ℓ₁ h₁ ℓ₂ h₂ ↦ (hseam ℓ₁ h₁ ℓ₂ h₂).mono_graph pathGraph_le_cycleGraph
  have hcol := pathSeam_cycle_concat ht C hC_ge φ hφ hseam_path ls hm hls
  rw [hsum] at hcol
  exact tToneChromaticNumber_le hcol

/-- Writes `n` as a nonempty sum `∑ i : Fin m, ls i` of elements of `C` whenever `step ∈ C`
and `b` is a nonempty list in `C` with `b.sum ≤ n` and `(n - b.sum) % step = 0`. -/
theorem exists_nat_combo_of_base {C : Finset ℕ} {step n : ℕ} (hstep : step ∈ C)
    (b : List ℕ) (hb_ne : b ≠ []) (hb_mem : ∀ x ∈ b, x ∈ C)
    (hb_le : b.sum ≤ n) (hb_mod : (n - b.sum) % step = 0) :
    ∃ (m : ℕ) (ls : Fin m → ℕ), 1 ≤ m ∧ (∀ i, ls i ∈ C) ∧ ∑ i : Fin m, ls i = n := by
  let q := (n - b.sum) / step
  let L := b ++ List.replicate q step
  have hL_ne : L ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [L, List.length_pos_of_ne_nil hb_ne |>.ne'] at this
  have hL_mem : ∀ x ∈ L, x ∈ C := by
    intro x hx
    simp only [L, List.mem_append, List.mem_replicate] at hx
    rcases hx with hx | ⟨_, rfl⟩
    · exact hb_mem x hx
    · exact hstep
  have hL_sum : L.sum = n := by
    simp only [L, List.sum_append, List.sum_replicate, smul_eq_mul]
    have hdvd : step ∣ n - b.sum := Nat.dvd_of_mod_eq_zero hb_mod
    have hq : q * step = n - b.sum := by
      dsimp [q]
      exact Nat.div_mul_cancel hdvd
    omega
  refine ⟨L.length, fun i ↦ L[i.val], List.length_pos_of_ne_nil hL_ne,
    fun i ↦ hL_mem _ (List.getElem_mem _), ?_⟩
  dsimp only
  rw [Fin.sum_univ_getElem, hL_sum]

/-! ### 2. Path Subgraph Homomorphisms and Path-Sum Lower Bounds -/

/-- Inclusion of `pathGraph m` into `cycleGraph n` for `m ≤ n`. -/
def pathGraphHomCycleGraph {m n : ℕ} (hmn : m ≤ n) : pathGraph m →g cycleGraph n where
  toFun i := ⟨i.val, i.isLt.trans_le hmn⟩
  map_rel' {u v} hadj := by
    rw [pathGraph_adj] at hadj
    rw [cycleGraph_adj']
    rcases hadj with h | h
    · right
      have hle : (⟨u.val, u.isLt.trans_le hmn⟩ : Fin n) ≤ ⟨v.val, v.isLt.trans_le hmn⟩ :=
        Fin.mk_le_mk.mpr (by omega)
      rw [Fin.sub_val_of_le hle]
      dsimp
      omega
    · left
      have hle : (⟨v.val, v.isLt.trans_le hmn⟩ : Fin n) ≤ ⟨u.val, u.isLt.trans_le hmn⟩ :=
        Fin.mk_le_mk.mpr (by omega)
      rw [Fin.sub_val_of_le hle]
      dsimp
      omega

lemma pathGraphHomCycleGraph_injective {m n : ℕ} (hmn : m ≤ n) :
    Function.Injective (pathGraphHomCycleGraph hmn) := fun u v huv ↦ by
  have h := congrArg Fin.val huv
  exact Fin.ext h

private lemma sum_range_pred_sub (i : ℕ) :
    ∑ j ∈ Finset.range i, (i - 1 - j) = i.choose 2 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ']
    have heq : ∑ k ∈ Finset.range i, (i + 1 - 1 - (k + 1)) = ∑ k ∈ Finset.range i, (i - 1 - k) :=
      Finset.sum_congr rfl fun k _ ↦ by omega
    rw [heq, ih]
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- Lower bound `pathBound t n ≤ (pathGraph n).tToneChromaticNumber t` for all `t, n : ℕ`. -/
theorem pathBound_le_tToneChromaticNumber_pathGraph (t n : ℕ) :
    pathBound t n ≤ (pathGraph n).tToneChromaticNumber t := by
  rw [le_tToneChromaticNumber_iff]
  rintro l hl ⟨f, hcard, hdist⟩
  let prefUnion : ℕ → Finset (Fin l) := fun k ↦
    (Finset.univ.filter (fun j : Fin n ↦ j.val < k)).biUnion f
  let fresh : Fin n → Finset (Fin l) := fun i ↦ f i \ prefUnion i.val
  have hdisj : (Set.univ : Set (Fin n)).PairwiseDisjoint fresh := by
    intro i _ j _ hij
    change Disjoint (fresh i) (fresh j)
    rw [Finset.disjoint_left]
    intro c hci hcj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · have hc_mem : c ∈ f i := (Finset.mem_sdiff.mp hci).1
      have hc_pref : c ∈ prefUnion j.val :=
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩, hc_mem⟩
      exact (Finset.mem_sdiff.mp hcj).2 hc_pref
    · have hc_mem : c ∈ f j := (Finset.mem_sdiff.mp hcj).1
      have hc_pref : c ∈ prefUnion i.val :=
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩, hc_mem⟩
      exact (Finset.mem_sdiff.mp hci).2 hc_pref
  have hsum_le : ∑ i : Fin n, (fresh i).card ≤ l := by
    rw [← Finset.card_biUnion (fun i _ j _ hij ↦ hdisj (Set.mem_univ i) (Set.mem_univ j) hij)]
    simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.biUnion fresh)
  have hfresh_ge : ∀ i : Fin n, t - i.val.choose 2 ≤ (fresh i).card := by
    intro i
    have hinter_le : (f i ∩ prefUnion i.val).card ≤ i.val.choose 2 := by
      have hsub : f i ∩ prefUnion i.val =
          (Finset.univ.filter (fun j : Fin n ↦ j.val < i.val)).biUnion (fun j ↦ f i ∩ f j) := by
        ext c
        simp only [prefUnion, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and]
        tauto
      rw [hsub]
      calc
        ((Finset.univ.filter (fun j : Fin n ↦ j.val < i.val)).biUnion
            (fun j ↦ f i ∩ f j)).card
            ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < i.val), (f i ∩ f j).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < i.val), (i.val - 1 - j.val) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_lt : j.val < i.val := (Finset.mem_filter.mp hj).2
          have hij : i ≠ j := fun h ↦ by subst h; omega
          have hlt := hdist hij
          rw [pathGraph_edist] at hlt
          have hnat : (f i ∩ f j).card < ((i.val : ℤ) - j.val).natAbs := by exact_mod_cast hlt
          omega
        _ = ∑ k ∈ Finset.range i.val, (i.val - 1 - k) := by
          symm
          refine Finset.sum_bij (fun k hk ↦ (⟨k, (Finset.mem_range.mp hk).trans i.isLt⟩ : Fin n))
            ?_ ?_ ?_ ?_
          · intro k hk
            rw [Finset.mem_range] at hk
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
          · intro k₁ _ k₂ _ h
            exact congrArg Fin.val h
          · intro j hj
            have hj_lt := (Finset.mem_filter.mp hj).2
            exact ⟨j.val, Finset.mem_range.mpr hj_lt, Fin.ext rfl⟩
          · intro _ _; rfl
        _ = i.val.choose 2 := sum_range_pred_sub i.val
    have hsdiff := Finset.card_sdiff_add_card_inter (f i) (prefUnion i.val)
    rw [hcard i] at hsdiff
    change (fresh i).card + (f i ∩ prefUnion i.val).card = t at hsdiff
    omega
  have hbound_le : pathBound t n ≤ ∑ i : Fin n, (fresh i).card := by
    rw [pathBound_def, ← Fin.sum_univ_eq_sum_range (fun (k : ℕ) ↦ t - k.choose 2) n]
    exact Finset.sum_le_sum fun i _ ↦ hfresh_ge i
  omega

/-- Path-subgraph lower bound `pathBound t m ≤ (cycleGraph n).tToneChromaticNumber t` for
`m ≤ n`. -/
theorem le_tToneChromaticNumber_cycleGraph_of_path {t m n : ℕ} (hmn : m ≤ n) :
    pathBound t m ≤ (cycleGraph n).tToneChromaticNumber t :=
  (pathBound_le_tToneChromaticNumber_pathGraph t m).trans
    (tToneChromaticNumber_le_of_hom_injective (pathGraphHomCycleGraph hmn)
      (pathGraphHomCycleGraph_injective hmn) t)

/-! ### 3. Computable List-Based Cycle and Seam Verifiers -/

/-- Computable cyclic distance on `[0, n)`. -/
@[expose] def cycDistNat (n i j : ℕ) : ℕ :=
  min ((i + n - j) % n) ((j + n - i) % n)

/-- Checks that a color list represents a valid `t`-subset of `Fin k`. -/
@[expose] def validRow (t k : ℕ) (r : List ℕ) : Bool :=
  r.length == t && decide r.Nodup && r.all (· < k)

/-- Checks pairwise intersection bounds for a cyclic coloring table `rows` on `cycleGraph ℓ`. -/
@[expose] def validCycleRows (t k ℓ : ℕ) (rows : List (List ℕ)) : Bool :=
  rows.length == ℓ && rows.all (validRow t k) &&
    (List.range ℓ).all fun i ↦
      (List.range ℓ).all fun j ↦
        if i < j then
          ((rows.getD i []).filter (· ∈ rows.getD j [])).length < cycDistNat ℓ i j
        else true

/-- Checks pairwise intersection bounds along the `2 * t`-vertex path seam between `r₁` and `r₂`. -/
@[expose] def validPathSeamRows (t : ℕ) (r₁ r₂ : List (List ℕ)) : Bool :=
  let seam := r₁.drop (r₁.length - t) ++ r₂.take t
  seam.length == 2 * t &&
    (List.range (2 * t)).all fun i ↦
      (List.range (2 * t)).all fun j ↦
        if i < j then
          ((seam.getD i []).filter (· ∈ seam.getD j [])).length < j - i
        else true

/-- Converts a `List ℕ` row into a `Finset (Fin k)`. -/
@[expose] def listColorRow (k : ℕ) (r : List ℕ) : Finset (Fin k) :=
  (r.filterMap fun c ↦ if h : c < k then some ⟨c, h⟩ else none).toFinset

private lemma mem_listColorRow_iff {k : ℕ} {r : List ℕ} (c : Fin k) :
    c ∈ listColorRow k r ↔ c.val ∈ r := by
  simp only [listColorRow, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, hsome⟩
    split_ifs at hsome with hxk
    · simp only [Option.some.injEq] at hsome
      have : x = c.val := congrArg Fin.val hsome
      rwa [← this]
  · intro hc
    exact ⟨c.val, hc, by simp [c.isLt]⟩

private lemma list_getD_eq_getElem {α : Type*} (l : List α) {i : ℕ} (h : i < l.length) (d : α) :
    l.getD i d = l[i] := by
  simp [List.getD, List.getElem?_eq_getElem h]

private lemma listColorRow_card {t k : ℕ} {r : List ℕ} (h : validRow t k r = true) :
    (listColorRow k r).card = t := by
  simp only [validRow, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨hlen, hnd⟩, hlt⟩
  have heq : ∀ (l : List ℕ) (hl : ∀ c ∈ l, c < k),
      (l.filterMap fun c ↦ if hc : c < k then some (⟨c, hc⟩ : Fin k) else none) =
        l.pmap (fun c hc ↦ ⟨c, hc⟩) hl := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a as ih =>
      intro hl
      have ha : a < k := hl a (by simp)
      simp only [List.filterMap_cons, List.pmap_cons, ha, ↓reduceDIte]
      congr 1
      exact ih fun x hx ↦ hl x (by simp [hx])
  dsimp [listColorRow]
  rw [heq r hlt, List.toFinset_card_of_nodup]
  · rw [List.length_pmap, hlen]
  · refine hnd.pmap fun _ _ _ _ heq' ↦ congrArg Fin.val heq'

private lemma listColorRow_inter_card {k : ℕ} {r₁ r₂ : List ℕ}
    (h₁nd : r₁.Nodup) (h₁lt : ∀ c ∈ r₁, c < k) :
    (listColorRow k r₁ ∩ listColorRow k r₂).card = (r₁.filter (· ∈ r₂)).length := by
  have hcard_eq : (listColorRow k r₁ ∩ listColorRow k r₂).card =
      (r₁.filter (fun c ↦ decide (c ∈ r₂))).toFinset.card := by
    refine Finset.card_bij (fun c _ ↦ c.val) ?_ ?_ ?_
    · intro c hc
      rw [Finset.mem_inter, mem_listColorRow_iff, mem_listColorRow_iff] at hc
      simp [List.mem_toFinset, hc.1, hc.2]
    · intro c₁ _ c₂ _ h
      exact Fin.ext h
    · intro x hx
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hx
      exact ⟨⟨x, h₁lt x hx.1⟩, by simp [Finset.mem_inter, mem_listColorRow_iff, hx.1, hx.2], rfl⟩
  rw [hcard_eq, List.toFinset_card_of_nodup (h₁nd.filter _)]

/-- A `List (List ℕ)` table passing `validCycleRows` defines a valid $t$-tone $k$-coloring of
`cycleGraph ℓ`. -/
theorem isTToneColoring_of_validCycleRows {t k ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (rows : List (List ℕ)) (hval : validCycleRows t k ℓ rows = true) :
    (cycleGraph ℓ).IsTToneColoring t fun i : Fin ℓ ↦
      listColorRow k (rows[i.val]'(by
        simp only [validCycleRows, Bool.and_eq_true, beq_iff_eq] at hval
        omega)) := by
  simp only [validCycleRows, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hval
  rcases hval with ⟨⟨hlen, hrows⟩, hpair⟩
  have hrow_valid : ∀ i : Fin ℓ, validRow t k (rows[i.val]'(by omega)) = true :=
    fun i ↦ hrows _ (List.getElem_mem _)
  refine ⟨fun i ↦ listColorRow_card (hrow_valid i), fun u v huv ↦ ?_⟩
  rw [cycleGraph_edist hℓ u v]
  suffices hlt : (listColorRow k (rows[u.val]'(by omega)) ∩
      listColorRow k (rows[v.val]'(by omega))).card < cycDist u v by exact_mod_cast hlt
  have hcheck : ∀ (p q : Fin ℓ), p.val < q.val →
      (listColorRow k (rows[p.val]'(by omega)) ∩
        listColorRow k (rows[q.val]'(by omega))).card < cycDist p q := by
    intro p q hpq
    have hpv := hrow_valid p
    simp only [validRow, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hpv
    rw [listColorRow_inter_card hpv.1.2 (fun c hc ↦ hpv.2 c hc)]
    have hbp := hpair p.val p.isLt q.val q.isLt
    simp only [hpq, ↓reduceIte, decide_eq_true_eq] at hbp
    rw [list_getD_eq_getElem rows (by omega), list_getD_eq_getElem rows (by omega)] at hbp
    have hcyc_eq : cycDist p q = cycDistNat ℓ p.val q.val := by
      have hpq_val : (p - q).val = (p.val + ℓ - q.val) % ℓ := by
        rw [Fin.sub_def]
        dsimp
        congr 1; omega
      have hqp_val : (q - p).val = (q.val + ℓ - p.val) % ℓ := by
        rw [Fin.sub_def]
        dsimp
        congr 1; omega
      simp only [cycDist_def, cycDistNat, hpq_val, hqp_val]
    rwa [hcyc_eq]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with hlt | hlt
  · exact hcheck u v hlt
  · rw [Finset.inter_comm, cycDist_comm]
    exact hcheck v u hlt

/-- Two cycle tables passing `validPathSeamRows` induce a valid $t$-tone $k$-coloring on the
$2t$-vertex path seam. -/
theorem isTToneColoring_seam_of_validPathSeamRows {t k ℓ₁ ℓ₂ : ℕ} (ht : 1 ≤ t)
    (h₁ : t ≤ ℓ₁) (h₂ : t ≤ ℓ₂) (r₁ r₂ : List (List ℕ))
    (hl₁ : r₁.length = ℓ₁) (hl₂ : r₂.length = ℓ₂)
    (hr₁ : r₁.all (validRow t k) = true) (hr₂ : r₂.all (validRow t k) = true)
    (hseam : validPathSeamRows t r₁ r₂ = true) :
    (pathGraph (2 * t)).IsTToneColoring t fun i : Fin (2 * t) ↦
      if hi : i.val < t then
        listColorRow k (r₁[ℓ₁ - t + i.val]'(by omega))
      else listColorRow k (r₂[i.val - t]'(by omega)) := by
  let seam := r₁.drop (r₁.length - t) ++ r₂.take t
  have hseam' : (seam.length == 2 * t &&
      (List.range (2 * t)).all (fun i ↦ (List.range (2 * t)).all fun j ↦
        if i < j then ((seam.getD i []).filter (· ∈ seam.getD j [])).length < j - i
        else true)) = true := hseam
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hseam'
  rcases hseam' with ⟨hslen, hspair⟩
  have hr₁' : ∀ x ∈ r₁, validRow t k x = true := by simpa [List.all_eq_true] using hr₁
  have hr₂' : ∀ x ∈ r₂, validRow t k x = true := by simpa [List.all_eq_true] using hr₂
  have hdrop_len : (r₁.drop (r₁.length - t)).length = t := by
    rw [List.length_drop, hl₁]; omega
  have hseam_get : ∀ i : Fin (2 * t),
      seam[i.val]'(by omega) =
        if hi : i.val < t then r₁[ℓ₁ - t + i.val]'(by omega) else r₂[i.val - t]'(by omega) := by
    intro i
    dsimp [seam]
    by_cases hi : i.val < t
    · rw [dite_eq_left_of_eq_true (eq_true hi), List.getElem_append_left (by omega),
        List.getElem_drop]
      congr 1; omega
    · rw [dite_eq_right_of_eq_false (eq_false hi), List.getElem_append_right (by omega),
        List.getElem_take]
      congr 1; omega
  have hseam_valid : ∀ i : Fin (2 * t), validRow t k (seam[i.val]'(by omega)) = true := by
    intro i
    rw [hseam_get i]
    split_ifs
    · exact hr₁' _ (List.getElem_mem _)
    · exact hr₂' _ (List.getElem_mem _)
  refine ⟨fun i ↦ ?_, fun u v huv ↦ ?_⟩
  · have hcard_i := listColorRow_card (hseam_valid i)
    rw [hseam_get i] at hcard_i
    dsimp only
    split_ifs with hi
    · simpa [hi] using hcard_i
    · simpa [hi] using hcard_i
  · rw [pathGraph_edist]
    have hrewrite : ∀ i : Fin (2 * t),
        (if hi : i.val < t then listColorRow k (r₁[ℓ₁ - t + i.val]'(by omega))
          else listColorRow k (r₂[i.val - t]'(by omega))) =
        listColorRow k (seam[i.val]'(by omega)) := by
      intro i
      rw [hseam_get i]
      split_ifs <;> rfl
    dsimp only
    rw [hrewrite u, hrewrite v]
    have hcheck : ∀ (p q : Fin (2 * t)), p.val < q.val →
        (listColorRow k (seam[p.val]'(by omega)) ∩
          listColorRow k (seam[q.val]'(by omega))).card < q.val - p.val := by
      intro p q hpq
      have hpv := hseam_valid p
      simp only [validRow, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hpv
      rw [listColorRow_inter_card hpv.1.2 (fun c hc ↦ hpv.2 c hc)]
      have hbp := hspair p.val p.isLt q.val q.isLt
      simp only [hpq, ↓reduceIte, decide_eq_true_eq] at hbp
      rwa [list_getD_eq_getElem seam (by omega), list_getD_eq_getElem seam (by omega)] at hbp
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with hlt | hlt
    · have hnat : ((u.val : ℤ) - v.val).natAbs = v.val - u.val := by omega
      rw [hnat]
      exact_mod_cast hcheck u v hlt
    · have hnat : ((u.val : ℤ) - v.val).natAbs = u.val - v.val := by omega
      rw [hnat, Finset.inter_comm]
      exact_mod_cast hcheck v u hlt

/-! ### 4. Cycle Color-Counting Helpers and Wu's Small Cycles -/

/-- Vertices of `Fin n` receiving color `c` under `f`. -/
def colorVertices {n l : ℕ} (f : Fin n → Finset (Fin l)) (c : Fin l) : Finset (Fin n) :=
  Finset.univ.filter fun v ↦ c ∈ f v

lemma mem_colorVertices {n l : ℕ} {f : Fin n → Finset (Fin l)} {c : Fin l} {v : Fin n} :
    v ∈ colorVertices f c ↔ c ∈ f v := by
  simp [colorVertices]

lemma colorVertices_indep {n l : ℕ} {f : Fin n → Finset (Fin l)} {t : ℕ}
    (hf : (cycleGraph n).IsTToneColoring t f) (c : Fin l) :
    ∀ u ∈ colorVertices f c, ∀ v ∈ colorVertices f c, ¬ (cycleGraph n).Adj u v := by
  intro u hu v hv hadj
  rw [mem_colorVertices] at hu hv
  have hlt := hf.2 hadj.ne
  rw [edist_eq_one_iff_adj.mpr hadj, Nat.cast_lt_one] at hlt
  have hc : c ∈ f u ∩ f v := Finset.mem_inter.mpr ⟨hu, hv⟩
  rw [Finset.card_eq_zero.mp hlt] at hc
  simp at hc

lemma sum_card_colorVertices {n l t : ℕ} {f : Fin n → Finset (Fin l)}
    (hf : ∀ v, (f v).card = t) :
    ∑ c : Fin l, (colorVertices f c).card = n * t := by
  calc
    ∑ c : Fin l, (colorVertices f c).card
        = ∑ c : Fin l, ∑ v : Fin n, if c ∈ f v then 1 else 0 := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [colorVertices, Finset.card_filter]
    _ = ∑ v : Fin n, ∑ c : Fin l, if c ∈ f v then 1 else 0 := Finset.sum_comm
    _ = ∑ v : Fin n, (f v).card := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← Finset.card_filter]
      simp
    _ = n * t := by simp [hf]

lemma sum_card_colorVertices_shift {n l : ℕ} (f : Fin n → Finset (Fin l)) (d : Fin n) :
    ∑ c : Fin l, ((colorVertices f c).filter fun v ↦ v + d ∈ colorVertices f c).card =
      ∑ v : Fin n, (f v ∩ f (v + d)).card := by
  calc
    ∑ c : Fin l, ((colorVertices f c).filter fun v ↦ v + d ∈ colorVertices f c).card
        = ∑ c : Fin l, ∑ v : Fin n, if c ∈ f v ∧ c ∈ f (v + d) then 1 else 0 := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [colorVertices, Finset.filter_filter, Finset.card_filter]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp
    _ = ∑ v : Fin n, ∑ c : Fin l, if c ∈ f v ∩ f (v + d) then 1 else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      simp [Finset.mem_inter]
    _ = ∑ v : Fin n, (f v ∩ f (v + d)).card := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← Finset.card_filter]
      congr 1
      ext c
      simp

lemma sum_mul_pred_colorVertices {n l : ℕ} (f : Fin n → Finset (Fin l)) :
    ∑ c : Fin l, (colorVertices f c).card * ((colorVertices f c).card - 1) =
      ∑ u : Fin n, ∑ v : Fin n, if u = v then 0 else (f u ∩ f v).card := by
  have hcell : ∀ c : Fin l, (colorVertices f c).card * ((colorVertices f c).card - 1) =
      ∑ u : Fin n, ∑ v : Fin n,
        if u ≠ v ∧ c ∈ f u ∧ c ∈ f v then 1 else 0 := by
    intro c
    set s := colorVertices f c
    have hs : s.card * (s.card - 1) = ∑ u ∈ s, (s.erase u).card := by
      have : ∀ u ∈ s, (s.erase u).card = s.card - 1 := fun u hu ↦ Finset.card_erase_of_mem hu
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
    rw [hs]
    calc
      ∑ u ∈ s, (s.erase u).card = ∑ u ∈ s, ∑ v : Fin n, if v ∈ s.erase u then 1 else 0 := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.card_filter]
        congr 1
        ext v
        simp
      _ = ∑ u : Fin n, if u ∈ s then ∑ v : Fin n, (if v ∈ s.erase u then 1 else 0) else 0 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ u : Fin n, ∑ v : Fin n, if u ≠ v ∧ c ∈ f u ∧ c ∈ f v then 1 else 0 := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        by_cases hu : u ∈ s
        · simp only [hu, ↓reduceIte]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          have hu' : c ∈ f u := mem_colorVertices.mp hu
          simp [s, mem_colorVertices, Finset.mem_erase, ne_comm, hu']
        · simp only [hu, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun v _ ↦ ?_
          have hu' : c ∉ f u := fun h ↦ hu (mem_colorVertices.mpr h)
          simp [hu']
  simp_rw [hcell]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases huv : u = v
  · simp [huv]
  · simp only [huv, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
    rw [← Finset.card_filter]
    congr 1
    ext c
    simp [Finset.mem_inter]

lemma card_le_half_of_indep_cycleGraph {n : ℕ} (hn : 3 ≤ n) {s : Finset (Fin n)}
    (hs : ∀ u ∈ s, ∀ v ∈ s, ¬ (cycleGraph n).Adj u v) : 2 * s.card ≤ n := by
  have : NeZero n := ⟨by omega⟩
  have himg : (s.image (· + 1)).card = s.card :=
    Finset.card_image_of_injective s (add_left_injective 1)
  have hdisj : Disjoint s (s.image (· + 1)) := by
    rw [Finset.disjoint_left]
    intro x hxs hximg
    rw [Finset.mem_image] at hximg
    obtain ⟨y, hys, rfl⟩ := hximg
    have hadj : (cycleGraph n).Adj (y + 1) y := by
      rw [cycleGraph_adj']
      left
      rw [add_sub_cancel_left, Fin.val_one']
      exact Nat.mod_eq_of_lt (by omega)
    exact hs (y + 1) hxs y hys hadj
  have hunion : (s ∪ s.image (· + 1)).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (s ∪ s.image (· + 1))
  rw [Finset.card_union_of_disjoint hdisj, himg] at hunion
  omega

private lemma cycle_quad_lower {n t k a b w : ℕ} (hn2 : 2 ≤ n)
    (hquad : ∀ m : ℕ, (a : ℤ) * m - b ≤ (m : ℤ) * ((m : ℤ) - 1))
    (hw : ∑ u : Fin n, ∑ v : Fin n, (if u = v then 0 else cycDist u v - 1) = w)
    (hineq : w + b * (k - 1) < a * (n * t)) :
    k ≤ (cycleGraph n).tToneChromaticNumber t := by
  rw [le_tToneChromaticNumber_iff]
  rintro l hl ⟨f, hcard, hdist⟩
  have hsum_pair : ∑ u : Fin n, ∑ v : Fin n,
      (if u = v then 0 else (f u ∩ f v).card) ≤ w := by
    calc
      ∑ u : Fin n, ∑ v : Fin n, (if u = v then 0 else (f u ∩ f v).card)
          ≤ ∑ u : Fin n, ∑ v : Fin n, (if u = v then 0 else cycDist u v - 1) := by
        refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
        split_ifs with huv
        · exact le_rfl
        · have hlt := hdist huv
          rw [cycleGraph_edist hn2 u v] at hlt
          have hnat : (f u ∩ f v).card < cycDist u v := by exact_mod_cast hlt
          omega
      _ = w := hw
  have hsumc : (∑ c : Fin l, ((colorVertices f c).card : ℤ)) = n * t := by
    have h := congrArg (Nat.cast (R := ℤ)) (sum_card_colorVertices hcard)
    simpa using h
  have hlhs : (a : ℤ) * (n * t) - (b : ℤ) * l ≤
      ∑ c : Fin l, ((colorVertices f c).card : ℤ) * (((colorVertices f c).card : ℤ) - 1) := by
    calc
      (a : ℤ) * (n * t) - (b : ℤ) * l
          = ∑ c : Fin l, ((a : ℤ) * ((colorVertices f c).card : ℤ) - b) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsumc]
        simp [mul_comm]
      _ ≤ ∑ c : Fin l, ((colorVertices f c).card : ℤ) * (((colorVertices f c).card : ℤ) - 1) :=
        Finset.sum_le_sum fun c _ ↦ hquad (colorVertices f c).card
  have heq_cast : (∑ c : Fin l,
      ((colorVertices f c).card : ℤ) * (((colorVertices f c).card : ℤ) - 1)) =
      ((∑ c : Fin l, (colorVertices f c).card * ((colorVertices f c).card - 1) : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    cases h : (colorVertices f c).card <;> simp
  rw [heq_cast, sum_mul_pred_colorVertices] at hlhs
  have hw' : (∑ u : Fin n, ∑ v : Fin n, (if u = v then 0 else (f u ∩ f v).card) : ℤ) ≤ w := by
    exact_mod_cast hsum_pair
  have hlt1 : l ≤ k - 1 := by omega
  have hmul : (b : ℤ) * l ≤ ((b * (k - 1) : ℕ) : ℤ) := by exact_mod_cast Nat.mul_le_mul_left b hlt1
  have hineq' : (w : ℤ) + ((b * (k - 1) : ℕ) : ℤ) < (a : ℤ) * (n * t) := by exact_mod_cast hineq
  omega

/-- Exact $t$-tone chromatic number of `cycleGraph 3`: `3 * t` for all `t`. -/
theorem tToneChromaticNumber_cycleGraph_three_eq (t : ℕ) :
    (cycleGraph 3).tToneChromaticNumber t = 3 * t := by
  have hiso : cycleGraph 3 ≃g (⊤ : SimpleGraph (Fin 3)) :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := by rw [cycleGraph_three_eq_top]; intro _ _; rfl }
  rw [hiso.tToneChromaticNumber_eq t, tToneChromaticNumber_top]
  simp [mul_comm]

private def rangeFinset (t n a : ℕ) (ha : a + t ≤ n) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin t)).map
    ⟨fun i ↦ ⟨a + i.val, by have := i.isLt; omega⟩,
      fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩

private lemma mem_rangeFinset {t n a : ℕ} (ha : a + t ≤ n) (x : Fin n) :
    x ∈ rangeFinset t n a ha ↔ a ≤ x.val ∧ x.val < a + t := by
  simp only [rangeFinset, Finset.mem_map, Finset.mem_univ, true_and, Fin.ext_iff]
  constructor
  · rintro ⟨i, hi⟩
    change a + i.val = x.val at hi
    have := i.isLt
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨⟨x.val - a, by omega⟩, ?_⟩
    change a + (x.val - a) = x.val
    omega

/-- Exact $t$-tone chromatic number of `cycleGraph 4`: `4 * t - 2` for `1 ≤ t`. -/
theorem tToneChromaticNumber_cycleGraph_four_eq {t : ℕ} (ht : 1 ≤ t) :
    (cycleGraph 4).tToneChromaticNumber t = 4 * t - 2 := by
  rw [tToneChromaticNumber_eq_iff]
  constructor
  · set N := 4 * t - 2
    let f0 : Finset (Fin N) := rangeFinset t N 0 (by omega)
    let f1 : Finset (Fin N) := rangeFinset t N t (by omega)
    let f2 : Finset (Fin N) := insert ⟨0, by omega⟩ (rangeFinset (t - 1) N (2 * t) (by omega))
    let f3 : Finset (Fin N) := insert ⟨t, by omega⟩ (rangeFinset (t - 1) N (3 * t - 1) (by omega))
    let f : Fin 4 → Finset (Fin N) := ![f0, f1, f2, f3]
    have h0_mem : ∀ x : Fin N, x ∈ f0 ↔ x.val < t := fun x ↦ by
      simp [f0, mem_rangeFinset]
    have h1_mem : ∀ x : Fin N, x ∈ f1 ↔ t ≤ x.val ∧ x.val < 2 * t := fun x ↦ by
      simp [f1, mem_rangeFinset, two_mul]
    have h2_mem : ∀ x : Fin N, x ∈ f2 ↔ x.val = 0 ∨ (2 * t ≤ x.val ∧ x.val < 3 * t - 1) := by
      intro x
      simp only [f2, Finset.mem_insert, mem_rangeFinset, Fin.ext_iff]
      omega
    have h3_mem : ∀ x : Fin N, x ∈ f3 ↔ x.val = t ∨ (3 * t - 1 ≤ x.val ∧ x.val < N) := by
      intro x
      simp only [f3, Finset.mem_insert, mem_rangeFinset, Fin.ext_iff]
      omega
    have hcard0 : f0.card = t := by simp [f0, rangeFinset]
    have hcard1 : f1.card = t := by simp [f1, rangeFinset]
    have hcard2 : f2.card = t := by
      rw [Finset.card_insert_of_notMem (by simp [mem_rangeFinset]; omega)]
      simp [rangeFinset]; omega
    have hcard3 : f3.card = t := by
      rw [Finset.card_insert_of_notMem (by simp [mem_rangeFinset]; omega)]
      simp [rangeFinset]; omega
    have hd01 : f0 ∩ f1 = ∅ := by ext x; simp [h0_mem, h1_mem]; omega
    have hd12 : f1 ∩ f2 = ∅ := by ext x; simp [h1_mem, h2_mem]; omega
    have hd23 : f2 ∩ f3 = ∅ := by ext x; simp [h2_mem, h3_mem]; omega
    have hd30 : f3 ∩ f0 = ∅ := by ext x; simp [h3_mem, h0_mem]; omega
    have h02 : f0 ∩ f2 = {⟨0, by omega⟩} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Fin.ext_iff, h0_mem, h2_mem]; omega
    have h13 : f1 ∩ f3 = {⟨t, by omega⟩} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Fin.ext_iff, h1_mem, h3_mem]; omega
    refine ⟨f, fun v ↦ by fin_cases v <;> simp [f, hcard0, hcard1, hcard2, hcard3],
      fun u v huv ↦ ?_⟩
    rw [cycleGraph_edist (by omega) u v]
    fin_cases u <;> fin_cases v
    all_goals first
      | exact absurd rfl huv
      | (dsimp [f];
         first
         | rw [hd01] | rw [hd12] | rw [hd23] | rw [hd30] | rw [h02] | rw [h13]
         | (rw [Finset.inter_comm];
            first | rw [hd01] | rw [hd12] | rw [hd23] | rw [hd30] | rw [h02] | rw [h13]);
         simp only [Finset.card_empty, Finset.card_singleton];
         decide)
  · rintro l hl ⟨f, hcard, hdist⟩
    have hdisj : ∀ a b : Fin 4, cycDist a b = 1 → Disjoint (f a) (f b) := by
      intro a b hab
      have hne : a ≠ b := by intro h; subst h; simp [cycDist_def] at hab
      have hlt := hdist hne
      rw [cycleGraph_edist (by omega) a b, hab] at hlt
      have h0 : (f a ∩ f b).card = 0 := Nat.lt_one_iff.mp (by exact_mod_cast hlt)
      exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)
    have hopp : ∀ a b : Fin 4, cycDist a b = 2 → (f a ∩ f b).card ≤ 1 := by
      intro a b hab
      have hne : a ≠ b := by intro h; subst h; simp [cycDist_def] at hab
      have hlt := hdist hne
      rw [cycleGraph_edist (by omega) a b, hab] at hlt
      have : (f a ∩ f b).card < 2 := by exact_mod_cast hlt
      omega
    have hd01 := hdisj 0 1 (by decide)
    have hd12 := hdisj 1 2 (by decide)
    have hd23 := hdisj 2 3 (by decide)
    have hd30 := hdisj 3 0 (by decide)
    have h02_le := hopp 0 2 (by decide)
    have h13_le := hopp 1 3 (by decide)
    have hu02 : 2 * t - 1 ≤ (f 0 ∪ f 2).card := by
      have := Finset.card_union_add_card_inter (f 0) (f 2)
      rw [hcard 0, hcard 2] at this; omega
    have hu13 : 2 * t - 1 ≤ (f 1 ∪ f 3).card := by
      have := Finset.card_union_add_card_inter (f 1) (f 3)
      rw [hcard 1, hcard 3] at this; omega
    have hdisj_union : Disjoint (f 0 ∪ f 2) (f 1 ∪ f 3) :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨hd01, hd30.symm⟩,
         Finset.disjoint_union_right.mpr ⟨hd12.symm, hd23⟩⟩
    have htotal : (f 0 ∪ f 2).card + (f 1 ∪ f 3).card ≤ l := by
      rw [← Finset.card_union_of_disjoint hdisj_union]
      simpa [Fintype.card_fin] using Finset.card_le_univ ((f 0 ∪ f 2) ∪ (f 1 ∪ f 3))
    omega

private lemma cycle5_shared_check :
    ∀ a b : Fin 5, a ≠ b →
      ({a.val, (a + 3).val} ∩ {b.val, (b + 3).val} : Finset ℕ).card < cycDist a b := by
  decide

private lemma cycle5_pair_nonadj_shift :
    ∀ u v : Fin 5, u ≠ v → ¬ (cycleGraph 5).Adj u v → u + 2 = v ∨ v + 2 = u := by
  decide

/-- Exact $t$-tone chromatic number of `cycleGraph 5`: `5 * t - 5` for `2 ≤ t`. -/
theorem tToneChromaticNumber_cycleGraph_five_eq {t : ℕ} (ht : 2 ≤ t) :
    (cycleGraph 5).tToneChromaticNumber t = 5 * t - 5 := by
  rw [tToneChromaticNumber_eq_iff]
  constructor
  · let shared : Fin 5 → Finset (Fin (5 * t - 5)) := fun v ↦
      {⟨v.val, by omega⟩, ⟨(v + 3).val, by omega⟩}
    let priv : Fin 5 → Finset (Fin (5 * t - 5)) := fun v ↦
      rangeFinset (t - 2) (5 * t - 5) (5 + (t - 2) * v.val) (by
        have hv : v.val ≤ 4 := by omega
        have : (t - 2) * v.val + (t - 2) = (t - 2) * (v.val + 1) := by ring
        have hmul : (t - 2) * (v.val + 1) ≤ (t - 2) * 5 := Nat.mul_le_mul_left _ (by omega)
        omega)
    let f : Fin 5 → Finset (Fin (5 * t - 5)) := fun v ↦ shared v ∪ priv v
    have hshared_card : ∀ v : Fin 5, (shared v).card = 2 := fun v ↦ by
      refine Finset.card_pair ?_
      intro heq
      have h0 : v = v + 3 := Fin.ext (Fin.mk.inj heq)
      fin_cases v <;> simp at h0
    have hdisj_sp : ∀ u v : Fin 5, Disjoint (shared u) (priv v) := by
      intro u v
      rw [Finset.disjoint_left]
      intro x hxs hxp
      simp only [shared, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hxs
      rw [mem_rangeFinset] at hxp
      rcases hxs with hx | hx <;> omega
    have hpriv_disj : ∀ {u v : Fin 5}, u ≠ v → Disjoint (priv u) (priv v) := by
      intro u v huv
      rw [Finset.disjoint_left]
      intro x hxu hxv
      rw [mem_rangeFinset] at hxu hxv
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with h | h
      · have : 5 + (t - 2) * (u.val + 1) ≤ 5 + (t - 2) * v.val :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ h) 5
        nlinarith
      · have : 5 + (t - 2) * (v.val + 1) ≤ 5 + (t - 2) * u.val :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ h) 5
        nlinarith
    refine ⟨f, fun v ↦ ?_, fun u v huv ↦ ?_⟩
    · dsimp [f]
      rw [Finset.card_union_of_disjoint (hdisj_sp v v), hshared_card v]
      simp [priv, rangeFinset]; omega
    · have hinter_eq : f u ∩ f v = shared u ∩ shared v := by
        ext x
        simp only [f, Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hu | hu, hv | hv⟩
          · exact ⟨hu, hv⟩
          · exact absurd hv ((Finset.disjoint_left.mp (hdisj_sp u v)) hu)
          · exact absurd hu ((Finset.disjoint_left.mp (hdisj_sp v u)) hv)
          · exact absurd hv ((Finset.disjoint_left.mp (hpriv_disj huv)) hu)
        · rintro ⟨hu, hv⟩
          exact ⟨Or.inl hu, Or.inl hv⟩
      rw [hinter_eq, cycleGraph_edist (by omega) u v]
      have hsub : (shared u ∩ shared v).card ≤
          ({u.val, (u + 3).val} ∩ {v.val, (v + 3).val} : Finset ℕ).card := by
        refine Finset.card_le_card_of_injOn Fin.val (fun x hx ↦ ?_)
          (fun _ _ _ _ h ↦ Fin.ext h)
        simp only [Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe] at hx ⊢
        rcases hx with ⟨hx1, hx2⟩
        simp only [shared, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hx1 hx2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨hx1, hx2⟩
      exact_mod_cast hsub.trans_lt (cycle5_shared_check u v huv)
  · rintro l hl ⟨f, hcard, hdist⟩
    have hV_le : ∀ c : Fin l, (colorVertices f c).card ≤ 2 := fun c ↦ by
      have := card_le_half_of_indep_cycleGraph (n := 5) (by omega)
        (colorVertices_indep ⟨hcard, hdist⟩ c)
      omega
    have hshift : ∑ c : Fin l, ((colorVertices f c).filter fun v ↦
        v + 2 ∈ colorVertices f c).card ≤ 5 := by
      rw [sum_card_colorVertices_shift f 2]
      calc
        ∑ v : Fin 5, (f v ∩ f (v + 2)).card ≤ ∑ _v : Fin 5, 1 := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          have hne : v ≠ v + 2 := by fin_cases v <;> decide
          have hlt := hdist hne
          rw [cycleGraph_edist (by omega) v (v + 2)] at hlt
          have h2 : cycDist v (v + 2) = 2 := by fin_cases v <;> decide
          rw [h2] at hlt
          have hnat : (f v ∩ f (v + 2)).card < 2 := by exact_mod_cast hlt
          omega
        _ = 5 := by simp
    have hcolor_bound : ∀ c : Fin l, (colorVertices f c).card ≤
        1 + ((colorVertices f c).filter fun v ↦ v + 2 ∈ colorVertices f c).card := by
      intro c
      have hcard_le := hV_le c
      by_cases h2 : (colorVertices f c).card = 2
      · obtain ⟨u, v, huv, heqs⟩ := Finset.card_eq_two.mp h2
        have hu_mem : u ∈ colorVertices f c := by rw [heqs]; simp
        have hv_mem : v ∈ colorVertices f c := by rw [heqs]; simp
        have hnotadj := colorVertices_indep ⟨hcard, hdist⟩ c u hu_mem v hv_mem
        have hpos : 1 ≤ ((colorVertices f c).filter fun w ↦
            w + 2 ∈ colorVertices f c).card := by
          rw [heqs]
          rcases cycle5_pair_nonadj_shift u v huv hnotadj with rfl | rfl
          · exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨by simp, by simp⟩⟩
          · exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨by simp, by simp⟩⟩
        omega
      · omega
    have hsum : 5 * t ≤ l + 5 := by
      calc
        5 * t = ∑ c : Fin l, (colorVertices f c).card := (sum_card_colorVertices hcard).symm
        _ ≤ ∑ c : Fin l,
            (1 + ((colorVertices f c).filter fun v ↦ v + 2 ∈ colorVertices f c).card) :=
          Finset.sum_le_sum fun c _ ↦ hcolor_bound c
        _ = l + ∑ c : Fin l,
            ((colorVertices f c).filter fun v ↦ v + 2 ∈ colorVertices f c).card := by
          rw [Finset.sum_add_distrib]
          simp
        _ ≤ l + 5 := Nat.add_le_add_left hshift l
    omega

/-- Exact $5$-tone chromatic number of `cycleGraph 6`: `18`. -/
theorem tToneChromaticNumber_cycleGraph_six_five :
    (cycleGraph 6).tToneChromaticNumber 5 = 18 := by
  rw [tToneChromaticNumber_eq_iff]
  constructor
  · let rows : List (List ℕ) :=
      [ [0, 4, 6, 7, 12], [1, 5, 8, 9, 13], [0, 2, 10, 11, 14],
        [1, 3, 6, 7, 15], [2, 4, 8, 9, 16], [3, 5, 10, 11, 17] ]
    have hval : validCycleRows 5 18 6 rows = true := by decide +kernel
    exact ⟨_, isTToneColoring_of_validCycleRows (by omega) rows hval⟩
  · have h := cycle_quad_lower (n := 6) (t := 5) (k := 18) (a := 2) (b := 2) (w := 24)
      (by omega) (fun m ↦ by
        have hsq : ((m : ℤ) - 1) * ((m : ℤ) - 2) ≥ 0 := by
          by_cases hm : m ≤ 1
          · have : (m : ℤ) ≤ 1 := by exact_mod_cast hm
            nlinarith
          · have : 2 ≤ (m : ℤ) := by exact_mod_cast (by omega : 2 ≤ m)
            nlinarith
        push_cast
        nlinarith) (by decide +kernel) (by omega)
    exact (le_tToneChromaticNumber_iff).mp h

private lemma cycle7_triple_shift_ge_two :
    ∀ a b d : Fin 7, a ≠ b → a ≠ d → b ≠ d →
      ¬ (cycleGraph 7).Adj a b → ¬ (cycleGraph 7).Adj a d → ¬ (cycleGraph 7).Adj b d →
        2 ≤ (({a, b, d} : Finset (Fin 7)).filter fun v ↦
          v + 2 ∈ ({a, b, d} : Finset (Fin 7))).card := by
  decide

private lemma cycle7_three_four_lower {t k : ℕ} (hk : 2 * (k - 1) + 3 < 7 * t) :
    k ≤ (cycleGraph 7).tToneChromaticNumber t := by
  rw [le_tToneChromaticNumber_iff]
  rintro l hl ⟨f, hcard, hdist⟩
  have hshift : ∑ c : Fin l, ((colorVertices f c).filter fun v ↦
      v + 2 ∈ colorVertices f c).card ≤ 7 := by
    rw [sum_card_colorVertices_shift f 2]
    calc
      ∑ v : Fin 7, (f v ∩ f (v + 2)).card ≤ ∑ _v : Fin 7, 1 := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        have hne : v ≠ v + 2 := by fin_cases v <;> decide
        have hlt := hdist hne
        rw [cycleGraph_edist (by omega) v (v + 2)] at hlt
        have h2 : cycDist v (v + 2) = 2 := by fin_cases v <;> decide
        rw [h2] at hlt
        have hnat : (f v ∩ f (v + 2)).card < 2 := by exact_mod_cast hlt
        omega
      _ = 7 := by simp
  have hcolor_bound : ∀ c : Fin l,
      2 * ((colorVertices f c).card - 2) ≤
        ((colorVertices f c).filter fun v ↦ v + 2 ∈ colorVertices f c).card := by
    intro c
    have hle3 : (colorVertices f c).card ≤ 3 := by
      have := card_le_half_of_indep_cycleGraph (n := 7) (by omega)
        (colorVertices_indep ⟨hcard, hdist⟩ c)
      omega
    by_cases hs3 : (colorVertices f c).card = 3
    · obtain ⟨a, b, d, hab, had, hbd, heqs⟩ := Finset.card_eq_three.mp hs3
      have hind := colorVertices_indep ⟨hcard, hdist⟩ c
      have ha : a ∈ colorVertices f c := by rw [heqs]; simp
      have hb : b ∈ colorVertices f c := by rw [heqs]; simp
      have hd : d ∈ colorVertices f c := by rw [heqs]; simp
      have h2 := cycle7_triple_shift_ge_two a b d hab had hbd
        (hind a ha b hb) (hind a ha d hd) (hind b hb d hd)
      have hcard3 : ({a, b, d} : Finset (Fin 7)).card = 3 := by rw [← heqs]; exact hs3
      rw [heqs]
      omega
    · omega
  have hs3_le : ∑ c : Fin l, ((colorVertices f c).card - 2) ≤ 3 := by
    have h2 : 2 * ∑ c : Fin l, ((colorVertices f c).card - 2) ≤
        ∑ c : Fin l, ((colorVertices f c).filter fun v ↦ v + 2 ∈ colorVertices f c).card := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun c _ ↦ hcolor_bound c
    omega
  have hsum_le : ∑ c : Fin l, (colorVertices f c).card ≤
      2 * l + ∑ c : Fin l, ((colorVertices f c).card - 2) := by
    calc
      ∑ c : Fin l, (colorVertices f c).card
          ≤ ∑ c : Fin l, (2 + ((colorVertices f c).card - 2)) :=
        Finset.sum_le_sum fun c _ ↦ by omega
      _ = 2 * l + ∑ c : Fin l, ((colorVertices f c).card - 2) := by
        rw [Finset.sum_add_distrib]
        simp [mul_comm]
  rw [sum_card_colorVertices hcard] at hsum_le
  omega

/-- Exact $3$-tone chromatic number of `cycleGraph 7`: `9`. -/
theorem tToneChromaticNumber_cycleGraph_seven_three :
    (cycleGraph 7).tToneChromaticNumber 3 = 9 := by
  rw [tToneChromaticNumber_eq_iff]
  constructor
  · let rows : List (List ℕ) :=
      [ [0, 4, 7], [1, 5, 6], [0, 2, 8], [1, 3, 7], [2, 4, 5], [0, 3, 6], [1, 2, 8] ]
    have hval : validCycleRows 3 9 7 rows = true := by decide +kernel
    exact ⟨_, isTToneColoring_of_validCycleRows (by omega) rows hval⟩
  · exact (le_tToneChromaticNumber_iff).mp (cycle7_three_four_lower (t := 3) (k := 9) (by omega))

/-- Exact $4$-tone chromatic number of `cycleGraph 7`: `13`. -/
theorem tToneChromaticNumber_cycleGraph_seven_four :
    (cycleGraph 7).tToneChromaticNumber 4 = 13 := by
  rw [tToneChromaticNumber_eq_iff]
  constructor
  · let rows : List (List ℕ) :=
      [ [0, 4, 7, 9], [1, 5, 6, 10], [0, 2, 8, 11], [1, 3, 7, 9],
        [2, 4, 5, 10], [0, 3, 6, 11], [1, 2, 8, 12] ]
    have hval : validCycleRows 4 13 7 rows = true := by decide +kernel
    exact ⟨_, isTToneColoring_of_validCycleRows (by omega) rows hval⟩
  · exact (le_tToneChromaticNumber_iff).mp (cycle7_three_four_lower (t := 4) (k := 13) (by omega))

/-- Exact $5$-tone chromatic number of `cycleGraph 7`: `17`. -/
theorem tToneChromaticNumber_cycleGraph_seven_five :
    (cycleGraph 7).tToneChromaticNumber 5 = 17 := by
  rw [tToneChromaticNumber_eq_iff]
  constructor
  · let rows : List (List ℕ) :=
      [ [0, 4, 7, 9, 13], [1, 5, 6, 10, 14], [0, 2, 8, 11, 16], [1, 3, 7, 9, 15],
        [2, 4, 5, 10, 13], [0, 3, 6, 11, 14], [1, 2, 8, 12, 15] ]
    have hval : validCycleRows 5 17 7 rows = true := by decide +kernel
    exact ⟨_, isTToneColoring_of_validCycleRows (by omega) rows hval⟩
  · have h := cycle_quad_lower (n := 7) (t := 5) (k := 17) (a := 4) (b := 6) (w := 42)
      (by omega) (fun m ↦ by
        have hsq : ((m : ℤ) - 2) * ((m : ℤ) - 3) ≥ 0 := by
          by_cases hm : m ≤ 2
          · have : (m : ℤ) ≤ 2 := by exact_mod_cast hm
            nlinarith
          · have : 3 ≤ (m : ℤ) := by exact_mod_cast (by omega : 3 ≤ m)
            nlinarith
        push_cast
        nlinarith) (by decide +kernel) (by omega)
    exact (le_tToneChromaticNumber_iff).mp h

end Papers.arxiv_2212_00610
