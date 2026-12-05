module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teeradej Kittipassorn, Thanaporn Sumalroj,
   "Multithreshold multipartite graphs with small parts", arXiv:2212.00745,
   https://arxiv.org/abs/2212.00745, DOI: https://doi.org/10.1016/j.disc.2024.113979. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Multithreshold

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multipartite Upper Bounds, Chen--Hao Theorem, and Small-Part Baselines

Threshold-number bounds and exact evaluations for complete multipartite graphs with general,
large, and very small parts (`t = 1, 2`), together with the resulting resolution of the
Jamison--Sprague conjecture, proved under standard Lean axioms for Kittipassorn and Sumalroj,
*Multithreshold multipartite graphs with small parts* (`arXiv:2212.00745`,
`main.tex`):

1. Exponential-rank representations (`3 ^ i` on part `i`) giving `IsKThresholdGraph (2 * n - 2)`
   for `2 ≤ n` (`isKThresholdGraph_completeMultipartite`) and the unconditional Jamison--Sprague
   upper bound `Θ(K_{m_1,...,m_n}) ≤ 2 * n` for all `n`
   (`thresholdNumber_completeMultipartite_le_two_mul`).
2. Chen--Hao's theorem (`chenHao`, `thresholdNumber_completeMultipartite_of_le`,
   `thresholdNumber_compl_completeMultipartite_of_le`, and equipartite specializations) and the
   unconditional resolution of the Jamison--Sprague conjecture (`jamisonSprague_of_chenHao`).
3. Small-part equipartite baselines `Θ(K_{n × 1}) = 1` for `2 ≤ n`
   (`thresholdNumber_completeEquipartite_one`) and `Θ(K_{n × 2}) ≤ 3` for all `n`
   (`isKThresholdGraph_completeEquipartite_two`, `thresholdNumber_completeEquipartite_two_le`).

## Main declarations

* `Papers.arxiv_2212_00745.isKThresholdGraph_completeMultipartite`
* `Papers.arxiv_2212_00745.thresholdNumber_completeMultipartite_le_two_mul`
* `Papers.arxiv_2212_00745.not_isKThresholdGraph_compl_completeMultipartite`
* `Papers.arxiv_2212_00745.chenHao`
* `Papers.arxiv_2212_00745.thresholdNumber_completeMultipartite_of_le`
* `Papers.arxiv_2212_00745.thresholdNumber_compl_completeMultipartite_of_le`
* `Papers.arxiv_2212_00745.thresholdNumber_completeEquipartite_of_le`
* `Papers.arxiv_2212_00745.thresholdNumber_compl_completeEquipartite_of_le`
* `Papers.arxiv_2212_00745.jamisonSprague_of_chenHao`
* `Papers.arxiv_2212_00745.thresholdNumber_completeEquipartite_two_three_pair`
* `Papers.arxiv_2212_00745.thresholdNumber_completeEquipartite_one`
* `Papers.arxiv_2212_00745.isKThresholdGraph_completeEquipartite_two`
* `Papers.arxiv_2212_00745.thresholdNumber_completeEquipartite_two_le`

## Source correspondence

* `main.tex` (`arXiv:2212.00745`):
  - Introductory `2n` upper bound via ranks `3 ^ i` (L135) —
    `Papers.arxiv_2212_00745.isKThresholdGraph_completeMultipartite`,
    `Papers.arxiv_2212_00745.thresholdNumber_completeMultipartite_le_two_mul`.
  - Conjecture `\label{conj}` (L129–131) —
    `Papers.arxiv_2212_00745.jamisonSprague_of_chenHao` (with `k = 1` witness
    `Papers.arxiv_2212_00745.thresholdNumber_completeEquipartite_two_three_pair`).
  - Theorem `\label{CH}` (L143–149) — `Papers.arxiv_2212_00745.chenHao`,
    `Papers.arxiv_2212_00745.thresholdNumber_completeMultipartite_of_le`,
    `Papers.arxiv_2212_00745.thresholdNumber_compl_completeMultipartite_of_le` (with
    equipartite specializations
    `Papers.arxiv_2212_00745.thresholdNumber_completeEquipartite_of_le`,
    `Papers.arxiv_2212_00745.thresholdNumber_compl_completeEquipartite_of_le`).
  - Small-part equipartite observations `Θ(K_{n × 1}) = 1` (L151) and `Θ(K_{n × 2}) ≤ 3`
    (L152) — `Papers.arxiv_2212_00745.thresholdNumber_completeEquipartite_one`,
    `Papers.arxiv_2212_00745.isKThresholdGraph_completeEquipartite_two`,
    `Papers.arxiv_2212_00745.thresholdNumber_completeEquipartite_two_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_00745

open SimpleGraph

section ChenHaoTheorem

private lemma three_pow_strictMono_even_odd {a b : ℕ} (h : a ≤ b) :
    (3 : ℝ) ^ a ≤ (3 : ℝ) ^ b :=
  pow_le_pow_right₀ (by norm_num) h

/-- Every complete `n`-partite graph (`2 ≤ n`) admits a `(2 * n - 2)`-threshold representation
via vertex ranks `3 ^ i` on part `i`. -/
theorem isKThresholdGraph_completeMultipartite {n : ℕ} (hn : 2 ≤ n) (m : Fin n → ℕ) :
    (completeMultipartiteGraph (fun i : Fin n ↦ Fin (m i))).IsKThresholdGraph (2 * n - 2) := by
  let r : (i : Fin n) × Fin (m i) → ℝ := fun u ↦ (3 : ℝ) ^ (u.1 : ℕ)
  let θ : Fin (2 * n - 2) → ℝ := fun i ↦
    if i.1 % 2 = 0 then 2 * (3 : ℝ) ^ (i.1 / 2) + 1 else 2 * (3 : ℝ) ^ (i.1 / 2 + 1)
  have hθ : StrictMono θ := by
    intro i j hij
    have hij' : i.1 < j.1 := Fin.lt_def.mp hij
    dsimp only [θ]
    split_ifs with hi hj hj
    · have hle : i.1 / 2 + 1 ≤ j.1 / 2 := by omega
      have hpow : (3 : ℝ) ^ (i.1 / 2 + 1) ≤ (3 : ℝ) ^ (j.1 / 2) :=
        three_pow_strictMono_even_odd hle
      have hpos : (1 : ℝ) ≤ (3 : ℝ) ^ (i.1 / 2) := one_le_pow₀ (by norm_num)
      rw [pow_succ'] at hpow
      linarith
    · have hle : i.1 / 2 + 1 ≤ j.1 / 2 + 1 := by omega
      have hpow : (3 : ℝ) ^ (i.1 / 2 + 1) ≤ (3 : ℝ) ^ (j.1 / 2 + 1) :=
        three_pow_strictMono_even_odd hle
      have hpos : (1 : ℝ) ≤ (3 : ℝ) ^ (i.1 / 2) := one_le_pow₀ (by norm_num)
      have hstep : (3 : ℝ) ^ (i.1 / 2 + 1) = 3 * (3 : ℝ) ^ (i.1 / 2) := pow_succ' 3 (i.1 / 2)
      linarith
    · have hle : i.1 / 2 + 1 ≤ j.1 / 2 := by omega
      have hpow := three_pow_strictMono_even_odd hle
      linarith
    · have hle : i.1 / 2 + 1 < j.1 / 2 + 1 := by omega
      have hpow : (3 : ℝ) ^ (i.1 / 2 + 1) < (3 : ℝ) ^ (j.1 / 2 + 1) :=
        pow_lt_pow_right₀ (by norm_num) hle
      linarith
  refine ⟨r, θ, hθ, fun u v huv ↦ ?_⟩
  rcases eq_or_ne u.1 v.1 with hpq | hpq
  · have hsum : r u + r v = 2 * (3 : ℝ) ^ (u.1 : ℕ) := by
      dsimp only [r]
      rw [hpq]
      ring
    have hcount : thresholdCount θ (r u + r v) = 2 * (u.1 : ℕ) := by
      rw [hsum]
      refine (thresholdCount_eq_iff_of_monotone hθ.monotone (by have := u.1.isLt; omega)).mpr
        ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · dsimp only [θ]
        split_ifs with hev
        · have hle : i.1 / 2 + 1 ≤ u.1 := by omega
          have hpow := three_pow_strictMono_even_odd hle
          have hpos : (1 : ℝ) ≤ (3 : ℝ) ^ (i.1 / 2) := one_le_pow₀ (by norm_num)
          rw [pow_succ'] at hpow
          linarith
        · have hle : i.1 / 2 + 1 ≤ u.1 := by omega
          have hpow := three_pow_strictMono_even_odd hle
          linarith
      · dsimp only [θ]
        split_ifs with hev
        · have hle : (u.1 : ℕ) ≤ i.1 / 2 := by omega
          have hpow := three_pow_strictMono_even_odd hle
          linarith
        · have hle : (u.1 : ℕ) + 1 ≤ i.1 / 2 + 1 := by omega
          have hpow := three_pow_strictMono_even_odd hle
          have hpos : (1 : ℝ) ≤ (3 : ℝ) ^ (u.1 : ℕ) := one_le_pow₀ (by norm_num)
          rw [pow_succ'] at hpow
          linarith
    have hnadj : ¬ (completeMultipartiteGraph (fun i : Fin n ↦ Fin (m i))).Adj u v := by
      simp [hpq]
    have hneven : ¬ Odd (thresholdCount θ (r u + r v)) := by
      rw [hcount]
      exact Nat.not_odd_iff_even.mpr ⟨u.1, by omega⟩
    exact iff_of_false hnadj hneven
  · have hadj : (completeMultipartiteGraph (fun i : Fin n ↦ Fin (m i))).Adj u v := by
      simp [hpq]
    let lo : ℕ := min u.1 v.1
    let hi : ℕ := max u.1 v.1
    have hlt_lh : lo < hi := by
      have hne : (u.1 : ℕ) ≠ v.1 := fun h ↦ hpq (Fin.ext h)
      rcases lt_or_gt_of_ne hne with h | h <;> simp [lo, hi, h, h.le]
    have hhi_pos : 1 ≤ hi := by omega
    have hhi_lt : hi < n := max_lt u.1.isLt v.1.isLt
    have hsum : r u + r v = (3 : ℝ) ^ lo + (3 : ℝ) ^ hi := by
      dsimp only [r, lo, hi]
      rcases le_total (u.1 : ℕ) v.1 with h | h
      · simp [min_eq_left h, max_eq_right h]
      · simp [min_eq_right h, max_eq_left h, add_comm]
    have hpow_hi : (3 : ℝ) ^ hi = 3 * (3 : ℝ) ^ (hi - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hhi_pos, pow_succ']
    have hpow_lo : (1 : ℝ) ≤ (3 : ℝ) ^ lo := one_le_pow₀ (by norm_num)
    have hpow_lt : (3 : ℝ) ^ lo < (3 : ℝ) ^ hi := pow_lt_pow_right₀ (by norm_num) hlt_lh
    have hcount : thresholdCount θ (r u + r v) = 2 * hi - 1 := by
      rw [hsum]
      refine (thresholdCount_eq_iff_of_monotone hθ.monotone (by omega)).mpr
        ⟨fun i hi_lt ↦ ?_, fun i hi_le ↦ ?_⟩
      · dsimp only [θ]
        split_ifs with hev
        · have hle : i.1 / 2 ≤ hi - 1 := by omega
          have hpow := three_pow_strictMono_even_odd hle
          linarith
        · have hle : i.1 / 2 + 1 ≤ hi - 1 := by omega
          have hpow := three_pow_strictMono_even_odd hle
          linarith
      · dsimp only [θ]
        split_ifs with hev
        · have hle : hi ≤ i.1 / 2 := by omega
          have hpow := three_pow_strictMono_even_odd hle
          linarith
        · have hle : hi ≤ i.1 / 2 + 1 := by omega
          have hpow := three_pow_strictMono_even_odd hle
          linarith
    have hod : Odd (thresholdCount θ (r u + r v)) := by
      rw [hcount]
      exact ⟨hi - 1, by omega⟩
    exact iff_of_true hadj hod

/-- **Jamison--Sprague multipartite upper bound**: for every `n : ℕ` and part sizes
`m : Fin n → ℕ`, the complete `n`-partite graph `K_{m_0,...,m_{n-1}}` has threshold number at
most `2 * n`. -/
theorem thresholdNumber_completeMultipartite_le_two_mul {n : ℕ} (m : Fin n → ℕ) :
    (completeMultipartiteGraph (fun i : Fin n ↦ Fin (m i))).thresholdNumber ≤ 2 * n := by
  by_cases hn : 2 ≤ n
  · exact (thresholdNumber_le_of_isKThresholdGraph
      (isKThresholdGraph_completeMultipartite hn m)).trans (by omega)
  · have hbot : completeMultipartiteGraph (fun i : Fin n ↦ Fin (m i)) = ⊥ := by
      ext u v
      simp only [bot_adj, iff_false]
      intro hadj
      have hne : u.1 ≠ v.1 := by simpa using hadj
      exact hne (Fin.ext (by have := u.1.isLt; have := v.1.isLt; omega))
    rw [hbot, thresholdNumber_bot]
    exact Nat.zero_le (2 * n)

/-- If `2 ≤ n` and every part of `completeMultipartiteGraph (fun i : Fin n ↦ Fin (m i))` has
size at least `n + 1`, its complement cannot be `(2 * n - 2)`-threshold. -/
theorem not_isKThresholdGraph_compl_completeMultipartite {n : ℕ} (hn : 2 ≤ n)
    {m : Fin n → ℕ} (hm : ∀ i, n + 1 ≤ m i) :
    ¬ ((completeMultipartiteGraph (fun i : Fin n ↦ Fin (m i)))ᶜ).IsKThresholdGraph
      (2 * n - 2) := by
  rintro ⟨r, θ, hrep⟩
  have hpart : ∀ p : Fin n, ∃ (x : (i : Fin n) × Fin (m i)) (c : Fin (n - 1)),
      x.1 = p ∧ thresholdCount θ (r x + r x) = 2 * c.1 + 1 := by
    intro p
    let idx : Fin (n + 1) → Fin (m p) := fun t ↦ ⟨t.1, lt_of_lt_of_le t.isLt (hm p)⟩
    have hidx : Function.Injective idx := fun a b h ↦ Fin.ext (Fin.mk.inj h)
    let f : Fin (n + 1) → ℝ := fun t ↦ r ⟨p, idx t⟩
    let σ := Tuple.sort f
    let w : Fin (n + 1) → (i : Fin n) × Fin (m i) := fun t ↦ ⟨p, idx (σ t)⟩
    have hw_mono : Monotone (fun t ↦ r (w t)) := Tuple.monotone_sort f
    have hw_inj : Function.Injective w := by
      intro a b h
      have hs : idx (σ a) = idx (σ b) := by
        simpa [w] using h
      exact σ.injective (hidx hs)
    have hedge : ∀ t : Fin n,
        ∃ c : Fin (n - 1),
          thresholdCount θ (r (w t.castSucc) + r (w t.succ)) = 2 * c.1 + 1 := by
      intro t
      have hne_idx : t.castSucc ≠ t.succ := Fin.ne_of_lt Fin.castSucc_lt_succ
      have hne_w : w t.castSucc ≠ w t.succ := hw_inj.ne hne_idx
      have hadj :
          ((completeMultipartiteGraph (fun i : Fin n ↦ Fin (m i)))ᶜ).Adj
            (w t.castSucc) (w t.succ) := by
        simp [compl_adj, hne_w, w]
      obtain ⟨c, hc⟩ := (hrep.adj_iff hne_w).mp hadj
      have hle : thresholdCount θ (r (w t.castSucc) + r (w t.succ)) ≤ 2 * n - 2 :=
        thresholdCount_le θ _
      exact ⟨⟨c, by omega⟩, hc⟩
    let col : Fin n → Fin (n - 1) := fun t ↦ (hedge t).choose
    obtain ⟨t₁, t₂, hne, hcol_eq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt col (by simp; omega)
    let lo : Fin n := min t₁ t₂
    let hi : Fin n := max t₁ t₂
    have hlt : lo < hi := by
      rcases lt_or_gt_of_ne hne with h | h
      · simpa [lo, hi, min_eq_left h.le, max_eq_right h.le] using h
      · simpa [lo, hi, min_eq_right h.le, max_eq_left h.le] using h
    have hcol_lh : col lo = col hi := by
      rcases le_total t₁ t₂ with h | h
      · simpa [lo, hi, min_eq_left h, max_eq_right h] using hcol_eq
      · simpa [lo, hi, min_eq_right h, max_eq_left h] using hcol_eq.symm
    have hcount_lo := (hedge lo).choose_spec
    have hcount_hi := (hedge hi).choose_spec
    have heq_cnt : thresholdCount θ (r (w lo.castSucc) + r (w lo.succ)) =
        thresholdCount θ (r (w hi.castSucc) + r (w hi.succ)) := by
      change thresholdCount θ (r (w lo.castSucc) + r (w lo.succ)) = 2 * (col lo).1 + 1
        at hcount_lo
      change thresholdCount θ (r (w hi.castSucc) + r (w hi.succ)) = 2 * (col hi).1 + 1
        at hcount_hi
      omega
    have hle₁ : r (w lo.castSucc) + r (w lo.succ) ≤ r (w lo.succ) + r (w lo.succ) :=
      add_le_add (hw_mono (Fin.castSucc_le_succ lo)) le_rfl
    have hle_mid : lo.succ ≤ hi.castSucc := Fin.le_def.mpr (by
      change lo.1 + 1 ≤ hi.1
      exact Fin.lt_def.mp hlt)
    have hle₂ : r (w lo.succ) + r (w lo.succ) ≤ r (w hi.castSucc) + r (w hi.succ) :=
      add_le_add (hw_mono hle_mid) (hw_mono (hle_mid.trans (Fin.castSucc_le_succ hi)))
    have hx := thresholdCount_eq_of_le_of_le_of_eq θ hle₁ hle₂ heq_cnt
    refine ⟨w lo.succ, col lo, rfl, ?_⟩
    exact hx.trans hcount_lo
  let xFn : Fin n → (i : Fin n) × Fin (m i) := fun p ↦ (hpart p).choose
  let cFn : Fin n → Fin (n - 1) := fun p ↦ (hpart p).choose_spec.choose
  obtain ⟨p, q, hpq, hc_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt cFn (by simp; omega)
  have hxp_fst : (xFn p).1 = p := (hpart p).choose_spec.choose_spec.1
  have hxq_fst : (xFn q).1 = q := (hpart q).choose_spec.choose_spec.1
  have hcp := (hpart p).choose_spec.choose_spec.2
  have hcq := (hpart q).choose_spec.choose_spec.2
  have heq_double : thresholdCount θ (r (xFn p) + r (xFn p)) =
      thresholdCount θ (r (xFn q) + r (xFn q)) := by
    change thresholdCount θ (r (xFn p) + r (xFn p)) = 2 * (cFn p).1 + 1 at hcp
    change thresholdCount θ (r (xFn q) + r (xFn q)) = 2 * (cFn q).1 + 1 at hcq
    rw [hc_eq] at hcp
    omega
  have hcnt_pq : thresholdCount θ (r (xFn p) + r (xFn q)) =
      thresholdCount θ (r (xFn p) + r (xFn p)) := by
    rcases le_total (r (xFn p)) (r (xFn q)) with hle | hle
    · exact thresholdCount_eq_of_le_of_le_of_eq θ (by linarith) (by linarith) heq_double
    · exact (thresholdCount_eq_of_le_of_le_of_eq θ
        (by linarith) (by linarith) heq_double.symm).trans heq_double.symm
  have hod : Odd (thresholdCount θ (r (xFn p) + r (xFn q))) := by
    rw [hcnt_pq]
    exact ⟨(cFn p).1, hcp⟩
  have hne_pq : xFn p ≠ xFn q := fun h ↦ hpq (by rw [← hxp_fst, ← hxq_fst, h])
  have hadj :
      ((completeMultipartiteGraph (fun i : Fin n ↦ Fin (m i)))ᶜ).Adj (xFn p) (xFn q) :=
    (hrep.adj_iff hne_pq).mpr hod
  simp [compl_adj, hxp_fst, hxq_fst, hpq] at hadj

/-- **Chen--Hao theorem**: for `2 ≤ n` and `∀ i, n + 1 ≤ m i`,
`Θ(K_{m_0,...,m_{n-1}}) = 2 * n - 2` and `Θ(K_{m_0,...,m_{n-1}}ᶜ) = 2 * n - 1`. -/
theorem chenHao {n : ℕ} (hn : 2 ≤ n) {m : Fin n → ℕ} (hm : ∀ i, n + 1 ≤ m i) :
    (completeMultipartiteGraph (fun i : Fin n ↦ Fin (m i))).thresholdNumber = 2 * n - 2 ∧
      ((completeMultipartiteGraph (fun i : Fin n ↦ Fin (m i)))ᶜ).thresholdNumber =
        2 * n - 1 := by
  have hle :
      (completeMultipartiteGraph (fun i : Fin n ↦ Fin (m i))).thresholdNumber ≤ 2 * n - 2 :=
    thresholdNumber_le_of_isKThresholdGraph (isKThresholdGraph_completeMultipartite hn m)
  have hge :
      2 * n - 1 ≤
        ((completeMultipartiteGraph (fun i : Fin n ↦ Fin (m i)))ᶜ).thresholdNumber := by
    by_contra hlt
    have hle' :
        ((completeMultipartiteGraph (fun i : Fin n ↦ Fin (m i)))ᶜ).thresholdNumber ≤
          2 * n - 2 := by
      omega
    exact not_isKThresholdGraph_compl_completeMultipartite hn hm
      (thresholdNumber_le_iff.mp hle')
  have hdiv :=
    thresholdNumber_compl_div_two (completeMultipartiteGraph (fun i : Fin n ↦ Fin (m i)))
  omega

/-- **Chen--Hao theorem** (multipartite part): `Θ(K_{m_0,...,m_{n-1}}) = 2 * n - 2` whenever
`2 ≤ n` and `∀ i, n + 1 ≤ m i`. -/
theorem thresholdNumber_completeMultipartite_of_le {n : ℕ} (hn : 2 ≤ n) {m : Fin n → ℕ}
    (hm : ∀ i, n + 1 ≤ m i) :
    (completeMultipartiteGraph (fun i : Fin n ↦ Fin (m i))).thresholdNumber = 2 * n - 2 :=
  (chenHao hn hm).1

/-- **Chen--Hao theorem** (complement part): `Θ(K_{m_0,...,m_{n-1}}ᶜ) = 2 * n - 1` whenever
`2 ≤ n` and `∀ i, n + 1 ≤ m i`. -/
theorem thresholdNumber_compl_completeMultipartite_of_le {n : ℕ} (hn : 2 ≤ n) {m : Fin n → ℕ}
    (hm : ∀ i, n + 1 ≤ m i) :
    ((completeMultipartiteGraph (fun i : Fin n ↦ Fin (m i)))ᶜ).thresholdNumber = 2 * n - 1 :=
  (chenHao hn hm).2

/-- Specialization of the Chen--Hao theorem to complete equipartite graphs `K_{n × t}` for
`2 ≤ n` and `n + 1 ≤ t`. -/
theorem thresholdNumber_completeEquipartite_of_le {n t : ℕ} (hn : 2 ≤ n) (ht : n + 1 ≤ t) :
    (completeEquipartiteGraph n t).thresholdNumber = 2 * n - 2 := by
  rw [(completeEquipartiteGraph.completeMultipartiteGraph (r := n) (t := t)).thresholdNumber_eq]
  exact thresholdNumber_completeMultipartite_of_le hn (m := fun _ ↦ t) fun _ ↦ ht

/-- Specialization of the Chen--Hao theorem to `nK_t = K_{n × t}ᶜ` for `2 ≤ n` and
`n + 1 ≤ t`. -/
theorem thresholdNumber_compl_completeEquipartite_of_le {n t : ℕ} (hn : 2 ≤ n)
    (ht : n + 1 ≤ t) :
    ((completeEquipartiteGraph n t)ᶜ).thresholdNumber = 2 * n - 1 := by
  let e := completeEquipartiteGraph.completeMultipartiteGraph (r := n) (t := t)
  have he : (completeEquipartiteGraph n t)ᶜ ≃g
      (completeMultipartiteGraph (fun _ : Fin n ↦ Fin t))ᶜ :=
    { toEquiv := e.toEquiv
      map_rel_iff' := fun {a b} ↦ by
        change (completeMultipartiteGraph _)ᶜ.Adj (e a) (e b) ↔
          (completeEquipartiteGraph n t)ᶜ.Adj a b
        rw [compl_adj, compl_adj, e.injective.ne_iff, e.map_rel_iff] }
  rw [he.thresholdNumber_eq]
  exact thresholdNumber_compl_completeMultipartite_of_le hn (m := fun _ ↦ t) fun _ ↦ ht

/-- **Jamison--Sprague conjecture** (resolved via Chen--Hao's theorem): for every `1 ≤ k`, there
exists a finite simple graph `G` with `Θ(G) = 2 * k` and `Θ(Gᶜ) = 2 * k + 1`, witnessed by
`K_{(k + 1) × (k + 2)}`. -/
theorem jamisonSprague_of_chenHao {k : ℕ} (hk : 1 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.thresholdNumber = 2 * k ∧ Gᶜ.thresholdNumber = 2 * k + 1 := by
  refine ⟨Fin (k + 1) × Fin (k + 2), inferInstance, completeEquipartiteGraph (k + 1) (k + 2),
    ?_, ?_⟩
  · have h := thresholdNumber_completeEquipartite_of_le (n := k + 1) (t := k + 2)
      (by omega) (by omega)
    omega
  · have h := thresholdNumber_compl_completeEquipartite_of_le (n := k + 1) (t := k + 2)
      (by omega) (by omega)
    omega

/-- Concrete `k = 1` witness for the Chen--Hao theorem and the Jamison--Sprague conjecture:
`Θ(K_{3,3}) = 2` and `Θ(2K_3) = 3`. -/
theorem thresholdNumber_completeEquipartite_two_three_pair :
    (completeEquipartiteGraph 2 3).thresholdNumber = 2 ∧
      ((completeEquipartiteGraph 2 3)ᶜ).thresholdNumber = 3 := by
  exact ⟨thresholdNumber_completeEquipartite_of_le (by norm_num) (by norm_num),
    thresholdNumber_compl_completeEquipartite_of_le (by norm_num) (by norm_num)⟩

end ChenHaoTheorem

section SmallPartsBaselines

/-- For `2 ≤ n`, the complete equipartite graph `K_{n × 1}` with parts of size `1` (isomorphic
to `K_n`) has threshold number `1`. -/
theorem thresholdNumber_completeEquipartite_one {n : ℕ} (hn : 2 ≤ n) :
    (completeEquipartiteGraph n 1).thresholdNumber = 1 := by
  have htop : completeEquipartiteGraph n 1 = ⊤ := by
    ext u v
    simp only [completeEquipartiteGraph_adj, top_adj, ne_eq]
    exact ⟨fun h heq ↦ h (congrArg Prod.fst heq),
      fun h h1 ↦ h (Prod.ext h1 (Subsingleton.elim u.2 v.2))⟩
  let _ : Nontrivial (Fin n × Fin 1) :=
    ⟨(⟨0, by omega⟩, 0), (⟨1, by omega⟩, 0), fun h ↦ by
      have h01 := congrArg (fun p : Fin n × Fin 1 ↦ p.1.1) h
      simp at h01⟩
  rw [htop]
  exact thresholdNumber_top_of_nontrivial

/-- For every `n : ℕ`, the complete equipartite graph `K_{n × 2}` (the cocktail-party graph) is
a `3`-threshold graph, realized by assigning opposite ranks `±(p + 1)` to the two vertices of
part `p` so every intra-part nonedge has rank sum `0`. -/
theorem isKThresholdGraph_completeEquipartite_two (n : ℕ) :
    (completeEquipartiteGraph n 2).IsKThresholdGraph 3 := by
  let r : Fin n × Fin 2 → ℝ := fun w ↦
    if w.2 = 0 then ((w.1 : ℕ) : ℝ) + 1 else -(((w.1 : ℕ) : ℝ) + 1)
  let θ : Fin 3 → ℝ := ![-2 * (n : ℝ) - 2, -1 / 2, 1 / 2]
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hθ : StrictMono θ :=
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
      fin_cases i <;> simp [θ] <;> linarith
  have hr_ge : ∀ w : Fin n × Fin 2, -(n : ℝ) ≤ r w := by
    intro w
    dsimp only [r]
    split_ifs with hw
    · have hw0 : (0 : ℝ) ≤ (w.1 : ℕ) := Nat.cast_nonneg w.1
      linarith
    · have hw_lt : (w.1 : ℕ) + 1 ≤ n := w.1.isLt
      have hw_real : ((w.1 : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hw_lt
      linarith
  refine ⟨r, θ, hθ, fun u v huv ↦ ?_⟩
  have hlo : -2 * (n : ℝ) - 2 ≤ r u + r v := by
    linarith [hr_ge u, hr_ge v]
  rcases eq_or_ne u.1 v.1 with hpq | hpq
  · have hu2 : u.2 ≠ v.2 := fun h2 ↦ huv (Prod.ext hpq h2)
    have hsum : r u + r v = 0 := by
      dsimp only [r]
      rw [hpq]
      rcases u with ⟨pu, u2⟩
      rcases v with ⟨pv, v2⟩
      fin_cases u2 <;> fin_cases v2
      · exact absurd rfl hu2
      · simp
      · simp
      · exact absurd rfl hu2
    have hcount : thresholdCount θ (r u + r v) = 2 := by
      rw [hsum]
      refine (thresholdCount_eq_iff_of_monotone hθ.monotone (by norm_num)).mpr
        ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · fin_cases i <;> simp [θ] at hi ⊢ <;> linarith
      · fin_cases i <;> simp [θ] at hi ⊢
    have hnadj : ¬ (completeEquipartiteGraph n 2).Adj u v := by
      simp [hpq]
    have hneven : ¬ Odd (thresholdCount θ (r u + r v)) := by
      rw [hcount]
      decide
    exact iff_of_false hnadj hneven
  · have hadj : (completeEquipartiteGraph n 2).Adj u v :=
      completeEquipartiteGraph_adj.mpr hpq
    have hne_nat : (u.1 : ℕ) ≠ v.1 := fun h ↦ hpq (Fin.ext h)
    have hgap : r u + r v ≤ -1 ∨ 1 ≤ r u + r v := by
      dsimp only [r]
      have hu0 : (0 : ℝ) ≤ (u.1 : ℕ) := Nat.cast_nonneg u.1
      have hv0 : (0 : ℝ) ≤ (v.1 : ℕ) := Nat.cast_nonneg v.1
      split_ifs with hu2 hv2 hv2
      · exact Or.inr (by linarith)
      · rcases lt_or_gt_of_ne hne_nat with hlt | hgt
        · have hle : ((u.1 : ℕ) : ℝ) + 1 ≤ (v.1 : ℕ) := by exact_mod_cast hlt
          exact Or.inl (by linarith)
        · have hle : ((v.1 : ℕ) : ℝ) + 1 ≤ (u.1 : ℕ) := by exact_mod_cast hgt
          exact Or.inr (by linarith)
      · rcases lt_or_gt_of_ne hne_nat with hlt | hgt
        · have hle : ((u.1 : ℕ) : ℝ) + 1 ≤ (v.1 : ℕ) := by exact_mod_cast hlt
          exact Or.inr (by linarith)
        · have hle : ((v.1 : ℕ) : ℝ) + 1 ≤ (u.1 : ℕ) := by exact_mod_cast hgt
          exact Or.inl (by linarith)
      · exact Or.inl (by linarith)
    have hod : Odd (thresholdCount θ (r u + r v)) := by
      rcases hgap with hle | hge
      · have h1 : thresholdCount θ (r u + r v) = 1 := by
          refine (thresholdCount_eq_iff_of_monotone hθ.monotone (by norm_num)).mpr
            ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
          · fin_cases i <;> simp [θ] at hi ⊢; linarith
          · fin_cases i <;> simp [θ] at hi ⊢ <;> linarith
        rw [h1]
        decide
      · have h3 : thresholdCount θ (r u + r v) = 3 :=
          thresholdCount_eq_card_iff.mpr fun i ↦ by
            fin_cases i <;> simp [θ] <;> linarith
        rw [h3]
        decide
    exact iff_of_true hadj hod

/-- For every `n : ℕ`, the complete equipartite graph `K_{n × 2}` has threshold number at most
`3`. -/
theorem thresholdNumber_completeEquipartite_two_le (n : ℕ) :
    (completeEquipartiteGraph n 2).thresholdNumber ≤ 3 :=
  thresholdNumber_le_of_isKThresholdGraph (isKThresholdGraph_completeEquipartite_two n)

end SmallPartsBaselines

end Papers.arxiv_2212_00745
