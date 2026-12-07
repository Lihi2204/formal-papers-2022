module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Dumitrescu, "The
   Dirac–Goodman–Pollack Conjecture", arXiv:2204.06101v3, https://arxiv.org/abs/2204.06101v3, DOI:
   https://doi.org/10.1007/s00454-023-00487-z. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith

/-!
# Allowable Sequences of Permutations and Local Sequences

Formalization of the combinatorial preliminaries on allowable sequences of permutations, local
sequences, and the sharpness construction with a single high-incidence line from Adrian
Dumitrescu, *The Dirac–Goodman–Pollack Conjecture* (`arXiv:2204.06101v3`).

Permutations of `{1, ..., n}` are represented canonically by `w : Equiv.Perm (Fin n)` mapping
position `p : Fin n` to element `w p : Fin n`, starting at `1 : Equiv.Perm (Fin n)` and ending
at `Fin.revPerm`. All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2204_06101

private theorem card_fin_lt (n k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n => i.1 < k)).card = k := by
  suffices h : (Finset.univ.filter (fun i : Fin n => i.1 < k)).card = (Finset.range k).card by
    simpa [Finset.card_range] using h
  refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  · intro a _ b _ hab
    exact Fin.ext hab
  · intro m hm
    have hmk : m < k := Finset.mem_range.mp hm
    exact ⟨⟨m, lt_of_lt_of_le hmk hk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk⟩, rfl⟩

private theorem card_fin_gt (n k : ℕ) (hk : k < n) :
    (Finset.univ.filter (fun i : Fin n => k < i.1)).card = n - 1 - k := by
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin n => i.1 ≤ k))
      (Finset.univ.filter (fun i : Fin n => k < i.1)) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    omega
  have hunion : Finset.univ.filter (fun i : Fin n => i.1 ≤ k) ∪
      Finset.univ.filter (fun i : Fin n => k < i.1) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have htot := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at htot
  have hle : (Finset.univ.filter (fun i : Fin n => i.1 ≤ k)).card = k + 1 := by
    have heq : Finset.univ.filter (fun i : Fin n => i.1 ≤ k) =
        Finset.univ.filter (fun i : Fin n => i.1 < k + 1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [heq, card_fin_lt n (k + 1) (by omega)]
  omega

private theorem card_fin_Ico (n a b : ℕ) (hab : a ≤ b) (hb : b ≤ n) :
    (Finset.univ.filter (fun i : Fin n => a ≤ i.1 ∧ i.1 < b)).card = b - a := by
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin n => i.1 < a))
      (Finset.univ.filter (fun i : Fin n => a ≤ i.1 ∧ i.1 < b)) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    omega
  have hunion : Finset.univ.filter (fun i : Fin n => i.1 < a) ∪
      Finset.univ.filter (fun i : Fin n => a ≤ i.1 ∧ i.1 < b) =
      Finset.univ.filter (fun i : Fin n => i.1 < b) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, card_fin_lt n a (by omega), card_fin_lt n b hb] at hcard
  omega

/-! ### Allowable steps and inversion characterization -/

/-- Two elements `x, y : Fin n` switch relative order between permutations `w` and `w'`. -/
@[expose] def switches {n : ℕ} (w w' : Equiv.Perm (Fin n)) (x y : Fin n) : Prop :=
  (x < y ∧ w.symm x < w.symm y ∧ w'.symm y < w'.symm x) ∨
    (y < x ∧ w.symm y < w.symm x ∧ w'.symm x < w'.symm y)

/-- Decidability of the relative-order switch predicate `switches`. -/
scoped instance instDecidableSwitches {n : ℕ} (w w' : Equiv.Perm (Fin n)) (x y : Fin n) :
    Decidable (switches w w' x y) := by
  unfold switches
  infer_instance

theorem switches_symm {n : ℕ} (w w' : Equiv.Perm (Fin n)) (x y : Fin n) :
    switches w w' x y ↔ switches w w' y x := by
  simp only [switches]
  tauto

theorem switches_irrefl {n : ℕ} (w w' : Equiv.Perm (Fin n)) (x : Fin n) :
    ¬ switches w w' x x := by
  simp [switches]

/-- An allowable step `w → w'` on permutations of `Fin n`: `w ≠ w'` and there exists a partition
of `Fin n` into contiguous intervals `[lo p, hi p]` on each of which `w` is strictly increasing
and `w'` reverses each interval. -/
@[expose] def IsAllowableStep {n : ℕ} (w w' : Equiv.Perm (Fin n)) : Prop :=
  w ≠ w' ∧
    ∃ lo hi : Fin n → ℕ,
      ∃ hbounds : ∀ p : Fin n, lo p ≤ p.1 ∧ p.1 ≤ hi p ∧ hi p < n,
        (∀ p q : Fin n, lo p ≤ q.1 → q.1 ≤ hi p → lo q = lo p ∧ hi q = hi p) ∧
        (∀ p q : Fin n, lo p ≤ q.1 → q.1 ≤ hi p → p < q → w p < w q) ∧
        (∀ p : Fin n, w' p = w ⟨lo p + hi p - p.1, by have := hbounds p; omega⟩)

theorem IsAllowableStep.ne {n : ℕ} {w w' : Equiv.Perm (Fin n)} (h : IsAllowableStep w w') :
    w ≠ w' :=
  h.1

private theorem step_rev_apply {n : ℕ} {w w' : Equiv.Perm (Fin n)} {lo hi : Fin n → ℕ}
    (hbounds : ∀ p : Fin n, lo p ≤ p.1 ∧ p.1 ≤ hi p ∧ hi p < n)
    (hsame : ∀ p q : Fin n, lo p ≤ q.1 → q.1 ≤ hi p → lo q = lo p ∧ hi q = hi p)
    (hrev : ∀ p : Fin n, w' p = w ⟨lo p + hi p - p.1, by have := hbounds p; omega⟩)
    (p : Fin n) :
    w' ⟨lo p + hi p - p.1, by have := hbounds p; omega⟩ = w p := by
  have hp := hbounds p
  let p' : Fin n := ⟨lo p + hi p - p.1, by omega⟩
  have heq := hsame p p' (by dsimp [p']; omega) (by dsimp [p']; omega)
  rw [hrev p']
  have hidx : (⟨lo p' + hi p' - p'.1, by have := hbounds p'; omega⟩ : Fin n) = p := by
    ext; dsimp [p'] at heq ⊢; omega
  rw [hidx]

/-- Every existing inversion of `w` remains an inversion of `w'` after an allowable step. -/
theorem IsAllowableStep.inversion_subset {n : ℕ} {w w' : Equiv.Perm (Fin n)}
    (h : IsAllowableStep w w') {x y : Fin n} (hxy : x < y) (hinv : w.symm y < w.symm x) :
    w'.symm y < w'.symm x := by
  rcases h with ⟨_, lo, hi, hbounds, hsame, hmono, hrev⟩
  generalize hp_def : w.symm y = p at hinv ⊢
  generalize hq_def : w.symm x = q at hinv ⊢
  have hwp : w p = y := by rw [← hp_def, Equiv.apply_symm_apply]
  have hwq : w q = x := by rw [← hq_def, Equiv.apply_symm_apply]
  have hpq : p.1 < q.1 := hinv
  obtain ⟨hp_lo, hp_hi, hp_lt⟩ := hbounds p
  obtain ⟨hq_lo, hq_hi, hq_lt⟩ := hbounds q
  have hnot_in : ¬ (lo p ≤ q.1 ∧ q.1 ≤ hi p) := by
    rintro ⟨hlo, hhi⟩
    have hlt := hmono p q hlo hhi hinv
    rw [hwp, hwq] at hlt
    exact lt_asymm hxy hlt
  have hdisj : hi p < lo q := by
    by_contra hle
    have hq_gt : hi p < q.1 := by
      by_contra hq_le
      exact hnot_in ⟨by omega, by omega⟩
    let r : Fin n := ⟨hi p, hp_lt⟩
    have hr1 : lo p ≤ r.1 := hp_lo.trans hp_hi
    have hr2 : r.1 ≤ hi p := le_rfl
    have hr3 : lo q ≤ r.1 := by change lo q ≤ hi p; omega
    have hr4 : r.1 ≤ hi q := by change hi p ≤ hi q; omega
    obtain ⟨_, hri_p⟩ := hsame p r hr1 hr2
    obtain ⟨_, hri_q⟩ := hsame q r hr3 hr4
    omega
  let p' : Fin n := ⟨lo p + hi p - p.1, by omega⟩
  let q' : Fin n := ⟨lo q + hi q - q.1, by omega⟩
  have hw'_p' : w' p' = y := by
    rw [← hwp]; exact step_rev_apply hbounds hsame hrev p
  have hw'_q' : w' q' = x := by
    rw [← hwq]; exact step_rev_apply hbounds hsame hrev q
  have hsymm_y : w'.symm y = p' := by rw [← hw'_p', Equiv.symm_apply_apply]
  have hsymm_x : w'.symm x = q' := by rw [← hw'_q', Equiv.symm_apply_apply]
  rw [hsymm_y, hsymm_x]
  change p'.1 < q'.1
  dsimp [p', q']
  omega

/-- Equivalent inversion characterization of an allowable step: `w ≠ w'`, no existing inversion
is undone (`Inv(w) ⊆ Inv(w')`), and any newly switched pair spans a contiguous `w`-increasing
interval that is reversed in `w'`. -/
theorem isAllowableStep_iff_inversion {n : ℕ} (w w' : Equiv.Perm (Fin n)) :
    IsAllowableStep w w' ↔
      w ≠ w' ∧
      (∀ x y : Fin n, x < y → w.symm y < w.symm x → w'.symm y < w'.symm x) ∧
      (∀ p q r s : Fin n, p ≤ r → r < s → s ≤ q →
        w p < w q → w'.symm (w q) < w'.symm (w p) →
        w r < w s ∧ w'.symm (w s) < w'.symm (w r)) := by
  constructor
  · intro hstep
    refine ⟨hstep.ne, fun x y hxy hinv => hstep.inversion_subset hxy hinv, ?_⟩
    rcases hstep with ⟨_, lo, hi, hbounds, hsame, hmono, hrev⟩
    intro p q r s hpr hrs hsq hwpq hsw_pq
    have hpq : p.1 < q.1 := lt_of_le_of_lt hpr (lt_of_lt_of_le hrs hsq)
    obtain ⟨hp_lo, hp_hi, hp_lt⟩ := hbounds p
    obtain ⟨hq_lo, hq_hi, hq_lt⟩ := hbounds q
    have hsame_pq : lo q = lo p ∧ hi q = hi p := by
      by_contra hne
      have hdisj : hi p < lo q := by
        by_contra hle
        have hq_gt : hi p < q.1 := by
          by_contra hq_le
          exact hne (hsame p q (by omega) (by omega))
        let t : Fin n := ⟨hi p, hp_lt⟩
        have ht1 : lo p ≤ t.1 := hp_lo.trans hp_hi
        have ht2 : t.1 ≤ hi p := le_rfl
        have ht3 : lo q ≤ t.1 := by change lo q ≤ hi p; omega
        have ht4 : t.1 ≤ hi q := by change hi p ≤ hi q; omega
        obtain ⟨_, hti_p⟩ := hsame p t ht1 ht2
        obtain ⟨_, hti_q⟩ := hsame q t ht3 ht4
        omega
      let p' : Fin n := ⟨lo p + hi p - p.1, by omega⟩
      let q' : Fin n := ⟨lo q + hi q - q.1, by omega⟩
      have hwp' : w' p' = w p := step_rev_apply hbounds hsame hrev p
      have hwq' : w' q' = w q := step_rev_apply hbounds hsame hrev q
      have hsp : w'.symm (w p) = p' := by rw [← hwp', Equiv.symm_apply_apply]
      have hsq' : w'.symm (w q) = q' := by rw [← hwq', Equiv.symm_apply_apply]
      rw [hsp, hsq'] at hsw_pq
      change q'.1 < p'.1 at hsw_pq
      dsimp [p', q'] at hsw_pq
      omega
    obtain ⟨hlo_pq, hhi_pq⟩ := hsame_pq
    have hr_in : lo p ≤ r.1 ∧ r.1 ≤ hi p := ⟨le_trans hp_lo hpr, le_trans (le_of_lt hrs)
      (le_trans hsq (hhi_pq ▸ hq_hi))⟩
    have hs_in : lo p ≤ s.1 ∧ s.1 ≤ hi p := ⟨le_trans hp_lo (le_trans hpr (le_of_lt hrs)),
      le_trans hsq (hhi_pq ▸ hq_hi)⟩
    obtain ⟨hr_lo, hr_hi, hr_lt⟩ := hbounds r
    obtain ⟨hs_lo, hs_hi, hs_lt⟩ := hbounds s
    obtain ⟨hlo_r, hhi_r⟩ := hsame p r hr_in.1 hr_in.2
    obtain ⟨hlo_s, hhi_s⟩ := hsame p s hs_in.1 hs_in.2
    refine ⟨hmono r s (hlo_r ▸ hs_in.1) (hhi_r ▸ hs_in.2) hrs, ?_⟩
    let r' : Fin n := ⟨lo r + hi r - r.1, by omega⟩
    let s' : Fin n := ⟨lo s + hi s - s.1, by omega⟩
    have hwr' : w' r' = w r := step_rev_apply hbounds hsame hrev r
    have hws' : w' s' = w s := step_rev_apply hbounds hsame hrev s
    have hsr_pos : w'.symm (w r) = r' := by rw [← hwr', Equiv.symm_apply_apply]
    have hss_pos : w'.symm (w s) = s' := by rw [← hws', Equiv.symm_apply_apply]
    rw [hsr_pos, hss_pos]
    change s'.1 < r'.1
    dsimp [r', s']
    have hrs_val : r.1 < s.1 := hrs
    omega
  · rintro ⟨hne, hinv_sub, hconv⟩
    refine ⟨hne, ?_⟩
    let inBlock (p q : Fin n) : Prop := q = p ∨ switches w w' (w p) (w q)
    have hblock_refl : ∀ p : Fin n, inBlock p p := fun _ => Or.inl rfl
    have hblock_symm : ∀ p q : Fin n, inBlock p q → inBlock q p := by
      intro p q h
      rcases h with hqp | hsw
      · exact Or.inl hqp.symm
      · exact Or.inr ((switches_symm w w' (w p) (w q)).mp hsw)
    have hblock_conv : ∀ p s q : Fin n, p ≤ s → s ≤ q → inBlock p q →
        inBlock p s ∧ inBlock s q := by
      intro p s q hps hsq hpq
      rcases eq_or_lt_of_le hps with rfl | hps_lt
      · exact ⟨hblock_refl p, hpq⟩
      rcases eq_or_lt_of_le hsq with rfl | hsq_lt
      · exact ⟨hpq, hblock_refl s⟩
      rcases hpq with hqp | ⟨hwpq, _, hpq_w'⟩ | ⟨_, hqp_w, _⟩
      · exact absurd (lt_trans hps_lt hsq_lt) (hqp ▸ lt_irrefl p)
      · have hc1 := hconv p q p s (le_refl p) hps_lt (le_of_lt hsq_lt) hwpq hpq_w'
        have hc2 := hconv p q s q (le_of_lt hps_lt) hsq_lt (le_refl q) hwpq hpq_w'
        refine ⟨Or.inr (Or.inl ⟨hc1.1, by simp only [Equiv.symm_apply_apply]; exact hps_lt,
            hc1.2⟩),
          Or.inr (Or.inl ⟨hc2.1, by simp only [Equiv.symm_apply_apply]; exact hsq_lt,
            hc2.2⟩)⟩
      · simp only [Equiv.symm_apply_apply] at hqp_w
        exact absurd hqp_w (lt_asymm (lt_trans hps_lt hsq_lt))
    have hblock_trans : ∀ p q r : Fin n, inBlock p q → inBlock q r → inBlock p r := by
      intro p q r hpq hqr
      rcases hpq with hqp | hpq
      · subst hqp; exact hqr
      rcases hqr with hrq | hqr
      · subst hrq; exact Or.inr hpq
      by_cases hpr : p = r
      · exact Or.inl hpr.symm
      refine Or.inr ?_
      rcases hpq with ⟨hwpq, hpq_w, hpq_w'⟩ | ⟨hwqp, hqp_w, hqp_w'⟩
      · simp only [Equiv.symm_apply_apply] at hpq_w hpq_w'
        rcases hqr with ⟨hwqr, hqr_w, hqr_w'⟩ | ⟨hwrq, hrq_w, hrq_w'⟩
        · simp only [Equiv.symm_apply_apply] at hqr_w hqr_w'
          refine Or.inl ⟨lt_trans hwpq hwqr, ?_, lt_trans hqr_w' hpq_w'⟩
          simp only [Equiv.symm_apply_apply]; exact lt_trans hpq_w hqr_w
        · simp only [Equiv.symm_apply_apply] at hrq_w hrq_w'
          rcases lt_trichotomy p r with hpr_lt | heq | hrp_lt
          · have hc := hconv p q p r (le_refl p) hpr_lt (le_of_lt hrq_w) hwpq hpq_w'
            exact Or.inl ⟨hc.1, by simp only [Equiv.symm_apply_apply]; exact hpr_lt, hc.2⟩
          · exact absurd heq hpr
          · have hc := hconv r q r p (le_refl r) hrp_lt (le_of_lt hpq_w) hwrq hrq_w'
            exact Or.inr ⟨hc.1, by simp only [Equiv.symm_apply_apply]; exact hrp_lt, hc.2⟩
      · simp only [Equiv.symm_apply_apply] at hqp_w hqp_w'
        rcases hqr with ⟨hwqr, hqr_w, hqr_w'⟩ | ⟨hwrq, hrq_w, hrq_w'⟩
        · simp only [Equiv.symm_apply_apply] at hqr_w hqr_w'
          rcases lt_trichotomy p r with hpr_lt | heq | hrp_lt
          · have hc := hconv q r p r (le_of_lt hqp_w) hpr_lt (le_refl r) hwqr hqr_w'
            exact Or.inl ⟨hc.1, by simp only [Equiv.symm_apply_apply]; exact hpr_lt, hc.2⟩
          · exact absurd heq hpr
          · have hc := hconv q p r p (le_of_lt hqr_w) hrp_lt (le_refl p) hwqp hqp_w'
            exact Or.inr ⟨hc.1, by simp only [Equiv.symm_apply_apply]; exact hrp_lt, hc.2⟩
        · simp only [Equiv.symm_apply_apply] at hrq_w hrq_w'
          refine Or.inr ⟨lt_trans hwrq hwqp, ?_, lt_trans hqp_w' hrq_w'⟩
          simp only [Equiv.symm_apply_apply]; exact lt_trans hrq_w hqp_w
    let blockSet (p : Fin n) : Finset (Fin n) :=
      Finset.univ.filter (fun q => inBlock p q)
    have hmem_self : ∀ p : Fin n, (blockSet p).Nonempty := fun p =>
      ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hblock_refl p⟩⟩
    let lo (p : Fin n) : ℕ := ((blockSet p).min' (hmem_self p)).1
    let hi (p : Fin n) : ℕ := ((blockSet p).max' (hmem_self p)).1
    have hlo_mem : ∀ p : Fin n, inBlock p ((blockSet p).min' (hmem_self p)) := fun p =>
      (Finset.mem_filter.mp (Finset.min'_mem _ _)).2
    have hhi_mem : ∀ p : Fin n, inBlock p ((blockSet p).max' (hmem_self p)) := fun p =>
      (Finset.mem_filter.mp (Finset.max'_mem _ _)).2
    have hbounds : ∀ p : Fin n, lo p ≤ p.1 ∧ p.1 ≤ hi p ∧ hi p < n := by
      intro p
      have hp_mem : p ∈ blockSet p := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hblock_refl p⟩
      refine ⟨Finset.min'_le _ p hp_mem, Finset.le_max' _ p hp_mem,
        ((blockSet p).max' (hmem_self p)).2⟩
    have hin_iff : ∀ p q : Fin n, lo p ≤ q.1 ∧ q.1 ≤ hi p ↔ inBlock p q := by
      intro p q
      constructor
      · rintro ⟨h1, h2⟩
        have h_lo_hi : inBlock ((blockSet p).min' (hmem_self p))
            ((blockSet p).max' (hmem_self p)) :=
          hblock_trans _ p _ (hblock_symm _ _ (hlo_mem p)) (hhi_mem p)
        have hc := hblock_conv _ q _ h1 h2 h_lo_hi
        exact hblock_trans p _ q (hlo_mem p) hc.1
      · intro hq
        have hq_mem : q ∈ blockSet p := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩
        exact ⟨Finset.min'_le _ q hq_mem, Finset.le_max' _ q hq_mem⟩
    have hsame : ∀ p q : Fin n, lo p ≤ q.1 → q.1 ≤ hi p → lo q = lo p ∧ hi q = hi p := by
      intro p q h1 h2
      have hpq : inBlock p q := (hin_iff p q).mp ⟨h1, h2⟩
      have hset_eq : blockSet q = blockSet p := by
        ext r
        simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hqr => hblock_trans p q r hpq hqr,
          fun hpr => hblock_trans q p r (hblock_symm p q hpq) hpr⟩
      simp only [lo, hi, hset_eq, and_self]
    have hmono : ∀ p q : Fin n, lo p ≤ q.1 → q.1 ≤ hi p → p < q → w p < w q := by
      intro p q h1 h2 hpq
      have hbq : inBlock p q := (hin_iff p q).mp ⟨h1, h2⟩
      rcases hbq with hqp | ⟨hwpq, _, _⟩ | ⟨_, hqp_w, _⟩
      · exact absurd hpq (hqp ▸ lt_irrefl p)
      · exact hwpq
      · simp only [Equiv.symm_apply_apply] at hqp_w
        exact absurd hqp_w (lt_asymm hpq)
    refine ⟨lo, hi, hbounds, hsame, hmono, ?_⟩
    intro p
    have hleft : ∀ s r : Fin n, s.1 < lo p → lo p ≤ r.1 → r.1 ≤ hi p →
        w'.symm (w s) < w'.symm (w r) := by
      intro s r hs hr1 hr2
      have hsr : s < r := Fin.lt_def.mpr (by omega)
      rcases lt_trichotomy (w s) (w r) with hwsr | heq | hwrs
      · by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with heq' | hsw
        · exact absurd (w.injective (w'.symm.injective heq')) (ne_of_lt hsr).symm
        · have hbrs : inBlock r s := Or.inr (Or.inr ⟨hwsr,
            by simp only [Equiv.symm_apply_apply]; exact hsr, hsw⟩)
          have hps : inBlock p s := hblock_trans p r s ((hin_iff p r).mp ⟨hr1, hr2⟩) hbrs
          have := ((hin_iff p s).mpr hps).1
          omega
      · exact absurd (w.injective heq) (ne_of_lt hsr)
      · exact hinv_sub (w r) (w s) hwrs (by simp only [Equiv.symm_apply_apply]; exact hsr)
    have hright : ∀ r s : Fin n, lo p ≤ r.1 → r.1 ≤ hi p → hi p < s.1 →
        w'.symm (w r) < w'.symm (w s) := by
      intro r s hr1 hr2 hs
      have hrs : r < s := Fin.lt_def.mpr (by omega)
      rcases lt_trichotomy (w r) (w s) with hwrs | heq | hwsr
      · by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with heq' | hsw
        · exact absurd (w.injective (w'.symm.injective heq')) (ne_of_lt hrs).symm
        · have hbrs : inBlock r s := Or.inr (Or.inl ⟨hwrs,
            by simp only [Equiv.symm_apply_apply]; exact hrs, hsw⟩)
          have hps : inBlock p s := hblock_trans p r s ((hin_iff p r).mp ⟨hr1, hr2⟩) hbrs
          have := ((hin_iff p s).mpr hps).2
          omega
      · exact absurd (w.injective heq) (ne_of_lt hrs)
      · exact hinv_sub (w s) (w r) hwsr (by simp only [Equiv.symm_apply_apply]; exact hrs)
    have hpos_in : ∀ r : Fin n, lo p ≤ r.1 → r.1 ≤ hi p →
        lo p ≤ (w'.symm (w r)).1 ∧ (w'.symm (w r)).1 ≤ hi p := by
      intro r hr1 hr2
      refine ⟨?_, ?_⟩
      · by_contra hlt
        let leftSet : Finset (Fin n) := Finset.univ.filter (fun s : Fin n => s.1 < lo p)
        let imgLeft : Finset (Fin n) := leftSet.image (fun s => w'.symm (w s))
        have hsub : imgLeft ⊆
            Finset.univ.filter (fun t : Fin n => t.1 < (w'.symm (w r)).1) := by
          intro t ht
          rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩
          have hs_lt : s.1 < lo p := (Finset.mem_filter.mp hs).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hleft s r hs_lt hr1 hr2⟩
        have hcard_le := Finset.card_le_card hsub
        have hinj : Set.InjOn (fun s : Fin n => w'.symm (w s)) leftSet := fun a _ b _ h =>
          w.injective (w'.symm.injective h)
        rw [Finset.card_image_of_injOn hinj] at hcard_le
        have hcard_left : leftSet.card = lo p :=
          card_fin_lt n (lo p) (by have := (hbounds p).1; have := p.2; omega)
        have hcard_rhs : (Finset.univ.filter (fun t : Fin n => t.1 < (w'.symm (w r)).1)).card =
            (w'.symm (w r)).1 :=
          card_fin_lt n (w'.symm (w r)).1 (le_of_lt (w'.symm (w r)).2)
        omega
      · by_contra hgt
        let rightSet : Finset (Fin n) := Finset.univ.filter (fun s : Fin n => hi p < s.1)
        let imgRight : Finset (Fin n) := rightSet.image (fun s => w'.symm (w s))
        have hsub : imgRight ⊆
            Finset.univ.filter (fun t : Fin n => (w'.symm (w r)).1 < t.1) := by
          intro t ht
          rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩
          have hs_gt : hi p < s.1 := (Finset.mem_filter.mp hs).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hright r s hr1 hr2 hs_gt⟩
        have hcard_le := Finset.card_le_card hsub
        have hinj : Set.InjOn (fun s : Fin n => w'.symm (w s)) rightSet := fun a _ b _ h =>
          w.injective (w'.symm.injective h)
        rw [Finset.card_image_of_injOn hinj] at hcard_le
        have hcard_right : rightSet.card = n - 1 - hi p :=
          card_fin_gt n (hi p) (hbounds p).2.2
        have hcard_rhs : (Finset.univ.filter (fun t : Fin n => (w'.symm (w r)).1 < t.1)).card =
            n - 1 - (w'.symm (w r)).1 :=
          card_fin_gt n (w'.symm (w r)).1 (w'.symm (w r)).2
        omega
    have hanti : ∀ r₁ r₂ : Fin n, lo p ≤ r₁.1 → r₁ < r₂ → r₂.1 ≤ hi p →
        w'.symm (w r₂) < w'.symm (w r₁) := by
      intro r₁ r₂ hr1 hr12 hr2
      have hbr : inBlock r₁ r₂ := hblock_trans r₁ p r₂
        (hblock_symm p r₁ ((hin_iff p r₁).mp ⟨hr1, by omega⟩))
        ((hin_iff p r₂).mp ⟨by omega, hr2⟩)
      rcases hbr with hr21 | ⟨_, _, hsw⟩ | ⟨_, hr21_w, _⟩
      · exact absurd hr12 (hr21 ▸ lt_irrefl r₁)
      · exact hsw
      · simp only [Equiv.symm_apply_apply] at hr21_w
        exact absurd hr21_w (lt_asymm hr12)
    have hp_bounds := hbounds p
    let q : Fin n := ⟨lo p + hi p - p.1, by omega⟩
    have hq_in : lo p ≤ q.1 ∧ q.1 ≤ hi p := by dsimp [q]; omega
    have hpos_q := hpos_in q hq_in.1 hq_in.2
    have hgt_cnt : (Finset.univ.filter (fun r : Fin n => q.1 + 1 ≤ r.1 ∧ r.1 < hi p + 1)).card ≤
        (Finset.univ.filter (fun t : Fin n => lo p ≤ t.1 ∧ t.1 < (w'.symm (w q)).1)).card := by
      let S := Finset.univ.filter (fun r : Fin n => q.1 + 1 ≤ r.1 ∧ r.1 < hi p + 1)
      have hsub : S.image (fun r => w'.symm (w r)) ⊆
          Finset.univ.filter (fun t : Fin n => lo p ≤ t.1 ∧ t.1 < (w'.symm (w q)).1) := by
        intro t ht
        rcases Finset.mem_image.mp ht with ⟨r, hr, rfl⟩
        rcases (Finset.mem_filter.mp hr).2 with ⟨hqr, hrhi⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · exact (hpos_in r (by omega) (by omega)).1
        · exact hanti q r hq_in.1 (Fin.lt_def.mpr (by omega)) (by omega)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn (fun a _ b _ h => w.injective (w'.symm.injective h))] at hcard
      exact hcard
    have hlt_cnt : (Finset.univ.filter (fun r : Fin n => lo p ≤ r.1 ∧ r.1 < q.1)).card ≤
        (Finset.univ.filter
          (fun t : Fin n => (w'.symm (w q)).1 + 1 ≤ t.1 ∧ t.1 < hi p + 1)).card := by
      let S := Finset.univ.filter (fun r : Fin n => lo p ≤ r.1 ∧ r.1 < q.1)
      have hsub : S.image (fun r => w'.symm (w r)) ⊆
          Finset.univ.filter (fun t : Fin n => (w'.symm (w q)).1 + 1 ≤ t.1 ∧ t.1 < hi p + 1) := by
        intro t ht
        rcases Finset.mem_image.mp ht with ⟨r, hr, rfl⟩
        rcases (Finset.mem_filter.mp hr).2 with ⟨hrlo, hrq⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · exact hanti r q hrlo (Fin.lt_def.mpr hrq) hq_in.2
        · have := (hpos_in r hrlo (by omega)).2
          omega
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn (fun a _ b _ h => w.injective (w'.symm.injective h))] at hcard
      exact hcard
    rw [card_fin_Ico n (q.1 + 1) (hi p + 1) (by omega) (by omega),
      card_fin_Ico n (lo p) (w'.symm (w q)).1 hpos_q.1 (le_of_lt (w'.symm (w q)).2)] at hgt_cnt
    rw [card_fin_Ico n (lo p) q.1 hq_in.1 (le_of_lt q.2),
      card_fin_Ico n ((w'.symm (w q)).1 + 1) (hi p + 1) (by omega) (by omega)] at hlt_cnt
    have hq_val : q.1 = lo p + hi p - p.1 := rfl
    rw [hq_val] at hgt_cnt hlt_cnt
    have hp_eq : w'.symm (w q) = p := by
      ext
      omega
    calc
      w' p = w' (w'.symm (w q)) := by rw [hp_eq]
      _ = w q := Equiv.apply_symm_apply w' (w q)

/-! ### Allowable sequences, local sequences, and counting bounds -/

/-- Adjacent pairs of permutations in a sequence `seq`. -/
@[expose] def stepPairs {n : ℕ} (seq : List (Equiv.Perm (Fin n))) :
    List (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :=
  seq.zip seq.tail

/-- Half-period of an allowable sequence `seq`, equal to `seq.length - 1` (the number of steps). -/
@[expose] def halfPeriod {n : ℕ} (seq : List (Equiv.Perm (Fin n))) : ℕ :=
  seq.length - 1

/-- An allowable `n`-sequence of permutations: nonempty, starting at `1`, ending at
`Fin.revPerm`, with every consecutive pair satisfying `IsAllowableStep`. -/
@[expose] def IsAllowableSequence {n : ℕ} (seq : List (Equiv.Perm (Fin n))) : Prop :=
  seq ≠ [] ∧
    seq.head? = some 1 ∧
    seq.getLast? = some Fin.revPerm ∧
    ∀ p ∈ stepPairs seq, IsAllowableStep p.1 p.2

/-- A simple step reverses a single adjacent increasing pair of positions `p` and `p + 1`. -/
@[expose] def IsSimpleStep {n : ℕ} (w w' : Equiv.Perm (Fin n)) : Prop :=
  ∃ p : Fin n, ∃ hp : p.1 + 1 < n,
    w p < w ⟨p.1 + 1, hp⟩ ∧ w' = w * Equiv.swap p ⟨p.1 + 1, hp⟩

/-- Every simple step is an allowable step. -/
theorem IsSimpleStep.isAllowableStep {n : ℕ} {w w' : Equiv.Perm (Fin n)}
    (h : IsSimpleStep w w') : IsAllowableStep w w' := by
  rcases h with ⟨p, hp, hlt, rfl⟩
  let q : Fin n := ⟨p.1 + 1, hp⟩
  refine ⟨?_, ?_⟩
  · intro heq
    have h1 := DFunLike.congr_fun heq p
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left] at h1
    exact ne_of_lt hlt h1
  let lo (r : Fin n) : ℕ := if r.1 = p.1 ∨ r.1 = p.1 + 1 then p.1 else r.1
  let hi (r : Fin n) : ℕ := if r.1 = p.1 ∨ r.1 = p.1 + 1 then p.1 + 1 else r.1
  refine ⟨lo, hi, ?_, ?_, ?_, ?_⟩
  · intro r
    dsimp [lo, hi]
    split_ifs <;> have := r.2 <;> omega
  · intro r s hr1 hr2
    dsimp [lo, hi] at hr1 hr2 ⊢
    split_ifs at hr1 hr2 ⊢ <;> omega
  · intro r s hr1 hr2 hrs
    dsimp [lo, hi] at hr1 hr2
    split_ifs at hr1 hr2 with hcond
    · have hr_eq : r = p := by ext; omega
      have hs_eq : s = q := by ext; dsimp [q]; omega
      rw [hr_eq, hs_eq]
      exact hlt
    · exfalso; have : r.1 < s.1 := hrs; omega
  · intro r
    dsimp [lo, hi]
    congr 1
    ext
    split_ifs with hcond
    · rcases hcond with h1 | h2
      · have hr_eq : r = p := Fin.ext h1
        have hswap : (Equiv.swap p q) r = q := by rw [hr_eq, Equiv.swap_apply_left]
        rw [hswap]
        dsimp [q]; omega
      · have hr_eq : r = q := Fin.ext h2
        have hswap : (Equiv.swap p q) r = p := by rw [hr_eq, Equiv.swap_apply_right]
        rw [hswap]
        dsimp [q]; omega
    · have hr_ne_p : r ≠ p := fun h => hcond (Or.inl (congrArg Fin.val h))
      have hr_ne_q : r ≠ q := fun h => hcond (Or.inr (congrArg Fin.val h))
      rw [Equiv.swap_apply_of_ne_of_ne hr_ne_p hr_ne_q]
      dsimp only [Fin.val]
      omega

/-- An allowable sequence is simple if every step reverses a single adjacent pair. -/
@[expose] def IsSimpleSequence {n : ℕ} (seq : List (Equiv.Perm (Fin n))) : Prop :=
  IsAllowableSequence seq ∧ ∀ p ∈ stepPairs seq, IsSimpleStep p.1 p.2

/-- An allowable sequence is nontrivial if it has more than two permutations
(`2 ≤ halfPeriod seq`). -/
@[expose] def IsNontrivialSequence {n : ℕ} (seq : List (Equiv.Perm (Fin n))) : Prop :=
  2 ≤ halfPeriod seq

/-- The increasing block of elements participating with `i` in the step `w → w'`. -/
@[expose] def stepBlock {n : ℕ} (w w' : Equiv.Perm (Fin n)) (i : Fin n) : List (Fin n) :=
  let p := w.symm i
  ((List.finRange n).filter fun q : Fin n => q = p ∨ switches w w' (w p) (w q)).map w

theorem mem_stepBlock_iff {n : ℕ} (w w' : Equiv.Perm (Fin n)) (i j : Fin n) :
    j ∈ stepBlock w w' i ↔ j = i ∨ switches w w' i j := by
  simp only [stepBlock, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rcases hq with rfl | hsw
    · exact Or.inl (Equiv.apply_symm_apply w i)
    · rw [Equiv.apply_symm_apply] at hsw
      exact Or.inr hsw
  · rintro (rfl | hsw)
    · exact ⟨w.symm j, Or.inl rfl, Equiv.apply_symm_apply w j⟩
    · refine ⟨w.symm j, Or.inr ?_, Equiv.apply_symm_apply w j⟩
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hsw

theorem stepBlock_nodup {n : ℕ} (w w' : Equiv.Perm (Fin n)) (i : Fin n) :
    (stepBlock w w' i).Nodup := by
  unfold stepBlock
  exact ((List.nodup_finRange n).filter _).map w.injective

theorem stepBlock_length_eq_card {n : ℕ} (w w' : Equiv.Perm (Fin n)) (i : Fin n) :
    (stepBlock w w' i).length =
      (Finset.univ.filter fun j : Fin n => j = i ∨ switches w w' i j).card := by
  rw [← List.toFinset_card_of_nodup (stepBlock_nodup w w' i)]
  congr 1
  ext j
  simp only [List.mem_toFinset, mem_stepBlock_iff, Finset.mem_filter, Finset.mem_univ, true_and]

theorem two_le_stepBlock_length_iff {n : ℕ} (w w' : Equiv.Perm (Fin n)) (i : Fin n) :
    2 ≤ (stepBlock w w' i).length ↔ ∃ j : Fin n, j ≠ i ∧ switches w w' i j := by
  rw [stepBlock_length_eq_card]
  have hi_mem : i ∈ Finset.univ.filter fun j : Fin n => j = i ∨ switches w w' i j :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl rfl⟩
  constructor
  · intro hcard
    have hpos :
        0 < ((Finset.univ.filter fun j : Fin n => j = i ∨ switches w w' i j).erase i).card := by
      rw [Finset.card_erase_of_mem hi_mem]
      omega
    rcases Finset.card_pos.mp hpos with ⟨j, hj⟩
    rcases Finset.mem_erase.mp hj with ⟨hne, hmem⟩
    rcases (Finset.mem_filter.mp hmem).2 with rfl | hsw
    · exact absurd rfl hne
    · exact ⟨j, hne, hsw⟩
  · rintro ⟨j, hne, hsw⟩
    have hj_mem : j ∈ (Finset.univ.filter fun k : Fin n => k = i ∨ switches w w' i k).erase i :=
      Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inr hsw⟩⟩
    have hle : 1 ≤ ((Finset.univ.filter fun k : Fin n => k = i ∨ switches w w' i k).erase i).card :=
      Finset.card_pos.mpr ⟨j, hj_mem⟩
    rw [Finset.card_erase_of_mem hi_mem] at hle
    omega

/-- The local sequence `Λ_i(seq)` of nontrivial reversed blocks involving element `i`. -/
@[expose] def localSequence {n : ℕ} (seq : List (Equiv.Perm (Fin n))) (i : Fin n) :
    List (List (Fin n)) :=
  (stepPairs seq).filterMap fun p =>
    let b := stepBlock p.1 p.2 i
    if 2 ≤ b.length then some b else none

/-- The half-period (length) of the local sequence `Λ_i(seq)`. -/
@[expose] def localHalfPeriod {n : ℕ} (seq : List (Equiv.Perm (Fin n))) (i : Fin n) : ℕ :=
  (localSequence seq i).length

theorem localHalfPeriod_eq_card_range {n : ℕ} {seq : List (Equiv.Perm (Fin n))} (hne : seq ≠ [])
    (i : Fin n) :
    localHalfPeriod seq i =
      ((Finset.range (halfPeriod seq)).filter fun k =>
        ∃ hk : k + 1 < seq.length,
          2 ≤ (stepBlock seq[k] seq[k + 1] i).length).card := by
  have hlen : (stepPairs seq).length = halfPeriod seq := by
    simp [stepPairs, halfPeriod, List.length_tail]
  unfold localHalfPeriod localSequence
  have hcount : ∀ l : List (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)),
      (l.filterMap fun p =>
        let b := stepBlock p.1 p.2 i
        if 2 ≤ b.length then some b else none).length =
      (l.filter fun p => decide (2 ≤ (stepBlock p.1 p.2 i).length)).length := by
    intro l
    induction l with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.filterMap_cons, List.filter_cons]
      by_cases h2 : 2 ≤ (stepBlock hd.1 hd.2 i).length <;> simp [h2, ih]
  have hcard_filter_ite : ∀ {α : Type} [DecidableEq α] (S : Finset α) (P : α → Prop)
      [DecidablePred P], (S.filter P).card = ∑ a ∈ S, if P a then 1 else 0 := by
    intro α _ S P _
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hnotMem : a ∉ s.filter P := by simp [ha]
      by_cases hPa : P a
      · simp only [Finset.filter_insert, hPa, ↓reduceIte,
          Finset.card_insert_of_notMem hnotMem, Finset.sum_insert ha, ih]
        omega
      · simp only [Finset.filter_insert, hPa, ↓reduceIte, Finset.sum_insert ha, ih]
        omega
  have hfilt : ∀ l : List (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)),
      (l.filter fun p => decide (2 ≤ (stepBlock p.1 p.2 i).length)).length =
        ∑ k ∈ Finset.range l.length,
          if ∃ hk : k < l.length, 2 ≤ (stepBlock l[k].1 l[k].2 i).length then 1 else 0 := by
    intro l
    induction l with
    | nil => simp
    | cons hd tl ih =>
      let f (k : ℕ) := if ∃ hk : k < (hd :: tl).length,
        2 ≤ (stepBlock (hd :: tl)[k].1 (hd :: tl)[k].2 i).length then 1 else 0
      change _ = ∑ k ∈ Finset.range (tl.length + 1), f k
      rw [List.filter_cons, Finset.sum_range_succ']
      dsimp only [f]
      simp only [List.length_cons, List.getElem_cons_zero, List.getElem_cons_succ,
        decide_eq_true_eq, Nat.add_lt_add_iff_right]
      by_cases h : 2 ≤ (stepBlock hd.1 hd.2 i).length <;> simp [h, ih, Nat.add_comm]
  classical
  rw [hcount, hfilt, hcard_filter_ite]
  refine Finset.sum_congr (by rw [hlen]) fun k hk => ?_
  have hk_hp : k < halfPeriod seq := Finset.mem_range.mp hk
  have hk_lt : k < (stepPairs seq).length := by omega
  have hk1 : k + 1 < seq.length := by
    simp only [halfPeriod] at hk_hp
    have : 1 ≤ seq.length := List.length_pos_of_ne_nil hne
    omega
  have hget : (stepPairs seq)[k]'hk_lt = (seq[k]'(by omega), seq[k + 1]'hk1) := by
    simp [stepPairs, List.getElem_zip, List.getElem_tail]
  have hiff : (∃ h : k < (stepPairs seq).length,
      2 ≤ (stepBlock (stepPairs seq)[k].1 (stepPairs seq)[k].2 i).length) ↔
      (∃ h : k + 1 < seq.length, 2 ≤ (stepBlock seq[k] seq[k + 1] i).length) := by
    constructor
    · rintro ⟨_, hblk⟩; rw [hget] at hblk; exact ⟨hk1, hblk⟩
    · rintro ⟨_, hblk⟩; refine ⟨hk_lt, ?_⟩; rw [hget]; exact hblk
  simp only [hiff]

/-- Every distinct pair of elements `x ≠ y` in an allowable sequence `seq` switches relative order
at a unique step `k < halfPeriod seq`. -/
theorem exists_unique_switch {n : ℕ} {seq : List (Equiv.Perm (Fin n))}
    (hseq : IsAllowableSequence seq) {x y : Fin n} (hxy : x ≠ y) :
    ∃! k : Fin (halfPeriod seq),
      ∃ hk : k.1 + 1 < seq.length, switches seq[k.1] seq[k.1 + 1] x y := by
  suffices hord : ∀ a b : Fin n, a < b →
      ∃! k : Fin (halfPeriod seq),
        ∃ hk : k.1 + 1 < seq.length, switches seq[k.1] seq[k.1 + 1] a b by
    rcases lt_trichotomy x y with hlt | heq | hgt
    · exact hord x y hlt
    · exact absurd heq hxy
    · obtain ⟨k, hk, huniq⟩ := hord y x hgt
      refine ⟨k, ?_, ?_⟩
      · rcases hk with ⟨hk1, hsw⟩
        exact ⟨hk1, (switches_symm _ _ _ _).mpr hsw⟩
      · intro k' hk'
        rcases hk' with ⟨hk1', hsw'⟩
        exact huniq k' ⟨hk1', (switches_symm _ _ _ _).mp hsw'⟩
  intro a b hab
  rcases hseq with ⟨hne, hhead, hlast, hsteps⟩
  have hlen_pos : 1 ≤ seq.length := List.length_pos_of_ne_nil hne
  have h0 : seq[0] = 1 := by
    cases seq with
    | nil => exact absurd rfl hne
    | cons hd tl => simp at hhead; simp [hhead]
  have hlast_eq : seq[halfPeriod seq]'(by simp [halfPeriod]; omega) = Fin.revPerm := by
    have hgl : seq.getLast? = seq[seq.length - 1]? := List.getLast?_eq_getElem?
    rw [hlast, List.getElem?_eq_getElem (by omega)] at hgl
    exact Option.some.inj hgl.symm
  have hstep_at : ∀ m : ℕ, (hm : m + 1 < seq.length) → IsAllowableStep seq[m] seq[m + 1] := by
    intro m hm
    have hmem : (seq[m], seq[m + 1]) ∈ stepPairs seq := by
      have hm' : m < (stepPairs seq).length := by simp [stepPairs, List.length_tail]; omega
      have heq : (stepPairs seq)[m]'hm' = (seq[m], seq[m + 1]) := by
        simp [stepPairs, List.getElem_zip, List.getElem_tail]
      rw [← heq]
      exact List.getElem_mem hm'
    exact hsteps _ hmem
  let invAt (m : ℕ) (hm : m < seq.length) : Prop :=
    (seq[m]'hm).symm b < (seq[m]'hm).symm a
  have hinv_zero : ¬ invAt 0 (by omega) := by
    dsimp [invAt]
    rw [h0]
    exact lt_asymm hab
  have hinv_end : invAt (halfPeriod seq) (by simp [halfPeriod]; omega) := by
    dsimp [invAt]
    rw [hlast_eq]
    simp only [Fin.revPerm_symm, Fin.revPerm_apply, Fin.rev_lt_rev]
    exact hab
  have hinv_mono : ∀ m : ℕ, (hm : m + 1 < seq.length) →
      invAt m (by omega) → invAt (m + 1) hm := by
    intro m hm hinv_m
    exact (hstep_at m hm).inversion_subset hab hinv_m
  have hinv_ge : ∀ m k : ℕ, (hm : m < seq.length) → (hk : k < seq.length) →
      m ≤ k → invAt m hm → invAt k hk := by
    intro m k hm hk hmk hinv_m
    induction k with
    | zero =>
      have : m = 0 := by omega
      subst this; exact hinv_m
    | succ k ih =>
      rcases eq_or_lt_of_le hmk with rfl | hlt
      · exact hinv_m
      · exact hinv_mono k hk (ih (by omega) (by omega))
  have hex : ∃ k : ℕ, ∃ hk : k + 1 < seq.length,
      ¬ invAt k (by omega) ∧ invAt (k + 1) hk := by
    by_contra hno
    push Not at hno
    have hall : ∀ m : ℕ, (hm : m < seq.length) → ¬ invAt m hm := by
      intro m hm
      induction m with
      | zero => exact hinv_zero
      | succ m ih => exact hno m hm (ih (by omega))
    exact hall (halfPeriod seq) (by simp [halfPeriod]; omega) hinv_end
  rcases hex with ⟨k, hk1, hnot_k, h_k1⟩
  have hk_hp : k < halfPeriod seq := by simp [halfPeriod]; omega
  refine ⟨⟨k, hk_hp⟩, ⟨hk1, Or.inl ⟨hab, not_lt.mp hnot_k |>.lt_of_ne ?_, h_k1⟩⟩, ?_⟩
  · intro heq
    exact absurd (seq[k].symm.injective heq) (ne_of_lt hab)
  · rintro ⟨k', hk'⟩ ⟨hk1', hsw'⟩
    ext
    have hk'_hp : k' < halfPeriod seq := hk'
    simp only [halfPeriod] at hk'_hp hk_hp
    have hnot_k' : ¬ invAt k' (by omega) := by
      rcases hsw' with ⟨_, hlt1, _⟩ | ⟨hba, _, _⟩
      · exact lt_asymm hlt1
      · exact absurd hab (lt_asymm hba)
    have h_k1' : invAt (k' + 1) hk1' := by
      rcases hsw' with ⟨_, _, hlt2⟩ | ⟨hba, _, _⟩
      · exact hlt2
      · exact absurd hab (lt_asymm hba)
    by_contra hne_kk'
    rcases lt_trichotomy k k' with hlt | heq | hgt
    · exact hnot_k' (hinv_ge (k + 1) k' hk1 (by omega) (by omega) h_k1)
    · exact hne_kk' heq.symm
    · exact hnot_k (hinv_ge (k' + 1) k hk1' (by omega) (by omega) h_k1')

/-- For every element `i : Fin n`, its local half-period is at most `n - 1`. -/
theorem localHalfPeriod_le {n : ℕ} {seq : List (Equiv.Perm (Fin n))}
    (hseq : IsAllowableSequence seq) (i : Fin n) :
    localHalfPeriod seq i ≤ n - 1 := by
  classical
  rw [localHalfPeriod_eq_card_range hseq.1 i]
  let S := (Finset.range (halfPeriod seq)).filter fun k =>
    ∃ hk : k + 1 < seq.length, 2 ≤ (stepBlock seq[k] seq[k + 1] i).length
  have hex_j : ∀ k ∈ S, ∃ j ∈ Finset.univ.erase i,
      ∃ hk : k + 1 < seq.length, switches seq[k] seq[k + 1] i j := by
    intro k hk
    rcases (Finset.mem_filter.mp hk).2 with ⟨hk1, hblk⟩
    rcases (two_le_stepBlock_length_iff _ _ _).mp hblk with ⟨j, hne, hsw⟩
    exact ⟨j, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩, hk1, hsw⟩
  choose f hf_mem hf_hk hf_sw using hex_j
  let g (k : ℕ) : Fin n := if hk : k ∈ S then f k hk else i
  have hg_mem : ∀ k ∈ S, g k ∈ Finset.univ.erase i := by
    intro k hk
    simp only [g, hk, ↓reduceDIte]
    exact hf_mem k hk
  have hinj : Set.InjOn g S := by
    intro k₁ hk₁ k₂ hk₂ heq
    have hk₁' : k₁ ∈ S := hk₁
    have hk₂' : k₂ ∈ S := hk₂
    simp only [g, hk₁', hk₂', ↓reduceDIte] at heq
    have hk₁_lt : k₁ < halfPeriod seq := Finset.mem_range.mp (Finset.mem_filter.mp hk₁').1
    have hk₂_lt : k₂ < halfPeriod seq := Finset.mem_range.mp (Finset.mem_filter.mp hk₂').1
    have hne_i : f k₁ hk₁' ≠ i := (Finset.mem_erase.mp (hf_mem k₁ hk₁')).1
    obtain ⟨_, _, huniq⟩ := exists_unique_switch hseq hne_i.symm
    have h1 := huniq ⟨k₁, hk₁_lt⟩ ⟨hf_hk k₁ hk₁', hf_sw k₁ hk₁'⟩
    have h2 := huniq ⟨k₂, hk₂_lt⟩ ⟨hf_hk k₂ hk₂', heq ▸ hf_sw k₂ hk₂'⟩
    exact congrArg Fin.val (h1.trans h2.symm)
  calc
    S.card ≤ (Finset.univ.erase i).card := Finset.card_le_card_of_injOn g hg_mem hinj
    _ = n - 1 := by simp [Finset.card_erase_of_mem]

/-- Counting bound relating total local half-periods to the `n.choose 2` pairwise switches:
`2 * n.choose 2 ≤ (n - 1) * ∑ i : Fin n, localHalfPeriod seq i`. -/
theorem two_mul_choose_two_le_mul_sum_localHalfPeriod {n : ℕ} {seq : List (Equiv.Perm (Fin n))}
    (hseq : IsAllowableSequence seq) :
    2 * n.choose 2 ≤ (n - 1) * ∑ i : Fin n, localHalfPeriod seq i := by
  have h1 : ∀ i : Fin n, n - 1 ≤ (n - 1) * localHalfPeriod seq i := by
    intro i
    rcases Nat.eq_zero_or_pos (n - 1) with h0 | hpos
    · simp [h0]
    · have hi_ne : ∃ j : Fin n, j ≠ i := by
        have hn2 : 2 ≤ n := by omega
        refine ⟨⟨if i.1 = 0 then 1 else 0, by split_ifs <;> omega⟩, ?_⟩
        intro heq
        have hval := congrArg Fin.val heq
        dsimp only [Fin.val] at hval
        split_ifs at hval <;> omega
      rcases hi_ne with ⟨j, hji⟩
      obtain ⟨k, ⟨hk1, hsw⟩, _⟩ := exists_unique_switch hseq hji.symm
      have hpos_lhp : 1 ≤ localHalfPeriod seq i := by
        rw [localHalfPeriod_eq_card_range hseq.1 i]
        refine Finset.card_pos.mpr ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr k.2, ?_⟩⟩
        refine ⟨hk1, (two_le_stepBlock_length_iff _ _ _).mpr ⟨j, hji, hsw⟩⟩
      exact Nat.le_mul_of_pos_right _ hpos_lhp
  have hchoose : ∀ m : ℕ, 2 * m.choose 2 = m * (m - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 : (m + 1).choose 2 = m.choose 1 + m.choose 2 := Nat.choose_succ_succ m 1
      rw [Nat.choose_one_right] at h1
      cases m with
      | zero => simp
      | succ k =>
        calc
          2 * (k + 1 + 1).choose 2 = 2 * ((k + 1) + (k + 1).choose 2) := by rw [h1]
          _ = 2 * (k + 1) + 2 * (k + 1).choose 2 := by rw [Nat.mul_add]
          _ = 2 * (k + 1) + (k + 1) * k := by rw [ih]; simp
          _ = (k + 1 + 1) * (k + 1 + 1 - 1) := by
            simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.mul_add]
            omega
  calc
    2 * n.choose 2 = n * (n - 1) := hchoose n
    _ = ∑ _i : Fin n, (n - 1) := by simp
    _ ≤ ∑ i : Fin n, (n - 1) * localHalfPeriod seq i :=
      Finset.sum_le_sum fun i _ => h1 i
    _ = (n - 1) * ∑ i : Fin n, localHalfPeriod seq i := by rw [← Finset.mul_sum]

/-- In a simple allowable sequence, each local step switches exactly one pair, so
`∑ i : Fin n, localHalfPeriod seq i = 2 * n.choose 2`. -/
theorem sum_localHalfPeriod_eq_of_simple {n : ℕ} {seq : List (Equiv.Perm (Fin n))}
    (hS : IsSimpleSequence seq) :
    ∑ i : Fin n, localHalfPeriod seq i = 2 * n.choose 2 := by
  rcases hS with ⟨hseq, hsimp⟩
  have hswap_adj : ∀ (p : Fin n) (hp : p.1 + 1 < n) (a b : Fin n),
      a < b → Equiv.swap p ⟨p.1 + 1, hp⟩ b < Equiv.swap p ⟨p.1 + 1, hp⟩ a →
      a = p ∧ b = ⟨p.1 + 1, hp⟩ := by
    intro p hp a b hab hsw
    let q : Fin n := ⟨p.1 + 1, hp⟩
    have ha_le : (Equiv.swap p q a).1 ≤ a.1 + 1 := by
      by_cases hap : a = p
      · subst hap; simp [q]
      · by_cases haq : a = q
        · subst haq; simp [q]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne hap haq]; omega
    have hb_ge : b.1 ≤ (Equiv.swap p q b).1 + 1 := by
      by_cases hbp : b = p
      · subst hbp; simp [q]; omega
      · by_cases hbq : b = q
        · subst hbq; simp [q]
        · rw [Equiv.swap_apply_of_ne_of_ne hbp hbq]; omega
    have hab_val : a.1 < b.1 := hab
    have hsw_val : (Equiv.swap p q b).1 < (Equiv.swap p q a).1 := hsw
    have ha_eq : a.1 = p.1 := by
      by_contra hne
      have ha_le' : (Equiv.swap p q a).1 ≤ a.1 := by
        by_cases haq : a = q
        · subst haq; simp [q]
        · rw [Equiv.swap_apply_of_ne_of_ne (fun h => hne (congrArg Fin.val h)) haq]
      omega
    have hb_eq : b.1 = p.1 + 1 := by
      by_contra hne
      have hb_ge' : b.1 ≤ (Equiv.swap p q b).1 := by
        by_cases hbp : b = p
        · subst hbp; simp [q]
        · rw [Equiv.swap_apply_of_ne_of_ne hbp (fun h => hne (congrArg Fin.val h))]
      omega
    exact ⟨Fin.ext ha_eq, Fin.ext hb_eq⟩
  let stepSet (k : Fin (halfPeriod seq)) : Finset (Fin n) :=
    Finset.univ.filter fun i : Fin n =>
      ∃ hk : k.1 + 1 < seq.length, 2 ≤ (stepBlock seq[k.1] seq[k.1 + 1] i).length
  have hstep_pair : ∀ k : Fin (halfPeriod seq),
      ∃ x y : Fin n, x < y ∧ stepSet k = {x, y} := by
    intro k
    have hk1 : k.1 + 1 < seq.length := by
      have := k.2; simp only [halfPeriod] at this
      have : 1 ≤ seq.length := List.length_pos_of_ne_nil hseq.1
      omega
    have hmem : (seq[k.1], seq[k.1 + 1]) ∈ stepPairs seq := by
      have hm' : k.1 < (stepPairs seq).length := by simp [stepPairs, List.length_tail]; omega
      have heq : (stepPairs seq)[k.1]'hm' = (seq[k.1], seq[k.1 + 1]) := by
        simp [stepPairs, List.getElem_zip, List.getElem_tail]
      rw [← heq]
      exact List.getElem_mem hm'
    rcases hsimp _ hmem with ⟨p, hp, hlt, hw'⟩
    dsimp only at hlt hw'
    let q : Fin n := ⟨p.1 + 1, hp⟩
    let x := seq[k.1] p
    let y := seq[k.1] q
    have hxy : x < y := hlt
    refine ⟨x, y, hxy, ?_⟩
    ext i
    simp only [stepSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    have hsymm_eq : ∀ z : Fin n,
        (seq[k.1 + 1]).symm z = Equiv.swap p q ((seq[k.1]).symm z) := by
      intro z
      rw [hw']
      simp [Equiv.Perm.mul_def, q]
    constructor
    · rintro ⟨_, hblk⟩
      rcases (two_le_stepBlock_length_iff _ _ _).mp hblk with ⟨j, _, hsw⟩
      have hswap_only : ∀ u v : Fin n, switches seq[k.1] seq[k.1 + 1] u v →
          (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
        intro u v huv
        rcases huv with ⟨_, huv_w, huv_w'⟩ | ⟨_, hvu_w, hvu_w'⟩
        · rw [hsymm_eq u, hsymm_eq v] at huv_w'
          obtain ⟨ha, hb⟩ := hswap_adj p hp _ _ huv_w huv_w'
          left
          exact ⟨by rw [← Equiv.apply_symm_apply seq[k.1] u, ha],
            by rw [← Equiv.apply_symm_apply seq[k.1] v, hb]⟩
        · rw [hsymm_eq u, hsymm_eq v] at hvu_w'
          obtain ⟨ha, hb⟩ := hswap_adj p hp _ _ hvu_w hvu_w'
          right
          exact ⟨by rw [← Equiv.apply_symm_apply seq[k.1] u, hb],
            by rw [← Equiv.apply_symm_apply seq[k.1] v, ha]⟩
      rcases hswap_only i j hsw with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · refine ⟨hk1, (two_le_stepBlock_length_iff _ _ _).mpr
          ⟨y, ne_of_gt hxy, Or.inl ⟨hxy, ?_, ?_⟩⟩⟩
        · dsimp [x, y]; simp only [Equiv.symm_apply_apply]
          exact Fin.lt_def.mpr (Nat.lt_succ_self p.1)
        · rw [hsymm_eq y, hsymm_eq x]
          simp only [x, y, Equiv.symm_apply_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, q]
          exact Fin.lt_def.mpr (Nat.lt_succ_self p.1)
      · refine ⟨hk1, (two_le_stepBlock_length_iff _ _ _).mpr
          ⟨x, ne_of_lt hxy, Or.inr ⟨hxy, ?_, ?_⟩⟩⟩
        · dsimp [x, y]; simp only [Equiv.symm_apply_apply]
          exact Fin.lt_def.mpr (Nat.lt_succ_self p.1)
        · rw [hsymm_eq x, hsymm_eq y]
          simp only [x, y, Equiv.symm_apply_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, q]
          exact Fin.lt_def.mpr (Nat.lt_succ_self p.1)
  have hstep_card : ∀ k : Fin (halfPeriod seq), (stepSet k).card = 2 := by
    intro k
    rcases hstep_pair k with ⟨x, y, hxy, hset⟩
    rw [hset, Finset.card_pair (ne_of_lt hxy)]
  have hcard_filter_ite : ∀ {α : Type} [DecidableEq α] (S : Finset α) (P : α → Prop)
      [DecidablePred P], (S.filter P).card = ∑ a ∈ S, if P a then 1 else 0 := by
    intro α _ S P _
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hnotMem : a ∉ s.filter P := by simp [ha]
      by_cases hPa : P a
      · simp only [Finset.filter_insert, hPa, ↓reduceIte,
          Finset.card_insert_of_notMem hnotMem, Finset.sum_insert ha, ih]
        omega
      · simp only [Finset.filter_insert, hPa, ↓reduceIte, Finset.sum_insert ha, ih]
        omega
  have hsum_fin_range : ∀ (m : ℕ) (f : ℕ → ℕ),
      (∑ k : Fin m, f k.1) = ∑ k ∈ Finset.range m, f k := by
    intro m f
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc, Finset.sum_range_succ]
      simp only [Fin.val_castSucc, Fin.val_last, ih]
  have hswap_sum :
      (∑ i : Fin n, localHalfPeriod seq i) =
      ∑ k : Fin (halfPeriod seq), (stepSet k).card := by
    classical
    simp_rw [localHalfPeriod_eq_card_range hseq.1, hcard_filter_ite]
    rw [Finset.sum_comm, ← hsum_fin_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hcard_filter_ite]
  have hhp : halfPeriod seq = n.choose 2 := by
    classical
    have hbij : (Finset.univ : Finset (Fin (halfPeriod seq))).card =
        ((Finset.univ : Finset (Fin n)).powersetCard 2).card := by
      refine Finset.card_bij (fun k _ => stepSet k) ?_ ?_ ?_
      · intro k _
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hstep_card k⟩
      · intro k₁ _ k₂ _ heq
        rcases hstep_pair k₁ with ⟨x, y, hxy, hset1⟩
        have hmem_x1 : x ∈ stepSet k₁ := by rw [hset1]; simp
        have hmem_y1 : y ∈ stepSet k₁ := by rw [hset1]; simp
        have hmem_x2 : x ∈ stepSet k₂ := by rw [← heq]; exact hmem_x1
        have hmem_y2 : y ∈ stepSet k₂ := by rw [← heq]; exact hmem_y1
        rcases hstep_pair k₂ with ⟨u, v, huv, hset2⟩
        have hmem_x2' := hmem_x2
        have hmem_y2' := hmem_y2
        rw [hset2, Finset.mem_insert, Finset.mem_singleton] at hmem_x2' hmem_y2'
        have hxy_uv : u = x ∧ v = y := by
          rcases hmem_x2' with rfl | rfl <;> rcases hmem_y2' with h2 | h2
          · exact absurd h2 (ne_of_gt hxy)
          · exact ⟨rfl, h2.symm⟩
          · rw [h2] at hxy; exact absurd (lt_trans hxy huv) (lt_irrefl x)
          · exact absurd h2 (ne_of_gt hxy)
        obtain ⟨rfl, rfl⟩ := hxy_uv
        have hsw1 : ∃ hk : k₁.1 + 1 < seq.length, switches seq[k₁.1] seq[k₁.1 + 1] u v := by
          rcases (Finset.mem_filter.mp hmem_x1).2 with ⟨hk1, hblk⟩
          rcases (two_le_stepBlock_length_iff _ _ _).mp hblk with ⟨z, hz_ne, hswz⟩
          have hz_mem : z ∈ stepSet k₁ := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, hk1, ?_⟩
            exact (two_le_stepBlock_length_iff _ _ _).mpr
              ⟨u, hz_ne.symm, (switches_symm _ _ _ _).mp hswz⟩
          rw [hset1, Finset.mem_insert, Finset.mem_singleton] at hz_mem
          rcases hz_mem with rfl | rfl
          · exact absurd rfl hz_ne
          · exact ⟨hk1, hswz⟩
        have hsw2 : ∃ hk : k₂.1 + 1 < seq.length, switches seq[k₂.1] seq[k₂.1 + 1] u v := by
          rcases (Finset.mem_filter.mp hmem_x2).2 with ⟨hk2, hblk⟩
          rcases (two_le_stepBlock_length_iff _ _ _).mp hblk with ⟨z, hz_ne, hswz⟩
          have hz_mem : z ∈ stepSet k₂ := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, hk2, ?_⟩
            exact (two_le_stepBlock_length_iff _ _ _).mpr
              ⟨u, hz_ne.symm, (switches_symm _ _ _ _).mp hswz⟩
          rw [hset2, Finset.mem_insert, Finset.mem_singleton] at hz_mem
          rcases hz_mem with rfl | rfl
          · exact absurd rfl hz_ne
          · exact ⟨hk2, hswz⟩
        obtain ⟨_, _, huniq⟩ := exists_unique_switch hseq (ne_of_lt huv)
        exact (huniq k₁ hsw1).trans (huniq k₂ hsw2).symm
      · intro S hS_mem
        rcases Finset.mem_powersetCard.mp hS_mem with ⟨_, hS_card⟩
        rcases Finset.card_eq_two.mp hS_card with ⟨x, y, hxy, rfl⟩
        obtain ⟨k, ⟨hk1, hsw⟩, _⟩ := exists_unique_switch hseq hxy
        have hsub : ({x, y} : Finset (Fin n)) ⊆ stepSet k := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hk1,
              (two_le_stepBlock_length_iff _ _ _).mpr ⟨y, hxy.symm, hsw⟩⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hk1,
              (two_le_stepBlock_length_iff _ _ _).mpr
                ⟨x, hxy, (switches_symm _ _ _ _).mp hsw⟩⟩
        have heq_set : stepSet k = {x, y} :=
          (Finset.eq_of_subset_of_card_le hsub (by rw [hstep_card k, Finset.card_pair hxy])).symm
        exact ⟨k, Finset.mem_univ k, heq_set⟩
    simpa [Finset.card_powersetCard] using hbij
  rw [hswap_sum]
  simp_rw [hstep_card]
  simp [hhp, Nat.mul_comm]

/-! ### Worked 5-sequence example -/

/-- The worked non-simple allowable 5-sequence:
`12345 → 21354 → 25314 → 52341 → 52431 → 54231 → 54321`. -/
@[expose] def workedFiveSequence : List (Equiv.Perm (Fin 5)) :=
  [ (1 : Equiv.Perm (Fin 5)),
    Equiv.swap (0 : Fin 5) 1 * Equiv.swap 3 4,
    Equiv.swap (0 : Fin 5) 1 * Equiv.swap 3 4 * Equiv.swap 1 3,
    Equiv.swap (0 : Fin 5) 1 * Equiv.swap 3 4 * Equiv.swap 1 3 *
      (Equiv.swap 0 1 * Equiv.swap 3 4),
    Equiv.swap (0 : Fin 5) 1 * Equiv.swap 3 4 * Equiv.swap 1 3 *
      (Equiv.swap 0 1 * Equiv.swap 3 4) * Equiv.swap 2 3,
    Equiv.swap (0 : Fin 5) 1 * Equiv.swap 3 4 * Equiv.swap 1 3 *
      (Equiv.swap 0 1 * Equiv.swap 3 4) * Equiv.swap 2 3 * Equiv.swap 1 2,
    Fin.revPerm ]

theorem workedFiveSequence_halfPeriod : halfPeriod workedFiveSequence = 6 := rfl

theorem workedFiveSequence_isNontrivial : IsNontrivialSequence workedFiveSequence := by
  unfold IsNontrivialSequence
  decide

theorem workedFiveSequence_isAllowable : IsAllowableSequence workedFiveSequence := by
  refine ⟨by decide, rfl, rfl, ?_⟩
  intro p hp
  rw [isAllowableStep_iff_inversion]
  revert p hp
  decide

theorem workedFiveSequence_localSequence :
    localSequence workedFiveSequence 0 = [[0, 1], [0, 2, 4], [0, 3]] ∧
    localSequence workedFiveSequence 1 = [[0, 1], [1, 4], [1, 3], [1, 2]] ∧
    localSequence workedFiveSequence 2 = [[0, 2, 4], [2, 3], [1, 2]] ∧
    localSequence workedFiveSequence 3 = [[3, 4], [0, 3], [2, 3], [1, 3]] ∧
    localSequence workedFiveSequence 4 = [[3, 4], [0, 2, 4], [1, 4]] := by
  decide

theorem workedFiveSequence_localHalfPeriod :
    localHalfPeriod workedFiveSequence 0 = 3 ∧
    localHalfPeriod workedFiveSequence 1 = 4 ∧
    localHalfPeriod workedFiveSequence 2 = 3 ∧
    localHalfPeriod workedFiveSequence 3 = 4 ∧
    localHalfPeriod workedFiveSequence 4 = 3 := by
  decide

/-! ### Sharpness construction with a single high-incidence element -/

/-- Forward map of the `k`-th permutation (`0 ≤ k ≤ n`) in the sharpness sequence
`1,2,...,n-1,n → n-1,...,1,n → n-1,...,2,n,1 → ... → n,n-1,...,1`. -/
@[expose] def singleHeavyFwd (n k : ℕ) (p : Fin n) : Fin n :=
  if k = 0 then p
  else if p.1 < n - k then ⟨n - 2 - p.1, by have := p.2; omega⟩
  else if p.1 = n - k then ⟨n - 1, by have := p.2; omega⟩
  else ⟨n - 1 - p.1, by have := p.2; omega⟩

/-- Inverse map of `singleHeavyFwd n k` for `k ≤ n`. -/
@[expose] def singleHeavyInv (n k : ℕ) (x : Fin n) : Fin n :=
  if hk0 : k = 0 then x
  else if x.1 = n - 1 then ⟨n - k, by have := x.2; omega⟩
  else if k - 1 ≤ x.1 then ⟨n - 2 - x.1, by have := x.2; omega⟩
  else ⟨n - 1 - x.1, by have := x.2; omega⟩

/-- The `k`-th permutation (`0 ≤ k ≤ n`) in the sharpness `n`-sequence. -/
@[expose] def singleHeavyPerm (n k : ℕ) (hk : k ≤ n) : Equiv.Perm (Fin n) where
  toFun := singleHeavyFwd n k
  invFun := singleHeavyInv n k
  left_inv p := by
    ext
    dsimp only [singleHeavyFwd]
    split_ifs <;> dsimp only [singleHeavyInv] <;> split_ifs <;>
      simp only [] <;> have := p.2 <;> have := hk <;> first | contradiction | omega
  right_inv x := by
    ext
    dsimp only [singleHeavyInv]
    split_ifs <;> dsimp only [singleHeavyFwd] <;> split_ifs <;>
      simp only [] <;> have := x.2 <;> have := hk <;> first | contradiction | omega

/-- The sharpness `n`-sequence (`3 ≤ n`) in which only the `n`-th element
`(Fin.last (n - 1)).cast _` has linear local half-period `n - 1`, while every other element
has local half-period `2`:
`1,2,...,n-1,n → n-1,...,1,n → n-1,...,2,n,1 → ... → n,n-1,...,1`. -/
@[expose] def singleHeavyLineSequence (n : ℕ) : List (Equiv.Perm (Fin n)) :=
  (List.range (n + 1)).attach.map fun ⟨k, hk⟩ =>
    singleHeavyPerm n k (Nat.le_of_lt_succ (List.mem_range.mp hk))

theorem singleHeavyLineSequence_length (n : ℕ) :
    (singleHeavyLineSequence n).length = n + 1 := by
  simp [singleHeavyLineSequence]

theorem singleHeavyLineSequence_halfPeriod (n : ℕ) :
    halfPeriod (singleHeavyLineSequence n) = n := by
  simp [halfPeriod, singleHeavyLineSequence_length]

theorem singleHeavyLineSequence_isNontrivial {n : ℕ} (hn : 3 ≤ n) :
    IsNontrivialSequence (singleHeavyLineSequence n) := by
  unfold IsNontrivialSequence
  rw [singleHeavyLineSequence_halfPeriod]
  omega

private theorem singleHeavyLineSequence_getElem (n k : ℕ) (hk : k < n + 1) :
    (singleHeavyLineSequence n)[k]'(by rw [singleHeavyLineSequence_length]; exact hk) =
      singleHeavyPerm n k (Nat.le_of_lt_succ hk) := by
  simp [singleHeavyLineSequence]

/-- The sharpness sequence is an allowable `n`-sequence for all `3 ≤ n`. -/
theorem singleHeavyLineSequence_isAllowable {n : ℕ} (hn : 3 ≤ n) :
    IsAllowableSequence (singleHeavyLineSequence n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hnil
    have := congrArg List.length hnil
    simp [singleHeavyLineSequence_length] at this
  · rw [List.head?_eq_getElem?]
    have h0 : 0 < (singleHeavyLineSequence n).length := by
      rw [singleHeavyLineSequence_length]; omega
    rw [List.getElem?_eq_getElem h0, singleHeavyLineSequence_getElem n 0 (by omega)]
    congr 1
  · rw [List.getLast?_eq_getElem?]
    have hlen : (singleHeavyLineSequence n).length - 1 = n := by
      rw [singleHeavyLineSequence_length]; omega
    have hn_lt : n < (singleHeavyLineSequence n).length := by
      rw [singleHeavyLineSequence_length]; omega
    rw [hlen, List.getElem?_eq_getElem hn_lt, singleHeavyLineSequence_getElem n n (by omega)]
    congr 1
    ext p
    simp only [singleHeavyPerm, singleHeavyFwd, Equiv.coe_fn_mk, Fin.revPerm_apply, Fin.val_rev]
    split_ifs <;> (try simp only []) <;> have := p.2 <;> have := hn <;> omega
  · intro pair hpair
    obtain ⟨k, hk_lt, hget⟩ := List.getElem_of_mem hpair
    have hk_n : k < n := by
      simp only [stepPairs, List.length_zip, List.length_tail,
        singleHeavyLineSequence_length] at hk_lt
      omega
    have hpair_eq : pair =
        (singleHeavyPerm n k (by omega), singleHeavyPerm n (k + 1) (by omega)) := by
      rw [← hget]
      simp [stepPairs, singleHeavyLineSequence, List.getElem_zip, List.getElem_tail]
    rw [hpair_eq]
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨?_, ?_⟩
      · intro heq
        have h1 := congrArg Fin.val (DFunLike.congr_fun heq ⟨0, by omega⟩)
        simp only [singleHeavyPerm, singleHeavyFwd, Equiv.coe_fn_mk] at h1
        split_ifs at h1 <;> simp only [] at h1 <;> first | contradiction | omega
      let lo (p : Fin n) : ℕ := if p.1 ≤ n - 2 then 0 else n - 1
      let hi (p : Fin n) : ℕ := if p.1 ≤ n - 2 then n - 2 else n - 1
      refine ⟨lo, hi, ?_, ?_, ?_, ?_⟩
      · intro p; simp only [lo, hi]; split_ifs <;> have := p.2 <;> omega
      · intro p q h1 h2; simp only [lo, hi] at h1 h2 ⊢; split_ifs at h1 h2 ⊢ <;> omega
      · intro p q h1 h2 hpq
        simp only [singleHeavyPerm, singleHeavyFwd, Equiv.coe_fn_mk, ↓reduceIte]
        exact hpq
      · intro p
        ext
        simp only [lo, hi, singleHeavyPerm, singleHeavyFwd, Equiv.coe_fn_mk]
        split_ifs <;> simp only [] <;> have := p.2 <;> first | contradiction | omega
    · refine ⟨?_, ?_⟩
      · intro heq
        have h1 := congrArg Fin.val (DFunLike.congr_fun heq ⟨n - k, by omega⟩)
        simp only [singleHeavyPerm, singleHeavyFwd, Equiv.coe_fn_mk] at h1
        split_ifs at h1 <;> simp only [] at h1 <;> first | contradiction | omega
      let lo (p : Fin n) : ℕ :=
        if p.1 = n - k - 1 ∨ p.1 = n - k then n - k - 1 else p.1
      let hi (p : Fin n) : ℕ :=
        if p.1 = n - k - 1 ∨ p.1 = n - k then n - k else p.1
      refine ⟨lo, hi, ?_, ?_, ?_, ?_⟩
      · intro p; simp only [lo, hi]; split_ifs <;> have := p.2 <;> omega
      · intro p q h1 h2; simp only [lo, hi] at h1 h2 ⊢; split_ifs at h1 h2 ⊢ <;> omega
      · intro p q h1 h2 hpq
        change (singleHeavyFwd n k p).1 < (singleHeavyFwd n k q).1
        have hpq' : p.1 < q.1 := hpq
        simp only [lo, hi, singleHeavyFwd] at h1 h2 ⊢
        split_ifs at h1 h2 ⊢ <;> simp only [] <;> have := p.2 <;> have := q.2 <;> omega
      · intro p
        ext
        simp only [lo, hi, singleHeavyPerm, singleHeavyFwd, Equiv.coe_fn_mk]
        split_ifs <;> simp only [] <;> have := p.2 <;> first | contradiction | omega

/-- In `singleHeavyLineSequence n` (`3 ≤ n`), the `n`-th element has local half-period `n - 1`. -/
theorem singleHeavyLineSequence_localHalfPeriod_last {n : ℕ} (hn : 3 ≤ n) :
    localHalfPeriod (singleHeavyLineSequence n) ((Fin.last (n - 1)).cast (by omega)) = n - 1 := by
  have hne : singleHeavyLineSequence n ≠ [] := (singleHeavyLineSequence_isAllowable hn).1
  rw [localHalfPeriod_eq_card_range hne, singleHeavyLineSequence_halfPeriod]
  let lastEl : Fin n := (Fin.last (n - 1)).cast (by omega)
  have hlast_val : lastEl.1 = n - 1 := by simp [lastEl]
  have hset : ((Finset.range n).filter fun k =>
      ∃ hk : k + 1 < (singleHeavyLineSequence n).length,
        2 ≤ (stepBlock (singleHeavyLineSequence n)[k]
          (singleHeavyLineSequence n)[k + 1] lastEl).length) =
      Finset.range n \ Finset.range 1 := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff]
    constructor
    · rintro ⟨hkn, hk1, hblk⟩
      refine ⟨hkn, ?_⟩
      intro hk1_lt
      have hk0 : k = 0 := by omega
      subst hk0
      rcases (two_le_stepBlock_length_iff _ _ _).mp hblk with ⟨j, hne_j, hsw⟩
      rw [singleHeavyLineSequence_getElem n 0 (by omega),
        singleHeavyLineSequence_getElem n 1 (by omega)] at hsw
      have hpos0 : (singleHeavyPerm n 0 (by omega)).symm lastEl = lastEl := by
        ext; simp [singleHeavyPerm, singleHeavyInv]
      have hpos1 : (singleHeavyPerm n 1 (by omega)).symm lastEl = lastEl := by
        ext; simp [singleHeavyPerm, singleHeavyInv, hlast_val]
      rcases hsw with ⟨hlt, _, hsw'⟩ | ⟨hgt, hsw0, _⟩
      · have : n - 1 < j.1 := by rw [← hlast_val]; exact hlt
        have := j.2
        omega
      · rw [hpos0] at hsw0
        have hj0 : ((singleHeavyPerm n 0 (by omega)).symm j).1 = j.1 := by
          simp [singleHeavyPerm, singleHeavyInv]
        have : j.1 < n - 1 := by rw [← hlast_val]; exact hgt
        change ((singleHeavyPerm n 0 (by omega)).symm j).1 < lastEl.1 at hsw0
        omega
    · rintro ⟨hkn, hk_ge1⟩
      have hk1 : k + 1 < (singleHeavyLineSequence n).length := by
        rw [singleHeavyLineSequence_length]; omega
      refine ⟨hkn, hk1, ?_⟩
      rw [singleHeavyLineSequence_getElem n k (by omega),
        singleHeavyLineSequence_getElem n (k + 1) (by omega)]
      let j : Fin n := ⟨k - 1, by omega⟩
      refine (two_le_stepBlock_length_iff _ _ _).mpr ⟨j, ?_, Or.inr ⟨?_, ?_, ?_⟩⟩
      · intro heq; have := congrArg Fin.val heq; simp only [j] at this; omega
      · change j.1 < lastEl.1
        simp only [j, lastEl, Fin.val_cast, Fin.val_last]; omega
      · change ((singleHeavyPerm n k (by omega)).symm j).1 <
          ((singleHeavyPerm n k (by omega)).symm lastEl).1
        simp only [j, lastEl, singleHeavyPerm, singleHeavyInv, Equiv.coe_fn_symm_mk,
          Fin.val_cast, Fin.val_last]
        split_ifs <;> simp only [] <;> omega
      · change ((singleHeavyPerm n (k + 1) (by omega)).symm lastEl).1 <
          ((singleHeavyPerm n (k + 1) (by omega)).symm j).1
        simp only [j, lastEl, singleHeavyPerm, singleHeavyInv, Equiv.coe_fn_symm_mk,
          Fin.val_cast, Fin.val_last]
        split_ifs <;> simp only [] <;> first | contradiction | omega
  have hsub : Finset.range 1 ⊆ Finset.range n := by
    intro x hx; simp at hx ⊢; omega
  rw [hset, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
    Finset.card_range, Finset.card_range]

/-- In `singleHeavyLineSequence n` (`3 ≤ n`), every element other than the `n`-th element has
local half-period `2` (participating only in the initial block reversal and its switch with `n`). -/
theorem singleHeavyLineSequence_localHalfPeriod_of_ne_last {n : ℕ} (hn : 3 ≤ n)
    {i : Fin n} (hi : i ≠ (Fin.last (n - 1)).cast (by omega)) :
    localHalfPeriod (singleHeavyLineSequence n) i = 2 := by
  have hi_lt : i.1 < n - 1 := by
    have := i.2
    have hne : i.1 ≠ n - 1 := fun h => hi (Fin.ext (by simp [h]))
    omega
  have hne : singleHeavyLineSequence n ≠ [] := (singleHeavyLineSequence_isAllowable hn).1
  rw [localHalfPeriod_eq_card_range hne, singleHeavyLineSequence_halfPeriod]
  have hset : ((Finset.range n).filter fun k =>
      ∃ hk : k + 1 < (singleHeavyLineSequence n).length,
        2 ≤ (stepBlock (singleHeavyLineSequence n)[k]
          (singleHeavyLineSequence n)[k + 1] i).length) = {0, i.1 + 1} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hkn, _, hblk⟩
      rcases (two_le_stepBlock_length_iff _ _ _).mp hblk with ⟨j, hne_j, hsw⟩
      rw [singleHeavyLineSequence_getElem n k (by omega),
        singleHeavyLineSequence_getElem n (k + 1) (by omega)] at hsw
      by_cases hk0 : k = 0
      · exact Or.inl hk0
      · right
        rcases hsw with ⟨hij, hw_ij, hw'_ji⟩ | ⟨hji, hw_ji, hw'_ij⟩
        · change ((singleHeavyPerm n k (by omega)).symm i).1 <
            ((singleHeavyPerm n k (by omega)).symm j).1 at hw_ij
          change ((singleHeavyPerm n (k + 1) (by omega)).symm j).1 <
            ((singleHeavyPerm n (k + 1) (by omega)).symm i).1 at hw'_ji
          simp only [singleHeavyPerm, singleHeavyInv, Equiv.coe_fn_symm_mk] at hw_ij hw'_ji
          have hj_lt : j.1 < n := j.2
          split_ifs at hw_ij hw'_ji <;> simp only [] at hw_ij hw'_ji <;>
            first | contradiction | omega
        · change ((singleHeavyPerm n k (by omega)).symm j).1 <
            ((singleHeavyPerm n k (by omega)).symm i).1 at hw_ji
          change ((singleHeavyPerm n (k + 1) (by omega)).symm i).1 <
            ((singleHeavyPerm n (k + 1) (by omega)).symm j).1 at hw'_ij
          simp only [singleHeavyPerm, singleHeavyInv, Equiv.coe_fn_symm_mk] at hw_ji hw'_ij
          have hj_lt : j.1 < n := j.2
          split_ifs at hw_ji hw'_ij <;> simp only [] at hw_ji hw'_ij <;>
            first | contradiction | omega
    · rintro (rfl | rfl)
      · have hk1 : 0 + 1 < (singleHeavyLineSequence n).length := by
          rw [singleHeavyLineSequence_length]; omega
        refine ⟨by omega, hk1, ?_⟩
        rw [singleHeavyLineSequence_getElem n 0 (by omega),
          singleHeavyLineSequence_getElem n 1 (by omega)]
        let j : Fin n := ⟨if i.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
        refine (two_le_stepBlock_length_iff _ _ _).mpr ⟨j, ?_, ?_⟩
        · intro heq; have := congrArg Fin.val heq
          simp only [j] at this; split_ifs at this <;> omega
        · by_cases hi0 : i.1 = 0
          · have hj : j = ⟨1, by omega⟩ := by ext; simp [j, hi0]
            rw [hj]
            refine Or.inl ⟨?_, ?_, ?_⟩
            · change i.1 < (⟨1, by omega⟩ : Fin n).1; simp only []; omega
            · change ((singleHeavyPerm n 0 (by omega)).symm i).1 <
                ((singleHeavyPerm n 0 (by omega)).symm ⟨1, by omega⟩).1
              simp only [singleHeavyPerm, singleHeavyInv, Equiv.coe_fn_symm_mk]
              split_ifs <;> simp only [] <;> first | contradiction | omega
            · change ((singleHeavyPerm n 1 (by omega)).symm ⟨1, by omega⟩).1 <
                ((singleHeavyPerm n 1 (by omega)).symm i).1
              simp only [singleHeavyPerm, singleHeavyInv, Equiv.coe_fn_symm_mk]
              split_ifs <;> simp only [] <;> first | contradiction | omega
          · have hj : j = ⟨0, by omega⟩ := by ext; simp [j, hi0]
            rw [hj]
            refine Or.inr ⟨?_, ?_, ?_⟩
            · change (⟨0, by omega⟩ : Fin n).1 < i.1; simp only []; omega
            · change ((singleHeavyPerm n 0 (by omega)).symm ⟨0, by omega⟩).1 <
                ((singleHeavyPerm n 0 (by omega)).symm i).1
              simp only [singleHeavyPerm, singleHeavyInv, Equiv.coe_fn_symm_mk]
              split_ifs <;> simp only [] <;> first | contradiction | omega
            · change ((singleHeavyPerm n 1 (by omega)).symm i).1 <
                ((singleHeavyPerm n 1 (by omega)).symm ⟨0, by omega⟩).1
              simp only [singleHeavyPerm, singleHeavyInv, Equiv.coe_fn_symm_mk]
              split_ifs <;> simp only [] <;> first | contradiction | omega
      · have hk1 : i.1 + 1 + 1 < (singleHeavyLineSequence n).length := by
          rw [singleHeavyLineSequence_length]; omega
        refine ⟨by omega, hk1, ?_⟩
        rw [singleHeavyLineSequence_getElem n (i.1 + 1) (by omega),
          singleHeavyLineSequence_getElem n (i.1 + 1 + 1) (by omega)]
        let lastEl : Fin n := (Fin.last (n - 1)).cast (by omega)
        refine (two_le_stepBlock_length_iff _ _ _).mpr ⟨lastEl, hi.symm, Or.inl ⟨?_, ?_, ?_⟩⟩
        · change i.1 < lastEl.1
          simp only [lastEl, Fin.val_cast, Fin.val_last]; omega
        · change ((singleHeavyPerm n (i.1 + 1) (by omega)).symm i).1 <
            ((singleHeavyPerm n (i.1 + 1) (by omega)).symm lastEl).1
          simp only [lastEl, singleHeavyPerm, singleHeavyInv, Equiv.coe_fn_symm_mk,
            Fin.val_cast, Fin.val_last]
          split_ifs <;> (try simp only []) <;> first | contradiction | omega
        · change ((singleHeavyPerm n (i.1 + 1 + 1) (by omega)).symm lastEl).1 <
            ((singleHeavyPerm n (i.1 + 1 + 1) (by omega)).symm i).1
          simp only [lastEl, singleHeavyPerm, singleHeavyInv, Equiv.coe_fn_symm_mk,
            Fin.val_cast, Fin.val_last]
          split_ifs <;> (try simp only []) <;> first | contradiction | omega
  rw [hset, Finset.card_pair (by omega)]

end Papers.arxiv_2204_06101
