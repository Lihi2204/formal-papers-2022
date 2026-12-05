module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramtin Afshar, Michael T. Goodrich, "Exact
   Learning of Multitrees and Almost-Trees Using Path Queries", arXiv:2208.04216,
   https://arxiv.org/abs/2208.04216. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2208_04216.ButterflyLearning
public import Papers.arxiv_2208_04216.QueryLowerBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Almost-Tree Query Lower Bound (`main.tex:915-921`) and Joint Non-Vacuity Witnesses

This module formalizes Section 5.1 (**Almost-Tree Lower Bound Theorem, `main.tex:915-921`**) of
Afshar and Goodrich (`arXiv:2208.04216`), proving that learning a degree-`d` (`d ≥ 3`) almost-tree
of height `h` on `n` vertices requires `Ω(n log n + n h)` path queries both in the deterministic
worst case and in expected cost for randomized (both Las Vegas and bounded-error Monte Carlo)
algorithms, together with unconditional joint non-vacuity witnesses for the headline theorems.

## Main definitions

- `almostTreeInst`: explicit degree-`3` height-`h` almost-tree family on `Fin n`.

## Main results

- `almostTreeInst_props`: every `almostTreeInst` is a degree-`d` (`d ≥ 3`) almost-tree of exact
  height `h`.
- `thm_almost_tree_lower_bound`: **Almost-Tree Lower Bound Theorem (`main.tex:915-921`)** for
  deterministic worst-case and randomized (Monte Carlo `Pr ≥ 3/4` and Las Vegas) expected queries.
- `nonvacuity_*`: joint non-degenerate finite witnesses for the paper's headline theorems.
-/

public section

namespace Papers.arxiv_2208_04216

open scoped ENNReal

/-! ## Section 1: Concrete Degree-3 Height-`h` Almost-Tree Construction on `Fin n` -/

section AlmostTreeConstruction

/-- Binary-tree depth parameter `r = ⌊log₂(n / 8)⌋` for the lower-bound construction. -/
abbrev lbR (n : ℕ) : ℕ := Nat.log 2 (n / 8)

/-- Number of leaves `m = 2^r` of the complete binary tree `B`. -/
abbrev lbM (n : ℕ) : ℕ := 2 ^ lbR n

/-- Caterpillar spine length `k = h - r`. -/
abbrev lbK (n h : ℕ) : ℕ := h - lbR n

/-- Starting index `2 * k` of the binary tree `B` in `Fin n`. -/
abbrev lbBaseB (n h : ℕ) : ℕ := 2 * lbK n h

/-- Starting index `2 * k + (2 * m - 1)` of the filler tree `F` in `Fin n`. -/
abbrev lbBaseF (n h : ℕ) : ℕ := 2 * lbK n h + (2 * lbM n - 1)

private theorem lb_params_props {n h : ℕ} (hn : 64 ≤ n) (hh_lo : Nat.clog 2 n + 2 ≤ h)
    (hh_hi : h ≤ n / 4) :
    3 ≤ lbR n ∧ 8 ≤ lbM n ∧ lbM n ≤ n / 8 ∧ n < 16 * lbM n ∧
    lbR n + 3 ≤ Nat.clog 2 n ∧ 5 ≤ lbK n h ∧ lbK n h + lbR n = h ∧
    lbBaseB n h = 2 * lbK n h ∧ lbBaseF n h = 2 * lbK n h + (2 * lbM n - 1) ∧
    lbBaseF n h < n := by
  have hr3 : 3 ≤ lbR n := by
    have h8 : 2 ^ 3 ≤ n / 8 := by omega
    exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr h8
  have hm8 : 8 ≤ lbM n := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ lbR n := Nat.pow_le_pow_right (by norm_num) hr3
  have hm_le : lbM n ≤ n / 8 := Nat.pow_log_le_self 2 (by omega)
  have hm_gt : n < 16 * lbM n := by
    have hlt : n / 8 < 2 ^ (lbR n + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n / 8)
    rw [pow_succ] at hlt
    have hm_def : lbM n = 2 ^ lbR n := rfl
    omega
  have hr_clog : lbR n + 3 ≤ Nat.clog 2 n := by
    have hlt : 2 ^ (lbR n + 2) < n := by
      have : 2 ^ (lbR n + 2) = 4 * lbM n := by rw [pow_add]; ring
      omega
    have := (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mpr hlt
    omega
  have hk_def : lbK n h = h - lbR n := rfl
  have hk5 : 5 ≤ lbK n h := by omega
  have hkh : lbK n h + lbR n = h := by omega
  have hB_eq : lbBaseB n h = 2 * lbK n h := rfl
  have hF_eq : lbBaseF n h = 2 * lbK n h + (2 * lbM n - 1) := rfl
  have hbf : lbBaseF n h < n := by omega
  exact ⟨hr3, hm8, hm_le, hm_gt, hr_clog, hk5, hkh, hB_eq, hF_eq, hbf⟩

/-- Parent index (in `ℕ`) of vertex `v` (`0 < v < n`) in the base arborescence `T_σ` on `Fin n`. -/
def lbParentNat (n h : ℕ) (σ : Equiv.Perm (Fin (lbM n))) (v : ℕ) : ℕ :=
  if v = 0 then 0
  else if v < lbK n h then v - 1
  else if v < lbBaseB n h then v - lbK n h
  else if v < lbBaseF n h then
    if v - lbBaseB n h + 1 = 1 then lbK n h - 1
    else if v - lbBaseB n h + 1 < lbM n then lbBaseB n h + ((v - lbBaseB n h + 1) / 2 - 1)
    else if hidx : v - lbBaseB n h + 1 - lbM n < lbM n then
      lbBaseB n h + (lbM n / 2 + (σ ⟨v - lbBaseB n h + 1 - lbM n, hidx⟩).1 / 2 - 1)
    else 0
  else
    if v - lbBaseF n h + 1 = 1 then 0 else lbBaseF n h + ((v - lbBaseF n h + 1) / 2 - 1)

/-- Depth (distance from root `0`) of vertex `v < n` in `T_σ`. -/
private def lbDepthNat (n h : ℕ) (v : ℕ) : ℕ :=
  if v < lbK n h then v
  else if v < lbBaseB n h then (v - lbK n h) + 1
  else if v < lbBaseF n h then
    if v - lbBaseB n h + 1 < lbM n then lbK n h + Nat.log 2 (v - lbBaseB n h + 1)
    else lbK n h + lbR n
  else
    1 + Nat.log 2 (v - lbBaseF n h + 1)

private theorem lbParentNat_lt {n h : ℕ} (hn : 64 ≤ n) (hh_lo : Nat.clog 2 n + 2 ≤ h)
    (hh_hi : h ≤ n / 4) (σ : Equiv.Perm (Fin (lbM n))) {v : ℕ} (hv0 : 0 < v) :
    lbParentNat n h σ v < v := by
  obtain ⟨hr3, hm8, hm_le, hm_gt, hr_clog, hk5, hkh, hB_eq, hF_eq, hbf⟩ :=
    lb_params_props hn hh_lo hh_hi
  unfold lbParentNat
  simp only [Nat.ne_of_gt hv0, ↓reduceIte]
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  · omega
  · omega
  · omega
  · omega
  · have hσ : (σ ⟨v - lbBaseB n h + 1 - lbM n, h6⟩).1 < lbM n := (σ _).2
    omega
  · omega
  · omega
  · omega

private theorem lbDepthNat_parent {n h : ℕ} (hn : 64 ≤ n) (hh_lo : Nat.clog 2 n + 2 ≤ h)
    (hh_hi : h ≤ n / 4) (σ : Equiv.Perm (Fin (lbM n))) {v : ℕ} (hv0 : 0 < v) :
    lbDepthNat n h v = lbDepthNat n h (lbParentNat n h σ v) + 1 := by
  obtain ⟨hr3, hm8, hm_le, hm_gt, hr_clog, hk5, hkh, hB_eq, hF_eq, hbf⟩ :=
    lb_params_props hn hh_lo hh_hi
  have hlog_div : ∀ j : ℕ, 2 ≤ j → Nat.log 2 j = Nat.log 2 (j / 2) + 1 := fun j hj => by
    rw [Nat.log_of_one_lt_of_le (by norm_num) hj]
  have hlog_half : ∀ q : ℕ, lbM n / 2 ≤ q → q < lbM n → Nat.log 2 q = lbR n - 1 := by
    intro q hq1 hq2
    have hm_eq : lbM n = 2 * 2 ^ (lbR n - 1) := by
      rw [show lbM n = 2 ^ lbR n from rfl]
      conv_lhs => rw [show lbR n = (lbR n - 1) + 1 by omega, pow_succ, mul_comm]
    have hq_lo : 2 ^ (lbR n - 1) ≤ q := by omega
    have hq_hi : q < 2 ^ ((lbR n - 1) + 1) := by
      rw [pow_succ, mul_comm]; omega
    exact le_antisymm
      (Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hq_hi))
      ((Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hq_lo)
  unfold lbParentNat
  simp only [Nat.ne_of_gt hv0, ↓reduceIte]
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  · unfold lbDepthNat
    have hp : v - 1 < lbK n h := by omega
    simp only [h1, hp, ↓reduceIte]; omega
  · unfold lbDepthNat
    have hp : v - lbK n h < lbK n h := by omega
    simp only [h1, h2, hp, ↓reduceIte]
  · unfold lbDepthNat
    have hp : lbK n h - 1 < lbK n h := by omega
    have h1m : 1 < lbM n := by omega
    simp only [h1, h2, h3, h4, hp, h1m, ↓reduceIte, Nat.log_one_right]; omega
  · unfold lbDepthNat
    set idx := v - lbBaseB n h + 1
    have hidx2 : 2 ≤ idx := by omega
    have hp_lo : ¬(lbBaseB n h + (idx / 2 - 1) < lbK n h) := by omega
    have hp_lo2 : ¬(lbBaseB n h + (idx / 2 - 1) < lbBaseB n h) := by omega
    have hp_hi : lbBaseB n h + (idx / 2 - 1) < lbBaseF n h := by omega
    have hp_idx : lbBaseB n h + (idx / 2 - 1) - lbBaseB n h + 1 = idx / 2 := by omega
    have hp_m : idx / 2 < lbM n := by omega
    simp only [h1, h2, h3, h5, hp_lo, hp_lo2, hp_hi, hp_idx, hp_m, ↓reduceIte]
    rw [hlog_div idx hidx2]; omega
  · unfold lbDepthNat
    set idx := v - lbBaseB n h + 1
    set q := lbM n / 2 + (σ ⟨idx - lbM n, h6⟩).1 / 2
    have hσ : (σ ⟨idx - lbM n, h6⟩).1 < lbM n := (σ _).2
    have hm_even : 2 ∣ lbM n := by
      have : lbM n = 2 ^ lbR n := rfl
      rw [this, show lbR n = (lbR n - 1) + 1 by omega, pow_succ]
      exact dvd_mul_left 2 _
    have hq_lo : lbM n / 2 ≤ q := by omega
    have hq_hi : q < lbM n := by omega
    have hp_lo : ¬(lbBaseB n h + (q - 1) < lbK n h) := by omega
    have hp_lo2 : ¬(lbBaseB n h + (q - 1) < lbBaseB n h) := by omega
    have hp_hi : lbBaseB n h + (q - 1) < lbBaseF n h := by omega
    have hp_idx : lbBaseB n h + (q - 1) - lbBaseB n h + 1 = q := by omega
    have h5' : ¬(v - lbBaseB n h + 1 < lbM n) := h5
    simp only [h1, h2, h3, h5', hp_lo, hp_lo2, hp_hi, hp_idx, hq_hi, ↓reduceIte]
    rw [hlog_half q hq_lo hq_hi]; omega
  · exfalso; omega
  · unfold lbDepthNat
    have h0k : 0 < lbK n h := by omega
    simp only [h1, h2, h3, h7, h0k, ↓reduceIte, Nat.log_one_right]
  · unfold lbDepthNat
    set idx := v - lbBaseF n h + 1
    have hidx2 : 2 ≤ idx := by omega
    have hp1 : ¬(lbBaseF n h + (idx / 2 - 1) < lbK n h) := by omega
    have hp2 : ¬(lbBaseF n h + (idx / 2 - 1) < lbBaseB n h) := by omega
    have hp3 : ¬(lbBaseF n h + (idx / 2 - 1) < lbBaseF n h) := by omega
    have hp_idx : lbBaseF n h + (idx / 2 - 1) - lbBaseF n h + 1 = idx / 2 := by omega
    simp only [h1, h2, h3, hp1, hp2, hp3, hp_idx, ↓reduceIte]
    rw [hlog_div idx hidx2]; omega

private theorem lbDepthNat_le_h {n h : ℕ} (hn : 64 ≤ n) (hh_lo : Nat.clog 2 n + 2 ≤ h)
    (hh_hi : h ≤ n / 4) {v : ℕ} (hv : v < n) :
    lbDepthNat n h v ≤ h := by
  obtain ⟨hr3, hm8, hm_le, hm_gt, hr_clog, hk5, hkh, hB_eq, hF_eq, hbf⟩ :=
    lb_params_props hn hh_lo hh_hi
  unfold lbDepthNat
  split_ifs with h1 h2 h3 h4
  · omega
  · omega
  · have hlog : Nat.log 2 (v - lbBaseB n h + 1) ≤ lbR n := by
      have hlt : v - lbBaseB n h + 1 < 2 ^ (lbR n + 1) := by
        rw [pow_succ]; have : lbM n = 2 ^ lbR n := rfl; omega
      exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hlt)
    omega
  · omega
  · have hlog : Nat.log 2 (v - lbBaseF n h + 1) ≤ Nat.clog 2 n := by
      have h1 : v - lbBaseF n h + 1 ≤ n := by omega
      have h2 : n ≤ 2 ^ Nat.clog 2 n := (Nat.clog_le_iff_le_pow (by norm_num)).mp (le_refl _)
      have h3 : v - lbBaseF n h + 1 < 2 ^ (Nat.clog 2 n + 1) := by
        rw [pow_succ]; omega
      exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr h3)
    omega

/-- Base spanning arborescence `T_σ` on `Fin n` parameterized by a leaf permutation `σ`. -/
@[expose] def lbBaseTree (n h : ℕ) (σ : Equiv.Perm (Fin (lbM n))) : Digraph (Fin n) where
  Adj u v := 0 < v.1 ∧ u.1 = lbParentNat n h σ v.1

/-- Caterpillar leaf `a_i` (`i : Fin (lbK n h)`) in `Fin n`. -/
@[expose] def lbCatLeaf {n h : ℕ} (hn : 64 ≤ n) (hh_lo : Nat.clog 2 n + 2 ≤ h)
    (hh_hi : h ≤ n / 4) (i : Fin (lbK n h)) : Fin n :=
  ⟨lbK n h + i.1, by
    obtain ⟨_, _, _, _, _, _, _, _, hF_eq, hbf⟩ := lb_params_props hn hh_lo hh_hi
    omega⟩

/-- Binary-tree leaf `b_j` (`j : Fin (lbM n)`) in `Fin n`. -/
@[expose] def lbBLeaf {n h : ℕ} (hn : 64 ≤ n) (hh_lo : Nat.clog 2 n + 2 ≤ h)
    (hh_hi : h ≤ n / 4) (j : Fin (lbM n)) : Fin n :=
  ⟨lbBaseB n h + (lbM n - 1) + j.1, by
    obtain ⟨_, hm8, _, _, _, _, _, hB_eq, hF_eq, hbf⟩ := lb_params_props hn hh_lo hh_hi
    omega⟩

/-- Almost-tree instance `T_σ ⊔ singleEdge a_i b_j` on `Fin n`. -/
@[expose] def almostTreeInst {n h : ℕ} (hn : 64 ≤ n) (hh_lo : Nat.clog 2 n + 2 ≤ h)
    (hh_hi : h ≤ n / 4) (σ : Equiv.Perm (Fin (lbM n)))
    (i : Fin (lbK n h)) (j : Fin (lbM n)) : Digraph (Fin n) :=
  lbBaseTree n h σ ⊔ singleEdge (lbCatLeaf hn hh_lo hh_hi i) (lbBLeaf hn hh_lo hh_hi j)

private theorem lbBaseTree_isArborescence {n h : ℕ} (hn : 64 ≤ n)
    (hh_lo : Nat.clog 2 n + 2 ≤ h) (hh_hi : h ≤ n / 4) (σ : Equiv.Perm (Fin (lbM n))) :
    IsArborescence (lbBaseTree n h σ) ⟨0, by omega⟩ := by
  have hlt_adj : ∀ {u v : Fin n}, (lbBaseTree n h σ).Adj u v → u.1 < v.1 := by
    intro u v ⟨hv0, huv⟩
    rw [huv]
    exact lbParentNat_lt hn hh_lo hh_hi σ hv0
  have hdag : IsDAG (lbBaseTree n h σ) := by
    have htr : ∀ {u v : Fin n}, Relation.TransGen (lbBaseTree n h σ).Adj u v → u.1 < v.1 := by
      intro u v huv
      induction huv with
      | single h => exact hlt_adj h
      | tail _ hbc ih => exact lt_trans ih (hlt_adj hbc)
    exact ⟨fun v hv => lt_irrefl _ (htr hv)⟩
  have hreach : ∀ v : Fin n, Relation.ReflTransGen (lbBaseTree n h σ).Adj ⟨0, by omega⟩ v := by
    intro v
    induction hv : v.1 using Nat.strong_induction_on generalizing v with
    | ind k ih =>
      by_cases hk0 : k = 0
      · have : v = ⟨0, by omega⟩ := Fin.ext (hv.trans hk0)
        exact this ▸ .refl
      · have hv0 : 0 < v.1 := by omega
        have hp_lt : lbParentNat n h σ v.1 < v.1 := lbParentNat_lt hn hh_lo hh_hi σ hv0
        let p : Fin n := ⟨lbParentNat n h σ v.1, lt_trans hp_lt v.2⟩
        have hreach_p := ih p.1 (hv ▸ hp_lt) p rfl
        exact hreach_p.tail ⟨hv0, rfl⟩
  have huniq_par : ∀ {u₁ u₂ v : Fin n},
      (lbBaseTree n h σ).Adj u₁ v → (lbBaseTree n h σ).Adj u₂ v → u₁ = u₂ := by
    intro u₁ u₂ v h1 h2
    exact Fin.ext (h1.2.trans h2.2.symm)
  have huniq : ∀ v : Fin n, ∃! p : List (Fin n),
      (lbBaseTree n h σ).IsDipath ⟨0, by omega⟩ v p := by
    intro v
    obtain ⟨p, hp⟩ := hdag.reflTransGen_iff_exists_dipath.mp (hreach v)
    refine ⟨p, hp, fun q hq => ?_⟩
    have hpath_eq : ∀ (k : ℕ) (w : Fin n) (p₁ p₂ : List (Fin n)), w.1 = k →
        (lbBaseTree n h σ).IsDipath ⟨0, by omega⟩ w p₁ →
        (lbBaseTree n h σ).IsDipath ⟨0, by omega⟩ w p₂ → p₁ = p₂ := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro w p₁ p₂ hw hp₁ hp₂
        by_cases hk0 : k = 0
        · have hw0 : w = ⟨0, by omega⟩ := Fin.ext (hw.trans hk0)
          rw [hw0] at hp₁ hp₂
          have hsing : ∀ p : List (Fin n),
              (lbBaseTree n h σ).IsDipath ⟨0, by omega⟩ ⟨0, by omega⟩ p →
                p = [⟨0, by omega⟩] := by
            intro p hp
            cases p with
            | nil => simp [Digraph.IsDipath] at hp
            | cons a as =>
              have ha : a = ⟨0, by omega⟩ := Option.some.inj hp.2.1
              subst ha
              cases as with
              | nil => rfl
              | cons b bs =>
                exfalso
                have hab := (List.isChain_cons_cons.mp hp.2.2.2).1
                have hb0 := reflTransGen_of_isDipath
                  ⟨(List.nodup_cons.mp hp.1).2, rfl, by simpa using hp.2.2.1,
                    (List.isChain_cons_cons.mp hp.2.2.2).2⟩
                exact hdag.irrefl _ (.head' hab hb0)
          exact (hsing p₁ hp₁).trans (hsing p₂ hp₂).symm
        · have hsplit : ∀ p : List (Fin n),
              (lbBaseTree n h σ).IsDipath ⟨0, by omega⟩ w p →
              ∃ (pref : List (Fin n)) (u : Fin n),
                p = pref ++ [w] ∧ (lbBaseTree n h σ).Adj u w ∧
                (lbBaseTree n h σ).IsDipath ⟨0, by omega⟩ u pref := by
            intro p hp
            have hne_p : p ≠ [] := fun h => by simp [Digraph.IsDipath, h] at hp
            let pref := p.dropLast
            have hp_eq : p = pref ++ [w] := by
              have hlast : p.getLast hne_p = w := by
                have := hp.2.2.1
                rw [List.getLast?_eq_some_getLast hne_p] at this
                exact Option.some.inj this
              conv_lhs => rw [← List.dropLast_append_getLast hne_p, hlast]
            have hpref_ne : pref ≠ [] := by
              intro hnil
              rw [hnil, List.nil_append] at hp_eq
              rw [hp_eq] at hp
              have : w = ⟨0, by omega⟩ := Option.some.inj hp.2.1
              have : w.1 = 0 := congrArg Fin.val this
              omega
            let u := pref.getLast hpref_ne
            have hpref_eq : pref = pref.dropLast ++ [u] :=
              (List.dropLast_append_getLast hpref_ne).symm
            have hchain_all : (pref.dropLast ++ [u, w]).IsChain (lbBaseTree n h σ).Adj := by
              have h1 := hp.2.2.2
              rw [hp_eq, hpref_eq, List.append_assoc] at h1
              simpa using h1
            have huw : (lbBaseTree n h σ).Adj u w := by
              have h1 := (List.isChain_append.mp hchain_all).2.1
              exact (List.isChain_cons_cons.mp h1).1
            have hchain_pref : pref.IsChain (lbBaseTree n h σ).Adj := by
              have h1 := hp.2.2.2
              rw [hp_eq] at h1
              exact (List.isChain_append.mp h1).1
            have hnodup_pref : pref.Nodup := by
              have h1 := hp.1
              rw [hp_eq] at h1
              exact (List.nodup_append.mp h1).1
            have hhead_pref : pref.head? = some ⟨0, by omega⟩ := by
              have h1 := hp.2.1
              rw [hp_eq, List.head?_append_of_ne_nil _ hpref_ne] at h1
              exact h1
            have hlast_pref : pref.getLast? = some u := List.getLast?_eq_some_getLast hpref_ne
            exact ⟨pref, u, hp_eq, huw, ⟨hnodup_pref, hhead_pref, hlast_pref, hchain_pref⟩⟩
          obtain ⟨pr1, u1, rfl, hu1w, hpr1⟩ := hsplit p₁ hp₁
          obtain ⟨pr2, u2, rfl, hu2w, hpr2⟩ := hsplit p₂ hp₂
          have hu_eq : u1 = u2 := huniq_par hu1w hu2w
          subst hu_eq
          have hpr_eq := ih u1.1 (hw ▸ hlt_adj hu1w) u1 pr1 pr2 rfl hpr1 hpr2
          rw [hpr_eq]
    exact hpath_eq v.1 v q p rfl hq hp
  have hroot : IsRootedDAG (lbBaseTree n h σ) ⟨0, by omega⟩ := by
    refine ⟨hdag, fun v => ⟨fun hrv => ?_, fun hv u hadj => ?_⟩⟩
    · by_contra hne
      have hv0 : 0 < v.1 := Nat.pos_of_ne_zero fun h0 => hne (Fin.ext h0)
      have hp_lt := lbParentNat_lt hn hh_lo hh_hi σ hv0
      exact hrv ⟨lbParentNat n h σ v.1, lt_trans hp_lt v.2⟩ ⟨hv0, rfl⟩
    · subst hv
      exact Nat.lt_irrefl 0 hadj.1
  exact ⟨hroot, huniq⟩

private theorem lbBaseTree_not_adj_of_leaf {n h : ℕ} (hn : 64 ≤ n)
    (hh_lo : Nat.clog 2 n + 2 ≤ h) (hh_hi : h ≤ n / 4) (σ : Equiv.Perm (Fin (lbM n))) :
    (∀ (i : Fin (lbK n h)) (w : Fin n), ¬(lbBaseTree n h σ).Adj (lbCatLeaf hn hh_lo hh_hi i) w) ∧
    (∀ (j : Fin (lbM n)) (w : Fin n), ¬(lbBaseTree n h σ).Adj (lbBLeaf hn hh_lo hh_hi j) w) := by
  obtain ⟨hr3, hm8, hm_le, hm_gt, hr_clog, hk5, hkh, hB_eq, hF_eq, hbf⟩ :=
    lb_params_props hn hh_lo hh_hi
  have hpar_range : ∀ w : Fin n, 0 < w.1 →
      lbParentNat n h σ w.1 < lbK n h ∨
      (lbBaseB n h ≤ lbParentNat n h σ w.1 ∧ lbParentNat n h σ w.1 < lbBaseB n h + (lbM n - 1)) ∨
      lbBaseF n h ≤ lbParentNat n h σ w.1 := by
    intro w hw0
    unfold lbParentNat
    simp only [Nat.ne_of_gt hw0, ↓reduceIte]
    split_ifs with h1 h2 h3 h4 h5 h6 h7
    · left; omega
    · left; omega
    · left; omega
    · right; left; omega
    · right; left
      have hσ : (σ ⟨w.1 - lbBaseB n h + 1 - lbM n, h6⟩).1 < lbM n := (σ _).2
      have hm_even : 2 ∣ lbM n := by
        have : lbM n = 2 ^ lbR n := rfl
        rw [this, show lbR n = (lbR n - 1) + 1 by omega, pow_succ]
        exact dvd_mul_left 2 _
      omega
    · left; omega
    · left; omega
    · right; right; omega
  refine ⟨fun i w ⟨hw0, hEq⟩ => ?_, fun j w ⟨hw0, hEq⟩ => ?_⟩
  · have hr := hpar_range w hw0
    simp only [lbCatLeaf] at hEq
    omega
  · have hr := hpar_range w hw0
    simp only [lbBLeaf] at hEq
    omega

/-- Every `almostTreeInst` is a genuine degree-`d` (`d ≥ 3`) almost-tree of exact height `h`. -/
theorem almostTreeInst_props {n h d : ℕ} (hd : 3 ≤ d) (hn : 64 ≤ n)
    (hh_lo : Nat.clog 2 n + 2 ≤ h) (hh_hi : h ≤ n / 4) (σ : Equiv.Perm (Fin (lbM n)))
    (i : Fin (lbK n h)) (j : Fin (lbM n)) :
    let G := almostTreeInst hn hh_lo hh_hi σ i j
    IsAlmostTree G ⟨0, by omega⟩ ∧ MaxDegreeLe G d ∧ HasHeight G h := by
  classical
  obtain ⟨hr3, hm8, hm_le, hm_gt, hr_clog, hk5, hkh, hB_eq, hF_eq, hbf⟩ :=
    lb_params_props hn hh_lo hh_hi
  set T := lbBaseTree n h σ
  set a := lbCatLeaf hn hh_lo hh_hi i
  set b := lbBLeaf hn hh_lo hh_hi j
  set G := almostTreeInst hn hh_lo hh_hi σ i j
  have hT_arb : IsArborescence T ⟨0, by omega⟩ := lbBaseTree_isArborescence hn hh_lo hh_hi σ
  obtain ⟨ha_leaf, hb_leaf⟩ := lbBaseTree_not_adj_of_leaf hn hh_lo hh_hi σ
  have hnotT : ¬T.Adj a b := ha_leaf i b
  have hab_lt : a.1 < b.1 := by simp only [a, b, lbCatLeaf, lbBLeaf]; omega
  have hlt_G : ∀ {u v : Fin n}, G.Adj u v → u.1 < v.1 := by
    intro u v huv
    rcases huv with ⟨hv0, hEq⟩ | ⟨rfl, rfl⟩
    · rw [hEq]; exact lbParentNat_lt hn hh_lo hh_hi σ hv0
    · exact hab_lt
  have hdag_G : IsDAG G := by
    have htr : ∀ {u v : Fin n}, Relation.TransGen G.Adj u v → u.1 < v.1 := by
      intro u v huv
      induction huv with
      | single h => exact hlt_G h
      | tail _ hbc ih => exact lt_trans ih (hlt_G hbc)
    exact ⟨fun v hv => lt_irrefl _ (htr hv)⟩
  have hb_sinkG : ∀ w : Fin n, ¬G.Adj b w := by
    intro w hbw
    rcases hbw with h1 | ⟨hEq, _⟩
    · exact hb_leaf j w h1
    · omega
  have ha_onlyG : ∀ w : Fin n, G.Adj a w → w = b := by
    intro w haw
    rcases haw with h1 | ⟨_, rfl⟩
    · exact absurd h1 (ha_leaf i w)
    · rfl
  have hnoTrans : HasNoTransitiveEdge G := by
    rintro u v ⟨huv, p, hp, hlen⟩
    have hex : ∃ w : Fin n, G.Adj u w ∧ Relation.TransGen G.Adj w v := by
      match p, hp, hlen with
      | x :: w :: z :: zs, hp, _ =>
        have hxu : x = u := Option.some.inj hp.2.1
        subst x
        have huw : G.Adj u w := (List.isChain_cons_cons.mp hp.2.2.2).1
        have hwz : G.Adj w z :=
          (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hp.2.2.2).2).1
        have hzv : Relation.ReflTransGen G.Adj z v :=
          reflTransGen_of_isDipath ⟨(List.nodup_cons.mp (List.nodup_cons.mp hp.1).2).2, rfl,
            by simpa using hp.2.2.1,
            (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hp.2.2.2).2).2⟩
        exact ⟨w, huw, .head' hwz hzv⟩
    obtain ⟨w, huw, hwv⟩ := hex
    rcases huv with hTuv | ⟨rfl, rfl⟩
    · have hT_noTrans : ¬(Relation.TransGen T.Adj u w ∧ Relation.TransGen T.Adj w v) := by
        rintro ⟨h1, h2⟩
        have hd_trans : ∀ {x y : Fin n}, Relation.TransGen T.Adj x y →
            lbDepthNat n h x.1 + 1 ≤ lbDepthNat n h y.1 := by
          intro x y hxy
          induction hxy with
          | single h =>
            have hd := lbDepthNat_parent hn hh_lo hh_hi σ h.1
            rw [← h.2] at hd; omega
          | tail _ hbc ih =>
            have hd := lbDepthNat_parent hn hh_lo hh_hi σ hbc.1
            rw [← hbc.2] at hd; omega
        have hd_uv : lbDepthNat n h v.1 = lbDepthNat n h u.1 + 1 := by
          have hd := lbDepthNat_parent hn hh_lo hh_hi σ hTuv.1
          rw [← hTuv.2] at hd; exact hd
        have hd_1 := hd_trans h1
        have hd_2 := hd_trans h2
        omega
      have hG_reach : ∀ {x y : Fin n}, Relation.TransGen G.Adj x y →
          Relation.TransGen T.Adj x y ∨
            (Relation.ReflTransGen T.Adj x a ∧ y = b) := by
        intro x y hxy
        induction hxy with
        | single h =>
          rcases h with h1 | ⟨rfl, rfl⟩
          · exact Or.inl (.single h1)
          · exact Or.inr ⟨.refl, rfl⟩
        | tail _ hbc ih =>
          rcases ih with hT1 | ⟨-, rfl⟩
          · rcases hbc with h1 | ⟨rfl, rfl⟩
            · exact Or.inl (hT1.tail h1)
            · exact Or.inr ⟨hT1.to_reflTransGen, rfl⟩
          · exact absurd hbc (hb_sinkG _)
      rcases hG_reach (.single huw) with h1 | ⟨-, rfl⟩
      · rcases hG_reach hwv with h2 | ⟨h2a, rfl⟩
        · exact hT_noTrans ⟨h1, h2⟩
        · have hu_ge : lbBaseB n h ≤ u.1 := by
            have hEq := hTuv.2
            have hb_val : b.1 = lbBaseB n h + (lbM n - 1) + j.1 := rfl
            unfold lbParentNat at hEq
            have h1' : ¬(b.1 = 0) := by omega
            have h2' : ¬(b.1 < lbK n h) := by omega
            have h3' : ¬(b.1 < lbBaseB n h) := by omega
            have h4' : b.1 < lbBaseF n h := by omega
            have h5' : ¬(b.1 - lbBaseB n h + 1 = 1) := by omega
            have h6' : ¬(b.1 - lbBaseB n h + 1 < lbM n) := by omega
            have h7' : b.1 - lbBaseB n h + 1 - lbM n < lbM n := by omega
            simp only [h1', h2', h3', h4', h5', h6', h7', ↓reduceIte, ↓reduceDIte] at hEq
            omega
          have htr_rtr : ∀ {x y z : Fin n},
              Relation.TransGen T.Adj x y → Relation.ReflTransGen T.Adj y z →
                Relation.TransGen T.Adj x z := fun hx hy => by
            induction hy with
            | refl => exact hx
            | tail _ hbc ih => exact ih.tail hbc
          have hua_T : Relation.TransGen T.Adj u a := htr_rtr h1 h2a
          have hlt_tr : ∀ {x y : Fin n}, Relation.TransGen T.Adj x y → x.1 < y.1 := fun h => by
            induction h with
            | single h => exact hlt_G (Or.inl h)
            | tail _ hbc ih => exact lt_trans ih (hlt_G (Or.inl hbc))
          have hlt_ua : u.1 < a.1 := hlt_tr hua_T
          have ha_lt : a.1 < lbBaseB n h := by simp only [a, lbCatLeaf]; omega
          omega
      · have hnot_out : ∀ {x : Fin n}, ¬Relation.TransGen G.Adj b x := fun h => by
          induction h with
          | single h => exact hb_sinkG _ h
          | tail _ _ ih => exact ih
        exact hnot_out hwv
    · have hwb : w = b := ha_onlyG w huw
      subst hwb
      exact hdag_G.irrefl b hwv
  have hAlmost : IsAlmostTree G ⟨0, by omega⟩ :=
    ⟨hdag_G, hnoTrans, ⟨T, a, b, hT_arb, hnotT, rfl⟩⟩
  have hdeg_G : MaxDegreeLe G d := by
    intro v
    have hin_T : inDegree T v ≤ if v.1 = 0 then 0 else 1 := by
      rw [inDegree_eq_card_parents]
      by_cases hv0 : v.1 = 0
      · simp only [hv0, ↓reduceIte]
        have hem : parents T v = ∅ := by
          ext u; simp [mem_parents, T, lbBaseTree, hv0]
        simp [hem]
      · simp only [hv0, ↓reduceIte]
        refine Finset.card_le_one.mpr fun u₁ h₁ u₂ h₂ => ?_
        have h1 := (mem_parents.mp h₁).2
        have h2 := (mem_parents.mp h₂).2
        exact Fin.ext (h1.trans h2.symm)
    have hout_T : outDegree T v ≤ if v.1 = 0 then 3 else if v = a ∨ v = b then 0 else 2 := by
      rw [outDegree_eq_card_children]
      by_cases hv0 : v.1 = 0
      · simp only [hv0, ↓reduceIte]
        have hsub : children T v ⊆ ({⟨1, by omega⟩, ⟨lbK n h, by omega⟩,
            ⟨lbBaseF n h, by omega⟩} : Finset (Fin n)) := by
          intro w hw
          obtain ⟨hw0, hpar⟩ := mem_children.mp hw
          rw [hv0] at hpar
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          unfold lbParentNat at hpar
          simp only [Nat.ne_of_gt hw0, ↓reduceIte] at hpar
          split_ifs at hpar with h1 h2 h3 h4 h5 h6 h7
          · left; omega
          · right; left; omega
          · omega
          · omega
          · omega
          · omega
          · right; right; omega
          · omega
        exact (Finset.card_le_card hsub).trans (by
          calc ({⟨1, by omega⟩, ⟨lbK n h, by omega⟩, ⟨lbBaseF n h, by omega⟩} :
                Finset (Fin n)).card
              ≤ ({⟨lbK n h, by omega⟩, ⟨lbBaseF n h, by omega⟩} : Finset (Fin n)).card + 1 :=
                Finset.card_insert_le _ _
            _ ≤ ({⟨lbBaseF n h, by omega⟩} : Finset (Fin n)).card + 1 + 1 :=
                Nat.add_le_add_right (Finset.card_insert_le _ _) 1
            _ = 3 := by simp)
      · simp only [hv0, ↓reduceIte]
        by_cases hab : v = a ∨ v = b
        · simp only [hab, ↓reduceIte]
          have hem : children T v = ∅ := by
            ext w; simp only [mem_children, Finset.notMem_empty, iff_false]
            rcases hab with rfl | rfl
            · exact ha_leaf i w
            · exact hb_leaf j w
          simp [hem]
        · simp only [hab, ↓reduceIte]
          by_cases hvk : v.1 < lbK n h
          · have hsub : children T v ⊆
                ({⟨if v.1 + 1 < lbK n h then v.1 + 1 else lbBaseB n h, by split_ifs <;> omega⟩,
                  ⟨v.1 + lbK n h, by omega⟩} : Finset (Fin n)) := by
              intro w hw
              obtain ⟨hw0, hpar⟩ := mem_children.mp hw
              simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
              unfold lbParentNat at hpar
              simp only [Nat.ne_of_gt hw0, ↓reduceIte] at hpar
              split_ifs at hpar with h1 h2 h3 h4 h5 h6 h7
              · left; split_ifs <;> omega
              · right; omega
              · left; split_ifs <;> omega
              · omega
              · omega
              · omega
              · omega
              · omega
            exact (Finset.card_le_card hsub).trans Finset.card_le_two
          · by_cases hvB : v.1 < lbBaseB n h
            · have hem : children T v = ∅ := by
                ext w; simp only [mem_children, Finset.notMem_empty, iff_false]
                have hv_eq : v = lbCatLeaf hn hh_lo hh_hi ⟨v.1 - lbK n h, by omega⟩ :=
                  Fin.ext (by simp only [lbCatLeaf]; omega)
                rw [hv_eq]
                exact ha_leaf _ w
              simp [hem]
            · by_cases hvBF : v.1 < lbBaseF n h
              · set pIdx := v.1 - lbBaseB n h + 1
                by_cases hp_half : pIdx < lbM n / 2
                · have hsub : children T v ⊆
                      ({⟨lbBaseB n h + (2 * pIdx - 1), by omega⟩,
                        ⟨lbBaseB n h + 2 * pIdx, by omega⟩} : Finset (Fin n)) := by
                    intro w hw
                    obtain ⟨hw0, hpar⟩ := mem_children.mp hw
                    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
                    unfold lbParentNat at hpar
                    simp only [Nat.ne_of_gt hw0, ↓reduceIte] at hpar
                    split_ifs at hpar with h1 h2 h3 h4 h5 h6 h7 <;> omega
                  exact (Finset.card_le_card hsub).trans Finset.card_le_two
                · by_cases hp_m : pIdx < lbM n
                  · set q := pIdx - lbM n / 2
                    have hm_even : 2 ∣ lbM n := by
                      have : lbM n = 2 ^ lbR n := rfl
                      rw [this, show lbR n = (lbR n - 1) + 1 by omega, pow_succ]
                      exact dvd_mul_left 2 _
                    have hq2 : 2 * q + 1 < lbM n := by omega
                    let l0 : Fin (lbM n) := σ.symm ⟨2 * q, by omega⟩
                    let l1 : Fin (lbM n) := σ.symm ⟨2 * q + 1, hq2⟩
                    have hsub : children T v ⊆
                        ({lbBLeaf hn hh_lo hh_hi l0,
                          lbBLeaf hn hh_lo hh_hi l1} : Finset (Fin n)) := by
                      intro w hw
                      obtain ⟨hw0, hpar⟩ := mem_children.mp hw
                      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, lbBLeaf]
                      unfold lbParentNat at hpar
                      simp only [Nat.ne_of_gt hw0, ↓reduceIte] at hpar
                      split_ifs at hpar with h1 h2 h3 h4 h5 h6 h7
                      · omega
                      · omega
                      · omega
                      · omega
                      · have hqEq : (σ ⟨w.1 - lbBaseB n h + 1 - lbM n, h6⟩).1 / 2 = q := by omega
                        have hcases : (σ ⟨w.1 - lbBaseB n h + 1 - lbM n, h6⟩).1 = 2 * q ∨
                            (σ ⟨w.1 - lbBaseB n h + 1 - lbM n, h6⟩).1 = 2 * q + 1 := by omega
                        rcases hcases with hc | hc
                        · left
                          have hf : σ ⟨w.1 - lbBaseB n h + 1 - lbM n, h6⟩ = ⟨2 * q, by omega⟩ :=
                            Fin.ext hc
                          have hsym := congrArg (fun x => (σ.symm x).1) hf
                          simp only [Equiv.symm_apply_apply] at hsym
                          change w.1 = lbBaseB n h + (lbM n - 1) + l0.1
                          omega
                        · right
                          have hf : σ ⟨w.1 - lbBaseB n h + 1 - lbM n, h6⟩ = ⟨2 * q + 1, hq2⟩ :=
                            Fin.ext hc
                          have hsym := congrArg (fun x => (σ.symm x).1) hf
                          simp only [Equiv.symm_apply_apply] at hsym
                          change w.1 = lbBaseB n h + (lbM n - 1) + l1.1
                          omega
                      · omega
                      · omega
                      · omega
                    exact (Finset.card_le_card hsub).trans Finset.card_le_two
                  · have hem : children T v = ∅ := by
                      ext w; simp only [mem_children, Finset.notMem_empty, iff_false]
                      have hv_eq : v =
                          lbBLeaf hn hh_lo hh_hi ⟨v.1 - lbBaseB n h - (lbM n - 1), by omega⟩ :=
                        Fin.ext (by simp only [lbBLeaf]; omega)
                      rw [hv_eq]
                      exact hb_leaf _ w
                    simp [hem]
              · set pIdx := v.1 - lbBaseF n h + 1
                have hsub : children T v ⊆
                    (Finset.univ.filter fun w : Fin n =>
                      w.1 = lbBaseF n h + (2 * pIdx - 1) ∨ w.1 = lbBaseF n h + 2 * pIdx) := by
                  intro w hw
                  obtain ⟨hw0, hpar⟩ := mem_children.mp hw
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  unfold lbParentNat at hpar
                  simp only [Nat.ne_of_gt hw0, ↓reduceIte] at hpar
                  split_ifs at hpar with h1 h2 h3 h4 h5 h6 h7 <;> omega
                have hle2 : (Finset.univ.filter fun w : Fin n =>
                    w.1 = lbBaseF n h + (2 * pIdx - 1) ∨
                      w.1 = lbBaseF n h + 2 * pIdx).card ≤ 2 := by
                  have hsub' : (Finset.univ.filter fun w : Fin n =>
                      w.1 = lbBaseF n h + (2 * pIdx - 1) ∨ w.1 = lbBaseF n h + 2 * pIdx).image
                      Fin.val ⊆ {lbBaseF n h + (2 * pIdx - 1), lbBaseF n h + 2 * pIdx} := by
                    intro x hx
                    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
                    simpa using (Finset.mem_filter.mp hw).2
                  rw [← Finset.card_image_of_injective _ Fin.val_injective]
                  exact (Finset.card_le_card hsub').trans Finset.card_le_two
                exact (Finset.card_le_card hsub).trans hle2
    have hin_G : inDegree G v ≤ inDegree T v + if v = b then 1 else 0 := by
      rw [inDegree_eq_card_parents, inDegree_eq_card_parents]
      have hsub : parents G v ⊆ parents T v ∪ if v = b then {a} else ∅ := by
        intro u hu
        rcases mem_parents.mp hu with h1 | ⟨rfl, rfl⟩
        · exact Finset.mem_union_left _ (mem_parents.mpr h1)
        · exact Finset.mem_union_right _ (by change a ∈ if b = b then {a} else ∅; simp)
      refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
      split_ifs <;> simp
    have hout_G : outDegree G v ≤ outDegree T v + if v = a then 1 else 0 := by
      rw [outDegree_eq_card_children, outDegree_eq_card_children]
      have hsub : children G v ⊆ children T v ∪ if v = a then {b} else ∅ := by
        intro w hw
        rcases mem_children.mp hw with h1 | ⟨rfl, rfl⟩
        · exact Finset.mem_union_left _ (mem_children.mpr h1)
        · exact Finset.mem_union_right _ (by change b ∈ if a = a then {b} else ∅; simp)
      refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
      split_ifs <;> simp
    have ha0 : a.1 ≠ 0 := by simp only [a, lbCatLeaf]; omega
    have hb0 : b.1 ≠ 0 := by simp only [b, lbBLeaf]; omega
    have hab_ne : a ≠ b := fun h => by omega
    by_cases hv0 : v.1 = 0
    · have hva : v ≠ a := fun h => ha0 (h ▸ hv0)
      have hvb : v ≠ b := fun h => hb0 (h ▸ hv0)
      simp only [hv0, hva, hvb, ↓reduceIte] at hin_T hout_T hin_G hout_G
      omega
    · by_cases hva : v = a
      · subst hva
        simp only [ha0, ↓reduceIte, true_or, hab_ne] at hin_T hout_T hin_G hout_G
        omega
      · by_cases hvb : v = b
        · subst hvb
          simp only [hb0, ↓reduceIte, or_true, hab_ne.symm] at hin_T hout_T hin_G hout_G
          omega
        · simp only [hv0, hva, hvb, or_self, ↓reduceIte] at hin_T hout_T hin_G hout_G
          omega
  have hmono_depth : ∀ {u w : Fin n},
      Relation.ReflTransGen T.Adj u w → lbDepthNat n h u.1 ≤ lbDepthNat n h w.1 := by
    intro u w hr
    induction hr with
    | refl => exact le_refl _
    | tail _ hbc ih =>
      have hd := lbDepthNat_parent hn hh_lo hh_hi σ hbc.1
      rw [← hbc.2] at hd
      omega
  have hlen_T : ∀ (p : List (Fin n)) (u v : Fin n),
      T.IsDipath u v p → p.length = lbDepthNat n h v.1 - lbDepthNat n h u.1 + 1 := by
    intro p
    induction p with
    | nil => intro _ _ hp; simp [Digraph.IsDipath] at hp
    | cons x xs ih =>
      intro u v hp
      rcases Option.some.inj hp.2.1 with rfl
      cases xs with
      | nil =>
        rcases Option.some.inj hp.2.2.1 with rfl
        simp
      | cons y ys =>
        have hxy := (List.isChain_cons_cons.mp hp.2.2.2).1
        have hp' : T.IsDipath y v (y :: ys) :=
          ⟨(List.nodup_cons.mp hp.1).2, rfl, by simpa using hp.2.2.1,
            (List.isChain_cons_cons.mp hp.2.2.2).2⟩
        have hrec := ih y v hp'
        have hd_xy : lbDepthNat n h y.1 = lbDepthNat n h x.1 + 1 := by
          have hd := lbDepthNat_parent hn hh_lo hh_hi σ hxy.1
          rw [← hxy.2] at hd; exact hd
        have hd_yv : lbDepthNat n h y.1 ≤ lbDepthNat n h v.1 :=
          hmono_depth (reflTransGen_of_isDipath hp')
        simp only [List.length_cons] at hrec ⊢
        omega
  have hheight_le : HeightLe G h := by
    intro u v p hp
    have hcases : T.IsDipath u v p ∨
        ∃ (pref : List (Fin n)), p = pref ++ [b] ∧ T.IsDipath u a pref := by
      have haux : ∀ (l : List (Fin n)) (x y : Fin n), G.IsDipath x y l →
          T.IsDipath x y l ∨
            ∃ (pref : List (Fin n)), l = pref ++ [b] ∧ T.IsDipath x a pref := by
        intro l
        induction l with
        | nil => intro _ _ hl; simp [Digraph.IsDipath] at hl
        | cons x xs ih =>
          intro u' v' hl
          rcases Option.some.inj hl.2.1 with rfl
          cases xs with
          | nil =>
            rcases Option.some.inj hl.2.2.1 with rfl
            exact Or.inl ⟨hl.1, rfl, rfl, .singleton _⟩
          | cons y ys =>
            have hxy := (List.isChain_cons_cons.mp hl.2.2.2).1
            have hl' : G.IsDipath y v' (y :: ys) :=
              ⟨(List.nodup_cons.mp hl.1).2, rfl, by simpa using hl.2.2.1,
                (List.isChain_cons_cons.mp hl.2.2.2).2⟩
            rcases hxy with hTxy | ⟨rfl, rfl⟩
            · rcases ih y v' hl' with hT' | ⟨pref, hEq, hTpref⟩
              · exact Or.inl ⟨hl.1, rfl, hl.2.2.1, List.isChain_cons_cons.mpr ⟨hTxy, hT'.2.2.2⟩⟩
              · refine Or.inr ⟨x :: pref, by simp [hEq], ?_⟩
                have hnd : (x :: pref).Nodup := by
                  have h1 := hl.1
                  rw [hEq, ← List.cons_append] at h1
                  exact (List.nodup_append.mp h1).1
                have hlast : (x :: pref).getLast? = some a := by
                  cases pref with
                  | nil => simp [Digraph.IsDipath] at hTpref
                  | cons _ _ => simpa using hTpref.2.2.1
                have hhead_p : pref.head? = some y := hTpref.2.1
                have hch : (x :: pref).IsChain T.Adj := by
                  cases pref with
                  | nil => simp [Digraph.IsDipath] at hTpref
                  | cons z zs =>
                    have hzy : z = y := Option.some.inj hhead_p
                    subst hzy
                    exact List.isChain_cons_cons.mpr ⟨hTxy, hTpref.2.2.2⟩
                exact ⟨hnd, rfl, hlast, hch⟩
            · cases ys with
              | nil =>
                have hvb : v' = b := (Option.some.inj (by simpa using hl.2.2.1)).symm
                subst hvb
                exact Or.inr ⟨[a], rfl, ⟨List.nodup_singleton a, rfl, rfl, .singleton a⟩⟩
              | cons z zs =>
                exact absurd (List.isChain_cons_cons.mp hl'.2.2.2).1 (hb_sinkG z)
      exact haux p u v hp
    rcases hcases with hTp | ⟨pref, rfl, hTpref⟩
    · have h1 := hlen_T p u v hTp
      have h2 := lbDepthNat_le_h hn hh_lo hh_hi v.2
      omega
    · have h1 := hlen_T pref u a hTpref
      have ha_depth : lbDepthNat n h a.1 ≤ lbK n h := by
        unfold lbDepthNat
        have h1' : ¬(a.1 < lbK n h) := by simp only [a, lbCatLeaf]; omega
        have h2' : a.1 < lbBaseB n h := by simp only [a, lbCatLeaf]; omega
        simp only [h1', h2', ↓reduceIte]
        simp only [a, lbCatLeaf]; omega
      simp only [List.length_append, List.length_singleton]
      omega
  have hhasHeight : HasHeight G h := by
    refine ⟨hheight_le, ⟨0, by omega⟩, b, ?_⟩
    obtain ⟨p, hp, -⟩ := hT_arb.unique_dipath b
    have hpG : G.IsDipath ⟨0, by omega⟩ b p :=
      ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.imp fun _ _ h => Or.inl h⟩
    have hlen := hlen_T p ⟨0, by omega⟩ b hp
    have hd0 : lbDepthNat n h 0 = 0 := by unfold lbDepthNat; simp [show 0 < lbK n h by omega]
    have hdb : lbDepthNat n h b.1 = h := by
      unfold lbDepthNat
      have h1' : ¬(b.1 < lbK n h) := by simp only [b, lbBLeaf]; omega
      have h2' : ¬(b.1 < lbBaseB n h) := by simp only [b, lbBLeaf]; omega
      have h3' : b.1 < lbBaseF n h := by simp only [b, lbBLeaf]; omega
      have h4' : ¬(b.1 - lbBaseB n h + 1 < lbM n) := by simp only [b, lbBLeaf]; omega
      simp only [h1', h2', h3', h4', ↓reduceIte]; exact hkh
    exact ⟨p, hpG, by rw [hlen, hd0, hdb]; omega⟩
  exact ⟨hAlmost, hdeg_G, hhasHeight⟩

/-- **Family 1 single-query distinguishing property**: for `σ = 1`, `almostTreeInst ... 1 i j`
agrees with `lbBaseTree n h 1` on every path query `(x, y) ≠ (lbCatLeaf i, lbBLeaf j)`. -/
private theorem family1_pathQuery_agree {n h : ℕ} (hn : 64 ≤ n)
    (hh_lo : Nat.clog 2 n + 2 ≤ h) (hh_hi : h ≤ n / 4)
    (i : Fin (lbK n h)) (j : Fin (lbM n)) (q : Fin n × Fin n)
    (hq : q ≠ (lbCatLeaf hn hh_lo hh_hi i, lbBLeaf hn hh_lo hh_hi j)) :
    pathQuery (almostTreeInst hn hh_lo hh_hi 1 i j) q.1 q.2 =
      pathQuery (lbBaseTree n h 1) q.1 q.2 := by
  obtain ⟨hr3, hm8, hm_le, hm_gt, hr_clog, hk5, hkh, hB_eq, hF_eq, hbf⟩ :=
    lb_params_props hn hh_lo hh_hi
  set T := lbBaseTree n h 1
  set a := lbCatLeaf hn hh_lo hh_hi i
  set b := lbBLeaf hn hh_lo hh_hi j
  set G := almostTreeInst hn hh_lo hh_hi 1 i j
  obtain ⟨ha_leaf, hb_leaf⟩ := lbBaseTree_not_adj_of_leaf hn hh_lo hh_hi 1
  have hreach_iff : Relation.ReflTransGen G.Adj q.1 q.2 ↔ Relation.ReflTransGen T.Adj q.1 q.2 := by
    constructor
    · intro hG
      have hcases : ∀ {x y : Fin n}, Relation.ReflTransGen G.Adj x y →
          Relation.ReflTransGen T.Adj x y ∨ (Relation.ReflTransGen T.Adj x a ∧ y = b) := by
        intro x y hxy
        induction hxy with
        | refl => exact Or.inl .refl
        | tail _ hbc ih =>
          rcases ih with hT1 | ⟨-, rfl⟩
          · rcases hbc with h1 | ⟨rfl, rfl⟩
            · exact Or.inl (hT1.tail h1)
            · exact Or.inr ⟨hT1, rfl⟩
          · rcases hbc with h1 | ⟨hEq, _⟩
            · exact absurd h1 (hb_leaf j _)
            · have hab : a.1 < b.1 := by simp only [a, b, lbCatLeaf, lbBLeaf]; omega
              omega
      rcases hcases hG with hT | ⟨hxa, hqb⟩
      · exact hT
      · have hq1_ne : q.1 ≠ a := fun hEq => hq (Prod.ext hEq hqb)
        have hq1_spine : q.1.1 < lbK n h := by
          rcases Relation.ReflTransGen.cases_tail hxa with hEq | ⟨z, hxz, hza⟩
          · exact absurd hEq.symm hq1_ne
          · have hz_eq : z.1 = i.1 := by
              have hp := hza.2
              unfold lbParentNat at hp
              have h1 : ¬(a.1 = 0) := by simp only [a, lbCatLeaf]; omega
              have h2 : ¬(a.1 < lbK n h) := by simp only [a, lbCatLeaf]; omega
              have h3 : a.1 < lbBaseB n h := by simp only [a, lbCatLeaf]; omega
              simp only [h1, h2, h3, ↓reduceIte] at hp
              simp only [a, lbCatLeaf] at hp
              omega
            have hle_T : ∀ {x y : Fin n}, Relation.ReflTransGen T.Adj x y → x.1 ≤ y.1 := by
              intro x y hr
              induction hr with
              | refl => exact le_refl _
              | tail _ hbc ih =>
                have hlt_bc : _ < _ := hbc.2 ▸ lbParentNat_lt hn hh_lo hh_hi 1 hbc.1
                exact le_trans ih (le_of_lt hlt_bc)
            have hlt : q.1.1 ≤ z.1 := hle_T hxz
            omega
        have hspine_end : ∀ m : ℕ, (hm : m < lbK n h) →
            Relation.ReflTransGen T.Adj ⟨m, by omega⟩ ⟨lbK n h - 1, by omega⟩ := by
          intro m
          induction d_rem : (lbK n h - 1) - m generalizing m with
          | zero =>
            intro hm
            have : (⟨m, by omega⟩ : Fin n) = ⟨lbK n h - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            exact this ▸ .refl
          | succ r' ihr =>
            intro hm
            have hadj : T.Adj ⟨m, by omega⟩ ⟨m + 1, by omega⟩ := by
              refine ⟨by dsimp; omega, ?_⟩
              unfold lbParentNat
              have h1 : ¬(m + 1 = 0) := by omega
              have h2 : m + 1 < lbK n h := by omega
              simp only [h1, h2, ↓reduceIte]; omega
            exact .head hadj (ihr (m + 1) (by omega) (by omega))
        have h1 : Relation.ReflTransGen T.Adj q.1 ⟨lbK n h - 1, by omega⟩ :=
          hspine_end q.1.1 hq1_spine
        have h2 : T.Adj ⟨lbK n h - 1, by omega⟩ ⟨lbBaseB n h, by omega⟩ := by
          refine ⟨by dsimp; omega, ?_⟩
          unfold lbParentNat
          have h1' : ¬(lbBaseB n h = 0) := by omega
          have h2' : ¬(lbBaseB n h < lbK n h) := by omega
          have h3' : ¬(lbBaseB n h < lbBaseB n h) := by omega
          have h4' : lbBaseB n h < lbBaseF n h := by omega
          have h5' : lbBaseB n h - lbBaseB n h + 1 = 1 := by omega
          simp only [h1', h2', h3', h4', h5', ↓reduceIte]
        have h3 : ∀ (w : Fin n), lbBaseB n h ≤ w.1 → w.1 < lbBaseF n h →
            Relation.ReflTransGen T.Adj ⟨lbBaseB n h, by omega⟩ w := by
          intro w
          induction hidx : w.1 - lbBaseB n h using Nat.strong_induction_on generalizing w with
          | ind d' ih =>
            intro hw1 hw2
            by_cases hd0 : d' = 0
            · have : w = ⟨lbBaseB n h, by omega⟩ := Fin.ext (by dsimp; omega)
              exact this ▸ .refl
            · have hw0 : 0 < w.1 := by omega
              have hp_lt : lbParentNat n h 1 w.1 < w.1 := lbParentNat_lt hn hh_lo hh_hi 1 hw0
              have hp_ge : lbBaseB n h ≤ lbParentNat n h 1 w.1 := by
                unfold lbParentNat
                have h1' : ¬(w.1 = 0) := by omega
                have h2' : ¬(w.1 < lbK n h) := by omega
                have h3' : ¬(w.1 < lbBaseB n h) := by omega
                have h4' : ¬(w.1 - lbBaseB n h + 1 = 1) := by omega
                simp only [h1', h2', h3', hw2, h4', ↓reduceIte]
                split_ifs with h5 h6 <;> omega
              let p : Fin n := ⟨lbParentNat n h 1 w.1, lt_trans hp_lt w.2⟩
              have hrec := ih (p.1 - lbBaseB n h) (by dsimp [p]; omega) p rfl hp_ge
                (by dsimp [p]; omega)
              exact hrec.tail ⟨hw0, rfl⟩
        rw [hqb]
        exact (h1.tail h2).trans (h3 b (by simp only [b, lbBLeaf]; omega)
          (by simp only [b, lbBLeaf]; omega))
    · intro hT
      exact Relation.ReflTransGen.mono (fun _ _ h => Or.inl h) _ _ hT
  exact pathQuery_eq_iff.mpr hreach_iff

/-- **Family 2 cardinality bound**: the distinct almost-trees `almostTreeInst ... σ 0 0` over
`σ : Equiv.Perm (Fin (lbM n))` have cardinality at least `(lbM n / 4) ^ (lbM n / 2)`. -/
private theorem family2_card_ge {n h : ℕ} [DecidableEq (Digraph (Fin n))] (hn : 64 ≤ n)
    (hh_lo : Nat.clog 2 n + 2 ≤ h) (hh_hi : h ≤ n / 4) :
    let m := lbM n
    let i₀ : Fin (lbK n h) := ⟨0, by
      obtain ⟨_, _, _, _, _, hk5, _, _, _, _⟩ := lb_params_props hn hh_lo hh_hi; omega⟩
    let j₀ : Fin m := ⟨0, by
      obtain ⟨_, hm8, _, _, _, _, _, _, _, _⟩ := lb_params_props hn hh_lo hh_hi; omega⟩
    let F₂ : Finset (Digraph (Fin n)) :=
      Finset.univ.image fun σ : Equiv.Perm (Fin m) => almostTreeInst hn hh_lo hh_hi σ i₀ j₀
    (m / 4) ^ (m / 2) ≤ F₂.card := by
  obtain ⟨hr3, hm8, hm_le, hm_gt, hr_clog, hk5, hkh, hB_eq, hF_eq, hbf⟩ :=
    lb_params_props hn hh_lo hh_hi
  intro m i₀ j₀ F₂
  have hm_even : 4 ∣ m := by
    have : m = 2 ^ lbR n := rfl
    rw [this, show lbR n = (lbR n - 2) + 2 by omega, pow_add]
    exact dvd_mul_left 4 _
  have hfiber : ∀ G ∈ F₂,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
        almostTreeInst hn hh_lo hh_hi σ i₀ j₀ = G).card ≤ 2 ^ (m / 2) := by
    intro G hG
    obtain ⟨σ₀, -, rfl⟩ := Finset.mem_image.mp hG
    let S := Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
      almostTreeInst hn hh_lo hh_hi σ i₀ j₀ = almostTreeInst hn hh_lo hh_hi σ₀ i₀ j₀
    have hdiv_eq : ∀ σ ∈ S, ∀ l : Fin m, (σ l).1 / 2 = (σ₀ l).1 / 2 := by
      intro σ hσ l
      have hEq := (Finset.mem_filter.mp hσ).2
      let p : Fin n := ⟨lbBaseB n h + (m / 2 + (σ₀ l).1 / 2 - 1), by omega⟩
      let bl := lbBLeaf hn hh_lo hh_hi l
      have hp_ne_a : p ≠ lbCatLeaf hn hh_lo hh_hi i₀ := by
        intro hEq'
        have := congrArg Fin.val hEq'
        simp only [p, lbCatLeaf] at this; omega
      have hadj0 : (almostTreeInst hn hh_lo hh_hi σ₀ i₀ j₀).Adj p bl := by
        left
        refine ⟨by simp only [bl, lbBLeaf]; omega, ?_⟩
        unfold lbParentNat
        have h1 : ¬(bl.1 = 0) := by simp only [bl, lbBLeaf]; omega
        have h2 : ¬(bl.1 < lbK n h) := by simp only [bl, lbBLeaf]; omega
        have h3 : ¬(bl.1 < lbBaseB n h) := by simp only [bl, lbBLeaf]; omega
        have h4 : bl.1 < lbBaseF n h := by simp only [bl, lbBLeaf]; omega
        have h5 : ¬(bl.1 - lbBaseB n h + 1 = 1) := by simp only [bl, lbBLeaf]; omega
        have h6 : ¬(bl.1 - lbBaseB n h + 1 < lbM n) := by simp only [bl, lbBLeaf]; omega
        have h7 : bl.1 - lbBaseB n h + 1 - lbM n < lbM n := by simp only [bl, lbBLeaf]; omega
        simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceIte, ↓reduceDIte]
        have hfin : (⟨bl.1 - lbBaseB n h + 1 - lbM n, h7⟩ : Fin (lbM n)) = l := by
          apply Fin.ext; simp only [bl, lbBLeaf]; omega
        rw [hfin]
      have hadj1 : (almostTreeInst hn hh_lo hh_hi σ i₀ j₀).Adj p bl := hEq.symm ▸ hadj0
      rcases hadj1 with ⟨_, hpar⟩ | ⟨hpa, _⟩
      · unfold lbParentNat at hpar
        have h1 : ¬(bl.1 = 0) := by simp only [bl, lbBLeaf]; omega
        have h2 : ¬(bl.1 < lbK n h) := by simp only [bl, lbBLeaf]; omega
        have h3 : ¬(bl.1 < lbBaseB n h) := by simp only [bl, lbBLeaf]; omega
        have h4 : bl.1 < lbBaseF n h := by simp only [bl, lbBLeaf]; omega
        have h5 : ¬(bl.1 - lbBaseB n h + 1 = 1) := by simp only [bl, lbBLeaf]; omega
        have h6 : ¬(bl.1 - lbBaseB n h + 1 < lbM n) := by simp only [bl, lbBLeaf]; omega
        have h7 : bl.1 - lbBaseB n h + 1 - lbM n < lbM n := by simp only [bl, lbBLeaf]; omega
        simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceIte, ↓reduceDIte] at hpar
        have hfin : (⟨bl.1 - lbBaseB n h + 1 - lbM n, h7⟩ : Fin (lbM n)) = l := by
          apply Fin.ext; simp only [bl, lbBLeaf]; omega
        rw [hfin] at hpar
        have hσ0_lt : (σ₀ l).1 < m := (σ₀ l).2
        have hσ_lt : (σ l).1 < m := (σ l).2
        simp only [p] at hpar
        omega
      · exact absurd hpa hp_ne_a
    let encode : S → (Fin (m / 2) → Bool) := fun ⟨σ, _⟩ q =>
      decide ((σ (σ₀.symm ⟨2 * q.1, by omega⟩)).1 % 2 = 1)
    have henc_inj : Function.Injective encode := by
      rintro ⟨σ₁, h₁⟩ ⟨σ₂, h₂⟩ hEq
      refine Subtype.ext (Equiv.ext fun l => ?_)
      set q : Fin (m / 2) := ⟨(σ₀ l).1 / 2, by have := (σ₀ l).2; omega⟩
      have hd1 : (σ₁ l).1 / 2 = q.1 := hdiv_eq σ₁ h₁ l
      have hd2 : (σ₂ l).1 / 2 = q.1 := hdiv_eq σ₂ h₂ l
      set l0 := σ₀.symm ⟨2 * q.1, by omega⟩
      have hbit := congrFun hEq q
      simp only [encode, decide_eq_decide] at hbit
      change (σ₁ l0).1 % 2 = 1 ↔ (σ₂ l0).1 % 2 = 1 at hbit
      have hl0_d1 : (σ₁ l0).1 / 2 = q.1 := by
        rw [hdiv_eq σ₁ h₁ l0]; simp [l0]
      have hl0_d2 : (σ₂ l0).1 / 2 = q.1 := by
        rw [hdiv_eq σ₂ h₂ l0]; simp [l0]
      by_cases hl : l = l0
      · rw [hl]; exact Fin.ext (by dsimp; omega)
      · have hne1 : (σ₁ l).1 ≠ (σ₁ l0).1 := fun h => hl (σ₁.injective (Fin.ext h))
        have hne2 : (σ₂ l).1 ≠ (σ₂ l0).1 := fun h => hl (σ₂.injective (Fin.ext h))
        exact Fin.ext (by dsimp; omega)
    calc S.card = Fintype.card S := (Fintype.card_coe _).symm
      _ ≤ Fintype.card (Fin (m / 2) → Bool) := Fintype.card_le_of_injective encode henc_inj
      _ = 2 ^ (m / 2) := by simp
  have hfact_le : Nat.factorial m ≤ F₂.card * 2 ^ (m / 2) := by
    have hcard_univ : (Finset.univ : Finset (Equiv.Perm (Fin m))).card = Nat.factorial m := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [← hcard_univ, Finset.card_eq_sum_card_fiberwise (f := fun σ =>
      almostTreeInst hn hh_lo hh_hi σ i₀ j₀) (t := F₂) (fun σ _ => Finset.mem_image_of_mem _
        (Finset.mem_univ σ))]
    calc ∑ G ∈ F₂, (Finset.univ.filter fun σ =>
            almostTreeInst hn hh_lo hh_hi σ i₀ j₀ = G).card
        ≤ ∑ _G ∈ F₂, 2 ^ (m / 2) := Finset.sum_le_sum hfiber
      _ = F₂.card * 2 ^ (m / 2) := by rw [Finset.sum_const, smul_eq_mul]
  have hpow_fact : ∀ q : ℕ, q ^ q ≤ Nat.factorial (2 * q) := by
    intro q
    have haux : ∀ j : ℕ, q ^ j * Nat.factorial q ≤ Nat.factorial (q + j) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ', mul_assoc, show q + (j + 1) = (q + j) + 1 by omega, Nat.factorial_succ]
        exact Nat.mul_le_mul (by omega) ih
    have h1 := haux q
    rw [show q + q = 2 * q by omega] at h1
    exact (Nat.le_mul_of_pos_right _ (Nat.factorial_pos q)).trans h1
  have hmul_le : (m / 4) ^ (m / 2) * 2 ^ (m / 2) ≤ F₂.card * 2 ^ (m / 2) := by
    calc (m / 4) ^ (m / 2) * 2 ^ (m / 2)
        = (m / 4 * 2) ^ (m / 2) := (Nat.mul_pow _ _ _).symm
      _ = (m / 2) ^ (m / 2) := by congr 1; omega
      _ ≤ Nat.factorial (2 * (m / 2)) := hpow_fact (m / 2)
      _ = Nat.factorial m := by congr 1; omega
      _ ≤ F₂.card * 2 ^ (m / 2) := hfact_le
  exact Nat.le_of_mul_le_mul_right hmul_le (by positivity)

/-- **Almost-Tree Lower Bound Theorem (`main.tex:915-921`)**:
there exists an explicit universal constant `c > 0` (`c = 1 / 8192`) such that for every degree
bound `d ≥ 3`, vertex count `n ≥ 64`, and height `Nat.clog 2 n + 2 ≤ h ≤ n / 4`:
1. **Randomized (Monte Carlo `Pr ≥ 3/4` and Las Vegas)**: every randomized sequential algorithm
   `alg` that learns every degree-`d` height-`h` almost-tree on `Fin n` with probability at least
   `3/4` incurs expected query cost at least `c * (n * log n + n * h)` on some degree-`d`
   height-`h` almost-tree `G` on `Fin n`.
2. **Deterministic worst-case**: every deterministic sequential algorithm `prog` that learns every
   degree-`d` height-`h` almost-tree on `Fin n` makes at least `c * (n * log n + n * h)` path
   queries on some degree-`d` height-`h` almost-tree `G` on `Fin n`. -/
theorem thm_almost_tree_lower_bound :
    ∃ c : ℝ, 0 < c ∧
      ∀ (d n h : ℕ), 3 ≤ d → 64 ≤ n → Nat.clog 2 n + 2 ≤ h → h ≤ n / 4 →
        (∀ (alg : PMF (Cslib.FreeM (PathQuery (Fin n)) (Digraph (Fin n)))),
          (∀ (r : Fin n) (G : Digraph (Fin n)),
            IsAlmostTree G r → MaxDegreeLe G d → HasHeight G h →
              (3 / 4 : ℝ) ≤ (alg.toOuterMeasure
                {prog | Cslib.FreeM.eval (pathOracle G) prog = G}).toReal) →
          ∃ (r : Fin n) (G : Digraph (Fin n)),
            IsAlmostTree G r ∧ MaxDegreeLe G d ∧ HasHeight G h ∧
            ENNReal.ofReal (c * ((n : ℝ) * Real.log (n : ℝ) + (n : ℝ) * (h : ℝ))) ≤
              expectedQueriesENN G alg) ∧
        (∀ (prog : Cslib.FreeM (PathQuery (Fin n)) (Digraph (Fin n))),
          (∀ (r : Fin n) (G : Digraph (Fin n)),
            IsAlmostTree G r → MaxDegreeLe G d → HasHeight G h →
              Cslib.FreeM.eval (pathOracle G) prog = G) →
          ∃ (r : Fin n) (G : Digraph (Fin n)),
            IsAlmostTree G r ∧ MaxDegreeLe G d ∧ HasHeight G h ∧
            c * ((n : ℝ) * Real.log (n : ℝ) + (n : ℝ) * (h : ℝ)) ≤
              (Cslib.FreeM.countQueries (pathOracle G) prog : ℝ)) := by
  classical
  refine ⟨1 / 8192, by norm_num, ?_⟩
  intro d n h hd hn hh_lo hh_hi
  obtain ⟨hr3, hm8, hm_le, hm_gt, hr_clog, hk5, hkh, hB_eq, hF_eq, hbf⟩ :=
    lb_params_props hn hh_lo hh_hi
  set m := lbM n
  set k := lbK n h
  have hrand : ∀ (alg : PMF (Cslib.FreeM (PathQuery (Fin n)) (Digraph (Fin n)))),
      (∀ (r : Fin n) (G : Digraph (Fin n)),
        IsAlmostTree G r → MaxDegreeLe G d → HasHeight G h →
          (3 / 4 : ℝ) ≤ (alg.toOuterMeasure
            {prog | Cslib.FreeM.eval (pathOracle G) prog = G}).toReal) →
      ∃ (r : Fin n) (G : Digraph (Fin n)),
        IsAlmostTree G r ∧ MaxDegreeLe G d ∧ HasHeight G h ∧
        ENNReal.ofReal ((1 / 8192 : ℝ) * ((n : ℝ) * Real.log (n : ℝ) + (n : ℝ) * (h : ℝ))) ≤
          expectedQueriesENN G alg := by
    intro alg hacc
    let i₀ : Fin k := ⟨0, by omega⟩
    let j₀ : Fin m := ⟨0, by omega⟩
    let F₂ : Finset (Digraph (Fin n)) :=
      Finset.univ.image fun σ : Equiv.Perm (Fin m) => almostTreeInst hn hh_lo hh_hi σ i₀ j₀
    have hF₂_valid : ∀ G ∈ F₂,
        IsAlmostTree G ⟨0, by omega⟩ ∧ MaxDegreeLe G d ∧ HasHeight G h := by
      intro G hG
      obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hG
      exact almostTreeInst_props hd hn hh_lo hh_hi σ i₀ j₀
    have hF₂_card : (m / 4) ^ (m / 2) ≤ F₂.card := family2_card_ge hn hh_lo hh_hi
    have hF₂_16 : 16 ≤ F₂.card := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ (m / 4) ^ (m / 2) := by
          have h1 : 2 ≤ m / 4 := by omega
          have h2 : 4 ≤ m / 2 := by omega
          calc 2 ^ 4 ≤ (m / 4) ^ 4 := Nat.pow_le_pow_left h1 4
            _ ≤ (m / 4) ^ (m / 2) := Nat.pow_le_pow_right (by omega) h2
        _ ≤ F₂.card := hF₂_card
    obtain ⟨G₂, hG₂F, hG₂_cost⟩ := yao_kraft_mc hF₂_16 alg fun G hG =>
      have ⟨hA, hD, hH⟩ := hF₂_valid G hG
      hacc ⟨0, by omega⟩ G hA hD hH
    have hm4_div : 4 ∣ m := by
      have : m = 2 ^ lbR n := rfl
      rw [this, show lbR n = (lbR n - 2) + 2 by omega, pow_add]
      exact dvd_mul_left 4 _
    have hn_le_pow7 : n ≤ (m / 4) ^ 7 := by
      by_cases hr4 : lbR n = 3
      · have hm_eq8 : m = 8 := by change 2 ^ lbR n = 8; rw [hr4]; norm_num
        have hlt128 : n < 128 := by omega
        rw [hm_eq8]; norm_num; omega
      · have hr_ge4 : 4 ≤ lbR n := by omega
        have hm16 : 16 ≤ m := by
          calc 16 = 2 ^ 4 := by norm_num
            _ ≤ 2 ^ lbR n := Nat.pow_le_pow_right (by norm_num) hr_ge4
        have hm4_4 : 4 ≤ m / 4 := by omega
        have h6 : 64 ≤ (m / 4) ^ 6 := by
          calc 64 ≤ 4 ^ 6 := by norm_num
            _ ≤ (m / 4) ^ 6 := Nat.pow_le_pow_left hm4_4 6
        calc n ≤ 16 * m := by omega
          _ = 64 * (m / 4) := by omega
          _ ≤ (m / 4) ^ 6 * (m / 4) := Nat.mul_le_mul_right _ h6
          _ = (m / 4) ^ 7 := by ring
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hnlogn_nn : 0 ≤ (n : ℝ) * Real.log (n : ℝ) := by positivity
    have hnh_nn : 0 ≤ (n : ℝ) * (h : ℝ) := by positivity
    have hG₂_nlogn : ENNReal.ofReal ((n : ℝ) * Real.log (n : ℝ) / 1024) ≤
        expectedQueriesENN G₂ alg := by
      refine (ENNReal.ofReal_le_ofReal ?_).trans hG₂_cost
      have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      have hlog2_le1 : Real.log 2 ≤ 1 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have := Real.log_le_log (by norm_num) h2e
        rwa [Real.log_exp] at this
      have hlog_n_le : Real.log (n : ℝ) ≤ 7 * Real.log ((m / 4 : ℕ) : ℝ) := by
        have h1 : (n : ℝ) ≤ (((m / 4 : ℕ) : ℝ)) ^ 7 := by exact_mod_cast hn_le_pow7
        have h2 := Real.log_le_log (by positivity) h1
        rwa [Real.log_pow, Nat.cast_ofNat] at h2
      have hF₂_ge : (((m / 4 : ℕ) : ℝ)) ^ (m / 2) ≤ (F₂.card : ℝ) := by exact_mod_cast hF₂_card
      have hlog_F₂ : ((m / 2 : ℕ) : ℝ) * Real.log ((m / 4 : ℕ) : ℝ) ≤ Real.log (F₂.card : ℝ) := by
        have h1 := Real.log_le_log (by
          have : (2 : ℝ) ≤ ((m / 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m / 4)
          positivity) hF₂_ge
        rwa [Real.log_pow] at h1
      have hlog34 : Real.log (F₂.card : ℝ) / 2 ≤ Real.log ((3 / 4 : ℝ) * (F₂.card : ℝ)) := by
        rw [Real.log_mul (by norm_num) (by positivity)]
        have hF16R : (16 : ℝ) ≤ (F₂.card : ℝ) := by exact_mod_cast hF₂_16
        have h1 : Real.log (4 / 3 : ℝ) ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
        have h2 : Real.log 4 ≤ Real.log (F₂.card : ℝ) / 2 := by
          have : (4 : ℝ) ^ 2 ≤ (F₂.card : ℝ) := by nlinarith
          have := Real.log_le_log (by norm_num) this
          rw [Real.log_pow, Nat.cast_ofNat] at this; linarith
        have hneg : Real.log (3 / 4 : ℝ) = -Real.log (4 / 3 : ℝ) := by
          rw [← Real.log_inv]; norm_num
        linarith
      have hm2_ge : (n : ℝ) / 32 ≤ ((m / 2 : ℕ) : ℝ) := by
        have : n ≤ 32 * (m / 2) := by omega
        have hR : (n : ℝ) ≤ 32 * ((m / 2 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hlogm4_nn : 0 ≤ Real.log ((m / 4 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m / 4))
      have h1 : (n : ℝ) * Real.log (n : ℝ) / 224 ≤ Real.log (F₂.card : ℝ) := by
        have hmul := mul_le_mul hm2_ge (show Real.log (n : ℝ) / 7 ≤ Real.log ((m / 4 : ℕ) : ℝ) by
          linarith) (by positivity) (by positivity)
        linarith
      have h2 : (3 / 4 : ℝ) * Real.log ((3 / 4 : ℝ) * (F₂.card : ℝ)) ≤
          (3 / 4 : ℝ) * Real.log ((3 / 4 : ℝ) * (F₂.card : ℝ)) / Real.log 2 :=
        (le_div_iff₀ hlog2_pos).mpr (mul_le_of_le_one_right (by linarith) hlog2_le1)
      linarith
    by_cases hsmall : h ≤ 2 * Nat.clog 2 n
    · refine ⟨⟨0, by omega⟩, G₂, (hF₂_valid G₂ hG₂F).1, (hF₂_valid G₂ hG₂F).2.1,
        (hF₂_valid G₂ hG₂F).2.2, (ENNReal.ofReal_le_ofReal ?_).trans hG₂_nlogn⟩
      have hclog_le : (Nat.clog 2 n : ℝ) ≤ 3 * Real.log (n : ℝ) := by
        have hcl_pos : 1 ≤ Nat.clog 2 n := by omega
        have hpow : 2 ^ (Nat.clog 2 n - 1) < n :=
          (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp (by omega)
        have hpowR : (2 : ℝ) ^ (Nat.clog 2 n - 1) < (n : ℝ) := by exact_mod_cast hpow
        have hlog := Real.log_lt_log (by positivity) hpowR
        rw [Real.log_pow] at hlog
        have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
          have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
            have h13 : (2 / 3 : ℝ) ≤ Real.exp (-(1 / 3 : ℝ)) := by
              linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]
            rw [Real.exp_neg] at h13
            have he13 : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
              have hp := Real.exp_pos (1 / 3 : ℝ)
              have hmul : (2 / 3 : ℝ) * Real.exp (1 / 3 : ℝ) ≤ 1 := by
                have := mul_le_mul_of_nonneg_right h13 (le_of_lt hp)
                rwa [inv_mul_cancel₀ (ne_of_gt hp)] at this
              linarith
            have he1 : Real.exp 1 < 4 := by
              have hpow3 : Real.exp 1 = (Real.exp (1 / 3 : ℝ)) ^ 3 := by
                rw [← Real.exp_nat_mul]; norm_num
              rw [hpow3]
              have h0 := Real.exp_pos (1 / 3 : ℝ)
              nlinarith [sq_nonneg (Real.exp (1 / 3 : ℝ))]
            have h2 : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
              rw [← Real.exp_nat_mul]; norm_num
            nlinarith [Real.exp_pos (1 / 2 : ℝ)]
          have := Real.log_lt_log (Real.exp_pos _) hexp
          rwa [Real.log_exp] at this
        have hlogn_gt : (2 : ℝ) < Real.log (n : ℝ) := by
          have : (2 : ℝ) ^ 4 < (n : ℝ) := by exact_mod_cast (by omega : 16 < n)
          have := Real.log_lt_log (by positivity) this
          rw [Real.log_pow, Nat.cast_ofNat] at this; nlinarith
        have hcast : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
          rw [Nat.cast_sub hcl_pos, Nat.cast_one]
        rw [hcast] at hlog
        nlinarith
      have hhR : (h : ℝ) ≤ 6 * Real.log (n : ℝ) := by
        have h1 : (h : ℝ) ≤ 2 * (Nat.clog 2 n : ℝ) := by exact_mod_cast hsmall
        linarith
      nlinarith
    · have h2k : h ≤ 2 * k := by omega
      let idxF : Finset (Fin k × Fin m) := Finset.univ
      let mkG : Fin k × Fin m → Digraph (Fin n) := fun p =>
        almostTreeInst hn hh_lo hh_hi 1 p.1 p.2
      let mkW : Fin k × Fin m → Fin n × Fin n := fun p =>
        (lbCatLeaf hn hh_lo hh_hi p.1, lbBLeaf hn hh_lo hh_hi p.2)
      have hmkW_inj : Function.Injective mkW := by
        rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hEq
        have h1 : lbK n h + i₁.1 = lbK n h + i₂.1 := congrArg (fun p => p.1.1) hEq
        have h2 : lbBaseB n h + (lbM n - 1) + j₁.1 = lbBaseB n h + (lbM n - 1) + j₂.1 :=
          congrArg (fun p => p.2.1) hEq
        exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      have hmkG_inj : Function.Injective mkG := by
        rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hEq
        have hadj : (mkG (i₁, j₁)).Adj (lbCatLeaf hn hh_lo hh_hi i₁)
            (lbBLeaf hn hh_lo hh_hi j₁) := Or.inr ⟨rfl, rfl⟩
        rw [hEq] at hadj
        rcases hadj with hT | ⟨hi, hj⟩
        · exact absurd hT ((lbBaseTree_not_adj_of_leaf hn hh_lo hh_hi 1).1 i₁ _)
        · exact hmkW_inj (Prod.ext hi hj)
      let F₁ : Finset (Digraph (Fin n)) := idxF.image mkG
      have hF₁_card : F₁.card = k * m := by
        rw [Finset.card_image_of_injective _ hmkG_inj, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_fin]
      have hF₁_16 : 16 ≤ F₁.card := by rw [hF₁_card]; nlinarith
      have hF₁_valid : ∀ G ∈ F₁,
          IsAlmostTree G ⟨0, by omega⟩ ∧ MaxDegreeLe G d ∧ HasHeight G h := by
        intro G hG
        obtain ⟨⟨i, j⟩, -, rfl⟩ := Finset.mem_image.mp hG
        exact almostTreeInst_props hd hn hh_lo hh_hi 1 i j
      have hdet1 : ∀ (prog : Cslib.FreeM (PathQuery (Fin n)) (Digraph (Fin n)))
          (S : Finset (Digraph (Fin n))), S ⊆ F₁ →
          (∀ G ∈ S, Cslib.FreeM.eval (pathOracle G) prog = G) →
          (S.card - 1) * S.card ≤ 2 * ∑ G ∈ F₁, Cslib.FreeM.countQueries (pathOracle G) prog := by
        intro prog S hSF hS_exact
        let I_S := idxF.filter fun p => mkG p ∈ S
        have hI_card : I_S.card = S.card := by
          have hEq : I_S.image mkG = S := by
            ext G
            simp only [I_S, Finset.mem_image, Finset.mem_filter, idxF, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨p, hp, rfl⟩; exact hp
            · intro hGS
              obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp (hSF hGS)
              exact ⟨p, hGS, rfl⟩
          rw [← hEq, Finset.card_image_of_injective _ hmkG_inj]
        have hadv := avg_countQueries_ge_of_unique_witness (lbBaseTree n h 1) I_S mkG mkW
          (fun a _ b _ h => hmkW_inj h)
          (fun p _ q hq => family1_pathQuery_agree hn hh_lo hh_hi p.1 p.2 q hq)
          prog
          (fun a ha b hb heq => by
            have ea := hS_exact (mkG a) (Finset.mem_filter.mp ha).2
            have eb := hS_exact (mkG b) (Finset.mem_filter.mp hb).2
            exact hmkG_inj (ea.symm.trans (heq.trans eb)))
        rw [hI_card] at hadv
        have hsum_le : ∑ p ∈ I_S, Cslib.FreeM.countQueries (pathOracle (mkG p)) prog ≤
            ∑ G ∈ F₁, Cslib.FreeM.countQueries (pathOracle G) prog := by
          rw [← Finset.sum_image (f := fun G => Cslib.FreeM.countQueries (pathOracle G) prog)
            (fun a _ b _ h => hmkG_inj h)]
          refine Finset.sum_le_sum_of_subset fun G hG => ?_
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hG
          exact Finset.mem_image_of_mem mkG (Finset.mem_univ p)
        omega
      obtain ⟨G₁, hG₁F, hG₁_cost⟩ := yao_quad_mc hF₁_16 alg (fun G hG =>
        have ⟨hA, hD, hH⟩ := hF₁_valid G hG
        hacc ⟨0, by omega⟩ G hA hD hH) hdet1
      have hG₁_nh : ENNReal.ofReal ((n : ℝ) * (h : ℝ) / 128) ≤ expectedQueriesENN G₁ alg := by
        refine (ENNReal.ofReal_le_ofReal ?_).trans hG₁_cost
        rw [hF₁_card]
        have hkm : n * h ≤ 32 * (k * m) := by
          calc n * h ≤ (16 * m) * (2 * k) := Nat.mul_le_mul (by omega) h2k
            _ = 32 * (k * m) := by ring
        have hkmR : (n : ℝ) * (h : ℝ) ≤ 32 * ((k * m : ℕ) : ℝ) := by exact_mod_cast hkm
        linarith
      by_cases hcmp : (n : ℝ) * (h : ℝ) / 128 ≤ (n : ℝ) * Real.log (n : ℝ) / 1024
      · refine ⟨⟨0, by omega⟩, G₂, (hF₂_valid G₂ hG₂F).1, (hF₂_valid G₂ hG₂F).2.1,
          (hF₂_valid G₂ hG₂F).2.2, (ENNReal.ofReal_le_ofReal ?_).trans hG₂_nlogn⟩
        linarith
      · refine ⟨⟨0, by omega⟩, G₁, (hF₁_valid G₁ hG₁F).1, (hF₁_valid G₁ hG₁F).2.1,
          (hF₁_valid G₁ hG₁F).2.2, (ENNReal.ofReal_le_ofReal ?_).trans hG₁_nh⟩
        linarith
  refine ⟨hrand, ?_⟩
  intro prog hdet
  obtain ⟨r, G, hA, hD, hH, hcost⟩ := hrand (PMF.pure prog) fun r G hA hD hH => by
    simp only [PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq, hdet r G hA hD hH, ↓reduceIte,
      ENNReal.toReal_one]
    norm_num
  refine ⟨r, G, hA, hD, hH, ?_⟩
  rw [expectedQueriesENN_pure] at hcost
  exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)).mp hcost

end AlmostTreeConstruction

/-! ## Section 2: Joint Non-Vacuity Witnesses for Headline Theorems -/

section NonVacuityWitnesses

/-- Non-degenerate joint witness (`|V| = 64`, `d = 3`, `h = 8`) satisfying all hypotheses of the
almost-tree upper bound (`thm_almost_tree_learning`) and lower bound
(`thm_almost_tree_lower_bound`). -/
theorem nonvacuity_almostTree :
    ∃ (G : Digraph (Fin 64)) (r : Fin 64),
      IsAlmostTree G r ∧ MaxDegreeLe G 3 ∧ HasHeight G 8 := by
  have hn : 64 ≤ (64 : ℕ) := le_refl 64
  have hlo : Nat.clog 2 64 + 2 ≤ 8 := by decide
  have hhi : 8 ≤ 64 / 4 := by decide
  have hk0 : 0 < lbK 64 8 := by decide
  have hm0 : 0 < lbM 64 := by decide
  exact ⟨almostTreeInst hn hlo hhi 1 ⟨0, hk0⟩ ⟨0, hm0⟩, ⟨0, by decide⟩,
    almostTreeInst_props (le_refl 3) hn hlo hhi 1 ⟨0, hk0⟩ ⟨0, hm0⟩⟩

/-- Non-degenerate joint witness (`butterflyDigraph 2`, `12` vertices, `4` roots, degree `≤ 4`,
exact height `2`) satisfying all hypotheses of `thm_butterfly_learning` and `thm_multitree`. -/
theorem nonvacuity_butterfly_multitree :
    ∃ (G : Digraph (ButterflyVertex 2)),
      Fintype.card (ButterflyVertex 2) = 12 ∧
      IsButterflyNetwork 2 G ∧ IsMultitree G ∧ MaxDegreeLe G 4 ∧
      HasHeight G 2 ∧ (rootSet G).card = 4 :=
  ⟨butterflyDigraph 2, by rw [card_butterflyVertex]; norm_num,
    ⟨Equiv.refl _, fun _ _ => Iff.rfl⟩,
    butterflyDigraph_isMultitree 2,
    butterflyDigraph_maxDegreeLe_four 2,
    butterflyDigraph_hasHeight 2,
    by rw [butterflyDigraph_card_roots]; norm_num⟩

/-- Non-degenerate joint witness (`Fin 64`, `d = 3`, `c = 2`) satisfying all hypotheses of
`thm_DAG_complexity` (Algorithm 5) and `exists_repairedEvenSeparator`. -/
theorem nonvacuity_rootedDAG :
    ∃ (G : Digraph (Fin 64)) (r : Fin 64),
      IsRootedDAG G r ∧ MaxDegreeLe G 3 ∧ HasBoundedPathsFromRoot G r 2 := by
  obtain ⟨G, r, hAlmost, hdeg, -⟩ := nonvacuity_almostTree
  exact ⟨G, r, hAlmost.isRootedDAG, hdeg, hAlmost.hasBoundedPathsFromRoot_two⟩

/-- Non-degenerate joint witness (`Fin 64`, `d = 3`, `h = 8`) satisfying all hypotheses of the
arborescence learning theorems (`learn_short_directed_tree`, `learn_arbitrary_directed_tree`,
`thm_alg_reduction`). -/
theorem nonvacuity_arborescence :
    ∃ (T : Digraph (Fin 64)) (r : Fin 64),
      IsArborescence T r ∧ MaxDegreeLe T 3 ∧ HeightLe T 8 := by
  obtain ⟨G, r, hAlmost, hdeg, hH⟩ := nonvacuity_almostTree
  obtain ⟨T, s, t, hT, -, hEq⟩ := hAlmost.exists_decomp
  have hle : T ≤ G := fun _ _ h => hEq ▸ Or.inl h
  have hdegT : MaxDegreeLe T 3 := fun v => by
    have h1 := hdeg v
    have h2 : inDegree T v ≤ inDegree G v :=
      Finset.card_le_card fun u hu => mem_parents.mpr (hle (mem_parents.mp hu))
    have h3 : outDegree T v ≤ outDegree G v :=
      Finset.card_le_card fun w hw => mem_children.mpr (hle (mem_children.mp hw))
    omega
  have hHT : HeightLe T 8 := fun u v p hp =>
    hH.1 u v p ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.imp fun _ _ h => hle h⟩
  exact ⟨T, r, hT, hdegT, hHT⟩

end NonVacuityWitnesses

end Papers.arxiv_2208_04216
