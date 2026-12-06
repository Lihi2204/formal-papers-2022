module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuke Liao,
   "A recursive coloring function without $\Pi_3^0$ solution for Hindman's theorem",
   arXiv:2206.06859v1 (mypaper_test.tex), https://arxiv.org/abs/2206.06859.
   Original paper copyright (c) 2022 Yuke Liao, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by or affiliation
   with the original author or copyright holder is implied.
   See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Computability.RecursiveIn
public import Mathlib.Data.Nat.ModEq
public import Papers.arxiv_2206_06859.Defs
public import Papers.arxiv_2206_06859.RequestTree

import Mathlib.Computability.Primrec.List
import TauCeti.Computability.Primrec.Bitwise
import TauCeti.Computability.RecursiveIn

/-!
# Signed Request-Tree Path Potentials and Computable Tree Colorings

This module constructs the recursive signed path potential modulo `r` on the request trees of
`RequestTree`, defines the total `treeColoringNat` and `Fin r`-valued `treeColoring` operators,
verifies uniqueness on each dyadic block `bitBlock s` and graph-distance parity agreement at
`r = 2`, and proves uniform parameterized `ComputableIn` and `Computable₂` closure via finite
dyadic block tables (`arXiv:2206.06859v1`, Lemmas 2.3 and 3.1), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2206_06859.intervalPot`,
  `Papers.arxiv_2206_06859.intervalPot_step`,
  `Papers.arxiv_2206_06859.intervalPot_congr`: recursive signed path potential modulo `r` on
  dyadic intervals, its `+ 1 mod r` step law, and local request agreement.
- `Papers.arxiv_2206_06859.treeColoringNat`,
  `Papers.arxiv_2206_06859.treeColoring`,
  `Papers.arxiv_2206_06859.treeColoring_step`,
  `Papers.arxiv_2206_06859.treeColoring_two_ne`,
  `Papers.arxiv_2206_06859.treeColoring_block_unique`,
  `Papers.arxiv_2206_06859.val_treeColoring_two_eq_dist_mod`: total coloring operators on
  `bitBlock s`, block uniqueness, and distance-parity agreement at `r = 2`.
- `Papers.arxiv_2206_06859.computableIn_treeColoringNat`,
  `Papers.arxiv_2206_06859.computableIn_treeColoringNat_param`,
  `Papers.arxiv_2206_06859.computable₂_treeColoringNat`,
  `Papers.arxiv_2206_06859.computableIn_treeColoring`,
  `Papers.arxiv_2206_06859.computable_treeColoring`: uniform oracle and total computability
  of `treeColoringNat` and `treeColoring`.

## Source correspondence

- Lemma 2.3 (`\label{lem:main0}`, `mypaper_test.tex:266–272`, `arXiv:2206.06859v1`):
  `val_treeColoring_two_eq_dist_mod`, `treeColoring_two_ne`, `computableIn_treeColoring`.
- Lemma 3.1 (`\label{lem_main}`, `mypaper_test.tex:426–441`, `arXiv:2206.06859v1`):
  `intervalPot`, `treeColoringNat`, `treeColoring`, `treeColoring_step`,
  `treeColoring_block_unique`, `computableIn_treeColoringNat`, `computable₂_treeColoringNat`,
  `computable_treeColoring`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_06859

private theorem two_pow_succ_eq_add (n : ℕ) : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
  ring

/-! ### Recursive signed path potential and total coloring operators -/

/-- Recursive signed path potential modulo `r` on the dyadic interval `[base, base + 2 ^ m)`,
normalized to `0` at `base`. -/
def intervalPot (r : ℕ) (R : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, base, u =>
    if u < base + 2 ^ n then
      intervalPot r R n base u
    else
      (1 + r + intervalPot r R n (base + 2 ^ n) u -
        intervalPot r R n (base + 2 ^ n) (base + R n base) % r) % r

/-- Height-`0` unfolding lemma for `intervalPot`. -/
@[simp]
theorem intervalPot_zero (r : ℕ) (R : ℕ → ℕ → ℕ) (base u : ℕ) :
    intervalPot r R 0 base u = 0 := by
  rfl

/-- Successor-height unfolding lemma for `intervalPot`. -/
@[simp]
theorem intervalPot_succ (r : ℕ) (R : ℕ → ℕ → ℕ) (n base u : ℕ) :
    intervalPot r R (n + 1) base u =
      if u < base + 2 ^ n then
        intervalPot r R n base u
      else
        (1 + r + intervalPot r R n (base + 2 ^ n) u -
          intervalPot r R n (base + 2 ^ n) (base + R n base) % r) % r := by
  rfl

/-- For `0 < r`, `intervalPot r R m base u` always lies strictly below `r`. -/
theorem intervalPot_lt {r : ℕ} (hr : 0 < r) (R : ℕ → ℕ → ℕ) (m base u : ℕ) :
    intervalPot r R m base u < r := by
  induction m generalizing base u with
  | zero => exact hr
  | succ n ih =>
    rw [intervalPot_succ]
    split_ifs
    · exact ih base u
    · exact Nat.mod_lt _ hr

/-- For `u ≤ base`, `intervalPot r R m base u` evaluates to `0`. -/
theorem intervalPot_eq_zero_of_le (r : ℕ) (R : ℕ → ℕ → ℕ) (m : ℕ) {base u : ℕ} (hu : u ≤ base) :
    intervalPot r R m base u = 0 := by
  induction m generalizing base u with
  | zero => rfl
  | succ n ih =>
    have hlt : u < base + 2 ^ n := Nat.lt_of_le_of_lt hu (Nat.lt_add_of_pos_right (by positivity))
    simp only [intervalPot_succ, hlt, ↓reduceIte]
    exact ih hu

/-- Normalization of `intervalPot` at the interval base `base`. -/
@[simp]
theorem intervalPot_base (r : ℕ) (R : ℕ → ℕ → ℕ) (m base : ℕ) :
    intervalPot r R m base base = 0 :=
  intervalPot_eq_zero_of_le r R m le_rfl

/-- Local request agreement for `intervalPot`: if `R₁` and `R₂` agree on all bit indices `k < m`
and starting vertices `u < 2 ^ (s + 1)`, then they induce the same potential on every dyadic
interval `[base, base + 2 ^ m)` contained in `[0, 2 ^ (s + 1))`. -/
theorem intervalPot_congr (r : ℕ) {R₁ R₂ : ℕ → ℕ → ℕ} {s : ℕ} :
    ∀ {m base x : ℕ}, base + 2 ^ m ≤ 2 ^ (s + 1) →
      (∀ k u, k < m → u < 2 ^ (s + 1) → R₁ k u = R₂ k u) →
      intervalPot r R₁ m base x = intervalPot r R₂ m base x
  | 0, _, _, _, _ => rfl
  | n + 1, base, x, hbound, hagree => by
    have hpow := two_pow_succ_eq_add n
    have hb_lt : base < 2 ^ (s + 1) := by
      have hpos_np1 : 0 < 2 ^ (n + 1) := by positivity
      omega
    have hR_eq : R₁ n base = R₂ n base := hagree n base (Nat.lt_succ_self n) hb_lt
    have h1 := intervalPot_congr r (s := s) (m := n) (base := base) (x := x)
      (by omega) (fun k u hk hu ↦ hagree k u (Nat.lt_succ_of_lt hk) hu)
    have h2 := intervalPot_congr r (s := s) (m := n) (base := base + 2 ^ n) (x := x)
      (by omega) (fun k u hk hu ↦ hagree k u (Nat.lt_succ_of_lt hk) hu)
    have h3 := intervalPot_congr r (s := s) (m := n) (base := base + 2 ^ n) (x := base + R₂ n base)
      (by omega) (fun k u hk hu ↦ hagree k u (Nat.lt_succ_of_lt hk) hu)
    simp only [intervalPot_succ, hR_eq, h1, h2, h3]

/-- Step invariance of `intervalPot`: for `0 < r`, `2 ^ m ∣ base`, `u ∈ [base, base + 2 ^ m)`,
`k < m`, and `k < lam u`, stepping to `u + R k u` increments `intervalPot` by `1` modulo `r`. -/
theorem intervalPot_step {r : ℕ} (hr : 0 < r) {R : ℕ → ℕ → ℕ}
    (hR : ∀ k w, R k w ∈ bitBlock k) :
    ∀ {m base u k : ℕ}, 2 ^ m ∣ base → u ∈ Finset.Ico base (base + 2 ^ m) →
      k < m → k < lam u →
      intervalPot r R m base (u + R k u) = (intervalPot r R m base u + 1) % r
  | 0, _, _, _, _, _, hkm, _ => absurd hkm (Nat.not_lt_zero _)
  | n + 1, base, u, k, hdvd, hu, hkm, hku => by
    have hu_Ico := Finset.mem_Ico.1 hu
    have hpow2 := two_pow_succ_eq_add n
    have hdvd_n : 2 ^ n ∣ base := dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ n)) hdvd
    by_cases hlt : u < base + 2 ^ n
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hkm with hkn | hkeq
      · have hu₀ : u ∈ Finset.Ico base (base + 2 ^ n) := Finset.mem_Ico.2 ⟨hu_Ico.1, hlt⟩
        have hnext_lt : u + R k u < base + 2 ^ n :=
          (Finset.mem_Ico.1 (add_mem_Ico_of_lt_lam hR hdvd_n hu₀ hkn hku)).2
        simp only [intervalPot_succ, hnext_lt, hlt, ↓reduceIte]
        exact intervalPot_step hr hR hdvd_n hu₀ hkn hku
      · have hu_eq : u = base :=
          eq_base_of_dvd_mem_Ico hdvd (hkeq ▸ two_pow_succ_dvd_of_lt_lam hku) hu
        rw [hu_eq, hkeq]
        have hlt_base : base < base + 2 ^ n := Nat.lt_add_of_pos_right (by positivity)
        have hR_Ico := mem_bitBlock_iff_Ico.1 (hR n base)
        have hnot_lt : ¬ base + R n base < base + 2 ^ n := by omega
        simp only [intervalPot_succ, hnot_lt, hlt_base, ↓reduceIte, intervalPot_base, zero_add]
        set p := intervalPot r R n (base + 2 ^ n) (base + R n base)
        have hp : p % r = p := Nat.mod_eq_of_lt (intervalPot_lt hr R n (base + 2 ^ n) _)
        have hsub : 1 + r + p - p = 1 + r := by omega
        rw [hp, hsub, Nat.add_mod_right]
    · have hkn : k < n := by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hkm with hkn | hkeq
        · exact hkn
        · have hu_eq : u = base :=
            eq_base_of_dvd_mem_Ico hdvd (hkeq ▸ two_pow_succ_dvd_of_lt_lam hku) hu
          have : 0 < 2 ^ n := by positivity
          omega
      have hdvd₁ : 2 ^ n ∣ base + 2 ^ n := Nat.dvd_add hdvd_n (dvd_refl _)
      have hu₁ : u ∈ Finset.Ico (base + 2 ^ n) (base + 2 ^ n + 2 ^ n) :=
        Finset.mem_Ico.2 ⟨by omega, by omega⟩
      have hnext₁ := Finset.mem_Ico.1 (add_mem_Ico_of_lt_lam hR hdvd₁ hu₁ hkn hku)
      have hnext_not_lt : ¬ u + R k u < base + 2 ^ n := by omega
      simp only [intervalPot_succ, hnext_not_lt, hlt, ↓reduceIte]
      rw [intervalPot_step hr hR hdvd₁ hu₁ hkn hku]
      set pu := intervalPot r R n (base + 2 ^ n) u
      set c := intervalPot r R n (base + 2 ^ n) (base + R n base) % r
      have hc : c < r := Nat.mod_lt _ hr
      have h1 : 1 + r + (pu + 1) % r - c = (pu + 1) % r + (1 + r - c) := by omega
      have h2 : 1 + r + pu - c = pu + (1 + r - c) := by omega
      rw [h1, h2, Nat.mod_add_mod]
      calc
        (pu + 1 + (1 + r - c)) % r = (pu + (1 + r - c) + 1) % r := by ring_nf
        _ = ((pu + (1 + r - c)) % r + 1) % r := (Nat.mod_add_mod _ _ _).symm

/-- Total natural-number tree coloring operator on `ℕ`, assigning `0` when `w = 0` or `r = 0` and
otherwise evaluating `intervalPot r R (mu w) (2 ^ mu w) w` on the dyadic block `bitBlock (mu w)`. -/
def treeColoringNat (r : ℕ) (R : ℕ → ℕ → ℕ) (w : ℕ) : ℕ :=
  if w = 0 ∨ r = 0 then 0 else intervalPot r R (mu w) (2 ^ mu w) w

/-- Unfolding identity for `treeColoringNat`. -/
theorem treeColoringNat_def (r : ℕ) (R : ℕ → ℕ → ℕ) :
    treeColoringNat r R =
      fun w ↦ if w = 0 ∨ r = 0 then 0 else intervalPot r R (mu w) (2 ^ mu w) w := by
  rfl

/-- Pointwise unfolding lemma for `treeColoringNat`. -/
theorem treeColoringNat_apply (r : ℕ) (R : ℕ → ℕ → ℕ) (w : ℕ) :
    treeColoringNat r R w =
      if w = 0 ∨ r = 0 then 0 else intervalPot r R (mu w) (2 ^ mu w) w := by
  rfl

/-- `treeColoringNat` takes value `0` at `w = 0`. -/
@[simp]
theorem treeColoringNat_zero_right (r : ℕ) (R : ℕ → ℕ → ℕ) :
    treeColoringNat r R 0 = 0 := by
  simp [treeColoringNat_apply]

/-- `treeColoringNat` takes value `0` when `r = 0`. -/
@[simp]
theorem treeColoringNat_zero_left (R : ℕ → ℕ → ℕ) (w : ℕ) :
    treeColoringNat 0 R w = 0 := by
  simp [treeColoringNat_apply]

/-- At each dyadic block root `2 ^ s`, `treeColoringNat r R (2 ^ s) = 0`. -/
@[simp]
theorem treeColoringNat_two_pow (r : ℕ) (R : ℕ → ℕ → ℕ) (s : ℕ) :
    treeColoringNat r R (2 ^ s) = 0 := by
  rw [treeColoringNat_apply]
  split_ifs
  · rfl
  · rw [mu_two_pow, intervalPot_base]

/-- For `0 < r`, every output of `treeColoringNat r R` is strictly less than `r`. -/
theorem treeColoringNat_lt {r : ℕ} (hr : 0 < r) (R : ℕ → ℕ → ℕ) (w : ℕ) :
    treeColoringNat r R w < r := by
  rw [treeColoringNat_apply]
  split_ifs
  · exact hr
  · exact intervalPot_lt hr R (mu w) (2 ^ mu w) w

/-- Step formula for `treeColoringNat` for any `0 < r`. -/
theorem treeColoringNat_step_of_pos {r : ℕ} (hr : 0 < r) {R : ℕ → ℕ → ℕ}
    (hR : ∀ n w, R n w ∈ bitBlock n) {n w : ℕ} (hn : n < lam w) :
    treeColoringNat r R (w + R n w) = (treeColoringNat r R w + 1) % r := by
  have hw_pos : 0 < w := pos_of_lt_lam hn
  let s := mu w
  have hpow2 := two_pow_succ_eq_add s
  have hns : n < s := lt_of_lt_of_le hn (lam_le_mu hw_pos)
  have hw_lt : w < 2 ^ (s + 1) := lt_two_pow_mu_succ w
  have hw_Ico : w ∈ Finset.Ico (2 ^ s) (2 ^ s + 2 ^ s) :=
    Finset.mem_Ico.2 ⟨two_pow_mu_le hw_pos, by omega⟩
  have hnext_Ico := Finset.mem_Ico.1 (add_mem_Ico_of_lt_lam hR (dvd_refl (2 ^ s)) hw_Ico hns hn)
  have hnext_mem : w + R n w ∈ bitBlock s :=
    mem_bitBlock_iff_Ico.2 ⟨hnext_Ico.1, by omega⟩
  obtain ⟨hnext_pos, hmu_next⟩ := mem_bitBlock_iff.1 hnext_mem
  have hc1 : ¬ (w + R n w = 0 ∨ r = 0) := by omega
  have hc2 : ¬ (w = 0 ∨ r = 0) := by omega
  simp only [treeColoringNat_apply, hc1, hc2, ↓reduceIte, hmu_next]
  exact intervalPot_step hr hR (dvd_refl (2 ^ s)) hw_Ico hns hn

/-- Step formula for `treeColoringNat` when `1 < r`: for `n < lam w`, `treeColoringNat` at
`w + R n w` increments `treeColoringNat r R w` by `1` modulo `r`. -/
theorem treeColoringNat_step {r : ℕ} (hr : 1 < r) {R : ℕ → ℕ → ℕ}
    (hR : ∀ n w, R n w ∈ bitBlock n) {n w : ℕ} (hn : n < lam w) :
    treeColoringNat r R (w + R n w) = (treeColoringNat r R w + 1) % r :=
  treeColoringNat_step_of_pos (lt_trans Nat.zero_lt_one hr) hR hn

/-- Total `Fin r`-valued tree coloring operator for `NeZero r`. -/
def treeColoring (r : ℕ) [NeZero r] (R : ℕ → ℕ → ℕ) (w : ℕ) : Fin r :=
  ⟨treeColoringNat r R w, treeColoringNat_lt (NeZero.pos r) R w⟩

/-- Unfolding identity for `treeColoring`. -/
theorem treeColoring_def (r : ℕ) [NeZero r] (R : ℕ → ℕ → ℕ) :
    treeColoring r R =
      fun w ↦ ⟨treeColoringNat r R w, treeColoringNat_lt (NeZero.pos r) R w⟩ := by
  rfl

/-- Underlying natural-number value of `treeColoring r R w`. -/
@[simp]
theorem val_treeColoring (r : ℕ) [NeZero r] (R : ℕ → ℕ → ℕ) (w : ℕ) :
    (treeColoring r R w).1 = treeColoringNat r R w := by
  rfl

/-- At each dyadic block root `2 ^ s`, `treeColoring r R (2 ^ s) = 0`. -/
@[simp]
theorem treeColoring_two_pow (r : ℕ) [NeZero r] (R : ℕ → ℕ → ℕ) (s : ℕ) :
    treeColoring r R (2 ^ s) = 0 := by
  ext
  simp

/-- Step identity for `treeColoring`: when `1 < r` and `n < lam w`, the color of `w + R n w`
equals `(c(w) + 1) % r`. -/
theorem treeColoring_step {r : ℕ} (hr : 1 < r) [NeZero r] {R : ℕ → ℕ → ℕ}
    (hR : ∀ n w, R n w ∈ bitBlock n) {n w : ℕ} (hn : n < lam w) :
    (treeColoring r R (w + R n w)).1 = ((treeColoring r R w).1 + 1) % r :=
  treeColoringNat_step hr hR hn

/-- Modular congruence form of `treeColoring_step`. -/
theorem treeColoring_modEq_step {r : ℕ} (hr : 1 < r) [NeZero r] {R : ℕ → ℕ → ℕ}
    (hR : ∀ n w, R n w ∈ bitBlock n) {n w : ℕ} (hn : n < lam w) :
    (treeColoring r R (w + R n w)).1 ≡ (treeColoring r R w).1 + 1 [MOD r] := by
  rw [Nat.ModEq, treeColoring_step hr hR hn, Nat.mod_mod]

/-- Two-color separation for `treeColoring 2 R`: whenever `n < lam w`, `w` and `w + R n w` receive
distinct colors in `Fin 2`. -/
theorem treeColoring_two_ne {R : ℕ → ℕ → ℕ} (hR : ∀ n w, R n w ∈ bitBlock n)
    {n w : ℕ} (hn : n < lam w) :
    treeColoring 2 R w ≠ treeColoring 2 R (w + R n w) := by
  intro heq
  have hval : (treeColoring 2 R (w + R n w)).1 = (treeColoring 2 R w).1 :=
    congrArg Fin.val heq.symm
  rw [treeColoring_step Nat.one_lt_two hR hn] at hval
  have hlt := (treeColoring 2 R w).2
  omega

/-- On each dyadic block `bitBlock s`, `treeColoring r R` is the unique `Fin r`-coloring normalized
by `f ⟨2 ^ s, _⟩ = 0` that advances by `+ 1 mod r` along every valid request edge. -/
theorem treeColoring_block_unique {r : ℕ} [NeZero r] {R : ℕ → ℕ → ℕ}
    (hR : ∀ n w, R n w ∈ bitBlock n) (s : ℕ) (f : bitBlock s → Fin r)
    (hroot : f ⟨2 ^ s, two_pow_mem_bitBlock s⟩ = 0)
    (hstep : ∀ (u : bitBlock s) (n : ℕ), n < lam u.1 →
      ∀ (hu' : u.1 + R n u.1 ∈ bitBlock s),
      (f ⟨u.1 + R n u.1, hu'⟩).1 = ((f u).1 + 1) % r) :
    ∀ u : bitBlock s, f u = treeColoring r R u.1 := by
  have hr : 0 < r := NeZero.pos r
  have hadj_eq : ∀ {x y : bitBlock s}, (requestBlockGraph R s).Adj x y →
      (f x = treeColoring r R x.1 → f y = treeColoring r R y.1) := by
    intro x y hxy hfx
    rcases (requestBlockGraph_adj_of_mem_bitBlock hR).1 hxy with ⟨n, hn, hy⟩ | ⟨n, hn, hx⟩
    · have hy_mem : x.1 + R n x.1 ∈ bitBlock s := hy ▸ y.2
      rw [show y = ⟨x.1 + R n x.1, hy_mem⟩ from Subtype.ext hy]
      ext
      rw [hstep x n hn hy_mem, hfx, val_treeColoring, val_treeColoring,
        treeColoringNat_step_of_pos hr hR hn]
    · have hx_mem : y.1 + R n y.1 ∈ bitBlock s := hx ▸ x.2
      have h1 : (f x).1 = ((f y).1 + 1) % r := by
        rw [show x = ⟨y.1 + R n y.1, hx_mem⟩ from Subtype.ext hx, hstep y n hn hx_mem]
      have h2 : (treeColoring r R x.1).1 = ((treeColoring r R y.1).1 + 1) % r := by
        rw [hx, val_treeColoring, val_treeColoring, treeColoringNat_step_of_pos hr hR hn]
      have h3 : ((f y).1 + 1) % r = ((treeColoring r R y.1).1 + 1) % r := by
        rw [← h1, ← h2, hfx]
      ext
      have hfy_lt := (f y).2
      have hcy_lt := (treeColoring r R y.1).2
      have hmod1 : ((f y).1 + 1) % r = if (f y).1 + 1 = r then 0 else (f y).1 + 1 := by
        split_ifs with h
        · rw [h, Nat.mod_self]
        · exact Nat.mod_eq_of_lt (by omega)
      have hmod2 : ((treeColoring r R y.1).1 + 1) % r =
          if (treeColoring r R y.1).1 + 1 = r then 0 else (treeColoring r R y.1).1 + 1 := by
        split_ifs with h
        · rw [h, Nat.mod_self]
        · exact Nat.mod_eq_of_lt (by omega)
      rw [hmod1, hmod2] at h3
      split_ifs at h3 <;> omega
  intro u
  let root : bitBlock s := ⟨2 ^ s, two_pow_mem_bitBlock s⟩
  obtain ⟨w⟩ := (requestBlockGraph_isTree hR s).connected root u
  have hwalk : ∀ {a b : bitBlock s} (p : (requestBlockGraph R s).Walk a b),
      f a = treeColoring r R a.1 → f b = treeColoring r R b.1 := by
    intro a b p
    induction p with
    | nil => exact id
    | cons hadj _ ih => exact fun ha ↦ ih (hadj_eq hadj ha)
  exact hwalk w (by rw [hroot, treeColoring_two_pow])

/-- For `r = 2`, `treeColoring 2 R` on `bitBlock s` coincides with the parity of the unique-path
distance from the block root `2 ^ s` in the tree `requestBlockGraph R s`. -/
theorem val_treeColoring_two_eq_dist_mod {R : ℕ → ℕ → ℕ} (hR : ∀ n w, R n w ∈ bitBlock n)
    {s w : ℕ} (hw : w ∈ bitBlock s) :
    (treeColoring 2 R w).1 =
      (requestBlockGraph R s).dist ⟨2 ^ s, two_pow_mem_bitBlock s⟩ ⟨w, hw⟩ % 2 := by
  let T := requestBlockGraph R s
  have hT := requestBlockGraph_isTree hR s
  let root : bitBlock s := ⟨2 ^ s, two_pow_mem_bitBlock s⟩
  let g : bitBlock s → Fin 2 := fun u ↦ ⟨T.dist root u % 2, Nat.mod_lt _ Nat.zero_lt_two⟩
  have hroot : g root = 0 := by ext; simp [g, root]
  have hstep : ∀ (u : bitBlock s) (n : ℕ), n < lam u.1 →
      ∀ (hu' : u.1 + R n u.1 ∈ bitBlock s),
      (g ⟨u.1 + R n u.1, hu'⟩).1 = ((g u).1 + 1) % 2 := by
    intro u n hn hu'
    have hadj : T.Adj u ⟨u.1 + R n u.1, hu'⟩ :=
      (requestBlockGraph_adj_of_mem_bitBlock hR).2 (Or.inl ⟨n, hn, rfl⟩)
    have hdist := hT.dist_eq_dist_add_one_of_adj root hadj
    change T.dist root ⟨u.1 + R n u.1, hu'⟩ % 2 = (T.dist root u % 2 + 1) % 2
    rcases hdist with h1 | h2
    · have : T.dist root u = T.dist root ⟨u.1 + R n u.1, hu'⟩ + 1 := h1
      omega
    · have : T.dist root ⟨u.1 + R n u.1, hu'⟩ = T.dist root u + 1 := h2
      omega
  exact (congrArg Fin.val (treeColoring_block_unique hR s g hroot hstep ⟨w, hw⟩)).symm

/-! ### Finite block-table equivalence and uniform oracle computability -/

private theorem intervalPot_clamp_right (r : ℕ) (R : ℕ → ℕ → ℕ) :
    ∀ (m base u : ℕ), base + 2 ^ m - 1 ≤ u →
      intervalPot r R m base u = intervalPot r R m base (base + 2 ^ m - 1)
  | 0, _, _, _ => rfl
  | n + 1, base, u, hu => by
    have hpow : 0 < 2 ^ n := by positivity
    have hpow2 := two_pow_succ_eq_add n
    have hnot1 : ¬ u < base + 2 ^ n := by omega
    have hnot2 : ¬ base + 2 ^ (n + 1) - 1 < base + 2 ^ n := by omega
    simp only [intervalPot_succ, hnot1, hnot2, ↓reduceIte]
    rw [intervalPot_clamp_right r R n (base + 2 ^ n) u (by omega),
      show base + 2 ^ n + 2 ^ n - 1 = base + 2 ^ (n + 1) - 1 by omega]

private theorem intervalPot_clamp (r : ℕ) (R : ℕ → ℕ → ℕ) (m base v : ℕ) :
    intervalPot r R m base v =
      intervalPot r R m base (min (max v base) (base + 2 ^ m - 1)) := by
  have hpow : 0 < 2 ^ m := by positivity
  by_cases hv1 : v ≤ base
  · rw [show min (max v base) (base + 2 ^ m - 1) = base by omega,
      intervalPot_eq_zero_of_le r R m hv1, intervalPot_base]
  · by_cases hv2 : v ≤ base + 2 ^ m - 1
    · rw [show min (max v base) (base + 2 ^ m - 1) = v by omega]
    · rw [show min (max v base) (base + 2 ^ m - 1) = base + 2 ^ m - 1 by omega]
      exact intervalPot_clamp_right r R m base v (by omega)

private def stepCell (r n : ℕ) (tab : List ℕ) (idx reqVal : ℕ) : ℕ :=
  let b₁ := 2 ^ (n + 1) * (idx / 2 ^ (n + 1))
  if idx < b₁ + 2 ^ n then
    tab.getD idx 0
  else
    let targetIdx := min (max (b₁ + reqVal) (b₁ + 2 ^ n)) (b₁ + 2 ^ (n + 1) - 1)
    (1 + r + tab.getD idx 0 - tab.getD targetIdx 0 % r) % r

private def potTable (r : ℕ) (R : ℕ → ℕ → ℕ) (s : ℕ) : ℕ → List ℕ
  | 0 => (List.range (2 ^ s)).map (fun _ ↦ 0)
  | n + 1 =>
    let tab := potTable r R s n
    (List.range (2 ^ s)).map fun idx ↦
      stepCell r n tab idx (R n (2 ^ s + 2 ^ (n + 1) * (idx / 2 ^ (n + 1))))

private theorem div_two_pow_eq {n t c : ℕ} (hlo : 2 ^ n * c ≤ t) (hhi : t < 2 ^ n * (c + 1)) :
    t / 2 ^ n = c := by
  have hpos : 0 < 2 ^ n := by positivity
  refine le_antisymm ?_ ?_
  · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hpos).2 (by rw [mul_comm]; exact hhi))
  · exact (Nat.le_div_iff_mul_le hpos).2 (by rw [mul_comm]; exact hlo)

private theorem mul_div_two_pow_left {n idx : ℕ}
    (h : idx < 2 ^ (n + 1) * (idx / 2 ^ (n + 1)) + 2 ^ n) :
    2 ^ n * (idx / 2 ^ n) = 2 ^ (n + 1) * (idx / 2 ^ (n + 1)) := by
  set q := idx / 2 ^ (n + 1)
  have hle : 2 ^ (n + 1) * q ≤ idx := Nat.mul_div_le idx (2 ^ (n + 1))
  have heq1 : 2 ^ n * (2 * q) = 2 ^ (n + 1) * q := by ring
  have heq2 : 2 ^ n * (2 * q + 1) = 2 ^ (n + 1) * q + 2 ^ n := by ring
  rw [div_two_pow_eq (c := 2 * q) (by omega) (by omega), heq1]

private theorem mul_div_two_pow_right {n b₁ t : ℕ}
    (hlo : b₁ + 2 ^ n ≤ t) (hhi : t < b₁ + 2 ^ (n + 1)) (hb₁ : 2 ^ (n + 1) ∣ b₁) :
    2 ^ n * (t / 2 ^ n) = b₁ + 2 ^ n := by
  obtain ⟨q, rfl⟩ := hb₁
  have heq1 : 2 ^ n * (2 * q + 1) = 2 ^ (n + 1) * q + 2 ^ n := by ring
  have heq2 : 2 ^ n * (2 * q + 1 + 1) = 2 ^ (n + 1) * q + 2 ^ (n + 1) := by ring
  rw [div_two_pow_eq (c := 2 * q + 1) (by omega) (by omega), heq1]

private theorem potTable_getD_eq_intervalPot (r : ℕ) (R : ℕ → ℕ → ℕ) (s : ℕ) :
    ∀ {m : ℕ}, m ≤ s → ∀ {idx : ℕ}, idx < 2 ^ s →
      (potTable r R s m).getD idx 0 =
        intervalPot r R m (2 ^ s + 2 ^ m * (idx / 2 ^ m)) (2 ^ s + idx)
  | 0, _, idx, hidx => by
    simp [potTable, List.getD_eq_getElem?_getD, hidx]
  | n + 1, hm, idx, hidx => by
    have hns : n ≤ s := Nat.le_of_succ_le hm
    have hpow2 := two_pow_succ_eq_add n
    have hpow_pos : 0 < 2 ^ n := by positivity
    have hget : (potTable r R s (n + 1)).getD idx 0 =
        stepCell r n (potTable r R s n) idx
          (R n (2 ^ s + 2 ^ (n + 1) * (idx / 2 ^ (n + 1)))) := by
      simp [potTable, List.getD_eq_getElem?_getD, hidx]
    rw [hget]
    unfold stepCell
    set b₁ := 2 ^ (n + 1) * (idx / 2 ^ (n + 1))
    have hb₁_le : b₁ + 2 ^ (n + 1) ≤ 2 ^ s := by
      obtain ⟨k, hk⟩ : 2 ^ (n + 1) ∣ 2 ^ s := Nat.pow_dvd_pow 2 hm
      have hdiv_lt : idx / 2 ^ (n + 1) < k :=
        (Nat.div_lt_iff_lt_mul (by positivity)).2 (by rw [mul_comm, ← hk]; exact hidx)
      calc
        b₁ + 2 ^ (n + 1) = 2 ^ (n + 1) * (idx / 2 ^ (n + 1) + 1) := by ring
        _ ≤ 2 ^ (n + 1) * k := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hdiv_lt)
        _ = 2 ^ s := hk.symm
    have hidx_b₁ : idx < b₁ + 2 ^ (n + 1) := by
      have hmod := Nat.mod_lt idx (by positivity : 0 < 2 ^ (n + 1))
      have hdiv_mod := Nat.div_add_mod idx (2 ^ (n + 1))
      omega
    by_cases hlt : idx < b₁ + 2 ^ n
    · have hlt' : 2 ^ s + idx < 2 ^ s + b₁ + 2 ^ n := by omega
      simp only [hlt, hlt', ↓reduceIte, intervalPot_succ]
      rw [potTable_getD_eq_intervalPot r R s hns hidx, mul_div_two_pow_left hlt]
    · have hlt' : ¬ 2 ^ s + idx < 2 ^ s + b₁ + 2 ^ n := by omega
      simp only [hlt, hlt', ↓reduceIte, intervalPot_succ]
      have h1 : (potTable r R s n).getD idx 0 =
          intervalPot r R n (2 ^ s + b₁ + 2 ^ n) (2 ^ s + idx) := by
        rw [potTable_getD_eq_intervalPot r R s hns hidx,
          mul_div_two_pow_right (by omega) hidx_b₁ ⟨idx / 2 ^ (n + 1), rfl⟩, add_assoc]
      set reqVal := R n (2 ^ s + b₁)
      set targetIdx := min (max (b₁ + reqVal) (b₁ + 2 ^ n)) (b₁ + 2 ^ (n + 1) - 1)
      have ht_lo : b₁ + 2 ^ n ≤ targetIdx := by omega
      have ht_hi : targetIdx < b₁ + 2 ^ (n + 1) := by omega
      have ht_lt : targetIdx < 2 ^ s := lt_of_lt_of_le ht_hi hb₁_le
      have h2 : (potTable r R s n).getD targetIdx 0 =
          intervalPot r R n (2 ^ s + b₁ + 2 ^ n) (2 ^ s + b₁ + reqVal) := by
        rw [potTable_getD_eq_intervalPot r R s hns ht_lt,
          mul_div_two_pow_right ht_lo ht_hi ⟨idx / 2 ^ (n + 1), rfl⟩,
          intervalPot_clamp r R n (2 ^ s + b₁ + 2 ^ n) (2 ^ s + b₁ + reqVal)]
        congr 1
        · ring
        · omega
      rw [h1, h2, add_assoc (2 ^ s) b₁ (2 ^ n), add_assoc (2 ^ s) b₁ reqVal]

private theorem treeColoringNat_eq_potTable (r : ℕ) (R : ℕ → ℕ → ℕ) (w : ℕ) :
    treeColoringNat r R w =
      if w = 0 ∨ r = 0 then 0 else (potTable r R (mu w) (mu w)).getD (w - 2 ^ mu w) 0 := by
  rw [treeColoringNat_apply]
  split_ifs with h
  · rfl
  · push Not at h
    have hw_pos : 0 < w := Nat.pos_of_ne_zero h.1
    let s := mu w
    have hpow2 := two_pow_succ_eq_add s
    have hle : 2 ^ s ≤ w := two_pow_mu_le hw_pos
    have hlt : w < 2 ^ (s + 1) := lt_two_pow_mu_succ w
    have hidx_lt : w - 2 ^ s < 2 ^ s := by omega
    rw [potTable_getD_eq_intervalPot r R s le_rfl hidx_lt, Nat.div_eq_of_lt hidx_lt,
      mul_zero, add_zero, Nat.add_sub_of_le hle]

private theorem primrec_stepCell :
    Primrec fun p : ℕ × ℕ × List ℕ × ℕ × ℕ ↦
      stepCell p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  let T := ℕ × ℕ × List ℕ × ℕ × ℕ
  have pr : Primrec (fun p : T ↦ p.1) := Primrec.fst
  have pn : Primrec (fun p : T ↦ p.2.1) := Primrec.fst.comp Primrec.snd
  have ptab : Primrec (fun p : T ↦ p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have pidx : Primrec (fun p : T ↦ p.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have preq : Primrec (fun p : T ↦ p.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have ppow_n := Primrec.nat_pow.comp (Primrec.const 2) pn
  have ppow_succ := Primrec.nat_pow.comp (Primrec.const 2) (Primrec.succ.comp pn)
  have pb1 := Primrec.nat_mul.comp ppow_succ (Primrec.nat_div.comp pidx ppow_succ)
  have pget_idx := (Primrec.list_getD 0).comp ptab pidx
  have pmax := Primrec.nat_max.comp (Primrec.nat_add.comp pb1 preq)
    (Primrec.nat_add.comp pb1 ppow_n)
  have ptgt := Primrec.nat_min.comp pmax
    (Primrec.nat_sub.comp (Primrec.nat_add.comp pb1 ppow_succ) (Primrec.const 1))
  have pget_tgt := (Primrec.list_getD 0).comp ptab ptgt
  have pelse := Primrec.nat_mod.comp
    (Primrec.nat_sub.comp
      (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 1) pr) pget_idx)
      (Primrec.nat_mod.comp pget_tgt pr)) pr
  exact Primrec.ite (Primrec.nat_lt.comp pidx (Primrec.nat_add.comp pb1 ppow_n)) pget_idx pelse

private theorem primrec_reqArg :
    Primrec fun x : ℕ × ℕ × ℕ ↦ 2 ^ x.1 + 2 ^ (x.2.1 + 1) * (x.2.2 / 2 ^ (x.2.1 + 1)) := by
  have ps : Primrec (fun x : ℕ × ℕ × ℕ ↦ x.1) := Primrec.fst
  have pxn : Primrec (fun x : ℕ × ℕ × ℕ ↦ x.2.1) := Primrec.fst.comp Primrec.snd
  have pxidx : Primrec (fun x : ℕ × ℕ × ℕ ↦ x.2.2) := Primrec.snd.comp Primrec.snd
  have ppow := Primrec.nat_pow.comp (Primrec.const 2) (Primrec.succ.comp pxn)
  exact Primrec.nat_add.comp (Primrec.nat_pow.comp (Primrec.const 2) ps)
    (Primrec.nat_mul.comp ppow (Primrec.nat_div.comp pxidx ppow))

private theorem primrec_finishLookup :
    Primrec fun x : ℕ × ℕ × List ℕ ↦
      if x.1 = 0 ∨ x.2.1 = 0 then 0 else x.2.2.getD (x.1 - 2 ^ mu x.1) 0 := by
  have pw : Primrec (fun x : ℕ × ℕ × List ℕ ↦ x.1) := Primrec.fst
  have pr : Primrec (fun x : ℕ × ℕ × List ℕ ↦ x.2.1) := Primrec.fst.comp Primrec.snd
  have pl : Primrec (fun x : ℕ × ℕ × List ℕ ↦ x.2.2) := Primrec.snd.comp Primrec.snd
  have pcond : PrimrecPred fun x : ℕ × ℕ × List ℕ ↦ x.1 = 0 ∨ x.2.1 = 0 :=
    (Primrec.eq.comp pw (Primrec.const 0)).or (Primrec.eq.comp pr (Primrec.const 0))
  have pidx := Primrec.nat_sub.comp pw
    (Primrec.nat_pow.comp (Primrec.const 2) (primrec_mu.comp pw))
  exact Primrec.ite pcond (Primrec.const 0) ((Primrec.list_getD 0).comp pl pidx)

private def potTableBase (s : ℕ) : List ℕ :=
  (List.range (2 ^ s)).map (fun _ ↦ 0)

private def potTableStep (r s n : ℕ) (tab : List ℕ) (req : ℕ → ℕ → ℕ) : List ℕ :=
  (List.range (2 ^ s)).map fun idx ↦
    stepCell r n tab idx (req n (2 ^ s + 2 ^ (n + 1) * (idx / 2 ^ (n + 1))))

private theorem potTable_eq_rec (r : ℕ) (R : ℕ → ℕ → ℕ) (s m : ℕ) :
    potTable r R s m =
      Nat.rec (potTableBase s) (fun n b ↦ potTableStep r s n b R) m := by
  induction m with
  | zero => rfl
  | succ n ih => simp [potTable, potTableStep, ih]

private theorem computableIn_potTableBase {α : Type*} [Primcodable α] {O : Set (ℕ →. ℕ)}
    {s_fn : α → ℕ} (hs : ComputableIn O s_fn) :
    ComputableIn O (fun a ↦ potTableBase (s_fn a)) := by
  have htwo : Primrec (fun n : ℕ ↦ 2 ^ n) :=
    Primrec.nat_pow.comp (Primrec.const 2) Primrec.id
  have hbase : Primrec (fun s : ℕ ↦ potTableBase s) :=
    Primrec.list_map (Primrec.list_range.comp htwo) (Primrec.const 0)
  exact hbase.computableIn.comp hs

private theorem computableIn₂_potTableStep {α : Type*} [Primcodable α] {O : Set (ℕ →. ℕ)}
    {r_fn : α → ℕ} (hr : ComputableIn O r_fn)
    {F : α → ℕ → ℕ → ℕ} (hF : ComputableIn O (fun p : α × ℕ × ℕ ↦ F p.1 p.2.1 p.2.2))
    {s_fn : α → ℕ} (hs : ComputableIn O s_fn) :
    ComputableIn₂ O (fun a (nt : ℕ × List ℕ) ↦ potTableStep (r_fn a) (s_fn a) nt.1 nt.2 (F a)) := by
  let T := (α × ℕ × List ℕ) × ℕ
  have pa : ComputableIn O (fun p : T ↦ p.1.1) :=
    ComputableIn.fst.comp ComputableIn.fst
  have pn : ComputableIn O (fun p : T ↦ p.1.2.1) :=
    ComputableIn.fst.comp (ComputableIn.snd.comp ComputableIn.fst)
  have ptab : ComputableIn O (fun p : T ↦ p.1.2.2) :=
    ComputableIn.snd.comp (ComputableIn.snd.comp ComputableIn.fst)
  have pidx : ComputableIn O (fun p : T ↦ p.2) := ComputableIn.snd
  have hs_a : ComputableIn O (fun p : T ↦ s_fn p.1.1) :=
    RecursiveIn.of_eq (hs.comp pa) fun _ ↦ rfl
  have hr_a : ComputableIn O (fun p : T ↦ r_fn p.1.1) :=
    RecursiveIn.of_eq (hr.comp pa) fun _ ↦ rfl
  have parg : ComputableIn O (fun p : T ↦
      2 ^ s_fn p.1.1 + 2 ^ (p.1.2.1 + 1) * (p.2 / 2 ^ (p.1.2.1 + 1))) :=
    RecursiveIn.of_eq (primrec_reqArg.computableIn.comp (hs_a.pair (pn.pair pidx)))
      fun _ ↦ rfl
  have preq : ComputableIn O (fun p : T ↦
      F p.1.1 p.1.2.1
        (2 ^ s_fn p.1.1 + 2 ^ (p.1.2.1 + 1) * (p.2 / 2 ^ (p.1.2.1 + 1)))) :=
    RecursiveIn.of_eq (hF.comp (pa.pair (pn.pair parg))) fun _ ↦ rfl
  have hcell : ComputableIn₂ O (fun (q : α × ℕ × List ℕ) (idx : ℕ) ↦
      stepCell (r_fn q.1) q.2.1 q.2.2 idx
        (F q.1 q.2.1 (2 ^ s_fn q.1 + 2 ^ (q.2.1 + 1) * (idx / 2 ^ (q.2.1 + 1))))) :=
    RecursiveIn.of_eq
      (primrec_stepCell.computableIn.comp (hr_a.pair (pn.pair (ptab.pair (pidx.pair preq)))))
      fun _ ↦ rfl
  have hmap := ComputableIn₂.list_range_map hcell
  have htwo : Primrec (fun n : ℕ ↦ 2 ^ n) :=
    Primrec.nat_pow.comp (Primrec.const 2) Primrec.id
  have htwo_s : ComputableIn O (fun q : α × (ℕ × List ℕ) ↦ 2 ^ s_fn q.1) :=
    RecursiveIn.of_eq (htwo.computableIn.comp (hs.comp ComputableIn.fst)) fun _ ↦ rfl
  exact RecursiveIn.of_eq
    (hmap.comp ((ComputableIn.fst.pair ComputableIn.snd).pair htwo_s))
    fun _ ↦ rfl

/-- Uniform oracle-computability of `treeColoringNat` with arbitrary parameter type `α`, variable
color count `r_fn`, parameterized request family `F`, and input `w_fn`. -/
theorem computableIn_treeColoringNat {α : Type*} [Primcodable α] {O : Set (ℕ →. ℕ)}
    {r_fn : α → ℕ} (hr : ComputableIn O r_fn)
    {F : α → ℕ → ℕ → ℕ} (hF : ComputableIn O (fun p : α × ℕ × ℕ ↦ F p.1 p.2.1 p.2.2))
    {w_fn : α → ℕ} (hw : ComputableIn O w_fn) :
    ComputableIn O (fun a ↦ treeColoringNat (r_fn a) (F a) (w_fn a)) := by
  have hs : ComputableIn O (fun a ↦ mu (w_fn a)) := primrec_mu.computableIn.comp hw
  have htab_rec := ComputableIn.nat_rec hs (computableIn_potTableBase hs)
    (computableIn₂_potTableStep hr hF hs)
  have htab : ComputableIn O (fun a ↦ potTable (r_fn a) (F a) (mu (w_fn a)) (mu (w_fn a))) :=
    RecursiveIn.of_eq htab_rec fun a ↦ by
      congr 1
      exact (potTable_eq_rec (r_fn a) (F a) (mu (w_fn a)) (mu (w_fn a))).symm
  exact RecursiveIn.of_eq (primrec_finishLookup.computableIn.comp (hw.pair (hr.pair htab)))
    fun a ↦ by
      congr 1
      exact (treeColoringNat_eq_potTable (r_fn a) (F a) (w_fn a)).symm

/-- Parameterized `ComputableIn` version of `treeColoringNat` on `ℕ × ℕ`. -/
theorem computableIn_treeColoringNat_param {O : Set (ℕ →. ℕ)}
    {r_fn : ℕ → ℕ} (hr : ComputableIn O r_fn)
    {F : ℕ → ℕ → ℕ → ℕ} (hF : ComputableIn O (fun p : ℕ × ℕ × ℕ ↦ F p.1 p.2.1 p.2.2)) :
    ComputableIn O (fun p : ℕ × ℕ ↦ treeColoringNat (r_fn p.1) (F p.1) p.2) := by
  have pfst : ComputableIn O (fun p : ℕ × ℕ ↦ p.1) := ComputableIn.fst
  have psnd : ComputableIn O (fun p : ℕ × ℕ ↦ p.2) := ComputableIn.snd
  have qfst : ComputableIn O (fun q : (ℕ × ℕ) × ℕ × ℕ ↦ q.1.1) :=
    ComputableIn.fst.comp ComputableIn.fst
  have qsnd : ComputableIn O (fun q : (ℕ × ℕ) × ℕ × ℕ ↦ q.2) := ComputableIn.snd
  exact computableIn_treeColoringNat (hr.comp pfst) (hF.comp (qfst.pair qsnd)) psnd

/-- Parameterized binary computability of `fun n w ↦ treeColoringNat (r_fn n) (F n) w` when `r_fn`
and `F` are computable. -/
theorem computable₂_treeColoringNat {r_fn : ℕ → ℕ} (hr : Computable r_fn)
    {F : ℕ → ℕ → ℕ → ℕ} (hF : Computable (fun p : ℕ × ℕ × ℕ ↦ F p.1 p.2.1 p.2.2)) :
    Computable₂ (fun n w ↦ treeColoringNat (r_fn n) (F n) w) :=
  recursiveIn_empty_iff.1
    (computableIn_treeColoringNat_param hr.computableIn hF.computableIn)

/-- Canonical primitive-recursive modulo projection from `ℕ` to `Fin r` for `NeZero r`. -/
def natToFinMod (r : ℕ) [NeZero r] (x : ℕ) : Fin r :=
  ⟨x % r, Nat.mod_lt x (NeZero.pos r)⟩

/-- Unfolding identity for `natToFinMod`. -/
theorem natToFinMod_def (r : ℕ) [NeZero r] (x : ℕ) :
    natToFinMod r x = ⟨x % r, Nat.mod_lt x (NeZero.pos r)⟩ := by
  rfl

/-- Underlying natural-number value of `natToFinMod r x`. -/
@[simp]
theorem val_natToFinMod (r : ℕ) [NeZero r] (x : ℕ) : (natToFinMod r x).1 = x % r := by
  rfl

/-- `natToFinMod r` is primitive recursive. -/
theorem primrec_natToFinMod (r : ℕ) [NeZero r] : Primrec (natToFinMod r) :=
  Primrec.fin_val_iff.1 (Primrec.nat_mod.comp Primrec.id (Primrec.const r))

/-- Oracle-relative computability of `treeColoring r R`. -/
theorem computableIn_treeColoring {O : Set (ℕ →. ℕ)} {r : ℕ} [NeZero r] {R : ℕ → ℕ → ℕ}
    (hR : ComputableIn O (fun p : ℕ × ℕ ↦ R p.1 p.2)) :
    ComputableIn O (treeColoring r R) := by
  have qsnd : ComputableIn O (fun q : ℕ × ℕ × ℕ ↦ q.2) := ComputableIn.snd
  have hnat : ComputableIn O (treeColoringNat r R) :=
    computableIn_treeColoringNat (ComputableIn.const r) (hR.comp qsnd) ComputableIn.id
  refine RecursiveIn.of_eq ((primrec_natToFinMod r).computableIn.comp hnat) fun w ↦ ?_
  congr 1
  ext
  exact Nat.mod_eq_of_lt (treeColoringNat_lt (NeZero.pos r) R w)

/-- Total computability of `treeColoring r R` whenever `R` is computable. -/
theorem computable_treeColoring {r : ℕ} [NeZero r] {R : ℕ → ℕ → ℕ} (hR : Computable₂ R) :
    Computable (treeColoring r R) :=
  recursiveIn_empty_iff.1 (computableIn_treeColoring hR.computableIn)

end Papers.arxiv_2206_06859
