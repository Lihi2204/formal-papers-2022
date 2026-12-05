module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aren Martinian, Andrés R. Vindas-Meléndez,
   "On the critical group of hinge graphs", arXiv:2210.01793, https://arxiv.org/abs/2210.01793.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Divisor Arithmetic, Greatest Common Divisors, and Minor-GCD Identities

This module develops the divisor, least-common-multiple, and greatest-common-divisor identities
underlying divisor-order calculations and invariant-factor decompositions for critical groups of
hinge graphs under standard Lean axioms (`arXiv:2210.01793v3`, Sections 2 and 4):

1. Full-tuple (`gcd_lcm_div_eq_one`, Lemma 2.11) and omitted-index (`gcd_erase_lcm_div_eq`,
   `gcd_erase_lcm_div_eq_one_iff`, `gcd_erase_lcm_div_eq_one_of_exists_dvd`, Remark 2.12) greatest
   common divisors of quotients `lcm(d) / d_j`, together with the concrete witness
   `gcd_erase_lcm_div_ne_one_witness` (`k = (3, 4, 6)`) illustrating why Remark 2.12 requires
   omitting index `i` to preserve the least common multiple.
2. Kernel-shift invariance `gcd_shift_const_eq_one_of_zero_entry` for integer tuples with a
   vanishing entry.
3. Unit-distance multiples `exists_mul_diff_eq_one_of_coprime` in `{n, 2n, ..., mn}` and
   `{m, 2m, ..., nm}` for coprime `(n, m) ≠ (1, 1)`, together with the `(1, 1)` boundary
   counterexample `invariantgcd_one_one_counterexample`.
4. The omitted-entry and `(n - 1)`-subset-product formulas `lcm_mul_gcd_erase_prod_eq_prod`,
   `lcm_eq_prod_div_gcd_erase_prod`, and `lcm_eq_prod_div_subsetProdGcd_sub_one`.
5. Subset-product minor-gcd quantities `subsetProdGcd`, step quotients `hingeSmallFactor`, the
   prime-valuation identities `subsetProdGcd_pred_eq_mul_lcm_pairwise_gcd` and
   `lcm_erase_lcm_mul_div_eq_lcm_pairwise_gcd`, and the minor-gcd divisibility helpers
   `dvd_hingeSmallFactor_of_card_dvd` and `dvd_offDiag_lcm_gcd_of_card_dvd`.

## Main declarations

* `Papers.«arxiv-2210.01793».gcd_lcm_div_eq_one`,
  `Papers.«arxiv-2210.01793».gcd_erase_lcm_div_eq`,
  `Papers.«arxiv-2210.01793».gcd_erase_lcm_div_eq_one_iff`,
  `Papers.«arxiv-2210.01793».gcd_erase_lcm_div_eq_one_of_exists_dvd`,
  `Papers.«arxiv-2210.01793».gcd_erase_lcm_div_ne_one_witness`.
* `Papers.«arxiv-2210.01793».gcd_shift_const_eq_one_of_zero_entry`.
* `Papers.«arxiv-2210.01793».exists_mul_diff_eq_one_of_coprime`,
  `Papers.«arxiv-2210.01793».invariantgcd_one_one_counterexample`.
* `Papers.«arxiv-2210.01793».lcm_mul_gcd_erase_prod_eq_prod`,
  `Papers.«arxiv-2210.01793».lcm_eq_prod_div_gcd_erase_prod`,
  `Papers.«arxiv-2210.01793».lcm_eq_prod_div_subsetProdGcd_sub_one`.
* `Papers.«arxiv-2210.01793».subsetProdGcd`, `Papers.«arxiv-2210.01793».subsetProdGcd_dvd_succ`,
  `Papers.«arxiv-2210.01793».hingeSmallFactor`, `Papers.«arxiv-2210.01793».hingeSmallFactor_pos`,
  `Papers.«arxiv-2210.01793».hingeSmallFactor_dvd_le`,
  `Papers.«arxiv-2210.01793».prod_hingeSmallFactor_eq`,
  `Papers.«arxiv-2210.01793».subsetProdGcd_pred_eq_mul_lcm_pairwise_gcd`,
  `Papers.«arxiv-2210.01793».lcm_erase_lcm_mul_div_eq_lcm_pairwise_gcd`,
  `Papers.«arxiv-2210.01793».dvd_hingeSmallFactor_of_card_dvd`,
  `Papers.«arxiv-2210.01793».dvd_offDiag_lcm_gcd_of_card_dvd`.

## Source correspondence

* Section 2: Lemma 2.11 (`\label{lemma:bgcd}`, `arxiv.tex:354-366`), Remark 2.12
  (`arxiv.tex:368-370`: "provided that the least common multiple does not change"), Lemma 2.13
  (`\label{thm:invariantgcd}`, `arxiv.tex:377-379`).
* Section 4: Theorem 4.4 (`\label{thm:diffepsilon}`, `arxiv.tex:790-813`), Remark 4.5
  (`\label{rmk:lcmep}`, `arxiv.tex:815-818`), Theorem 4.6 (`\label{thm:diffcyclebasis}`,
  `arxiv.tex:834-849`), Lemma 4.8 (`\label{thm:gcd}`, `arxiv.tex:996-999`).

## Formalization notes

* Lemma 2.13 (`\label{thm:invariantgcd}`, `arxiv.tex:377-379`) omits `(n, m) ≠ (1, 1)`
  (`invariantgcd_one_one_counterexample`); repaired in `exists_mul_diff_eq_one_of_coprime`.
-/

namespace Papers.arxiv_2210_01793

public section

private lemma finset_gcd_mul_left {ι : Type*} (s : Finset ι) (c : ℕ) (f : ι → ℕ) :
    s.gcd (fun x ↦ c * f x) = c * s.gcd f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.gcd_insert, Finset.gcd_insert, ih]; exact Nat.gcd_mul_left c (f a) (s.gcd f)

private lemma finset_gcd_lcm_div_eq_one {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {d : ι → ℕ} (hd : ∀ j ∈ s, 0 < d j) :
    s.gcd (fun j ↦ s.lcm d / d j) = 1 := by
  set b := s.lcm d; set g := s.gcd (fun j ↦ b / d j)
  have hb_pos : 0 < b :=
    Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun j hj ↦ (hd j hj).ne')
  obtain ⟨j₀, hj₀⟩ := hs
  have hg_dvd_b : g ∣ b :=
    (Finset.gcd_dvd hj₀).trans ⟨d j₀, (Nat.div_mul_cancel (Finset.dvd_lcm hj₀)).symm⟩
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd_b hb_pos
  have hb_dvd : b ∣ b / g := Finset.lcm_dvd fun j hj ↦ by
    have hmul : g * d j ∣ g * (b / g) := by
      rw [Nat.mul_div_cancel' hg_dvd_b]
      exact (Nat.mul_dvd_mul_right (Finset.gcd_dvd hj) (d j)).trans
        (by rw [Nat.div_mul_cancel (Finset.dvd_lcm hj)])
    exact Nat.dvd_of_mul_dvd_mul_left hg_pos hmul
  obtain ⟨k, hk⟩ := hb_dvd
  have hgk : b * (g * k) = b * 1 := by
    calc
      b * (g * k) = g * (b * k) := by ring
      _ = g * (b / g) := by rw [← hk]
      _ = b * 1 := by rw [Nat.mul_div_cancel' hg_dvd_b, Nat.mul_one]
  exact Nat.eq_one_of_mul_eq_one_right (Nat.eq_of_mul_eq_mul_left hb_pos hgk)

/-- For positive `d : Fin n → ℕ` (`1 ≤ n`), `gcd_j (lcm(d) / d_j) = 1`. -/
theorem gcd_lcm_div_eq_one {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ} (hd : ∀ j, 0 < d j) :
    Finset.univ.gcd (fun j ↦ Finset.univ.lcm d / d j) = 1 :=
  finset_gcd_lcm_div_eq_one ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun j _ ↦ hd j

/-- Omitting index `i` from `lcm(d) / d_j` gives greatest common divisor
`lcm(d) / lcm_{j ≠ i}(d_j)`. -/
theorem gcd_erase_lcm_div_eq {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ} (hd : ∀ j, 0 < d j)
    (i : Fin n) :
    (Finset.univ.erase i).gcd (fun j ↦ Finset.univ.lcm d / d j) =
      Finset.univ.lcm d / (Finset.univ.erase i).lcm d := by
  set s := Finset.univ.erase i; set b := Finset.univ.lcm d; set b' := s.lcm d
  have hs : s.Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; omega)
  have hb'_dvd : b' ∣ b := Finset.lcm_mono (Finset.erase_subset i Finset.univ)
  have hcongr : ∀ j ∈ s, b / d j = (b / b') * (b' / d j) := fun j hj ↦ by
    have hmul : ((b / b') * (b' / d j)) * d j = b := by
      calc
        ((b / b') * (b' / d j)) * d j = (b / b') * ((b' / d j) * d j) := by ring
        _ = b := by rw [Nat.div_mul_cancel (Finset.dvd_lcm hj), Nat.div_mul_cancel hb'_dvd]
    rw [← Nat.mul_div_cancel ((b / b') * (b' / d j)) (hd j), hmul]
  rw [Finset.gcd_congr rfl hcongr, finset_gcd_mul_left,
    finset_gcd_lcm_div_eq_one hs (fun j _ ↦ hd j), Nat.mul_one]

/-- `gcd_{j ≠ i}(lcm(d) / d_j) = 1` if and only if `d_i` divides `lcm_{j ≠ i}(d_j)`. -/
theorem gcd_erase_lcm_div_eq_one_iff {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ j, 0 < d j) (i : Fin n) :
    (Finset.univ.erase i).gcd (fun j ↦ Finset.univ.lcm d / d j) = 1 ↔
      d i ∣ (Finset.univ.erase i).lcm d := by
  rw [gcd_erase_lcm_div_eq hn hd i]
  set s := Finset.univ.erase i; set b := Finset.univ.lcm d; set b' := s.lcm d
  have hb'_dvd : b' ∣ b := Finset.lcm_mono (Finset.erase_subset i Finset.univ)
  have hb'_pos : 0 < b' :=
    Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun j _ ↦ (hd j).ne')
  have hb_eq : b = Nat.lcm (d i) b' := by
    change Finset.univ.lcm d = GCDMonoid.lcm (d i) (s.lcm d)
    rw [← Finset.lcm_insert, Finset.insert_erase (Finset.mem_univ i)]
  refine ⟨fun hdiv ↦ ?_, fun hdvd ↦ ?_⟩
  · have h := Nat.div_mul_cancel hb'_dvd
    rw [hdiv, Nat.one_mul] at h; rw [h, hb_eq]; exact Nat.dvd_lcm_left (d i) b'
  · have hbb' : b = b' := by
      rw [hb_eq]; exact Nat.dvd_antisymm (Nat.lcm_dvd hdvd dvd_rfl) (Nat.dvd_lcm_right (d i) b')
    rw [hbb', Nat.div_self hb'_pos]

/-- If `d_i` divides `d_j` for some index `j ≠ i`, then `gcd_{j ≠ i}(lcm(d) / d_j) = 1`. -/
theorem gcd_erase_lcm_div_eq_one_of_exists_dvd {n : ℕ} {d : Fin n → ℕ} (hd : ∀ j, 0 < d j)
    {i : Fin n} (h : ∃ j ≠ i, d i ∣ d j) :
    (Finset.univ.erase i).gcd (fun j ↦ Finset.univ.lcm d / d j) = 1 := by
  obtain ⟨j, hj_ne, hdiv⟩ := h
  have hn : 2 ≤ n := by
    have hlt : 1 < Fintype.card (Fin n) := Fintype.one_lt_card_iff.mpr ⟨j, i, hj_ne⟩
    rwa [Fintype.card_fin] at hlt
  rw [gcd_erase_lcm_div_eq_one_iff hn hd i]
  exact hdiv.trans (Finset.dvd_lcm (Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ j⟩))

/-- Concrete witness illustrating why omitting index `i` requires preserving the least common
multiple: for `k = ![3, 4, 6]`, `b = lcm(2, 3, 5) = 30`, and omitting `i = 2` drops the `lcm`
of `k j - 1` from `30` to `6`, yielding `gcd(15, 10) = 5 ≠ 1`. -/
theorem gcd_erase_lcm_div_ne_one_witness :
    let k : Fin 3 → ℕ := ![3, 4, 6]
    let b : ℕ := Finset.univ.lcm (fun j ↦ k j - 1)
    (∀ j, 3 ≤ k j) ∧ b = 30 ∧
      (Finset.univ.erase (2 : Fin 3)).gcd (fun j ↦ b / (k j - 1)) = 5 ∧
      (Finset.univ.erase (2 : Fin 3)).gcd (fun j ↦ b / (k j - 1)) ≠ 1 := by
  decide

/-- If `r : V → ℤ` on a finite type vanishes at `v₀` and has coprime absolute values, then
shifting `r` by any constant `c : ℤ` preserves greatest common divisor `1`. -/
theorem gcd_shift_const_eq_one_of_zero_entry {V : Type*} [Fintype V] {r : V → ℤ} {v₀ : V}
    (hv₀ : r v₀ = 0) (hgcd : Finset.univ.gcd (fun v ↦ (r v).natAbs) = 1) (c : ℤ) :
    Finset.univ.gcd (fun v ↦ (r v + c).natAbs) = 1 := by
  set g := Finset.univ.gcd (fun v ↦ (r v + c).natAbs)
  have hgc : (g : ℤ) ∣ c := by
    have h₀ : g ∣ (r v₀ + c).natAbs := Finset.gcd_dvd (Finset.mem_univ v₀)
    rw [hv₀, zero_add] at h₀; exact Int.ofNat_dvd_left.mpr h₀
  have hg_all : g ∣ Finset.univ.gcd (fun v ↦ (r v).natAbs) := Finset.dvd_gcd fun v _ ↦ by
    have hv : (g : ℤ) ∣ r v + c := Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_univ v))
    have hsub : (g : ℤ) ∣ (r v + c) - c := dvd_sub hv hgc
    rw [add_sub_cancel_right] at hsub; exact Int.ofNat_dvd_left.mp hsub
  rw [hgcd] at hg_all; exact Nat.dvd_one.mp hg_all

private lemma exists_mul_diff_eq_one_of_lt {n m : ℕ} (hn : 0 < n) (hnm : n < m)
    (hcop : Nat.Coprime n m) :
    ∃ a ∈ (Finset.Icc 1 m).image (· * n),
      ∃ b ∈ (Finset.Icc 1 n).image (· * m),
        Int.natAbs ((a : ℤ) - (b : ℤ)) = 1 := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn2
  · exact ⟨m - 1,
      Finset.mem_image.mpr ⟨m - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩,
      m, Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, one_mul m⟩, by omega⟩
  · have : Fact (1 < m) := ⟨by omega⟩
    set k : ℕ := ((n : ZMod m)⁻¹).val
    have hk_lt : k < m := ZMod.val_lt _
    have hrem : (k * n) % m = 1 := by
      have hval := congrArg ZMod.val (show ((k * n : ℕ) : ZMod m) = 1 by
        simpa [k] using ZMod.val_inv_mul hcop)
      rwa [ZMod.val_natCast, ZMod.val_one m] at hval
    have hk_pos : 1 ≤ k := by
      rcases eq_or_lt_of_le (Nat.zero_le k) with hk0 | hk_pos
      · rw [← hk0, zero_mul, Nat.zero_mod] at hrem; exact absurd hrem zero_ne_one
      · exact hk_pos
    set q : ℕ := (k * n) / m
    have hdiv_eq : m * q + 1 = k * n := by
      have h := Nat.div_add_mod (k * n) m; rwa [hrem] at h
    have hkn_ge : 2 ≤ k * n := Nat.mul_le_mul hk_pos hn2
    have hq_pos : 1 ≤ q := by
      rcases eq_or_lt_of_le (Nat.zero_le q) with hq0 | hq_pos
      · rw [← hq0, mul_zero, zero_add] at hdiv_eq; omega
      · exact hq_pos
    have hq_le : q ≤ n := by
      have hkn_lt : k * n < m * n := Nat.mul_lt_mul_of_pos_right hk_lt hn
      exact le_of_lt (Nat.lt_of_mul_lt_mul_left (by omega : m * q < m * n))
    refine ⟨k * n, Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, le_of_lt hk_lt⟩, rfl⟩,
      q * m, Finset.mem_image.mpr ⟨q, Finset.mem_Icc.mpr ⟨hq_pos, hq_le⟩, rfl⟩, ?_⟩
    have hqm : q * m + 1 = k * n := by simpa [Nat.mul_comm] using hdiv_eq
    omega

/-- For coprime positive integers `n` and `m` with `(n, m) ≠ (1, 1)`, `{n, 2n, ..., mn}` and
`{m, 2m, ..., nm}` contain elements differing by `1`. -/
theorem exists_mul_diff_eq_one_of_coprime {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) (hne : (n, m) ≠ (1, 1)) :
    ∃ a ∈ (Finset.Icc 1 m).image (· * n),
      ∃ b ∈ (Finset.Icc 1 n).image (· * m),
        Int.natAbs ((a : ℤ) - (b : ℤ)) = 1 := by
  rcases lt_trichotomy n m with hnm | rfl | hmn
  · exact exists_mul_diff_eq_one_of_lt hn hnm hcop
  · have hn1 : n = 1 := by simpa [Nat.Coprime, Nat.gcd_self] using hcop
    exact absurd (by simp [hn1]) hne
  · obtain ⟨b, hb, a, ha, hab⟩ := exists_mul_diff_eq_one_of_lt hm hmn hcop.symm
    refine ⟨a, ha, b, hb, ?_⟩
    rw [show (a : ℤ) - (b : ℤ) = -((b : ℤ) - (a : ℤ)) by ring, Int.natAbs_neg]; exact hab

/-- At `(n, m) = (1, 1)`, `1` and `1` are coprime, yet both sets equal `{1}` and contain no
elements differing by `1`. -/
theorem invariantgcd_one_one_counterexample :
    Nat.Coprime 1 1 ∧
      ¬ ∃ a ∈ (Finset.Icc 1 1).image (· * (1 : ℕ)),
        ∃ b ∈ (Finset.Icc 1 1).image (· * (1 : ℕ)),
          Int.natAbs ((a : ℤ) - (b : ℤ)) = 1 := by
  decide

/-- For positive `a : Fin n → ℕ` (`1 ≤ n`), `lcm(a) * gcd_i (∏_{j ≠ i} a_j) = ∏_i a_i`. -/
theorem lcm_mul_gcd_erase_prod_eq_prod {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ}
    (ha : ∀ i, 0 < a i) :
    Finset.univ.lcm a * Finset.univ.gcd (fun i ↦ ∏ j ∈ Finset.univ.erase i, a j) =
      ∏ i, a i := by
  set b := Finset.univ.lcm a; set P := ∏ i, a i
  have hb_dvd_P : b ∣ P := Finset.lcm_dvd_prod Finset.univ a
  have hcongr : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      (∏ j ∈ Finset.univ.erase i, a j) = (P / b) * (b / a i) := fun i _ ↦ by
    have hai_dvd_b : a i ∣ b := Finset.dvd_lcm (Finset.mem_univ i)
    have hmul : a i * (∏ j ∈ Finset.univ.erase i, a j) = a i * ((P / b) * (b / a i)) := by
      calc
        a i * (∏ j ∈ Finset.univ.erase i, a j) = P :=
          Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i)
        _ = (a i * (b / a i)) * (P / b) := by
          rw [Nat.mul_div_cancel' hai_dvd_b, Nat.mul_div_cancel' hb_dvd_P]
        _ = a i * ((P / b) * (b / a i)) := by ring
    exact Nat.eq_of_mul_eq_mul_left (ha i) hmul
  rw [Finset.gcd_congr rfl hcongr, finset_gcd_mul_left, gcd_lcm_div_eq_one hn ha,
    Nat.mul_one, Nat.mul_div_cancel' hb_dvd_P]

/-- For positive `a : Fin n → ℕ` (`1 ≤ n`), `lcm(a) = (∏_i a_i) / gcd_i (∏_{j ≠ i} a_j)`. -/
theorem lcm_eq_prod_div_gcd_erase_prod {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ}
    (ha : ∀ i, 0 < a i) :
    Finset.univ.lcm a =
      (∏ i, a i) / Finset.univ.gcd (fun i ↦ ∏ j ∈ Finset.univ.erase i, a j) := by
  have hmul := lcm_mul_gcd_erase_prod_eq_prod hn ha
  have hP_pos : 0 < ∏ i, a i := Finset.prod_pos fun i _ ↦ ha i
  have hg_pos : 0 < Finset.univ.gcd (fun i ↦ ∏ j ∈ Finset.univ.erase i, a j) :=
    Nat.pos_of_ne_zero fun hg0 ↦ by rw [hg0, Nat.mul_zero] at hmul; exact hP_pos.ne' hmul.symm
  rw [← hmul, Nat.mul_div_cancel _ hg_pos]

/-- Greatest common divisor of all `r`-element subset products `∏_{j ∈ J} d_j`. -/
def subsetProdGcd {n : ℕ} (d : Fin n → ℕ) (r : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n)).powersetCard r).gcd (fun J ↦ ∏ j ∈ J, d j)

/-- Definitional unfolding of `subsetProdGcd`. -/
theorem subsetProdGcd_def {n : ℕ} (d : Fin n → ℕ) (r : ℕ) :
    subsetProdGcd d r =
      ((Finset.univ : Finset (Fin n)).powersetCard r).gcd (fun J ↦ ∏ j ∈ J, d j) := by
  rfl

/-- At `r = 0`, `subsetProdGcd d 0 = 1`. -/
@[simp]
theorem subsetProdGcd_zero {n : ℕ} (d : Fin n → ℕ) : subsetProdGcd d 0 = 1 := by
  rw [subsetProdGcd_def, Finset.powersetCard_zero, Finset.gcd_singleton]; simp

/-- At `r = 1`, `subsetProdGcd d 1` equals the greatest common divisor of all entries of `d`. -/
theorem subsetProdGcd_one {n : ℕ} (d : Fin n → ℕ) : subsetProdGcd d 1 = Finset.univ.gcd d := by
  have h1 : (Finset.univ : Finset (Fin n)).powersetCard 1 =
      (Finset.univ : Finset (Fin n)).image (fun i ↦ ({i} : Finset (Fin n))) := by
    ext J; simp [Finset.mem_powersetCard, Finset.card_eq_one, eq_comm]
  rw [subsetProdGcd_def, h1, Finset.gcd_image]
  exact Finset.gcd_congr rfl fun i _ ↦ by simp

/-- At `r = n`, `subsetProdGcd d n` equals the full product `∏_j d_j`. -/
theorem subsetProdGcd_self {n : ℕ} (d : Fin n → ℕ) : subsetProdGcd d n = ∏ j, d j := by
  have hpow := Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  rw [Finset.card_fin] at hpow
  rw [subsetProdGcd_def, hpow, Finset.gcd_singleton, normalize_eq]

/-- For `1 ≤ n`, `subsetProdGcd d (n - 1)` equals `gcd_i (∏_{j ≠ i} d_j)`. -/
theorem subsetProdGcd_sub_one_eq_gcd_erase_prod {n : ℕ} (hn : 1 ≤ n) (d : Fin n → ℕ) :
    subsetProdGcd d (n - 1) = Finset.univ.gcd (fun i ↦ ∏ j ∈ Finset.univ.erase i, d j) := by
  have hpow : (Finset.univ : Finset (Fin n)).powersetCard (n - 1) =
      (Finset.univ : Finset (Fin n)).image (fun i ↦ Finset.univ.erase i) := by
    ext J
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_image,
      Finset.mem_univ]
    refine ⟨fun hJ ↦ ?_, ?_⟩
    · have hsdiff : (Finset.univ \ J).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hJ]; omega
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hsdiff
      refine ⟨i, Finset.ext fun x ↦ ?_⟩
      have hx : x ∈ Finset.univ \ J ↔ x = i := by rw [hi, Finset.mem_singleton]
      simp [Finset.mem_erase, ← hx]
    · rintro ⟨i, rfl⟩
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  rw [subsetProdGcd_def, hpow, Finset.gcd_image]; rfl

/-- Subset-product form of the lcm–gcd identity: for positive `a : Fin n → ℕ` (`1 ≤ n`),
`lcm(a) = (∏_i a_i) / subsetProdGcd a (n - 1)`. -/
theorem lcm_eq_prod_div_subsetProdGcd_sub_one {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ}
    (ha : ∀ i, 0 < a i) :
    Finset.univ.lcm a = (∏ i, a i) / subsetProdGcd a (n - 1) := by
  rw [subsetProdGcd_sub_one_eq_gcd_erase_prod hn a, lcm_eq_prod_div_gcd_erase_prod hn ha]

/-- For positive entries `d_i > 0` and `r ≤ n`, `subsetProdGcd d r` is positive. -/
theorem subsetProdGcd_pos {n : ℕ} {d : Fin n → ℕ} (hd : ∀ i, 0 < d i) {r : ℕ} (hr : r ≤ n) :
    0 < subsetProdGcd d r := by
  obtain ⟨J, -, hJ_card⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (by simpa using hr)
  have hJ_mem : J ∈ (Finset.univ : Finset (Fin n)).powersetCard r :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ J, hJ_card⟩
  rw [subsetProdGcd_def]
  exact Nat.pos_of_ne_zero
    (Finset.gcd_ne_zero_iff.mpr ⟨J, hJ_mem, (Finset.prod_pos fun j _ ↦ hd j).ne'⟩)

private lemma factorization_gcd_apply {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (p : ℕ) :
    (Nat.gcd x y).factorization p = min (x.factorization p) (y.factorization p) :=
  congrArg (fun g ↦ g p) (Nat.factorization_gcd hx hy)

private lemma factorization_finset_gcd {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℕ} (hf : ∀ x ∈ s, f x ≠ 0) (p : ℕ) :
    (s.gcd f).factorization p = s.inf' hs (fun x ↦ (f x).factorization p) := by
  have hsgcd : s.gcd f ≠ 0 := by
    obtain ⟨x₀, hx₀⟩ := hs; exact Finset.gcd_ne_zero_iff.mpr ⟨x₀, hx₀, hf x₀ hx₀⟩
  refine le_antisymm (Finset.le_inf' hs _ fun x hx ↦
    (Nat.factorization_le_iff_dvd hsgcd (hf x hx)).mpr (Finset.gcd_dvd hx) p) ?_
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t hat ht ih =>
    have hfa : f a ≠ 0 := hf a (Finset.mem_cons_self a t)
    have hft : ∀ x ∈ t, f x ≠ 0 := fun x hx ↦ hf x (Finset.mem_cons_of_mem hx)
    have htgcd : t.gcd f ≠ 0 := by
      obtain ⟨x₁, hx₁⟩ := ht; exact Finset.gcd_ne_zero_iff.mpr ⟨x₁, hx₁, hft x₁ hx₁⟩
    rw [Finset.gcd_cons]
    change _ ≤ (Nat.gcd (f a) (t.gcd f)).factorization p
    rw [factorization_gcd_apply hfa htgcd p]
    exact le_min (Finset.inf'_le _ (Finset.mem_cons_self a t))
      (le_trans (Finset.inf'_mono _ (Finset.subset_cons hat) ht) (ih hft htgcd))

private lemma strictMono_castLE_le {m n : ℕ} (hm : m ≤ n) (φ : Fin m ↪o Fin n) (k : Fin m) :
    Fin.castLE hm k ≤ φ k := by
  change k.val ≤ (φ k).val
  obtain ⟨kv, hkv⟩ := k
  induction kv with
  | zero => exact Nat.zero_le _
  | succ kv ih =>
    have hlt : (⟨kv, by omega⟩ : Fin m) < ⟨kv + 1, hkv⟩ := by simp [Fin.lt_def]
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih (by omega)) (φ.strictMono hlt))

private lemma factorization_subsetProdGcd_eq_sum_sort {n : ℕ} {d : Fin n → ℕ}
    (hd : ∀ i, 0 < d i) {m : ℕ} (hm : m ≤ n) (p : ℕ) :
    (subsetProdGcd d m).factorization p =
      ∑ k : Fin m,
        (d (Tuple.sort (fun i ↦ (d i).factorization p) (Fin.castLE hm k))).factorization p := by
  set v : Fin n → ℕ := fun i ↦ (d i).factorization p
  set σ : Equiv.Perm (Fin n) := Tuple.sort v; set e : Fin n → ℕ := v ∘ σ
  have he : Monotone e := Tuple.monotone_sort v
  change (subsetProdGcd d m).factorization p = ∑ k : Fin m, e (Fin.castLE hm k)
  set P := (Finset.univ : Finset (Fin n)).powersetCard m
  set J₀ : Finset (Fin n) :=
    Finset.univ.map ((Fin.castLEOrderEmb hm).toEmbedding.trans σ.toEmbedding)
  have hJ₀_mem : J₀ ∈ P := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
    rw [Finset.card_map, Finset.card_fin]⟩
  have hP_ne : P.Nonempty := ⟨J₀, hJ₀_mem⟩
  rw [subsetProdGcd_def,
    factorization_finset_gcd hP_ne (fun J _ ↦ (Finset.prod_pos fun j _ ↦ hd j).ne') p]
  have hval_prod : ∀ J : Finset (Fin n), (∏ j ∈ J, d j).factorization p = ∑ j ∈ J, v j :=
    fun J ↦ Nat.factorization_prod_apply fun j _ ↦ (hd j).ne'
  refine le_antisymm ?_ (Finset.le_inf' hP_ne _ fun J hJ ↦ ?_)
  · have hle := Finset.inf'_le (fun J ↦ (∏ j ∈ J, d j).factorization p) hJ₀_mem
    rwa [hval_prod J₀, Finset.sum_map] at hle
  · rw [hval_prod J]
    set I : Finset (Fin n) := J.map σ.symm.toEmbedding
    have hI_card : I.card = m := by rw [Finset.card_map, (Finset.mem_powersetCard.mp hJ).2]
    have hsum_IJ : ∑ j ∈ J, v j = ∑ i ∈ I, e i := by
      rw [Finset.sum_map]; exact Finset.sum_congr rfl fun j _ ↦ by simp [e]
    set φ : Fin m ↪o Fin n := I.orderEmbOfFin hI_card
    have hI_map : Finset.univ.map φ.toEmbedding = I := by ext x; simp [φ]
    rw [hsum_IJ, ← hI_map, Finset.sum_map]
    exact Finset.sum_le_sum fun k _ ↦ he (strictMono_castLE_le hm φ k)

/-- Every `r`-fold subset-product greatest common divisor divides the `(r + 1)`-fold one. -/
theorem subsetProdGcd_dvd_succ {n : ℕ} {d : Fin n → ℕ} (hd : ∀ i, 0 < d i) {r : ℕ}
    (hr : r + 1 ≤ n) :
    subsetProdGcd d r ∣ subsetProdGcd d (r + 1) := by
  have hr0 : r ≤ n := by omega
  rw [← Nat.factorization_le_iff_dvd (subsetProdGcd_pos hd hr0).ne'
    (subsetProdGcd_pos hd hr).ne']
  intro p
  rw [factorization_subsetProdGcd_eq_sum_sort hd hr0 p,
    factorization_subsetProdGcd_eq_sum_sort hd hr p, Fin.sum_univ_castSucc]
  exact Nat.le_add_right _ _

/-- The `r`-th small invariant-factor step quotient `Δ_{r+1}(d) / Δ_r(d)` (`r < n - 2`). -/
def hingeSmallFactor {n : ℕ} (d : Fin n → ℕ) (r : Fin (n - 2)) : ℕ :=
  subsetProdGcd d (r.val + 1) / subsetProdGcd d r.val

/-- Unapplied definitional equation for `hingeSmallFactor`. -/
theorem hingeSmallFactor_def {n : ℕ} (d : Fin n → ℕ) :
    hingeSmallFactor d = fun r ↦ subsetProdGcd d (r.val + 1) / subsetProdGcd d r.val := by rfl

/-- Pointwise evaluation of `hingeSmallFactor`. -/
@[simp]
theorem hingeSmallFactor_apply {n : ℕ} (d : Fin n → ℕ) (r : Fin (n - 2)) :
    hingeSmallFactor d r = subsetProdGcd d (r.val + 1) / subsetProdGcd d r.val := by rfl

private lemma factorization_hingeSmallFactor {n : ℕ} {d : Fin n → ℕ} (hd : ∀ i, 0 < d i)
    (r : Fin (n - 2)) (p : ℕ) :
    (hingeSmallFactor d r).factorization p =
      (d (Tuple.sort (fun i ↦ (d i).factorization p) ⟨r.val, by omega⟩)).factorization p := by
  have hr1 : r.val + 1 ≤ n := by omega
  rw [hingeSmallFactor_apply, Nat.factorization_div (subsetProdGcd_dvd_succ hd hr1),
    Finsupp.tsub_apply, factorization_subsetProdGcd_eq_sum_sort hd hr1 p,
    factorization_subsetProdGcd_eq_sum_sort hd (by omega : r.val ≤ n) p, Fin.sum_univ_castSucc]
  exact Nat.add_sub_cancel_left _ _

/-- For positive entries `d_i > 0`, every step quotient `hingeSmallFactor d r` is positive. -/
theorem hingeSmallFactor_pos {n : ℕ} {d : Fin n → ℕ} (hd : ∀ i, 0 < d i) (r : Fin (n - 2)) :
    0 < hingeSmallFactor d r := by
  have hr1 : r.val + 1 ≤ n := by omega
  exact Nat.div_pos (Nat.le_of_dvd (subsetProdGcd_pos hd hr1) (subsetProdGcd_dvd_succ hd hr1))
    (subsetProdGcd_pos hd (by omega))

/-- For `r ≤ s`, `hingeSmallFactor d r ∣ hingeSmallFactor d s`. -/
theorem hingeSmallFactor_dvd_le {n : ℕ} {d : Fin n → ℕ} (hd : ∀ i, 0 < d i)
    {r s : Fin (n - 2)} (hrs : r ≤ s) :
    hingeSmallFactor d r ∣ hingeSmallFactor d s := by
  rw [← Nat.factorization_le_iff_dvd (hingeSmallFactor_pos hd r).ne'
    (hingeSmallFactor_pos hd s).ne']
  intro p; rw [factorization_hingeSmallFactor hd r p, factorization_hingeSmallFactor hd s p]
  exact Tuple.monotone_sort (fun i ↦ (d i).factorization p)
    (show (⟨r.val, by omega⟩ : Fin n) ≤ ⟨s.val, by omega⟩ from hrs)

/-- Telescoping product of `hingeSmallFactor d r` equals `subsetProdGcd d (n - 2)`. -/
theorem prod_hingeSmallFactor_eq {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ} (hd : ∀ i, 0 < d i) :
    (∏ r : Fin (n - 2), hingeSmallFactor d r) = subsetProdGcd d (n - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine Nat.eq_of_factorization_eq (Finset.prod_pos fun r _ ↦ hingeSmallFactor_pos hd r).ne'
    (subsetProdGcd_pos hd (by omega)).ne' fun p ↦ ?_
  rw [Nat.factorization_prod_apply (fun r _ ↦ (hingeSmallFactor_pos hd r).ne'),
    factorization_subsetProdGcd_eq_sum_sort hd (by omega) p]
  exact Finset.sum_congr rfl fun r _ ↦ factorization_hingeSmallFactor hd r p

private lemma factorization_offDiag_lcm_gcd {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ i, 0 < d i) (p : ℕ) :
    ((Finset.univ.offDiag).lcm (fun q ↦ Nat.gcd (d q.1) (d q.2))).factorization p =
      (d (Tuple.sort (fun i ↦ (d i).factorization p) ⟨n - 2, by omega⟩)).factorization p := by
  set v : Fin n → ℕ := fun i ↦ (d i).factorization p
  set σ : Equiv.Perm (Fin n) := Tuple.sort v; set e : Fin n → ℕ := v ∘ σ
  have he : Monotone e := Tuple.monotone_sort v
  change ((Finset.univ.offDiag).lcm (fun q ↦ Nat.gcd (d q.1) (d q.2))).factorization p =
    e ⟨n - 2, by omega⟩
  rw [Finset.factorization_lcm (fun q _ ↦ Nat.gcd_ne_zero_left (hd q.1).ne') p]
  refine le_antisymm (Finset.sup_le fun q hq ↦ ?_) ?_
  · rw [factorization_gcd_apply (hd q.1).ne' (hd q.2).ne' p]
    set a := σ.symm q.1; set b := σ.symm q.2
    have hab : a.val ≠ b.val := Fin.val_ne_of_ne fun h ↦
      (Finset.mem_offDiag.mp hq).2.2 (σ.symm.injective h)
    have hmin_le : min a b ≤ ⟨n - 2, by omega⟩ := by
      change min a.val b.val ≤ n - 2; have := a.isLt; have := b.isLt; omega
    have hv_eq : min (v q.1) (v q.2) = min (e a) (e b) := by simp [e, a, b]
    rw [hv_eq, ← he.map_min]; exact he hmin_le
  · set i₀ : Fin n := σ ⟨n - 2, by omega⟩; set i₁ : Fin n := σ ⟨n - 1, by omega⟩
    have hi_ne : i₀ ≠ i₁ := fun h ↦ by
      have hval := congrArg Fin.val (σ.injective h); dsimp at hval; omega
    have hmem : (i₀, i₁) ∈ (Finset.univ : Finset (Fin n)).offDiag :=
      Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hi_ne⟩
    have hle := Finset.le_sup
      (f := fun q : Fin n × Fin n ↦ (Nat.gcd (d q.1) (d q.2)).factorization p) hmem
    rw [factorization_gcd_apply (hd i₀).ne' (hd i₁).ne' p] at hle
    rwa [show min (v i₀) (v i₁) = e ⟨n - 2, by omega⟩ from
      min_eq_left (he (show (⟨n - 2, by omega⟩ : Fin n) ≤ ⟨n - 1, by omega⟩ by
        change n - 2 ≤ n - 1; omega))] at hle

/-- For `2 ≤ n` and positive `d_i > 0`, `subsetProdGcd d (n - 1)` equals
`subsetProdGcd d (n - 2)` times the off-diagonal pairwise-gcd least common multiple. -/
theorem subsetProdGcd_pred_eq_mul_lcm_pairwise_gcd {n : ℕ} (hn : 2 ≤ n)
    {d : Fin n → ℕ} (hd : ∀ i, 0 < d i) :
    subsetProdGcd d (n - 1) =
      subsetProdGcd d (n - 2) *
        (Finset.univ.offDiag).lcm (fun p ↦ Nat.gcd (d p.1) (d p.2)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  change subsetProdGcd d (m + 1) =
    subsetProdGcd d m * (Finset.univ.offDiag).lcm (fun p ↦ Nat.gcd (d p.1) (d p.2))
  have hlhs : subsetProdGcd d (m + 1) ≠ 0 := (subsetProdGcd_pos hd (by omega)).ne'
  have hsub : subsetProdGcd d m ≠ 0 := (subsetProdGcd_pos hd (by omega)).ne'
  have hlcm : (Finset.univ.offDiag).lcm (fun p ↦ Nat.gcd (d p.1) (d p.2)) ≠ 0 :=
    Finset.lcm_ne_zero_iff.mpr fun q _ ↦ Nat.gcd_ne_zero_left (hd q.1).ne'
  refine Nat.eq_of_factorization_eq hlhs (mul_ne_zero hsub hlcm) fun p ↦ ?_
  rw [Nat.factorization_mul hsub hlcm, Finsupp.add_apply, factorization_offDiag_lcm_gcd hn hd p,
    factorization_subsetProdGcd_eq_sum_sort hd (by omega : m + 1 ≤ m + 2) p,
    factorization_subsetProdGcd_eq_sum_sort hd (by omega : m ≤ m + 2) p, Fin.sum_univ_castSucc]
  rfl

/-- For `2 ≤ n` and positive `d_i > 0`, `lcm_i ((lcm_{j ≠ i}(d_j) * d_i) / lcm(d))` equals the
off-diagonal pairwise-gcd least common multiple. -/
theorem lcm_erase_lcm_mul_div_eq_lcm_pairwise_gcd {n : ℕ} (hn : 2 ≤ n)
    {d : Fin n → ℕ} (hd : ∀ i, 0 < d i) :
    Finset.univ.lcm (fun i ↦ ((Finset.univ.erase i).lcm d * d i) / Finset.univ.lcm d) =
      (Finset.univ.offDiag).lcm (fun p ↦ Nat.gcd (d p.1) (d p.2)) := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      ((Finset.univ.erase i).lcm d * d i) / Finset.univ.lcm d =
        Nat.gcd ((Finset.univ.erase i).lcm d) (d i) := fun i _ ↦ by
    set bi := (Finset.univ.erase i).lcm d
    have hbi_lcm : Finset.univ.lcm d = Nat.lcm bi (d i) := by
      rw [Nat.lcm_comm]; change Finset.univ.lcm d = GCDMonoid.lcm (d i) bi
      rw [← Finset.lcm_insert, Finset.insert_erase (Finset.mem_univ i)]
    have hb_pos : 0 < Finset.univ.lcm d :=
      Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun j _ ↦ (hd j).ne')
    have hmul : Nat.gcd bi (d i) * Finset.univ.lcm d = bi * d i := by
      rw [hbi_lcm]; exact Nat.gcd_mul_lcm bi (d i)
    rw [← hmul, Nat.mul_div_cancel _ hb_pos]
  rw [Finset.lcm_congr rfl hterm]
  set g : Fin n → ℕ := fun i ↦ Nat.gcd ((Finset.univ.erase i).lcm d) (d i)
  have hg1 : ∀ i ∈ (Finset.univ : Finset (Fin n)), g i ≠ 0 :=
    fun i _ ↦ Nat.gcd_ne_zero_right (hd i).ne'
  have hg2 : ∀ q ∈ (Finset.univ : Finset (Fin n)).offDiag, Nat.gcd (d q.1) (d q.2) ≠ 0 :=
    fun q _ ↦ Nat.gcd_ne_zero_left (hd q.1).ne'
  refine Nat.eq_of_factorization_eq (Finset.lcm_ne_zero_iff.mpr hg1)
    (Finset.lcm_ne_zero_iff.mpr hg2) fun p ↦ ?_
  rw [Finset.factorization_lcm hg1 p, Finset.factorization_lcm hg2 p]
  set v : Fin n → ℕ := fun i ↦ (d i).factorization p
  have hpoint : ∀ i : Fin n, (Nat.gcd ((Finset.univ.erase i).lcm d) (d i)).factorization p =
      (Finset.univ.erase i).sup (fun j ↦ min (v j) (v i)) := fun i ↦ by
    have hs_ne : (Finset.univ.erase i).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; omega)
    rw [factorization_gcd_apply (Finset.lcm_ne_zero_iff.mpr fun j _ ↦ (hd j).ne') (hd i).ne' p,
      Finset.factorization_lcm (fun j _ ↦ (hd j).ne') p]
    refine le_antisymm ?_ (Finset.sup_le fun j hj ↦ min_le_min_right (v i) (Finset.le_sup hj))
    obtain ⟨j₀, hj₀, hsup⟩ := Finset.exists_mem_eq_sup (Finset.univ.erase i) hs_ne v
    rw [hsup]; exact Finset.le_sup (f := fun j ↦ min (v j) (v i)) hj₀
  refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) (Finset.sup_le fun q hq ↦ ?_)
  · rw [hpoint i]; refine Finset.sup_le fun j hj ↦ ?_
    have hji : (j, i) ∈ (Finset.univ : Finset (Fin n)).offDiag :=
      Finset.mem_offDiag.mpr ⟨Finset.mem_univ j, Finset.mem_univ i, (Finset.mem_erase.mp hj).1⟩
    rw [← factorization_gcd_apply (hd j).ne' (hd i).ne' p]
    exact Finset.le_sup
      (f := fun q : Fin n × Fin n ↦ (Nat.gcd (d q.1) (d q.2)).factorization p) hji
  · have hj_mem : q.1 ∈ Finset.univ.erase q.2 :=
      Finset.mem_erase.mpr ⟨(Finset.mem_offDiag.mp hq).2.2, Finset.mem_univ q.1⟩
    rw [factorization_gcd_apply (hd q.1).ne' (hd q.2).ne' p]
    refine le_trans (Finset.le_sup (f := fun j ↦ min (v j) (v q.2)) hj_mem) ?_
    rw [← hpoint q.2]
    exact Finset.le_sup
      (f := fun i ↦ (Nat.gcd ((Finset.univ.erase i).lcm d) (d i)).factorization p)
      (Finset.mem_univ q.2)

private lemma exists_mem_sort_le {n : ℕ} (v : Fin n → ℕ) {S : Finset (Fin n)} {k : ℕ}
    (hk : k < n) (hSk : n - S.card ≤ k) :
    ∃ j ∈ S, v j ≤ v (Tuple.sort v ⟨k, hk⟩) := by
  have hk1 : k + 1 ≤ n := by omega
  set σ : Equiv.Perm (Fin n) := Tuple.sort v
  set T : Finset (Fin n) := S.map σ.symm.toEmbedding
  set I : Finset (Fin n) := (Finset.univ : Finset (Fin (k + 1))).map (Fin.castLEEmb hk1)
  have hT_card : T.card = S.card := Finset.card_map _
  have hI_card : I.card = k + 1 := by rw [Finset.card_map, Finset.card_fin]
  have hUI_le : (T ∪ I).card ≤ (Finset.univ : Finset (Fin n)).card :=
    Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_fin n] at hUI_le
  have hsum : (T ∪ I).card + (T ∩ I).card = S.card + (k + 1) := by
    rw [Finset.card_union_add_card_inter T I, hT_card, hI_card]
  have hTI_pos : 0 < (T ∩ I).card := by omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hTI_pos
  rw [Finset.mem_inter] at hx
  have hσx : σ x ∈ S := by
    have hx' := Finset.mem_map_equiv.mp hx.1
    rwa [Equiv.symm_symm] at hx'
  obtain ⟨y, -, hyx⟩ := Finset.mem_map.mp hx.2
  have hx_le : x ≤ ⟨k, hk⟩ := by
    change x.val ≤ k
    rw [← hyx, Fin.castLEEmb_apply, Fin.val_castLE]
    exact Nat.lt_succ_iff.mp y.isLt
  exact ⟨σ x, hσx, Tuple.monotone_sort v hx_le⟩

/-- If `m` divides `d j` for every `j ∈ S` and `n - S.card ≤ r.val`, then `m` divides
`hingeSmallFactor d r`. -/
theorem dvd_hingeSmallFactor_of_card_dvd {n : ℕ} {d : Fin n → ℕ} (hd : ∀ i, 0 < d i)
    {m : ℕ} {S : Finset (Fin n)} (hS : ∀ j ∈ S, m ∣ d j) (r : Fin (n - 2))
    (hr : n - S.card ≤ r.val) : m ∣ hingeSmallFactor d r := by
  have hS_pos : 0 < S.card := by have : r.val < n - 2 := r.isLt; omega
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hS_pos
  have hm_ne : m ≠ 0 := fun hm0 ↦ by
    obtain ⟨q, hq⟩ := hS j₀ hj₀
    rw [hm0, zero_mul] at hq
    exact (hd j₀).ne' hq
  rw [← Nat.factorization_le_iff_dvd hm_ne (hingeSmallFactor_pos hd r).ne']
  intro p
  rw [factorization_hingeSmallFactor hd r p]
  have hr_lt : r.val < n := by have : r.val < n - 2 := r.isLt; omega
  obtain ⟨j, hjS, hj_le⟩ := exists_mem_sort_le (fun i ↦ (d i).factorization p) hr_lt hr
  exact ((Nat.factorization_le_iff_dvd hm_ne (hd j).ne').mpr (hS j hjS) p).trans hj_le

/-- If `2 ≤ n` and `m` divides `d j` for every `j ∈ S` with `3 ≤ S.card`, then `m` divides the
off-diagonal pairwise-gcd least common multiple. -/
theorem dvd_offDiag_lcm_gcd_of_card_dvd {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ i, 0 < d i) {m : ℕ} {S : Finset (Fin n)} (hS : ∀ j ∈ S, m ∣ d j)
    (hSc : 3 ≤ S.card) :
    m ∣ (Finset.univ.offDiag).lcm (fun p ↦ Nat.gcd (d p.1) (d p.2)) := by
  have hS_pos : 0 < S.card := by omega
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hS_pos
  have hm_ne : m ≠ 0 := fun hm0 ↦ by
    obtain ⟨q, hq⟩ := hS j₀ hj₀
    rw [hm0, zero_mul] at hq
    exact (hd j₀).ne' hq
  have hlcm_ne : (Finset.univ.offDiag).lcm (fun p ↦ Nat.gcd (d p.1) (d p.2)) ≠ 0 :=
    Finset.lcm_ne_zero_iff.mpr fun q _ ↦ Nat.gcd_ne_zero_left (hd q.1).ne'
  rw [← Nat.factorization_le_iff_dvd hm_ne hlcm_ne]
  intro q
  rw [factorization_offDiag_lcm_gcd hn hd q]
  have hk_lt : n - 2 < n := by omega
  have hSk : n - S.card ≤ n - 2 := by omega
  obtain ⟨j, hjS, hj_le⟩ := exists_mem_sort_le (fun i ↦ (d i).factorization q) hk_lt hSk
  exact ((Nat.factorization_le_iff_dvd hm_ne (hd j).ne').mpr (hS j hjS) q).trans hj_le

end

end Papers.arxiv_2210_01793
