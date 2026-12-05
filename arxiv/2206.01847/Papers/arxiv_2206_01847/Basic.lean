module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanchai Tapanyo, Tanyaton Tongpikul,
   Suphansa Kaewpradit, "gcd-Pairs in $\mathbb{Z}_{n}$ and their graph representations",
   arXiv:2206.01847, https://arxiv.org/abs/2206.01847. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Artinian.PolynomialZeroDivisor
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Basic Definitions, Section 2 Properties, and Algorithms for gcd-Pairs in $\mathbb{Z}_n$

Defines the finset `gcdPairSet n` ($\nu_n$) of gcd-pairs in $\mathbb{Z}_n$, its restriction
`gcdPairSubSet n A` ($\nu_{n,A}$) to a subset $A \subseteq \mathbb{Z}_n$, the unit and nonzero
zero-divisor finsets `zmodUnitFinset n` ($U(\mathbb{Z}_n)$) and `zmodZeroDivisorFinset n`
($Z(\mathbb{Z}_n)$), and the simple gcd-pair graph `gcdGraph n` ($G_n$) on `ZMod n`. Formalizes
all Section 2 characterizations and examples as well as the correctness of the three algorithms
in the unnumbered Coding section.

## Main declarations

* `gcdPairSet`, `gcdPairSubSet`, `zmodUnitFinset`, `zmodZeroDivisorFinset`, `gcdGraph`: core
  objects and their `@[simp, grind =]` APIs.
* `coe_zmodUnitFinset_eq_isUnit`, `coe_zmodZeroDivisorFinset_eq_nonZeroZeroDivisors`: bridges to
  the canonical unit set and `Ring.nonZeroZeroDivisors (ZMod n)`.
* `gcdPairSet_six_card`, `gcdPairSet_six_mem_iff`, `gcdPairSet_six_divisors_card`,
  `gcdPairSet_nine_card`, `gcdPairSet_nine_mem_iff`, `not_mem_gcdPairSet_nine_examples`,
  `zmodUnitFinset_nine`, `zero_notMem_zmodUnitFinset_nine`, `zmodZeroDivisorFinset_eight`:
  concrete examples in $\mathbb{Z}_6$, $\mathbb{Z}_8$, and $\mathbb{Z}_9$.
* `mem_gcdPairSet_of_dvd`: divisibility condition ($a \mid n \implies \{a, b\} \in \nu_n$).
* `coprime_of_mem_gcdPairSet_of_coprime`: unit necessity condition ($\gcd(a, n) = 1$ and
  $\{a, b\} \in \nu_n \implies \gcd(a, b) = 1$).
* `card_gcdPairSet_eq_upperTriangular_count`, `card_gcdPairSet_eq_divisorShortcut_count`,
  `int_cast_mem_gcdPairSet_iff`: correctness of the enumeration, divisor-shortcut, and residue
  checking algorithms.
-/

public section

namespace Papers.arxiv_2206_01847

/-! ### 1. Core Definitions and APIs -/

/-- The finset $\nu_n$ of all gcd-pairs $\{[a]_n, [b]_n\}$ in $\mathbb{Z}_n$ ($0 \le a, b < n$
with $\gcd(a, b) \mid n$). -/
@[expose] def gcdPairSet (n : ℕ) [NeZero n] : Finset (Sym2 (ZMod n)) :=
  ((Finset.univ (α := ZMod n × ZMod n)).filter (fun p ↦ Nat.gcd p.1.val p.2.val ∣ n)).image
    (fun p ↦ s(p.1, p.2))

/-- Definitional expansion of `gcdPairSet`. -/
lemma gcdPairSet_def (n : ℕ) [NeZero n] :
    gcdPairSet n =
      ((Finset.univ (α := ZMod n × ZMod n)).filter (fun p ↦ Nat.gcd p.1.val p.2.val ∣ n)).image
        (fun p ↦ s(p.1, p.2)) :=
  rfl

@[simp, grind =]
lemma mk_mem_gcdPairSet_iff {n : ℕ} [NeZero n] {a b : ZMod n} :
    s(a, b) ∈ gcdPairSet n ↔ Nat.gcd a.val b.val ∣ n := by
  simp only [gcdPairSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Sym2.eq_iff]
  constructor
  · rintro ⟨⟨x, y⟩, hdvd, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hdvd
    · rwa [Nat.gcd_comm]
  · intro hdvd
    exact ⟨(a, b), hdvd, Or.inl ⟨rfl, rfl⟩⟩

lemma mem_gcdPairSet_iff {n : ℕ} [NeZero n] {p : Sym2 (ZMod n)} :
    p ∈ gcdPairSet n ↔
      Sym2.lift ⟨fun a b ↦ Nat.gcd a.val b.val ∣ n, fun a b ↦ by simp [Nat.gcd_comm]⟩ p := by
  induction p using Sym2.ind with
  | _ a b => exact mk_mem_gcdPairSet_iff

/-- The finset $\nu_{n, A}$ of all gcd-pairs in $\mathbb{Z}_n$ whose elements both lie in $A$. -/
@[expose] def gcdPairSubSet (n : ℕ) [NeZero n] (A : Finset (ZMod n)) : Finset (Sym2 (ZMod n)) :=
  (gcdPairSet n).filter (fun p ↦ ∀ x ∈ p, x ∈ A)

/-- Definitional expansion of `gcdPairSubSet`. -/
lemma gcdPairSubSet_def (n : ℕ) [NeZero n] (A : Finset (ZMod n)) :
    gcdPairSubSet n A = (gcdPairSet n).filter (fun p ↦ ∀ x ∈ p, x ∈ A) :=
  rfl

@[simp, grind =]
lemma mem_gcdPairSubSet_iff {n : ℕ} [NeZero n] {A : Finset (ZMod n)} {p : Sym2 (ZMod n)} :
    p ∈ gcdPairSubSet n A ↔ p ∈ gcdPairSet n ∧ ∀ x ∈ p, x ∈ A := by
  simp [gcdPairSubSet]

lemma mk_mem_gcdPairSubSet_iff {n : ℕ} [NeZero n] {A : Finset (ZMod n)} {a b : ZMod n} :
    s(a, b) ∈ gcdPairSubSet n A ↔ Nat.gcd a.val b.val ∣ n ∧ a ∈ A ∧ b ∈ A := by
  simp only [mem_gcdPairSubSet_iff, mk_mem_gcdPairSet_iff]
  refine ⟨fun ⟨hdvd, hmem⟩ ↦ ⟨hdvd, hmem a (Sym2.mem_mk_left a b), hmem b (Sym2.mem_mk_right a b)⟩,
    fun ⟨hdvd, ha, hb⟩ ↦ ⟨hdvd, fun x hx ↦ ?_⟩⟩
  rcases Sym2.mem_iff.mp hx with rfl | rfl
  · exact ha
  · exact hb

@[simp]
lemma gcdPairSubSet_univ (n : ℕ) [NeZero n] : gcdPairSubSet n Finset.univ = gcdPairSet n := by
  ext p
  simp

@[simp]
lemma gcdPairSubSet_empty (n : ℕ) [NeZero n] : gcdPairSubSet n ∅ = ∅ := by
  ext p
  simp only [mem_gcdPairSubSet_iff, Finset.notMem_empty, iff_false, not_and]
  intro _ h
  induction p using Sym2.ind with
  | _ a b => exact h a (Sym2.mem_mk_left a b)

lemma gcdPairSubSet_subset_gcdPairSet (n : ℕ) [NeZero n] (A : Finset (ZMod n)) :
    gcdPairSubSet n A ⊆ gcdPairSet n :=
  Finset.filter_subset _ _

lemma gcdPairSubSet_mono {n : ℕ} [NeZero n] {A B : Finset (ZMod n)} (hAB : A ⊆ B) :
    gcdPairSubSet n A ⊆ gcdPairSubSet n B := by
  intro p hp
  rw [mem_gcdPairSubSet_iff] at hp ⊢
  exact ⟨hp.1, fun x hx ↦ hAB (hp.2 x hx)⟩

/-- The finset $U(\mathbb{Z}_n)$ of unit elements in $\mathbb{Z}_n$. -/
@[expose] def zmodUnitFinset (n : ℕ) [NeZero n] : Finset (ZMod n) :=
  Finset.univ.filter (fun x : ZMod n ↦ IsUnit x ∧ x.val < n)

/-- Definitional expansion of `zmodUnitFinset`. -/
lemma zmodUnitFinset_def (n : ℕ) [NeZero n] :
    zmodUnitFinset n = Finset.univ.filter IsUnit := by
  ext x
  simp [zmodUnitFinset, ZMod.val_lt]

@[simp, grind =]
lemma mem_zmodUnitFinset_iff {n : ℕ} [NeZero n] {x : ZMod n} :
    x ∈ zmodUnitFinset n ↔ IsUnit x := by
  simp [zmodUnitFinset_def]

lemma mem_zmodUnitFinset_iff_coprime {n : ℕ} [NeZero n] {x : ZMod n} :
    x ∈ zmodUnitFinset n ↔ Nat.Coprime x.val n := by
  rw [mem_zmodUnitFinset_iff]
  simpa [ZMod.natCast_zmod_val] using ZMod.isUnit_iff_coprime x.val n

/-- The underlying set of `zmodUnitFinset n` coincides with `{x : ZMod n | IsUnit x}`. -/
theorem coe_zmodUnitFinset_eq_isUnit (n : ℕ) [NeZero n] :
    (zmodUnitFinset n : Set (ZMod n)) = {x : ZMod n | IsUnit x} := by
  ext x
  simp

/-- The finset $Z(\mathbb{Z}_n)$ of nonzero zero-divisors in $\mathbb{Z}_n$. -/
@[expose] def zmodZeroDivisorFinset (n : ℕ) [NeZero n] : Finset (ZMod n) :=
  Finset.univ.filter (fun x : ZMod n ↦ x ≠ 0 ∧ ¬ IsUnit x ∧ x.val < n)

/-- Definitional expansion of `zmodZeroDivisorFinset`. -/
lemma zmodZeroDivisorFinset_def (n : ℕ) [NeZero n] :
    zmodZeroDivisorFinset n = Finset.univ.filter (fun x ↦ x ≠ 0 ∧ ¬ IsUnit x) := by
  ext x
  simp [zmodZeroDivisorFinset, ZMod.val_lt]

@[simp, grind =]
lemma mem_zmodZeroDivisorFinset_iff {n : ℕ} [NeZero n] {x : ZMod n} :
    x ∈ zmodZeroDivisorFinset n ↔ x ≠ 0 ∧ ¬ IsUnit x := by
  simp [zmodZeroDivisorFinset_def]

lemma mem_zmodZeroDivisorFinset_iff_not_coprime {n : ℕ} [NeZero n] {x : ZMod n} :
    x ∈ zmodZeroDivisorFinset n ↔ x ≠ 0 ∧ ¬ Nat.Coprime x.val n := by
  rw [mem_zmodZeroDivisorFinset_iff]
  have hunit : IsUnit x ↔ Nat.Coprime x.val n := by
    simpa [ZMod.natCast_zmod_val] using ZMod.isUnit_iff_coprime x.val n
  rw [hunit]

lemma zero_notMem_zmodZeroDivisorFinset (n : ℕ) [NeZero n] :
    (0 : ZMod n) ∉ zmodZeroDivisorFinset n := by
  simp

lemma zmodZeroDivisorFinset_prime (p : ℕ) [hp : Fact p.Prime] :
    zmodZeroDivisorFinset p = ∅ := by
  ext x
  rw [mem_zmodZeroDivisorFinset_iff_not_coprime]
  simp only [Finset.notMem_empty, iff_false, not_and, not_not]
  intro hx
  exact (hp.out.coprime_iff_not_dvd.mpr fun h ↦
    hx (ZMod.val_injective p ((Nat.eq_zero_of_dvd_of_lt h (ZMod.val_lt x)).trans
      ZMod.val_zero.symm))).symm

/-- The underlying set of `zmodZeroDivisorFinset n` coincides with the canonical set
`Ring.nonZeroZeroDivisors (ZMod n)` of nonzero zero-divisors. -/
theorem coe_zmodZeroDivisorFinset_eq_nonZeroZeroDivisors (n : ℕ) [NeZero n] :
    (zmodZeroDivisorFinset n : Set (ZMod n)) = Ring.nonZeroZeroDivisors (ZMod n) := by
  ext x
  rw [Finset.mem_coe, mem_zmodZeroDivisorFinset_iff, Ring.mem_nonZeroZeroDivisors_iff]
  refine ⟨fun ⟨hx0, hnu⟩ ↦ ⟨hx0, ?_⟩,
    fun ⟨hx0, s, hs0, hxs⟩ ↦ ⟨hx0, fun hu ↦ hs0 (hu.mul_right_eq_zero.mp hxs)⟩⟩
  have hnot_inj : ¬ Function.Injective (fun y : ZMod n ↦ x * y) := by
    intro hinj
    obtain ⟨y, hy⟩ := Finite.surjective_of_injective hinj 1
    exact hnu (isUnit_iff_exists_inv.mpr ⟨y, hy⟩)
  rw [Function.not_injective_iff] at hnot_inj
  obtain ⟨y₁, y₂, heq, hne⟩ := hnot_inj
  refine ⟨y₁ - y₂, sub_ne_zero.mpr hne, ?_⟩
  rw [mul_sub, sub_eq_zero]
  exact heq

/-- The simple graph $G_n$ on $\mathbb{Z}_n$ whose edges are the irreflexive gcd-pairs
$\{a, b\}$ ($a \neq b$ with $\gcd(a, b) \mid n$). -/
@[expose] def gcdGraph (n : ℕ) : SimpleGraph (ZMod n) where
  Adj a b := a ≠ b ∧ Nat.gcd a.val b.val ∣ n
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Nat.gcd_comm _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `gcdGraph`. -/
lemma gcdGraph_def (n : ℕ) :
    gcdGraph n =
      { Adj := fun a b ↦ a ≠ b ∧ Nat.gcd a.val b.val ∣ n
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Nat.gcd_comm _ _ ▸ h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } :=
  rfl

@[simp, grind =]
lemma gcdGraph_adj {n : ℕ} {a b : ZMod n} :
    (gcdGraph n).Adj a b ↔ a ≠ b ∧ Nat.gcd a.val b.val ∣ n :=
  Iff.rfl

lemma gcdGraph_adj_iff_mem_gcdPairSet {n : ℕ} [NeZero n] {a b : ZMod n} :
    (gcdGraph n).Adj a b ↔ a ≠ b ∧ s(a, b) ∈ gcdPairSet n := by
  simp

instance decidableRelGcdGraphAdj (n : ℕ) : DecidableRel (gcdGraph n).Adj :=
  fun a b ↦ inferInstanceAs (Decidable (a ≠ b ∧ Nat.gcd a.val b.val ∣ n))

/-! ### 2. Properties and Examples of gcd-Pairs (Section 2) -/

/-- The set $\nu_6$ of gcd-pairs in $\mathbb{Z}_6$ has cardinality $16$. -/
theorem gcdPairSet_six_card : (gcdPairSet 6).card = 16 := by
  decide

/-- Explicit membership characterization of $\nu_6$ (Example 2.1). -/
theorem gcdPairSet_six_mem_iff (p : Sym2 (ZMod 6)) :
    p ∈ gcdPairSet 6 ↔
      p ∈ ({s(0, 1), s(0, 2), s(0, 3), s(1, 1), s(1, 2), s(1, 3), s(1, 4), s(1, 5),
            s(2, 2), s(2, 3), s(2, 4), s(2, 5), s(3, 3), s(3, 4), s(3, 5), s(4, 5)} :
            Finset (Sym2 (ZMod 6))) := by
  revert p
  decide

/-- If the canonical representative of $a \in \mathbb{Z}_n$ divides $n$, then $\{a, b\}$ is a
gcd-pair in $\mathbb{Z}_n$ for every $b \in \mathbb{Z}_n$ (Theorem 2.2). -/
theorem mem_gcdPairSet_of_dvd {n : ℕ} [NeZero n] (a b : ZMod n) (ha : a.val ∣ n) :
    s(a, b) ∈ gcdPairSet n := by
  rw [mk_mem_gcdPairSet_iff]
  exact Nat.dvd_trans (Nat.gcd_dvd_left a.val b.val) ha

/-- In $\mathbb{Z}_6$, the $15$ pairs containing a divisor $1$, $2$, or $3$ of $6$ are all
gcd-pairs in $\nu_6$ (Example 2.3). -/
theorem gcdPairSet_six_divisors_card :
    ((gcdPairSet 6).filter
      (fun p ↦ (1 : ZMod 6) ∈ p ∨ (2 : ZMod 6) ∈ p ∨ (3 : ZMod 6) ∈ p)).card = 15 := by
  decide

/-- The set $\nu_9$ of gcd-pairs in $\mathbb{Z}_9$ has cardinality $26$ (Example 2.4). -/
theorem gcdPairSet_nine_card : (gcdPairSet 9).card = 26 := by
  decide

/-- Explicit membership characterization of $\nu_9$ (Example 2.4). -/
theorem gcdPairSet_nine_mem_iff (p : Sym2 (ZMod 9)) :
    p ∈ gcdPairSet 9 ↔
      p ∈ ({s(0, 3), s(3, 3), s(3, 6), s(0, 1), s(1, 1), s(1, 2), s(1, 3), s(2, 3),
            s(1, 4), s(3, 4), s(1, 5), s(2, 5), s(3, 5), s(4, 5), s(1, 6), s(5, 6),
            s(1, 7), s(2, 7), s(3, 7), s(4, 7), s(5, 7), s(6, 7), s(1, 8), s(3, 8),
            s(5, 8), s(7, 8)} : Finset (Sym2 (ZMod 9))) := by
  revert p
  decide

/-- If $\gcd(a, n) = 1$ and $\{a, b\} \in \nu_n$, then $\gcd(a, b) = 1$ (Theorem 2.5). -/
theorem coprime_of_mem_gcdPairSet_of_coprime {n : ℕ} [NeZero n] (a b : ZMod n)
    (ha : Nat.gcd a.val n = 1) (hab : s(a, b) ∈ gcdPairSet n) :
    Nat.gcd a.val b.val = 1 := by
  rw [mk_mem_gcdPairSet_iff] at hab
  have hdvd : Nat.gcd a.val b.val ∣ Nat.gcd a.val n :=
    Nat.dvd_gcd (Nat.gcd_dvd_left a.val b.val) hab
  rw [ha] at hdvd
  exact Nat.dvd_one.mp hdvd

/-- In $\mathbb{Z}_9$, neither $\{4, 6\}$ nor $\{4, 8\}$ is a gcd-pair (Example 2.6). -/
theorem not_mem_gcdPairSet_nine_examples :
    s((4 : ZMod 9), 6) ∉ gcdPairSet 9 ∧ s((4 : ZMod 9), 8) ∉ gcdPairSet 9 := by
  decide

/-- Explicit unit finset $U(\mathbb{Z}_9) = \{1, 2, 4, 5, 7, 8\}$ (clarifying Example 2.6). -/
theorem zmodUnitFinset_nine :
    zmodUnitFinset 9 = ({1, 2, 4, 5, 7, 8} : Finset (ZMod 9)) := by
  decide

/-- Zero is not a unit in $\mathbb{Z}_9$ (clarifying Example 2.6). -/
theorem zero_notMem_zmodUnitFinset_nine : (0 : ZMod 9) ∉ zmodUnitFinset 9 := by
  decide

/-- Explicit nonzero zero-divisor finset $Z(\mathbb{Z}_8) = \{2, 4, 6\}$ (clarifying
Example 3.11). -/
theorem zmodZeroDivisorFinset_eight :
    zmodZeroDivisorFinset 8 = ({2, 4, 6} : Finset (ZMod 8)) := by
  decide

/-! ### 3. Algorithmic Characterizations (Coding Section) -/

/-- Upper-triangular enumeration equivalence (Coding section, Algorithm 1): $|\nu_n|$ equals the
number of ordered pairs $(a, b)$ in $\mathbb{Z}_n \times \mathbb{Z}_n$ with $a \le b$ and
$\gcd(a, b) \mid n$. -/
theorem card_gcdPairSet_eq_upperTriangular_count (n : ℕ) [NeZero n] :
    (gcdPairSet n).card =
      (((Finset.univ : Finset (ZMod n)) ×ˢ (Finset.univ : Finset (ZMod n))).filter
        (fun p ↦ p.1.val ≤ p.2.val ∧ Nat.gcd p.1.val p.2.val ∣ n)).card := by
  let S := ((Finset.univ : Finset (ZMod n)) ×ˢ (Finset.univ : Finset (ZMod n))).filter
    (fun p ↦ p.1.val ≤ p.2.val ∧ Nat.gcd p.1.val p.2.val ∣ n)
  refine Eq.symm (Finset.card_bij (s := S) (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_)
  · intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
    exact mk_mem_gcdPairSet_iff.mpr hp.2
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp₁ hp₂
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · have hval : p₁.1.val = p₁.2.val := by
        have hle1 : p₁.1.val ≤ p₁.2.val := hp₁.1
        have hle2 : p₁.2.val ≤ p₁.1.val := by simpa [h1, h2] using hp₂.1
        exact le_antisymm hle1 hle2
      have hp1eq : p₁.1 = p₁.2 := ZMod.val_injective n hval
      exact Prod.ext (hp1eq.trans h2) (hp1eq.symm.trans h1)
  · intro q hq
    induction q using Sym2.ind with
    | _ a b =>
      rw [mk_mem_gcdPairSet_iff] at hq
      rcases le_total a.val b.val with hab | hba
      · exact ⟨(a, b), by simp [S, hab, hq], rfl⟩
      · refine ⟨(b, a), by simp [S, hba, Nat.gcd_comm, hq], Sym2.eq_swap⟩

/-- Divisor-shortcut enumeration formula (Coding section, Algorithm 2): summing $(n - a) + 1$
whenever $a \mid n$ ($1 \le a < n$) and counting $\{a, b\}$ ($a \le b < n$) otherwise recovers
$|\nu_n|$ for every $n \ge 1$. -/
theorem card_gcdPairSet_eq_divisorShortcut_count (n : ℕ) [NeZero n] :
    (gcdPairSet n).card =
      ∑ a ∈ Finset.Ico 1 n,
        if a ∣ n then (n - a) + 1
        else ((Finset.Ico a n).filter (fun b ↦ Nat.gcd a b ∣ n)).card := by
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  rcases eq_or_lt_of_le hn1 with rfl | hn
  · simp [gcdPairSet, Nat.ne_of_lt (ZMod.val_lt _)]
  rw [card_gcdPairSet_eq_upperTriangular_count]
  have hcast :
      (((Finset.univ : Finset (ZMod n)) ×ˢ (Finset.univ : Finset (ZMod n))).filter
        (fun p ↦ p.1.val ≤ p.2.val ∧ Nat.gcd p.1.val p.2.val ∣ n)).card =
      ∑ a ∈ Finset.range n, ((Finset.Ico a n).filter (fun b ↦ Nat.gcd a b ∣ n)).card := by
    let S := ((Finset.univ : Finset (ZMod n)) ×ˢ (Finset.univ : Finset (ZMod n))).filter
      (fun p ↦ p.1.val ≤ p.2.val ∧ Nat.gcd p.1.val p.2.val ∣ n)
    have hbij :
        S.card =
        ((Finset.range n ×ˢ Finset.range n).filter
          (fun p ↦ p.1 ≤ p.2 ∧ Nat.gcd p.1 p.2 ∣ n)).card := by
      refine Finset.card_bij (s := S) (fun p _ ↦ (p.1.val, p.2.val)) ?_ ?_ ?_
      · intro p hp
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
        simp [ZMod.val_lt, hp.1, hp.2]
      · intro p₁ _ p₂ _ heq
        obtain ⟨h1, h2⟩ := Prod.mk.inj heq
        exact Prod.ext (ZMod.val_injective n h1) (ZMod.val_injective n h2)
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
        refine ⟨((q.1 : ZMod n), (q.2 : ZMod n)), ?_, ?_⟩
        · simp [S, ZMod.val_natCast, Nat.mod_eq_of_lt hq.1.1, Nat.mod_eq_of_lt hq.1.2, hq.2]
        · exact Prod.ext (ZMod.val_natCast_of_lt hq.1.1) (ZMod.val_natCast_of_lt hq.1.2)
    rw [hbij, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.card_filter]
    have hsub : Finset.Ico a n ⊆ Finset.range n := fun x hx ↦
      Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hab : a ≤ b := (Finset.mem_Ico.mp hb).1
      simp [hab]
    · intro b hb_rng hb
      have hbn : b < n := Finset.mem_range.mp hb_rng
      have hlt : b < a := by
        simp only [Finset.mem_Ico, not_and] at hb
        by_contra hge
        push Not at hge
        exact absurd hbn (hb hge)
      simp [not_le.mpr hlt]
  have hico0 : Finset.Ico 0 n = insert 0 (Finset.Ico 1 n) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  rw [hcast, Finset.range_eq_Ico, hico0, Finset.sum_insert (by simp)]
  have hzero :
      ((Finset.Ico 0 n).filter (fun b ↦ Nat.gcd 0 b ∣ n)).card = (n.divisors.erase n).card := by
    refine Finset.card_bij (fun b _ ↦ b) ?_ (fun _ _ _ _ h ↦ h) ?_
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_Ico, Nat.gcd_zero_left] at hb
      have hb0 : b ≠ 0 := by rintro rfl; exact absurd hb.2 (by simp [NeZero.ne n])
      exact Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨hb.2, NeZero.ne n⟩⟩
    · intro d hd
      obtain ⟨hdn, hdmem⟩ := Finset.mem_erase.mp hd
      obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hdmem
      have hdlt : d < n := Nat.lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) hdn
      exact ⟨d, by simp [hdlt, hdvd], rfl⟩
  rw [hzero]
  have hdvd_split :
      ∑ a ∈ Finset.Ico 1 n,
        (if a ∣ n then (n - a) + 1
         else ((Finset.Ico a n).filter (fun b ↦ Nat.gcd a b ∣ n)).card) =
      (∑ a ∈ Finset.Ico 1 n, if a ∣ n then 1 else 0) +
        ∑ a ∈ Finset.Ico 1 n,
          if a ∣ n then n - a
          else ((Finset.Ico a n).filter (fun b ↦ Nat.gcd a b ∣ n)).card := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> ring
  rw [hdvd_split]
  have hdiv_card :
      (n.divisors.erase n).card = ∑ a ∈ Finset.Ico 1 n, if a ∣ n then 1 else 0 := by
    rw [← Finset.card_filter]
    refine Finset.card_bij (fun d _ ↦ d) ?_ (fun _ _ _ _ h ↦ h) ?_
    · intro d hd
      obtain ⟨hdn, hdmem⟩ := Finset.mem_erase.mp hd
      obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hdmem
      have hdpos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hdlt : d < n := Nat.lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) hdn
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hdpos, hdlt⟩, hdvd⟩
    · intro a ha
      obtain ⟨hico, hdvd⟩ := Finset.mem_filter.mp ha
      obtain ⟨_, han⟩ := Finset.mem_Ico.mp hico
      exact ⟨a, Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨hdvd, NeZero.ne n⟩⟩, rfl⟩
  rw [hdiv_card]
  congr 1
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  split_ifs with hdvd
  · have han : a ≤ n := le_of_lt (Finset.mem_Ico.mp ha).2
    have hfull : (Finset.Ico a n).filter (fun b ↦ Nat.gcd a b ∣ n) = Finset.Ico a n := by
      ext b
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro _
      exact Nat.dvd_trans (Nat.gcd_dvd_left a b) hdvd
    rw [hfull, Nat.card_Ico]
  · rfl

/-- Remainder-reduction characterization for arbitrary integer representatives (Coding section,
Algorithm 3): for $a, b \in \mathbb{Z}$, $\{[a]_n, [b]_n\} \in \nu_n$ if and only if
$(a \bmod n, b \bmod n) \neq (0, 0)$ and $\gcd(|a \bmod n|, |b \bmod n|) \mid n$. -/
theorem int_cast_mem_gcdPairSet_iff (n : ℕ) [NeZero n] (a b : ℤ) :
    s((a : ZMod n), (b : ZMod n)) ∈ gcdPairSet n ↔
      ¬ (a % (n : ℤ) = 0 ∧ b % (n : ℤ) = 0) ∧
        Nat.gcd (a % (n : ℤ)).natAbs (b % (n : ℤ)).natAbs ∣ n := by
  rw [mk_mem_gcdPairSet_iff]
  have ha : ZMod.val (a : ZMod n) = (a % (n : ℤ)).natAbs := by
    have hcast : ((ZMod.val (a : ZMod n) : ℕ) : ℤ) = a % (n : ℤ) := ZMod.val_intCast a
    have hnonneg : 0 ≤ a % (n : ℤ) := Int.emod_nonneg a (Nat.cast_ne_zero.mpr (NeZero.ne n))
    exact Int.ofNat_inj.mp (hcast.trans (Int.ofNat_natAbs_of_nonneg hnonneg).symm)
  have hb : ZMod.val (b : ZMod n) = (b % (n : ℤ)).natAbs := by
    have hcast : ((ZMod.val (b : ZMod n) : ℕ) : ℤ) = b % (n : ℤ) := ZMod.val_intCast b
    have hnonneg : 0 ≤ b % (n : ℤ) := Int.emod_nonneg b (Nat.cast_ne_zero.mpr (NeZero.ne n))
    exact Int.ofNat_inj.mp (hcast.trans (Int.ofNat_natAbs_of_nonneg hnonneg).symm)
  rw [ha, hb]
  refine ⟨fun hdvd ↦ ⟨?_, hdvd⟩, fun h ↦ h.2⟩
  rintro ⟨ha0, hb0⟩
  simp [ha0, hb0, NeZero.ne n] at hdvd

/-- Verification of Figure 1: in $G_5$, the vertex $1$ is adjacent to $0, 2, 3, 4$, and among
$\{0, 2, 3, 4\}$ the edges are $\{2, 3\}$ and $\{3, 4\}$. -/
theorem figure_one_gcdGraph_five :
    (gcdGraph 5).Adj 1 0 ∧ (gcdGraph 5).Adj 1 2 ∧ (gcdGraph 5).Adj 1 3 ∧ (gcdGraph 5).Adj 1 4 ∧
      (gcdGraph 5).Adj 2 3 ∧ (gcdGraph 5).Adj 3 4 ∧ ¬ (gcdGraph 5).Adj 2 4 ∧
      ¬ (gcdGraph 5).Adj 0 2 ∧ ¬ (gcdGraph 5).Adj 0 3 ∧ ¬ (gcdGraph 5).Adj 0 4 := by
  decide

/-- Intended-domain non-vacuity witness: for $n = 6$, $\nu_6$, $\nu_{6, Z(\mathbb{Z}_6)}$,
$U(\mathbb{Z}_6)$, $Z(\mathbb{Z}_6)$, and $G_6$ are all nonempty and non-trivial. -/
theorem exists_nontrivial_gcdPair_carriers :
    ∃ (n : ℕ) (_ : NeZero n),
      (gcdPairSet n).Nonempty ∧
      (gcdPairSubSet n (zmodZeroDivisorFinset n)).Nonempty ∧
      (zmodUnitFinset n).Nonempty ∧
      (zmodZeroDivisorFinset n).Nonempty ∧
      ∃ u v : ZMod n, (gcdGraph n).Adj u v := by
  refine ⟨6, ⟨by decide⟩, ⟨s(1, 2), by decide⟩, ⟨s(2, 3), by decide⟩,
    ⟨1, by decide⟩, ⟨2, by decide⟩, 1, 2, by decide⟩

end Papers.arxiv_2206_01847
