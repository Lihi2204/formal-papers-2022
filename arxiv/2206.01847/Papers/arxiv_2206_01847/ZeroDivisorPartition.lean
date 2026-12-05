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

public import Papers.arxiv_2206_01847.Basic
public import Papers.arxiv_2206_01847.PrimePowerEnumeration

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zero-Divisor Cell Partition and Subset Lower Bounds (Section 3, Part 2)

Formalizes the partition of $Z(\mathbb{Z}_n)$ into cells $S'_d$ ($d \in D_n$), Theorem 3.5,
Corollary 3.6, and Examples 3.4 and 3.7 of Tapanyo, Tongpikul, and Kaewpradit
(`arXiv:2206.01847`):

* `nontrivialDivisors`, `zeroDivisorCell`, `biUnion_zeroDivisorCell_eq_zmodZeroDivisorFinset`,
  `biUnion_divisors_erase_one_zeroDivisorCell`, `pairwiseDisjoint_zeroDivisorCell`: partition
  $Z(\mathbb{Z}_n) = \bigsqcup_{d \in D_n} S'_d$.
* `zeroDivisorCell_six_examples`: explicit cells and gcd-pairs in $\mathbb{Z}_6$ (Example 3.4).
* `card_gcdPairSubSet_zeroDivisorCell`, `sum_card_gcdPairSubSet_units_le`,
  `card_gcdPairSubSet_one_units`: bijection $|\nu_{n, S'_d}| = |\nu_{m, U(\mathbb{Z}_m)}|$ and
  lower bound $|\nu_{n, Z(\mathbb{Z}_n)}| \ge \sum_{d \in D_n} |\nu_{m, U(\mathbb{Z}_m)}|$
  (Theorem 3.5).
* `card_gcdPairSubSet_zeroDivisor_mul_primes_ge`: lower bound for $|\nu_{pq, Z(\mathbb{Z}_{pq})}|$
  (Corollary 3.6).
* `card_gcdPairSubSet_zeroDivisor_fifteen`, `zmodZeroDivisorFinset_fifteen`: numerical
  verification for $n = 15$ (Example 3.7).
-/

public section

namespace Papers.arxiv_2206_01847

/-- The finset $D_n = \{d \in \mathbb{N} : d \mid n,\ d \neq 1,\ d \neq n\}$ of nontrivial proper
positive divisors of $n$. -/
@[expose] def nontrivialDivisors (n : ℕ) : Finset ℕ :=
  n.divisors.filter (fun d ↦ d ≠ 1 ∧ d ≠ n)

/-- Definitional expansion of `nontrivialDivisors`. -/
lemma nontrivialDivisors_def (n : ℕ) :
    nontrivialDivisors n = n.divisors.filter (fun d ↦ d ≠ 1 ∧ d ≠ n) :=
  rfl

@[simp, grind =]
lemma mem_nontrivialDivisors_iff {n d : ℕ} :
    d ∈ nontrivialDivisors n ↔ d ∣ n ∧ n ≠ 0 ∧ d ≠ 1 ∧ d ≠ n := by
  simp [nontrivialDivisors, Nat.mem_divisors, and_assoc]

lemma neZero_div_of_mem_nontrivialDivisors {n d : ℕ} (hd : d ∈ nontrivialDivisors n) :
    NeZero (n / d) := by
  obtain ⟨hdvd, hn0, _, _⟩ := mem_nontrivialDivisors_iff.mp hd
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hnpos
  exact ⟨Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hnpos hdvd) hdpos)⟩

/-- The zero-divisor cell $S'_d = \{x \in \mathbb{Z}_n \setminus \{0\} : \gcd(x, n) = d\}$
for $d \in D_n$. -/
@[expose] def zeroDivisorCell (n : ℕ) [NeZero n] (d : ℕ) : Finset (ZMod n) :=
  Finset.univ.filter (fun x ↦ x ≠ 0 ∧ Nat.gcd x.val n = d)

/-- Definitional expansion of `zeroDivisorCell`. -/
lemma zeroDivisorCell_def (n : ℕ) [NeZero n] (d : ℕ) :
    zeroDivisorCell n d = Finset.univ.filter (fun x ↦ x ≠ 0 ∧ Nat.gcd x.val n = d) :=
  rfl

@[simp, grind =]
lemma mem_zeroDivisorCell_iff {n : ℕ} [NeZero n] {d : ℕ} {x : ZMod n} :
    x ∈ zeroDivisorCell n d ↔ x ≠ 0 ∧ Nat.gcd x.val n = d := by
  simp [zeroDivisorCell]

/-- Characterization of $S'_d$ as multiples $rd$ ($1 \le r < n / d$) with $\gcd(rd, n) = d$. -/
lemma mem_zeroDivisorCell_iff_exists_mul {n : ℕ} [NeZero n] {d : ℕ} (hd : d ∈ nontrivialDivisors n)
    {x : ZMod n} :
    x ∈ zeroDivisorCell n d ↔
      ∃ r, 1 ≤ r ∧ r < n / d ∧ x = ((r * d : ℕ) : ZMod n) ∧ Nat.gcd (r * d) n = d := by
  rw [mem_zeroDivisorCell_iff]
  obtain ⟨hdvd, hn0, _, _⟩ := mem_nontrivialDivisors_iff.mp hd
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn0)
  constructor
  · rintro ⟨hx0, hgcd⟩
    have hdx : d ∣ x.val := hgcd ▸ Nat.gcd_dvd_left x.val n
    obtain ⟨r, hr⟩ := hdx
    have hxpos : 0 < x.val := Nat.pos_of_ne_zero fun h0 ↦
      hx0 (ZMod.val_injective n (by simpa using h0))
    have hxlt : x.val < n := ZMod.val_lt x
    have hr1 : 1 ≤ r := by
      rcases Nat.eq_zero_or_pos r with rfl | hpos
      · simp [hr] at hxpos
      · exact hpos
    have hrd_lt : d * r < n := hr ▸ hxlt
    have hrlt : r < n / d :=
      (Nat.lt_div_iff_mul_lt' hdvd r).mpr (by simpa [Nat.mul_comm] using hrd_lt)
    refine ⟨r, hr1, hrlt, ?_, ?_⟩
    · apply ZMod.val_injective n
      rw [ZMod.val_natCast_of_lt (by simpa [Nat.mul_comm] using hrd_lt), hr, Nat.mul_comm]
    · rwa [Nat.mul_comm, ← hr]
  · rintro ⟨r, hr1, hrlt, rfl, hgcd⟩
    have hrd_lt : r * d < n := by
      have := (Nat.lt_div_iff_mul_lt' hdvd r).mp hrlt
      simpa [Nat.mul_comm] using this
    have hval : (((r * d : ℕ) : ZMod n)).val = r * d := ZMod.val_natCast_of_lt hrd_lt
    refine ⟨?_, by rwa [hval]⟩
    intro h0
    have := congrArg ZMod.val h0
    rw [hval, ZMod.val_zero] at this
    nlinarith

/-- The cells $\{S'_d : d \in D_n\}$ form a pairwise disjoint partition of $Z(\mathbb{Z}_n)$. -/
theorem biUnion_zeroDivisorCell_eq_zmodZeroDivisorFinset (n : ℕ) [NeZero n] :
    (nontrivialDivisors n).biUnion (zeroDivisorCell n) = zmodZeroDivisorFinset n := by
  ext x
  simp only [Finset.mem_biUnion, mem_nontrivialDivisors_iff, mem_zeroDivisorCell_iff,
    mem_zmodZeroDivisorFinset_iff_not_coprime, Nat.Coprime]
  constructor
  · rintro ⟨d, ⟨_, _, hd1, _⟩, hx0, hgcd⟩
    exact ⟨hx0, hgcd ▸ hd1⟩
  · rintro ⟨hx0, hgcd⟩
    have hxpos : 0 < x.val := Nat.pos_of_ne_zero fun h0 ↦
      hx0 (ZMod.val_injective n (h0.trans ZMod.val_zero.symm))
    have hne_n : Nat.gcd x.val n ≠ n := by
      have hle : Nat.gcd x.val n ≤ x.val := Nat.gcd_le_left n hxpos
      have hlt : x.val < n := ZMod.val_lt x
      omega
    exact ⟨Nat.gcd x.val n, ⟨Nat.gcd_dvd_right x.val n, NeZero.ne n, hgcd, hne_n⟩, hx0, rfl⟩

lemma pairwiseDisjoint_zeroDivisorCell (n : ℕ) [NeZero n] :
    Set.PairwiseDisjoint (nontrivialDivisors n : Set ℕ) (zeroDivisorCell n) := by
  intro d₁ _ d₂ _ hne
  exact Finset.disjoint_left.mpr fun x hx1 hx2 ↦
    hne ((mem_zeroDivisorCell_iff.mp hx1).2.symm.trans (mem_zeroDivisorCell_iff.mp hx2).2)

/-- The zero-divisor cell $S'_n$ for the improper divisor $d = n$ is empty. -/
lemma zeroDivisorCell_self_eq_empty (n : ℕ) [NeZero n] :
    zeroDivisorCell n n = ∅ := by
  ext x
  simp only [mem_zeroDivisorCell_iff, Finset.notMem_empty, iff_false, not_and]
  intro hx0 hgcd
  have hxpos : 0 < x.val := Nat.pos_of_ne_zero fun h0 ↦
    hx0 (ZMod.val_injective n (h0.trans ZMod.val_zero.symm))
  have hle : Nat.gcd x.val n ≤ x.val := Nat.gcd_le_left n hxpos
  have hlt : x.val < n := ZMod.val_lt x
  omega

/-- Exact partition of $Z(\mathbb{Z}_n)$ over $D_n = \{d \in \mathbb{N} : d \mid n,\ d \neq 1\}$
(`n.divisors.erase 1`), matching the definition of $D_n$ in Section 3. -/
theorem biUnion_divisors_erase_one_zeroDivisorCell (n : ℕ) [NeZero n] :
    (n.divisors.erase 1).biUnion (zeroDivisorCell n) = zmodZeroDivisorFinset n := by
  rcases eq_or_ne n 1 with rfl | hn1
  · have h1 : (1 : ℕ).divisors.erase 1 = ∅ := by decide
    have hz1 : zmodZeroDivisorFinset 1 = ∅ := by
      ext x
      simp [Subsingleton.elim x 0]
    rw [h1, Finset.biUnion_empty, hz1]
  · have hins : n.divisors.erase 1 = insert n (nontrivialDivisors n) := by
      ext d
      simp only [Finset.mem_erase, Nat.mem_divisors, Finset.mem_insert, mem_nontrivialDivisors_iff]
      constructor
      · rintro ⟨hd1, hdvd, hn0⟩
        rcases eq_or_ne d n with rfl | hdn
        · exact Or.inl rfl
        · exact Or.inr ⟨hdvd, hn0, hd1, hdn⟩
      · rintro (rfl | ⟨hdvd, hn0, hd1, _⟩)
        · exact ⟨hn1, dvd_refl d, NeZero.ne d⟩
        · exact ⟨hd1, hdvd, hn0⟩
    rw [hins, Finset.biUnion_insert, zeroDivisorCell_self_eq_empty, Finset.empty_union,
      biUnion_zeroDivisorCell_eq_zmodZeroDivisorFinset]

/-- The cells $\{S'_d : d \in D_n\}$ indexed over $D_n = \mathrm{divisors}(n) \setminus \{1\}$ are
pairwise disjoint. -/
lemma pairwiseDisjoint_divisors_erase_one_zeroDivisorCell (n : ℕ) [NeZero n] :
    Set.PairwiseDisjoint (n.divisors.erase 1 : Set ℕ) (zeroDivisorCell n) := by
  intro d₁ _ d₂ _ hne
  exact Finset.disjoint_left.mpr fun x hx1 hx2 ↦
    hne ((mem_zeroDivisorCell_iff.mp hx1).2.symm.trans (mem_zeroDivisorCell_iff.mp hx2).2)

/-- Example 3.4: in $\mathbb{Z}_6$, $S'_2 = \{2, 4\}$, $S'_3 = \{3\}$, and
$\{2, 3\}, \{3, 4\} \in \nu_6$. -/
theorem zeroDivisorCell_six_examples :
    zeroDivisorCell 6 2 = {(2 : ZMod 6), 4} ∧
      zeroDivisorCell 6 3 = {(3 : ZMod 6)} ∧
      s((2 : ZMod 6), 3) ∈ gcdPairSet 6 ∧
      s((3 : ZMod 6), 4) ∈ gcdPairSet 6 := by
  decide

lemma card_zeroDivisorCell_of_prime {n d m : ℕ} [NeZero n] (hd : d ∈ nontrivialDivisors n)
    (hdm : n / d = m) (hm : m.Prime) :
    (zeroDivisorCell n d).card = m - 1 := by
  obtain ⟨hdvd, hn0, _, _⟩ := mem_nontrivialDivisors_iff.mp hd
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn0)
  have hmul : d * m = n := hdm ▸ Nat.mul_div_cancel' hdvd
  have hcard : (zeroDivisorCell n d).card = (Finset.Ico 1 m).card := by
    refine Finset.card_bij (s := zeroDivisorCell n d) (t := Finset.Ico 1 m)
      (fun x _ ↦ x.val / d) ?_ ?_ ?_
    · intro x hx
      obtain ⟨r, hr1, hrp, rfl, _⟩ := (mem_zeroDivisorCell_iff_exists_mul hd).mp hx
      rw [hdm] at hrp
      have hrd_lt : r * d < n := by nlinarith
      rw [ZMod.val_natCast_of_lt hrd_lt, Nat.mul_div_cancel r hdpos]
      exact Finset.mem_Ico.mpr ⟨hr1, hrp⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      obtain ⟨r₁, _, hrp₁, rfl, _⟩ := (mem_zeroDivisorCell_iff_exists_mul hd).mp hx₁
      obtain ⟨r₂, _, hrp₂, rfl, _⟩ := (mem_zeroDivisorCell_iff_exists_mul hd).mp hx₂
      rw [hdm] at hrp₁ hrp₂
      have h1 : r₁ * d < n := by nlinarith
      have h2 : r₂ * d < n := by nlinarith
      rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2,
        Nat.mul_div_cancel r₁ hdpos, Nat.mul_div_cancel r₂ hdpos] at heq
      rw [heq]
    · intro r hr
      obtain ⟨hr1, hrp⟩ := Finset.mem_Ico.mp hr
      have hrd_lt : r * d < n := by nlinarith
      refine ⟨((r * d : ℕ) : ZMod n), (mem_zeroDivisorCell_iff_exists_mul hd).mpr ?_, ?_⟩
      · refine ⟨r, hr1, by rwa [hdm], rfl, ?_⟩
        have hcop : Nat.Coprime r m := (hm.coprime_iff_not_dvd.mpr fun hmr ↦
          Nat.not_dvd_of_pos_of_lt (by omega) hrp hmr).symm
        calc
          Nat.gcd (r * d) n = Nat.gcd (r * d) (m * d) := by rw [← hmul, Nat.mul_comm d m]
          _ = Nat.gcd r m * d := Nat.gcd_mul_right r d m
          _ = d := by rw [hcop.gcd_eq_one, one_mul]
      · rw [ZMod.val_natCast_of_lt hrd_lt, Nat.mul_div_cancel r hdpos]
  rw [hcard, Nat.card_Ico]

/-- Bijection between $\nu_{n, S'_d}$ and $\nu_{m, U(\mathbb{Z}_m)}$ for $d \in D_n$ and
$m = n / d$ (proof of Theorem 3.5). -/
theorem card_gcdPairSubSet_zeroDivisorCell (n : ℕ) [NeZero n] {d : ℕ}
    (hd : d ∈ nontrivialDivisors n) :
    have : NeZero (n / d) := neZero_div_of_mem_nontrivialDivisors hd
    (gcdPairSubSet n (zeroDivisorCell n d)).card =
      (gcdPairSubSet (n / d) (zmodUnitFinset (n / d))).card := by
  dsimp only
  obtain ⟨hdvd, hn0, _, hdn⟩ := mem_nontrivialDivisors_iff.mp hd
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hnpos
  have : NeZero (n / d) := neZero_div_of_mem_nontrivialDivisors hd
  have hdm : d * (n / d) = n := Nat.mul_div_cancel' hdvd
  let φ : ZMod (n / d) → ZMod n := fun r ↦ ((r.val * d : ℕ) : ZMod n)
  have hφ_val : ∀ r : ZMod (n / d), (φ r).val = r.val * d := by
    intro r
    apply ZMod.val_natCast_of_lt
    have hrm : r.val < n / d := ZMod.val_lt r
    nlinarith
  have hφ_inj : Function.Injective φ := by
    intro r₁ r₂ heq
    have := congrArg ZMod.val heq
    rw [hφ_val, hφ_val] at this
    exact ZMod.val_injective (n / d) (Nat.eq_of_mul_eq_mul_right hdpos this)
  have hφ_mem : ∀ r : ZMod (n / d), φ r ∈ zeroDivisorCell n d ↔ r ∈ zmodUnitFinset (n / d) := by
    intro r
    rw [mem_zeroDivisorCell_iff, mem_zmodUnitFinset_iff_coprime, hφ_val]
    constructor
    · rintro ⟨_, hgcd⟩
      have hgcd' : Nat.gcd (r.val * d) (d * (n / d)) = d := by rwa [hdm]
      rw [Nat.mul_comm r.val d, Nat.gcd_mul_left] at hgcd'
      have h1 : d * Nat.gcd r.val (n / d) = d * 1 := by simpa using hgcd'
      exact Nat.eq_of_mul_eq_mul_left hdpos h1
    · intro hcop
      have hgcd : Nat.gcd (r.val * d) n = d := by
        calc
          Nat.gcd (r.val * d) n = Nat.gcd (r.val * d) (d * (n / d)) := by rw [hdm]
          _ = d * Nat.gcd r.val (n / d) := by rw [Nat.mul_comm r.val d, Nat.gcd_mul_left]
          _ = d := by rw [hcop, Nat.mul_one]
      have hnd1 : n / d ≠ 1 := fun h1 ↦ hdn (by have := hdm; rw [h1, mul_one] at this; exact this)
      have hr0 : r.val ≠ 0 := fun h0 ↦ hnd1 (by simpa [h0] using hcop)
      refine ⟨?_, hgcd⟩
      intro h0
      have hv0 := congrArg ZMod.val h0
      rw [hφ_val, ZMod.val_zero] at hv0
      rcases mul_eq_zero.mp hv0 with h | h
      · exact hr0 h
      · omega
  refine (Finset.card_bij (s := gcdPairSubSet (n / d) (zmodUnitFinset (n / d)))
    (fun p _ ↦ Sym2.map φ p) ?_ ?_ ?_).symm
  · intro p hp
    induction p using Sym2.ind with
    | _ r s =>
      rw [mk_mem_gcdPairSubSet_iff] at hp
      rw [Sym2.map_mk, mk_mem_gcdPairSubSet_iff]
      obtain ⟨hdvd_m, hr, hs⟩ := hp
      refine ⟨?_, (hφ_mem r).mpr hr, (hφ_mem s).mpr hs⟩
      rw [hφ_val, hφ_val]
      calc
        Nat.gcd (r.val * d) (s.val * d) = d * Nat.gcd r.val s.val := by
          rw [Nat.mul_comm r.val d, Nat.mul_comm s.val d, Nat.gcd_mul_left]
        _ ∣ d * (n / d) := Nat.mul_dvd_mul_left d hdvd_m
        _ = n := hdm
  · intro p₁ _ p₂ _ heq
    exact Sym2.map.injective hφ_inj heq
  · intro q hq
    induction q using Sym2.ind with
    | _ a b =>
      rw [mk_mem_gcdPairSubSet_iff] at hq
      obtain ⟨hdvd_n, ha, hb⟩ := hq
      obtain ⟨r, _, hrlt, rfl, _⟩ := (mem_zeroDivisorCell_iff_exists_mul hd).mp ha
      obtain ⟨s, _, hslt, rfl, _⟩ := (mem_zeroDivisorCell_iff_exists_mul hd).mp hb
      let r' : ZMod (n / d) := (r : ZMod (n / d))
      let s' : ZMod (n / d) := (s : ZMod (n / d))
      have hrval : r'.val = r := ZMod.val_natCast_of_lt hrlt
      have hsval : s'.val = s := ZMod.val_natCast_of_lt hslt
      have hr'eq : φ r' = ((r * d : ℕ) : ZMod n) := by simp only [φ, hrval]
      have hs'eq : φ s' = ((s * d : ℕ) : ZMod n) := by simp only [φ, hsval]
      refine ⟨s(r', s'), ?_, by simp [Sym2.map_mk, hr'eq, hs'eq]⟩
      rw [mk_mem_gcdPairSubSet_iff]
      refine ⟨?_, (hφ_mem r').mp (hr'eq ▸ ha), (hφ_mem s').mp (hs'eq ▸ hb)⟩
      have hrd_lt : r * d < n := by nlinarith
      have hsd_lt : s * d < n := by nlinarith
      rw [ZMod.val_natCast_of_lt hrd_lt, ZMod.val_natCast_of_lt hsd_lt,
        ← hdm, Nat.mul_comm r d, Nat.mul_comm s d, Nat.gcd_mul_left] at hdvd_n
      have hdvd_m := (Nat.mul_dvd_mul_iff_left hdpos).mp hdvd_n
      simpa [hrval, hsval] using hdvd_m

/-- Lower bound for $|\nu_{n, Z(\mathbb{Z}_n)}|$ (Theorem 3.5):
$$|\nu_{n, Z(\mathbb{Z}_n)}| \ge \sum_{d \in D_n} |\nu_{m, U(\mathbb{Z}_m)}| \quad (m = n / d).$$ -/
theorem sum_card_gcdPairSubSet_units_le (n : ℕ) [NeZero n] :
    (∑ d ∈ (nontrivialDivisors n).attach,
      have : NeZero (n / d.1) := neZero_div_of_mem_nontrivialDivisors d.2
      (gcdPairSubSet (n / d.1) (zmodUnitFinset (n / d.1))).card) ≤
      (gcdPairSubSet n (zmodZeroDivisorFinset n)).card := by
  have hsub :
      (nontrivialDivisors n).biUnion (fun d ↦ gcdPairSubSet n (zeroDivisorCell n d)) ⊆
        gcdPairSubSet n (zmodZeroDivisorFinset n) := by
    intro p hp
    obtain ⟨d, hd, hpd⟩ := Finset.mem_biUnion.mp hp
    refine gcdPairSubSet_mono ?_ hpd
    rw [← biUnion_zeroDivisorCell_eq_zmodZeroDivisorFinset]
    exact Finset.subset_biUnion_of_mem _ hd
  have hdisj :
      Set.PairwiseDisjoint (nontrivialDivisors n : Set ℕ)
        (fun d ↦ gcdPairSubSet n (zeroDivisorCell n d)) := by
    intro d₁ hd₁ d₂ hd₂ hne
    refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
    induction p using Sym2.ind with
    | _ a b =>
      rw [mk_mem_gcdPairSubSet_iff] at hp1 hp2
      exact Finset.disjoint_left.mp (pairwiseDisjoint_zeroDivisorCell n hd₁ hd₂ hne) hp1.2.1 hp2.2.1
  calc
    (∑ d ∈ (nontrivialDivisors n).attach,
        have : NeZero (n / d.1) := neZero_div_of_mem_nontrivialDivisors d.2
        (gcdPairSubSet (n / d.1) (zmodUnitFinset (n / d.1))).card)
      = ∑ d ∈ (nontrivialDivisors n).attach, (gcdPairSubSet n (zeroDivisorCell n d.1)).card := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        exact (card_gcdPairSubSet_zeroDivisorCell n d.2).symm
    _ = ∑ d ∈ nontrivialDivisors n, (gcdPairSubSet n (zeroDivisorCell n d)).card :=
        Finset.sum_attach (nontrivialDivisors n)
          (fun d ↦ (gcdPairSubSet n (zeroDivisorCell n d)).card)
    _ = ((nontrivialDivisors n).biUnion (fun d ↦ gcdPairSubSet n (zeroDivisorCell n d))).card :=
        (Finset.card_biUnion hdisj).symm
    _ ≤ (gcdPairSubSet n (zmodZeroDivisorFinset n)).card := Finset.card_le_card hsub

/-- In $\mathbb{Z}_1$, there are no gcd-pairs, so $|\nu_{1, U(\mathbb{Z}_1)}| = 0$. -/
lemma card_gcdPairSubSet_one_units : (gcdPairSubSet 1 (zmodUnitFinset 1)).card = 0 := by
  decide

lemma neZero_div_of_mem_divisors_erase_one {n d : ℕ} (hd : d ∈ n.divisors.erase 1) :
    NeZero (n / d) := by
  obtain ⟨hdvd, hn0⟩ := Nat.mem_divisors.mp (Finset.mem_of_mem_erase hd)
  exact ⟨Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd)
    (Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn0)))⟩

lemma card_gcdPairSubSet_zmodUnitFinset_congr {a b : ℕ} (hab : a = b)
    [NeZero a] [NeZero b] :
    (gcdPairSubSet a (zmodUnitFinset a)).card = (gcdPairSubSet b (zmodUnitFinset b)).card := by
  subst hab
  rfl

/-- Lower bound for $|\nu_{n, Z(\mathbb{Z}_n)}|$ indexed over
$D_n = \{d \in \mathbb{N} : d \mid n \text{ and } d \neq 1\}$ (Theorem 3.5):
$$|\nu_{n, Z(\mathbb{Z}_n)}| \ge \sum_{d \in D_n} |\nu_{m, U(\mathbb{Z}_m)}| \quad (m = n / d).$$ -/
theorem sum_divisors_erase_one_card_gcdPairSubSet_units_le (n : ℕ) [NeZero n] :
    (∑ d ∈ (n.divisors.erase 1).attach,
      have : NeZero (n / d.1) := neZero_div_of_mem_divisors_erase_one d.2
      (gcdPairSubSet (n / d.1) (zmodUnitFinset (n / d.1))).card) ≤
      (gcdPairSubSet n (zmodZeroDivisorFinset n)).card := by
  let f : ℕ → ℕ := fun d ↦
    if h : decide (n / d ≠ 0) = true then
      have : NeZero (n / d) := ⟨of_decide_eq_true h⟩
      (gcdPairSubSet (n / d) (zmodUnitFinset (n / d))).card
    else 0
  have h1 :
      (∑ d ∈ (n.divisors.erase 1).attach,
        have : NeZero (n / d.1) := neZero_div_of_mem_divisors_erase_one d.2
        (gcdPairSubSet (n / d.1) (zmodUnitFinset (n / d.1))).card) =
      ∑ d ∈ n.divisors.erase 1, f d := by
    rw [← Finset.sum_attach (n.divisors.erase 1) f]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hne : decide (n / d.1 ≠ 0) = true :=
      decide_eq_true (neZero_div_of_mem_divisors_erase_one d.2).ne
    simp only [f, hne, ↓reduceDIte]
  have h2 :
      (∑ d ∈ (nontrivialDivisors n).attach,
        have : NeZero (n / d.1) := neZero_div_of_mem_nontrivialDivisors d.2
        (gcdPairSubSet (n / d.1) (zmodUnitFinset (n / d.1))).card) =
      ∑ d ∈ nontrivialDivisors n, f d := by
    rw [← Finset.sum_attach (nontrivialDivisors n) f]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hne : decide (n / d.1 ≠ 0) = true :=
      decide_eq_true (neZero_div_of_mem_nontrivialDivisors d.2).ne
    simp only [f, hne, ↓reduceDIte]
  rw [h1]
  rcases eq_or_ne n 1 with rfl | hn1
  · have hemp : (1 : ℕ).divisors.erase 1 = ∅ := by decide
    rw [hemp, Finset.sum_empty]
    exact Nat.zero_le _
  · have hins : n.divisors.erase 1 = insert n (nontrivialDivisors n) := by
      ext d
      simp only [Finset.mem_erase, Nat.mem_divisors, Finset.mem_insert, mem_nontrivialDivisors_iff]
      constructor
      · rintro ⟨hd1, hdvd, hn0⟩
        rcases eq_or_ne d n with rfl | hdn
        · exact Or.inl rfl
        · exact Or.inr ⟨hdvd, hn0, hd1, hdn⟩
      · rintro (rfl | ⟨hdvd, hn0, hd1, _⟩)
        · exact ⟨hn1, dvd_refl d, NeZero.ne d⟩
        · exact ⟨hd1, hdvd, hn0⟩
    have hn_notMem : n ∉ nontrivialDivisors n := by
      simp [mem_nontrivialDivisors_iff]
    have hfn : f n = 0 := by
      have hdiv : n / n = 1 := Nat.div_self (NeZero.pos n)
      have hne : decide (n / n ≠ 0) = true :=
        decide_eq_true (by rw [hdiv]; exact one_ne_zero)
      simp only [f, hne, ↓reduceDIte]
      have : NeZero (n / n) := ⟨of_decide_eq_true hne⟩
      exact (card_gcdPairSubSet_zmodUnitFinset_congr hdiv).trans card_gcdPairSubSet_one_units
    rw [hins, Finset.sum_insert hn_notMem, hfn, zero_add, ← h2]
    exact sum_card_gcdPairSubSet_units_le n

lemma card_gcdPairSubSet_prime_units {p : ℕ} (hp : p.Prime) :
    have : NeZero p := ⟨hp.ne_zero⟩
    (gcdPairSubSet p (zmodUnitFinset p)).card = (gcdPairSet p).card - 1 := by
  dsimp only
  have : NeZero p := ⟨hp.ne_zero⟩
  have hval1 : ((1 : ZMod p)).val = 1 := by
    simpa using ZMod.val_natCast_of_lt hp.one_lt
  have hins : insert s((0 : ZMod p), 1) (gcdPairSubSet p (zmodUnitFinset p)) = gcdPairSet p := by
    ext q
    induction q using Sym2.ind with
    | _ a b =>
      simp only [Finset.mem_insert, Sym2.eq_iff, mk_mem_gcdPairSubSet_iff, mk_mem_gcdPairSet_iff,
        mem_zmodUnitFinset_iff_coprime]
      constructor
      · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨hdvd, _, _⟩)
        · simp [hval1]
        · simp [hval1]
        · exact hdvd
      · intro hdvd
        rcases eq_or_ne a 0 with rfl | ha0
        · simp only [ZMod.val_zero, Nat.gcd_zero_left] at hdvd
          have hb1 : b = 1 := by
            apply ZMod.val_injective p
            rw [hval1]
            rcases hp.eq_one_or_self_of_dvd b.val hdvd with h1 | hp_eq
            · exact h1
            · exact absurd hp_eq (Nat.ne_of_lt (ZMod.val_lt b))
          exact Or.inl (Or.inl ⟨rfl, hb1⟩)
        · rcases eq_or_ne b 0 with rfl | hb0
          · simp only [ZMod.val_zero, Nat.gcd_zero_right] at hdvd
            have ha1 : a = 1 := by
              apply ZMod.val_injective p
              rw [hval1]
              rcases hp.eq_one_or_self_of_dvd a.val hdvd with h1 | hp_eq
              · exact h1
              · exact absurd hp_eq (Nat.ne_of_lt (ZMod.val_lt a))
            exact Or.inl (Or.inr ⟨ha1, rfl⟩)
          · refine Or.inr ⟨hdvd, ?_, ?_⟩
            · exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr fun hpa ↦
                ha0 (ZMod.val_injective p
                  ((Nat.eq_zero_of_dvd_of_lt hpa (ZMod.val_lt a)).trans ZMod.val_zero.symm))).symm
            · exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr fun hpb ↦
                hb0 (ZMod.val_injective p
                  ((Nat.eq_zero_of_dvd_of_lt hpb (ZMod.val_lt b)).trans ZMod.val_zero.symm))).symm
  have hnotmem : s((0 : ZMod p), 1) ∉ gcdPairSubSet p (zmodUnitFinset p) := by
    rw [mk_mem_gcdPairSubSet_iff, mem_zmodUnitFinset_iff_coprime]
    simp [hp.ne_one]
  rw [← hins, Finset.card_insert_of_notMem hnotmem, Nat.add_sub_cancel]

/-- Lower bound for $|\nu_{pq, Z(\mathbb{Z}_{pq})}|$ for distinct primes $p \neq q$
(Corollary 3.6):
$$|\nu_{pq, Z(\mathbb{Z}_{pq})}| \ge |\nu_p| + |\nu_q| + p + q - 5.$$ -/
theorem card_gcdPairSubSet_zeroDivisor_mul_primes_ge (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero q := ⟨hq.ne_zero⟩
    (gcdPairSet p).card + (gcdPairSet q).card + p + q - 5 ≤
      (gcdPairSubSet (p * q) (zmodZeroDivisorFinset (p * q))).card := by
  dsimp only
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  let n := p * q
  let A_p := gcdPairSubSet n (zeroDivisorCell n p)
  let A_q := gcdPairSubSet n (zeroDivisorCell n q)
  let B := ((zeroDivisorCell n q).image (fun x ↦ s((p : ZMod n), x))) ∪
           ((zeroDivisorCell n p).image (fun y ↦ s(y, (q : ZMod n))))
  have hdp : p ∈ nontrivialDivisors n :=
    mem_nontrivialDivisors_iff.mpr
      ⟨dvd_mul_right p q, NeZero.ne n, hp.ne_one,
        fun h ↦ hq.ne_one (Nat.eq_of_mul_eq_mul_left hp.pos (by simpa [n] using h.symm))⟩
  have hdq : q ∈ nontrivialDivisors n :=
    mem_nontrivialDivisors_iff.mpr
      ⟨dvd_mul_left q p, NeZero.ne n, hq.ne_one,
        fun h ↦ hp.ne_one (Nat.eq_of_mul_eq_mul_right hq.pos (by simpa [n] using h.symm))⟩
  have hdiv_p : n / p = q := Nat.mul_div_cancel_left q hp.pos
  have hdiv_q : n / q = p := Nat.mul_div_cancel p hq.pos
  have hp_cell : (p : ZMod n) ∈ zeroDivisorCell n p := by
    rw [mem_zeroDivisorCell_iff_exists_mul hdp]
    refine ⟨1, le_rfl, by rw [hdiv_p]; exact hq.one_lt, by simp, ?_⟩
    simp [n]
  have hq_cell : (q : ZMod n) ∈ zeroDivisorCell n q := by
    rw [mem_zeroDivisorCell_iff_exists_mul hdq]
    refine ⟨1, le_rfl, by rw [hdiv_q]; exact hp.one_lt, by simp, ?_⟩
    dsimp [n]
    rw [one_mul]
    exact Nat.gcd_eq_left (dvd_mul_left q p)
  have hB_sub : B ⊆ gcdPairSubSet n (zmodZeroDivisorFinset n) := by
    intro s hs
    have hzd_sub : ∀ d ∈ nontrivialDivisors n, zeroDivisorCell n d ⊆ zmodZeroDivisorFinset n := by
      intro d hd
      rw [← biUnion_zeroDivisorCell_eq_zmodZeroDivisorFinset]
      exact Finset.subset_biUnion_of_mem _ hd
    rcases Finset.mem_union.mp hs with h1 | h2
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1
      rw [mk_mem_gcdPairSubSet_iff]
      refine ⟨?_, hzd_sub p hdp hp_cell, hzd_sub q hdq hx⟩
      obtain ⟨r, hr1, hrq, rfl, _⟩ := (mem_zeroDivisorCell_iff_exists_mul hdq).mp hx
      rw [hdiv_q] at hrq
      have hplt : p < n := by dsimp [n]; nlinarith [hp.two_le, hq.two_le]
      have hrqlt : r * q < n := by dsimp [n]; nlinarith [hq.pos]
      rw [ZMod.val_natCast_of_lt hplt, ZMod.val_natCast_of_lt hrqlt]
      have hcop : Nat.Coprime p (r * q) :=
        (hp.coprime_iff_not_dvd.mpr fun hpr ↦
          Nat.not_dvd_of_pos_of_lt (by omega) hrq hpr).mul_right
          ((hp.coprime_iff_not_dvd).mpr fun hpq_dvd ↦
            hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hpq_dvd))
      rw [hcop.gcd_eq_one]
      exact one_dvd n
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h2
      rw [mk_mem_gcdPairSubSet_iff]
      refine ⟨?_, hzd_sub p hdp hy, hzd_sub q hdq hq_cell⟩
      obtain ⟨r, hr1, hrp, rfl, _⟩ := (mem_zeroDivisorCell_iff_exists_mul hdp).mp hy
      rw [hdiv_p] at hrp
      have hqlt : q < n := by dsimp [n]; nlinarith [hp.two_le, hq.two_le]
      have hrplt : r * p < n := by dsimp [n]; nlinarith [hp.pos]
      rw [ZMod.val_natCast_of_lt hrplt, ZMod.val_natCast_of_lt hqlt, Nat.gcd_comm]
      have hcop : Nat.Coprime q (r * p) :=
        (hq.coprime_iff_not_dvd.mpr fun hqr ↦
          Nat.not_dvd_of_pos_of_lt (by omega) hrp hqr).mul_right
          ((hq.coprime_iff_not_dvd).mpr fun hqp_dvd ↦
            hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp_dvd).symm)
      rw [hcop.gcd_eq_one]
      exact one_dvd n
  have hAp_sub : A_p ⊆ gcdPairSubSet n (zmodZeroDivisorFinset n) := by
    refine gcdPairSubSet_mono ?_
    rw [← biUnion_zeroDivisorCell_eq_zmodZeroDivisorFinset]
    exact Finset.subset_biUnion_of_mem _ hdp
  have hAq_sub : A_q ⊆ gcdPairSubSet n (zmodZeroDivisorFinset n) := by
    refine gcdPairSubSet_mono ?_
    rw [← biUnion_zeroDivisorCell_eq_zmodZeroDivisorFinset]
    exact Finset.subset_biUnion_of_mem _ hdq
  have hdisj_pq : Disjoint A_p A_q := by
    refine Finset.disjoint_left.mpr fun s hs1 hs2 ↦ ?_
    induction s using Sym2.ind with
    | _ a b =>
      rw [mk_mem_gcdPairSubSet_iff] at hs1 hs2
      exact Finset.disjoint_left.mp (pairwiseDisjoint_zeroDivisorCell n hdp hdq hpq) hs1.2.1 hs2.2.1
  have hdisj_ApB : Disjoint A_p B := by
    refine Finset.disjoint_left.mpr fun s hsA hsB ↦ ?_
    rcases Finset.mem_union.mp hsB with h1 | h2
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1
      rw [mk_mem_gcdPairSubSet_iff] at hsA
      exact Finset.disjoint_left.mp (pairwiseDisjoint_zeroDivisorCell n hdp hdq hpq) hsA.2.2 hx
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h2
      rw [mk_mem_gcdPairSubSet_iff] at hsA
      exact Finset.disjoint_left.mp (pairwiseDisjoint_zeroDivisorCell n hdp hdq hpq) hsA.2.2 hq_cell
  have hdisj_AqB : Disjoint A_q B := by
    refine Finset.disjoint_left.mpr fun s hsA hsB ↦ ?_
    rcases Finset.mem_union.mp hsB with h1 | h2
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      rw [mk_mem_gcdPairSubSet_iff] at hsA
      exact Finset.disjoint_left.mp (pairwiseDisjoint_zeroDivisorCell n hdp hdq hpq) hp_cell hsA.2.1
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h2
      rw [mk_mem_gcdPairSubSet_iff] at hsA
      exact Finset.disjoint_left.mp (pairwiseDisjoint_zeroDivisorCell n hdp hdq hpq) hy hsA.2.1
  have hAp_card : A_p.card = (gcdPairSet q).card - 1 := by
    have h1 := card_gcdPairSubSet_zeroDivisorCell n hdp
    have : NeZero (n / p) := neZero_div_of_mem_nontrivialDivisors hdp
    rw [h1, card_gcdPairSubSet_zmodUnitFinset_congr hdiv_p, card_gcdPairSubSet_prime_units hq]
  have hAq_card : A_q.card = (gcdPairSet p).card - 1 := by
    have h1 := card_gcdPairSubSet_zeroDivisorCell n hdq
    have : NeZero (n / q) := neZero_div_of_mem_nontrivialDivisors hdq
    rw [h1, card_gcdPairSubSet_zmodUnitFinset_congr hdiv_q, card_gcdPairSubSet_prime_units hp]
  have hcell_q_card : (zeroDivisorCell n q).card = p - 1 :=
    card_zeroDivisorCell_of_prime hdq hdiv_q hp
  have hcell_p_card : (zeroDivisorCell n p).card = q - 1 :=
    card_zeroDivisorCell_of_prime hdp hdiv_p hq
  have hB1_inj : Set.InjOn (fun x : ZMod n ↦ s((p : ZMod n), x)) (zeroDivisorCell n q) := by
    intro x₁ _ x₂ _ heq
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact h
    · exact h2.trans h1
  have hB2_inj : Set.InjOn (fun y : ZMod n ↦ s(y, (q : ZMod n))) (zeroDivisorCell n p) := by
    intro y₁ _ y₂ _ heq
    rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h1, h2⟩
    · exact h
    · exact h1.trans h2
  have hB_inter :
      ((zeroDivisorCell n q).image (fun x ↦ s((p : ZMod n), x))) ∩
        ((zeroDivisorCell n p).image (fun y ↦ s(y, (q : ZMod n)))) =
        {s((p : ZMod n), (q : ZMod n))} := by
    ext s
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨x, hx, h1⟩, ⟨y, hy, h2⟩⟩
      rcases Sym2.eq_iff.mp (h1.trans h2.symm) with ⟨_, hxq⟩ | ⟨hpq_eq, _⟩
      · exact h1.symm.trans (by rw [hxq])
      · exact absurd (hpq_eq ▸ hp_cell)
          (Finset.disjoint_left.mp (pairwiseDisjoint_zeroDivisorCell n hdq hdp hpq.symm) hq_cell)
    · rintro rfl
      exact ⟨⟨(q : ZMod n), hq_cell, rfl⟩, ⟨(p : ZMod n), hp_cell, rfl⟩⟩
  have hB_card : B.card = p + q - 3 := by
    have huc := Finset.card_union_add_card_inter
      ((zeroDivisorCell n q).image (fun x ↦ s((p : ZMod n), x)))
      ((zeroDivisorCell n p).image (fun y ↦ s(y, (q : ZMod n))))
    rw [Finset.card_image_of_injOn hB1_inj, Finset.card_image_of_injOn hB2_inj,
      hcell_q_card, hcell_p_card, hB_inter, Finset.card_singleton] at huc
    have hp2 : 2 ≤ p := hp.two_le
    have hq2 : 2 ≤ q := hq.two_le
    have hsum : (p + q - 3) + 1 = (q - 1) + (p - 1) := by omega
    linarith
  have hunion_sub : (A_p ∪ A_q) ∪ B ⊆ gcdPairSubSet n (zmodZeroDivisorFinset n) :=
    Finset.union_subset (Finset.union_subset hAp_sub hAq_sub) hB_sub
  have hdisj_AB : Disjoint (A_p ∪ A_q) B := Finset.disjoint_union_left.mpr ⟨hdisj_ApB, hdisj_AqB⟩
  have htotal : (A_p ∪ A_q ∪ B).card ≤ (gcdPairSubSet n (zmodZeroDivisorFinset n)).card :=
    Finset.card_le_card hunion_sub
  rw [Finset.card_union_of_disjoint hdisj_AB, Finset.card_union_of_disjoint hdisj_pq,
    hAp_card, hAq_card, hB_card] at htotal
  have hnu_p_pos : 1 ≤ (gcdPairSet p).card := by
    rw [card_gcdPairSet_prime p hp]; omega
  have hnu_q_pos : 1 ≤ (gcdPairSet q).card := by
    rw [card_gcdPairSet_prime q hq]; omega
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  dsimp [n] at htotal
  omega

/-- Example 3.7: $|\nu_{15, Z(\mathbb{Z}_{15})}| = 14 \ge |\nu_3| + |\nu_5| + 3 + 5 - 5 = 13$. -/
theorem card_gcdPairSubSet_zeroDivisor_fifteen :
    (gcdPairSubSet 15 (zmodZeroDivisorFinset 15)).card = 14 ∧
      (gcdPairSet 3).card + (gcdPairSet 5).card + 3 + 5 - 5 ≤ 14 := by
  have h15 : (gcdPairSubSet 15 (zmodZeroDivisorFinset 15)).card = 14 := by
    let S := ((Finset.univ : Finset (ZMod 15)) ×ˢ (Finset.univ : Finset (ZMod 15))).filter
      (fun p ↦ p.1.val ≤ p.2.val ∧ Nat.gcd p.1.val p.2.val ∣ 15 ∧
        p.1 ∈ zmodZeroDivisorFinset 15 ∧ p.2 ∈ zmodZeroDivisorFinset 15)
    have hbij1 : (gcdPairSubSet 15 (zmodZeroDivisorFinset 15)).card = S.card := by
      refine Eq.symm (Finset.card_bij (s := S) (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_)
      · intro p hp
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
        exact mk_mem_gcdPairSubSet_iff.mpr ⟨hp.2.1, hp.2.2.1, hp.2.2.2⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp₁ hp₂
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1 h2
        · have hval : p₁.1.val = p₁.2.val :=
            le_antisymm hp₁.1 (by simpa [h1, h2] using hp₂.1)
          have hp1eq : p₁.1 = p₁.2 := ZMod.val_injective 15 hval
          exact Prod.ext (hp1eq.trans h2) (hp1eq.symm.trans h1)
      · intro q hq
        induction q using Sym2.ind with
        | _ a b =>
          rw [mk_mem_gcdPairSubSet_iff] at hq
          rcases le_total a.val b.val with hab | hba
          · refine ⟨(a, b), ?_, rfl⟩
            simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
            exact ⟨hab, hq.1, hq.2.1, hq.2.2⟩
          · refine ⟨(b, a), ?_, Sym2.eq_swap⟩
            simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
            exact ⟨hba, Nat.gcd_comm _ _ ▸ hq.1, hq.2.2, hq.2.1⟩
    have hbij2 :
        S.card =
          ((Finset.range 15 ×ˢ Finset.range 15).filter
            (fun p ↦ p.1 ≤ p.2 ∧ Nat.gcd p.1 p.2 ∣ 15 ∧
              (p.1 ≠ 0 ∧ ¬ Nat.Coprime p.1 15) ∧ (p.2 ≠ 0 ∧ ¬ Nat.Coprime p.2 15))).card := by
      refine Finset.card_bij (s := S) (fun p _ ↦ (p.1.val, p.2.val)) ?_ ?_ ?_
      · intro p hp
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          mem_zmodZeroDivisorFinset_iff_not_coprime] at hp
        simp [ZMod.val_lt, hp.1, hp.2]
      · intro p₁ _ p₂ _ heq
        obtain ⟨h1, h2⟩ := Prod.mk.inj heq
        exact Prod.ext (ZMod.val_injective 15 h1) (ZMod.val_injective 15 h2)
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
        refine ⟨((q.1 : ZMod 15), (q.2 : ZMod 15)), ?_, ?_⟩
        · simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
            mem_zmodZeroDivisorFinset_iff_not_coprime, ZMod.val_natCast_of_lt hq.1.1,
            ZMod.val_natCast_of_lt hq.1.2]
          refine ⟨hq.2.1, hq.2.2.1, ⟨?_, hq.2.2.2.1.2⟩, ⟨?_, hq.2.2.2.2.2⟩⟩
          · intro h0; have := congrArg ZMod.val h0
            rw [ZMod.val_natCast_of_lt hq.1.1, ZMod.val_zero] at this; exact hq.2.2.2.1.1 this
          · intro h0; have := congrArg ZMod.val h0
            rw [ZMod.val_natCast_of_lt hq.1.2, ZMod.val_zero] at this; exact hq.2.2.2.2.1 this
        · exact Prod.ext (ZMod.val_natCast_of_lt hq.1.1) (ZMod.val_natCast_of_lt hq.1.2)
    rw [hbij1, hbij2]
    decide
  have h3 : (gcdPairSet 3).card = 3 := by decide
  have h5 : (gcdPairSet 5).card = 7 := by decide
  omega

/-- Explicit nonzero zero-divisor finset $Z(\mathbb{Z}_{15}) = \{3, 5, 6, 9, 10, 12\}$
(Example 3.7). -/
theorem zmodZeroDivisorFinset_fifteen :
    zmodZeroDivisorFinset 15 = ({3, 5, 6, 9, 10, 12} : Finset (ZMod 15)) := by
  decide

end Papers.arxiv_2206_01847
