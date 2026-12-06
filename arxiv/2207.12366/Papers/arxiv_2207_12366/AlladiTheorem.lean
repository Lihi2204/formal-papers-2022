module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Konan, "The arithmetical
   combinatorics of k,l-regular partitions", arXiv:2207.12366, https://arxiv.org/abs/2207.12366,
   DOI: https://doi.org/10.1016/j.disc.2022.113278. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12366.Basic
public import Papers.arxiv_2207_12366.OverpartitionBridge
public import Papers.arxiv_2207_12366.BivariateSeries

/-!
# Alladi's Overpartition Identity Reformulated (Theorem 5.2)

Unconditional formalization of Section 5 (Alladi's theorem reformulated, lines 410–420) of Isaac
Konan, *The arithmetical combinatorics of $k,l$-regular partitions*, `arXiv:2207.12366`, under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2207_12366

open Nat (Partition)
open Nat.Partition
open scoped PowerSeries PowerSeries.WithPiTopology

/-! ### Alladi's Theorem Reformulated -/

/-- An overpartition `x = (p, S)` of `n` satisfies the reformulated Alladi frequency conditions if
no part `i = 1` or `2 ∣ i` occurs overlined, and for every `i ≥ 1` the frequency sums over
`{i, i + 1, i + 2, i + 3}` (when `4 ∤ i`), `{i, ..., i + 3, i + 4}` without `\bar{i + 4}`
(when `4 ∣ i`), and `{\bar{i}, i + 1, ..., \bar{i + 4}}` (when `2 ∤ i`) are each at most `1`. -/
@[expose]
def IsAlladiOverpartition {n : ℕ} (x : Partition n × Finset ℕ) : Prop :=
  x ∈ overpartitions n ∧
    (∀ i ≥ 1, i = 1 ∨ 2 ∣ i → barredFreq x i = 0) ∧
    (∀ i ≥ 1, ¬ 4 ∣ i →
      unbarredFreq x i + barredFreq x i +
        unbarredFreq x (i + 1) + barredFreq x (i + 1) +
        unbarredFreq x (i + 2) + barredFreq x (i + 2) +
        unbarredFreq x (i + 3) + barredFreq x (i + 3) ≤ 1) ∧
    (∀ i ≥ 1, 4 ∣ i →
      unbarredFreq x i + barredFreq x i +
        unbarredFreq x (i + 1) + barredFreq x (i + 1) +
        unbarredFreq x (i + 2) + barredFreq x (i + 2) +
        unbarredFreq x (i + 3) + barredFreq x (i + 3) +
        unbarredFreq x (i + 4) ≤ 1) ∧
    (∀ i ≥ 1, ¬ 2 ∣ i →
      barredFreq x i +
        unbarredFreq x (i + 1) + barredFreq x (i + 1) +
        unbarredFreq x (i + 2) + barredFreq x (i + 2) +
        unbarredFreq x (i + 3) + barredFreq x (i + 3) +
        unbarredFreq x (i + 4) + barredFreq x (i + 4) ≤ 1)

/-- Definitional unfolding of `Papers.arxiv_2207_12366.IsAlladiOverpartition`. -/
theorem isAlladiOverpartition_def {n : ℕ} (x : Partition n × Finset ℕ) :
    IsAlladiOverpartition x ↔
      x ∈ overpartitions n ∧
        (∀ i ≥ 1, i = 1 ∨ 2 ∣ i → barredFreq x i = 0) ∧
        (∀ i ≥ 1, ¬ 4 ∣ i →
          unbarredFreq x i + barredFreq x i +
            unbarredFreq x (i + 1) + barredFreq x (i + 1) +
            unbarredFreq x (i + 2) + barredFreq x (i + 2) +
            unbarredFreq x (i + 3) + barredFreq x (i + 3) ≤ 1) ∧
        (∀ i ≥ 1, 4 ∣ i →
          unbarredFreq x i + barredFreq x i +
            unbarredFreq x (i + 1) + barredFreq x (i + 1) +
            unbarredFreq x (i + 2) + barredFreq x (i + 2) +
            unbarredFreq x (i + 3) + barredFreq x (i + 3) +
            unbarredFreq x (i + 4) ≤ 1) ∧
        (∀ i ≥ 1, ¬ 2 ∣ i →
          barredFreq x i +
            unbarredFreq x (i + 1) + barredFreq x (i + 1) +
            unbarredFreq x (i + 2) + barredFreq x (i + 2) +
            unbarredFreq x (i + 3) + barredFreq x (i + 3) +
            unbarredFreq x (i + 4) + barredFreq x (i + 4) ≤ 1) := Iff.rfl

@[simp, grind =]
theorem isAlladiOverpartition_iff {n : ℕ} {x : Partition n × Finset ℕ} :
    IsAlladiOverpartition x ↔
      x ∈ overpartitions n ∧
        (∀ i ≥ 1, i = 1 ∨ 2 ∣ i → barredFreq x i = 0) ∧
        (∀ i ≥ 1, ¬ 4 ∣ i →
          unbarredFreq x i + barredFreq x i +
            unbarredFreq x (i + 1) + barredFreq x (i + 1) +
            unbarredFreq x (i + 2) + barredFreq x (i + 2) +
            unbarredFreq x (i + 3) + barredFreq x (i + 3) ≤ 1) ∧
        (∀ i ≥ 1, 4 ∣ i →
          unbarredFreq x i + barredFreq x i +
            unbarredFreq x (i + 1) + barredFreq x (i + 1) +
            unbarredFreq x (i + 2) + barredFreq x (i + 2) +
            unbarredFreq x (i + 3) + barredFreq x (i + 3) +
            unbarredFreq x (i + 4) ≤ 1) ∧
        (∀ i ≥ 1, ¬ 2 ∣ i →
          barredFreq x i +
            unbarredFreq x (i + 1) + barredFreq x (i + 1) +
            unbarredFreq x (i + 2) + barredFreq x (i + 2) +
            unbarredFreq x (i + 3) + barredFreq x (i + 3) +
            unbarredFreq x (i + 4) + barredFreq x (i + 4) ≤ 1) := Iff.rfl

/-- Computable decidability of `Papers.arxiv_2207_12366.IsAlladiOverpartition`. -/
instance instDecidableIsAlladiOverpartition {n : ℕ} (x : Partition n × Finset ℕ) :
    Decidable (IsAlladiOverpartition x) := by
  refine decidable_of_iff
    (x ∈ overpartitions n ∧
      (∀ i ∈ Finset.Icc 1 n, i = 1 ∨ 2 ∣ i → barredFreq x i = 0) ∧
      (∀ i ∈ Finset.Icc 1 n, ¬ 4 ∣ i →
        unbarredFreq x i + barredFreq x i +
          unbarredFreq x (i + 1) + barredFreq x (i + 1) +
          unbarredFreq x (i + 2) + barredFreq x (i + 2) +
          unbarredFreq x (i + 3) + barredFreq x (i + 3) ≤ 1) ∧
      (∀ i ∈ Finset.Icc 1 n, 4 ∣ i →
        unbarredFreq x i + barredFreq x i +
          unbarredFreq x (i + 1) + barredFreq x (i + 1) +
          unbarredFreq x (i + 2) + barredFreq x (i + 2) +
          unbarredFreq x (i + 3) + barredFreq x (i + 3) +
          unbarredFreq x (i + 4) ≤ 1) ∧
      (∀ i ∈ Finset.Icc 1 n, ¬ 2 ∣ i →
        barredFreq x i +
          unbarredFreq x (i + 1) + barredFreq x (i + 1) +
          unbarredFreq x (i + 2) + barredFreq x (i + 2) +
          unbarredFreq x (i + 3) + barredFreq x (i + 3) +
          unbarredFreq x (i + 4) + barredFreq x (i + 4) ≤ 1))
    ⟨fun ⟨hx, h1, h2, h3, h4⟩ ↦ by
        refine ⟨hx, ?_, ?_, ?_, ?_⟩
        · exact (forall_ge_one_iff_Icc fun i hi (_ : i = 1 ∨ 2 ∣ i) ↦
            barredFreq_eq_zero_of_lt hx hi).mp h1
        · exact (forall_ge_one_iff_Icc fun i hi (_ : ¬ 4 ∣ i) ↦ by
            simp [unbarredFreq_eq_zero_of_lt x hi, barredFreq_eq_zero_of_lt hx hi,
              unbarredFreq_eq_zero_of_lt x (by omega : n < i + 1),
              barredFreq_eq_zero_of_lt hx (by omega : n < i + 1),
              unbarredFreq_eq_zero_of_lt x (by omega : n < i + 2),
              barredFreq_eq_zero_of_lt hx (by omega : n < i + 2),
              unbarredFreq_eq_zero_of_lt x (by omega : n < i + 3),
              barredFreq_eq_zero_of_lt hx (by omega : n < i + 3)]).mp h2
        · exact (forall_ge_one_iff_Icc fun i hi (_ : 4 ∣ i) ↦ by
            simp [unbarredFreq_eq_zero_of_lt x hi, barredFreq_eq_zero_of_lt hx hi,
              unbarredFreq_eq_zero_of_lt x (by omega : n < i + 1),
              barredFreq_eq_zero_of_lt hx (by omega : n < i + 1),
              unbarredFreq_eq_zero_of_lt x (by omega : n < i + 2),
              barredFreq_eq_zero_of_lt hx (by omega : n < i + 2),
              unbarredFreq_eq_zero_of_lt x (by omega : n < i + 3),
              barredFreq_eq_zero_of_lt hx (by omega : n < i + 3),
              unbarredFreq_eq_zero_of_lt x (by omega : n < i + 4)]).mp h3
        · exact (forall_ge_one_iff_Icc fun i hi (_ : ¬ 2 ∣ i) ↦ by
            simp [barredFreq_eq_zero_of_lt hx hi,
              unbarredFreq_eq_zero_of_lt x (by omega : n < i + 1),
              barredFreq_eq_zero_of_lt hx (by omega : n < i + 1),
              unbarredFreq_eq_zero_of_lt x (by omega : n < i + 2),
              barredFreq_eq_zero_of_lt hx (by omega : n < i + 2),
              unbarredFreq_eq_zero_of_lt x (by omega : n < i + 3),
              barredFreq_eq_zero_of_lt hx (by omega : n < i + 3),
              unbarredFreq_eq_zero_of_lt x (by omega : n < i + 4),
              barredFreq_eq_zero_of_lt hx (by omega : n < i + 4)]).mp h4,
      fun ⟨hx, h1, h2, h3, h4⟩ ↦ ⟨hx,
        fun i hi ↦ h1 i (Finset.mem_Icc.mp hi).1, fun i hi ↦ h2 i (Finset.mem_Icc.mp hi).1,
        fun i hi ↦ h3 i (Finset.mem_Icc.mp hi).1, fun i hi ↦ h4 i (Finset.mem_Icc.mp hi).1⟩⟩

/-- The `Finset` of overpartitions of `n` satisfying the reformulated Alladi frequency
conditions. -/
@[expose]
def alladiOverpartitions (n : ℕ) : Finset (Partition n × Finset ℕ) :=
  (overpartitions n).filter IsAlladiOverpartition

/-- Definitional unfolding of `Papers.arxiv_2207_12366.alladiOverpartitions`. -/
theorem alladiOverpartitions_def (n : ℕ) :
    alladiOverpartitions n = (overpartitions n).filter IsAlladiOverpartition := rfl

@[simp, grind =]
theorem mem_alladiOverpartitions {n : ℕ} {x : Partition n × Finset ℕ} :
    x ∈ alladiOverpartitions n ↔ IsAlladiOverpartition x := by
  simp only [alladiOverpartitions_def, Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- Every Alladi overpartition has distinct parts (`IsDistinctOverpartition x`). -/
theorem isDistinctOverpartition_of_isAlladiOverpartition {n : ℕ} {x : Partition n × Finset ℕ}
    (hx : IsAlladiOverpartition x) : IsDistinctOverpartition x := by
  obtain ⟨hov, _, h4n, h4y, _⟩ := hx
  refine isDistinctOverpartition_iff_freq.mpr ⟨hov, fun i ↦ ?_⟩
  cases i with
  | zero => simp [barredFreq_zero_of_mem hov]
  | succ k =>
    by_cases hd : 4 ∣ (k + 1)
    · have := h4y (k + 1) (Nat.succ_pos k) hd; omega
    · have := h4n (k + 1) (Nat.succ_pos k) hd; omega

/-- Pairwise difference-gap relation for Alladi overpartitions: consecutive parts differ by at
least `4`, and by at least `5` if the smaller part is overlined or divisible by `4`. -/
@[expose]
def AlladiGap (a b : ℕ × Bool) : Prop :=
  a.1 + 4 ≤ b.1 ∧ ((a.2 = true ∨ 4 ∣ a.1) → a.1 + 5 ≤ b.1)

/-- Definitional unfolding of `Papers.arxiv_2207_12366.AlladiGap`. -/
theorem alladiGap_def (a b : ℕ × Bool) :
    AlladiGap a b ↔ a.1 + 4 ≤ b.1 ∧ ((a.2 = true ∨ 4 ∣ a.1) → a.1 + 5 ≤ b.1) := Iff.rfl

@[simp, grind =]
theorem alladiGap_iff {a b : ℕ × Bool} :
    AlladiGap a b ↔ a.1 + 4 ≤ b.1 ∧ ((a.2 = true ∨ 4 ∣ a.1) → a.1 + 5 ≤ b.1) := Iff.rfl

/-- Characterization of `IsAlladiOverpartition` via `AlladiGap` and oddness `≥ 3` of barred parts
on the sorted tagged list under `distinctOverpartEquivList`. -/
theorem isAlladiOverpartition_iff_pairwise_distinctOverpartEquivList
    {n : ℕ} {x : Partition n × Finset ℕ} :
    IsAlladiOverpartition x ↔
      ∃ hx : IsDistinctOverpartition x,
        (∀ a ∈ (distinctOverpartEquivList n ⟨x, hx⟩).1, a.2 = true → 3 ≤ a.1 ∧ ¬ 2 ∣ a.1) ∧
          ((distinctOverpartEquivList n ⟨x, hx⟩).1).Pairwise AlladiGap := by
  constructor
  · intro hxA
    have hdo := isDistinctOverpartition_of_isAlladiOverpartition hxA
    obtain ⟨_, hbar0, h4n, h4y, h2n⟩ := hxA
    let l := (distinctOverpartEquivList n ⟨x, hdo⟩).1
    have hlt := (distinctOverpartEquivList n ⟨x, hdo⟩).2.1
    have hpos := (distinctOverpartEquivList n ⟨x, hdo⟩).2.2.1
    have hbf_mem : ∀ k, (k, true) ∈ l → barredFreq x k = 1 := fun k hk ↦ by
      rw [barredFreq_distinctOverpartEquivList ⟨x, hdo⟩, ite_eq_left_iff.mpr fun hn ↦ absurd hk hn]
    have hbar : ∀ a ∈ l, a.2 = true → 3 ≤ a.1 ∧ ¬ 2 ∣ a.1 := fun ⟨p, b⟩ ha hb ↦ by
      dsimp only at hb; subst hb
      have hap : 1 ≤ p := hpos (p, true) ha; have hbf : barredFreq x p = 1 := hbf_mem p ha
      have hno : ¬ (p = 1 ∨ 2 ∣ p) := fun hbad ↦ by have := hbar0 p hap hbad; omega
      exact ⟨by omega, fun h2 ↦ hno (Or.inr h2)⟩
    refine ⟨hdo, hbar, pairwise_of_lt_rel hlt fun a ha b hb hab ↦ ?_⟩
    have htot : ∀ u ∈ l, unbarredFreq x u.1 + barredFreq x u.1 = 1 := fun ⟨p, b'⟩ hu ↦ by
      have huf := unbarredFreq_distinctOverpartEquivList ⟨x, hdo⟩ p
      have hbf := barredFreq_distinctOverpartEquivList ⟨x, hdo⟩ p
      cases b'
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hu hn] at huf
        have hnot : (p, true) ∉ l := fun htr ↦
          Bool.false_ne_true (congrArg Prod.snd (eq_of_key_eq_pw_lt hlt hu htr rfl))
        rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy hnot] at hbf; rw [huf, hbf]
      · have hbf1 := hbf_mem p hu; have hle := (isDistinctOverpartition_iff_freq.mp hdo).2 p
        change unbarredFreq x p + barredFreq x p = 1; omega
    have hca := htot a ha; have hcb := htot b hb; have hapos : 1 ≤ a.1 := hpos a ha
    have hgap4 : a.1 + 4 ≤ b.1 := by
      by_contra hlt4
      rcases (by omega : b.1 = a.1 + 1 ∨ b.1 = a.1 + 2 ∨ b.1 = a.1 + 3) with hb1 | hb2 | hb3
      all_goals
        by_cases hd4 : 4 ∣ a.1
        · have := h4y a.1 hapos hd4; first | rw [hb1] at hcb | rw [hb2] at hcb | rw [hb3] at hcb
          omega
        · have := h4n a.1 hapos hd4; first | rw [hb1] at hcb | rw [hb2] at hcb | rw [hb3] at hcb
          omega
    refine ⟨hgap4, fun hor ↦ ?_⟩; by_contra hlt5; have hbeq : b.1 = a.1 + 4 := by omega
    rcases hor with htrue | hd4
    · have hmem : (a.1, true) ∈ l := by
        rcases a with ⟨p, b0⟩; dsimp only at htrue ⊢; subst htrue; exact ha
      have := hbf_mem a.1 hmem; have := h2n a.1 hapos (hbar a ha htrue).2
      rw [hbeq] at hcb; omega
    · obtain ⟨k, hk⟩ := hd4; have hk1 : 1 ≤ k := by omega
      have h1 := hbar0 b.1 (by omega) (Or.inr (by omega : 2 ∣ b.1))
      have h2 := h4y (4 * k) (by omega) ⟨k, rfl⟩
      rw [hk] at hca; rw [hbeq, hk] at hcb; rw [hbeq, hk] at h1; omega
  · rintro ⟨hdo, hbar, hpw⟩
    obtain ⟨hov, hle⟩ := isDistinctOverpartition_iff_freq.mp hdo
    let l := (distinctOverpartEquivList n ⟨x, hdo⟩).1
    have hlt := (distinctOverpartEquivList n ⟨x, hdo⟩).2.1
    let c : ℕ → ℕ := fun k ↦ unbarredFreq x k + barredFreq x k
    have hmem_of_c1 : ∀ k, c k = 1 → (k, false) ∈ l ∨ (k, true) ∈ l := fun k hk ↦ by
      have huf := unbarredFreq_distinctOverpartEquivList ⟨x, hdo⟩ k
      have hbf := barredFreq_distinctOverpartEquivList ⟨x, hdo⟩ k
      by_cases hf : (k, false) ∈ l
      · exact Or.inl hf
      · by_cases ht : (k, true) ∈ l
        · exact Or.inr ht
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hf] at huf
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht] at hbf
          dsimp only [c] at hk; rw [huf, hbf] at hk; exact absurd hk (by decide)
    have hpair : ∀ u v, u < v → c u = 0 ∨ c v = 0 ∨
        ∃ a ∈ l, ∃ b ∈ l, a.1 = u ∧ b.1 = v ∧ AlladiGap a b := fun u v huv ↦ by
      by_cases hu : c u = 0
      · exact Or.inl hu
      · by_cases hv : c v = 0
        · exact Or.inr (Or.inl hv)
        · have hcu1 : c u = 1 := Nat.le_antisymm (hle u) (Nat.pos_of_ne_zero hu)
          have hcv1 : c v = 1 := Nat.le_antisymm (hle v) (Nat.pos_of_ne_zero hv)
          obtain ⟨a, ha, ha1⟩ : ∃ a ∈ l, a.1 = u :=
            (hmem_of_c1 u hcu1).elim (fun h ↦ ⟨_, h, rfl⟩) (fun h ↦ ⟨_, h, rfl⟩)
          obtain ⟨b, hb, hb1⟩ : ∃ b ∈ l, b.1 = v :=
            (hmem_of_c1 v hcv1).elim (fun h ↦ ⟨_, h, rfl⟩) (fun h ↦ ⟨_, h, rfl⟩)
          exact Or.inr (Or.inr ⟨a, ha, b, hb, ha1, hb1,
            rel_of_mem_pw_lt hlt hpw ha hb (by omega)⟩)
    refine ⟨hov, fun i _ _ ↦ ?_, fun i _ _ ↦ ?_, fun i _ hd4 ↦ ?_, fun i _ _ ↦ ?_⟩
    · rw [barredFreq_distinctOverpartEquivList ⟨x, hdo⟩ i]
      exact ite_eq_right_iff.mpr fun hmem ↦ by obtain ⟨_, _⟩ := hbar (i, true) hmem rfl; omega
    · have hs := sum_le1_of_pw_zero hle [i, i + 1, i + 2, i + 3] (by simp)
        fun u hu v hv huv ↦ by
          rcases hpair u v huv with h0 | h0 | ⟨a, _, b, _, ha1, hb1, hg, _⟩
          · exact Or.inl h0
          · exact Or.inr h0
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv; omega
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs
      omega
    · have hs := sum_le1_of_pw_zero hle [i, i + 1, i + 2, i + 3, i + 4] (by simp)
        fun u hu v hv huv ↦ by
          rcases hpair u v huv with h0 | h0 | ⟨a, _, b, _, ha1, hb1, hg4, hg5⟩
          · exact Or.inl h0
          · exact Or.inr h0
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
            rcases hu with rfl | rfl | rfl | rfl | rfl <;>
              rcases hv with rfl | rfl | rfl | rfl | rfl <;> [
              omega; omega; omega; omega; (have := hg5 (Or.inr (ha1 ▸ hd4)); omega);
              omega; omega; omega; omega; omega;
              omega; omega; omega; omega; omega;
              omega; omega; omega; omega; omega;
              omega; omega; omega; omega; omega]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs
      omega
    · by_cases hbi : barredFreq x i = 0
      · have hs := sum_le1_of_pw_zero hle [i + 1, i + 2, i + 3, i + 4] (by simp)
          fun u hu v hv huv ↦ by
            rcases hpair u v huv with h0 | h0 | ⟨a, _, b, _, ha1, hb1, hg, _⟩
            · exact Or.inl h0
            · exact Or.inr h0
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv; omega
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs
        omega
      · have hmem : (i, true) ∈ l := by
          have hbf := barredFreq_distinctOverpartEquivList ⟨x, hdo⟩ i
          by_contra hm; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm] at hbf; exact hbi hbf
        have hbi1 := Nat.le_antisymm (barredFreq_le_one x i) (Nat.pos_of_ne_zero hbi)
        have hz : ∀ k, i + 1 ≤ k → k ≤ i + 4 → c k = 0 := fun k hk1 hk4 ↦ by
          by_contra hne
          have hck1 : c k = 1 := Nat.le_antisymm (hle k) (Nat.pos_of_ne_zero hne)
          obtain ⟨b, hb, hb1⟩ : ∃ b ∈ l, b.1 = k :=
            (hmem_of_c1 k hck1).elim (fun h ↦ ⟨_, h, rfl⟩) (fun h ↦ ⟨_, h, rfl⟩)
          have := (rel_of_mem_pw_lt hlt hpw hmem hb (by omega)).2 (Or.inl rfl); omega
        have h1 := hz (i + 1) (by omega) (by omega); have h2 := hz (i + 2) (by omega) (by omega)
        have h3 := hz (i + 3) (by omega) (by omega); have h4 := hz (i + 4) (by omega) (by omega)
        dsimp only [c] at h1 h2 h3 h4; omega

private def alladiBlockSet (W u : ℕ) : Finset (List (ℕ × Bool)) :=
  let S := (Finset.range (W + 1)).image fun c ↦ List.replicate c (u, false)
  if u = 1 then S ∪ (Finset.Icc 1 W).image fun c ↦ List.replicate c (1, false) ++ [(1, true)]
  else if 4 ∣ u then {[], [(u, false)]}
  else if 2 ∣ u then S
  else S ∪ (Finset.range (W + 1)).image fun c ↦ List.replicate c (u, false) ++ [(u, true)]

private theorem mem_alladiBlockSet {W u : ℕ} (hW : 1 ≤ W) (hu : 1 ≤ u) {bk : List (ℕ × Bool)} :
    bk ∈ alladiBlockSet W u ↔
      (∀ x ∈ bk, x.1 = u ∧ (x.2 = true → ¬ 2 ∣ x.1)) ∧
      bk.Pairwise (GenShift Prod.fst fun a ↦ a.2 = true ∨ 4 ∣ a.1) ∧
      bk.count (u, false) ≤ W ∧ (∀ b, some (1, true) = some b → ∀ t, bk ≠ b :: t) := by
  let R := GenShift Prod.fst fun a ↦ a.2 = true ∨ 4 ∣ a.1
  have hpw_rep : ∀ (h4 : ¬ 4 ∣ u) c, (List.replicate c (u, false)).Pairwise R := fun h4 c ↦ by
    rw [List.pairwise_replicate]
    exact Or.inr ⟨le_rfl, fun hor ↦ hor.elim (fun h ↦ absurd h Bool.false_ne_true) (absurd · h4)⟩
  have hpw_snoc : ∀ (h4 : ¬ 4 ∣ u) c, (List.replicate c (u, false) ++ [(u, true)]).Pairwise R :=
    fun h4 c ↦ by
      rw [List.pairwise_append]; refine ⟨hpw_rep h4 c, by simp, fun a ha b hb ↦ ?_⟩
      obtain rfl := List.eq_of_mem_replicate ha; obtain rfl := List.mem_singleton.mp hb
      exact ⟨le_rfl, fun hor ↦ hor.elim (fun h ↦ absurd h Bool.false_ne_true) (absurd · h4)⟩
  have hcnt_snoc : ∀ c, (List.replicate c (u, false) ++ [(u, true)]).count (u, false) = c :=
    fun c ↦ by simp [List.count_append, List.count_replicate_self]
  have hdecon : ∀ {bk : List (ℕ × Bool)}, (∀ x ∈ bk, x.1 = u ∧ (x.2 = true → ¬ 2 ∣ u)) →
      bk.Pairwise R → (∃ c, bk = List.replicate c (u, false)) ∨
        (¬ 2 ∣ u ∧ ∃ c, bk = List.replicate c (u, false) ++ [(u, true)]) := by
    intro bk hall hpw; induction bk with
    | nil => exact Or.inl ⟨0, rfl⟩
    | cons x t ih =>
      rcases x with ⟨a, b⟩; obtain ⟨rfl, hb_odd⟩ := hall (a, b) List.mem_cons_self
      obtain ⟨ha_pw, ht_pw⟩ := List.pairwise_cons.mp hpw
      cases b
      · rcases ih (fun y hy ↦ hall y (List.mem_cons_of_mem (a, false) hy)) ht_pw with
          ⟨c, rfl⟩ | ⟨hodd, c, rfl⟩
        · exact Or.inl ⟨c + 1, rfl⟩
        · exact Or.inr ⟨hodd, c + 1, rfl⟩
      · have hnil : t = [] := by cases t with
          | nil => rfl
          | cons y _ =>
            have := (hall y (List.mem_cons_of_mem (a, true) List.mem_cons_self)).1
            have := (ha_pw y List.mem_cons_self).2 (Or.inl rfl); omega
        subst hnil; exact Or.inr ⟨hb_odd rfl, 0, rfl⟩
  simp only [Option.some.injEq, forall_eq']; by_cases hu1 : u = 1
  · subst hu1; simp only [alladiBlockSet, ↓reduceIte, Finset.mem_union, Finset.mem_image,
      Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)
      · refine ⟨fun x hx ↦ by obtain rfl := List.eq_of_mem_replicate hx; simp,
          hpw_rep (by decide) c, by rw [List.count_replicate_self]; omega, fun t ht ↦ ?_⟩
        cases c with
        | zero => injection ht
        | succ _ => rw [List.replicate_succ, List.cons.injEq] at ht; exact absurd ht.1 (by decide)
      · obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
        refine ⟨fun x hx ↦ ?_, hpw_snoc (by decide) (k + 1),
          by rw [hcnt_snoc]; omega, fun t ht ↦ ?_⟩
        · rcases List.mem_append.mp hx with h1 | h2
          · obtain rfl := List.eq_of_mem_replicate h1; simp
          · obtain rfl := List.mem_singleton.mp h2; simp
        · rw [List.replicate_succ, List.cons_append, List.cons.injEq] at ht
          exact absurd ht.1 (by decide)
    · rintro ⟨hall, hpw, hcnt, hno1⟩
      rcases hdecon (fun x hx ↦ by have h := hall x hx; exact ⟨h.1, h.1 ▸ h.2⟩) hpw with
        ⟨c, rfl⟩ | ⟨_, c, rfl⟩
      · rw [List.count_replicate_self] at hcnt; exact Or.inl ⟨c, by omega, rfl⟩
      · rw [hcnt_snoc] at hcnt; cases c with
        | zero => exact absurd rfl (hno1 [])
        | succ c => exact Or.inr ⟨c + 1, ⟨by omega, hcnt⟩, rfl⟩
  · have hno1_all : (∀ x ∈ bk, x.1 = u ∧ (x.2 = true → ¬ 2 ∣ x.1)) → ∀ t, bk ≠ (1, true) :: t :=
      fun hall t ht ↦ hu1 (by rw [ht] at hall; exact (hall (1, true) List.mem_cons_self).1.symm)
    by_cases hu4 : 4 ∣ u
    · have hu2 : 2 ∣ u := dvd_trans ⟨2, by ring⟩ hu4
      simp only [alladiBlockSet, hu1, ↓reduceIte, hu4, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · refine ⟨by simp, by simp, by simp, hno1_all (by simp)⟩
        · refine ⟨by simp, by simp, by simpa using hW, hno1_all (by simp)⟩
      · rintro ⟨hall, hpw, _, _⟩
        rcases hdecon (fun x hx ↦ by have h := hall x hx; exact ⟨h.1, h.1 ▸ h.2⟩) hpw with
          ⟨c, rfl⟩ | ⟨hodd, _, _⟩
        · rcases c with _ | _ | c
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exfalso; rw [List.replicate_succ, List.replicate_succ, List.pairwise_cons] at hpw
            exact Nat.lt_irrefl u ((hpw.1 (u, false) List.mem_cons_self).2 (Or.inr hu4))
        · exact absurd hu2 hodd
    · by_cases hu2 : 2 ∣ u
      · simp only [alladiBlockSet, hu1, ↓reduceIte, hu4, hu2, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨c, hc, rfl⟩
          refine ⟨fun x hx ↦ by obtain rfl := List.eq_of_mem_replicate hx; simp,
            hpw_rep hu4 c, by rw [List.count_replicate_self]; omega,
            hno1_all fun x hx ↦ by obtain rfl := List.eq_of_mem_replicate hx; simp⟩
        · rintro ⟨hall, hpw, hcnt, _⟩
          rcases hdecon (fun x hx ↦ by have h := hall x hx; exact ⟨h.1, h.1 ▸ h.2⟩) hpw with
            ⟨c, rfl⟩ | ⟨hodd, _, _⟩
          · rw [List.count_replicate_self] at hcnt; exact ⟨c, by omega, rfl⟩
          · exact absurd hu2 hodd
      · simp only [alladiBlockSet, hu1, ↓reduceIte, hu4, hu2, Finset.mem_union, Finset.mem_image,
          Finset.mem_range]
        constructor
        · rintro (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)
          · refine ⟨fun x hx ↦ by obtain rfl := List.eq_of_mem_replicate hx; simp,
              hpw_rep hu4 c, by rw [List.count_replicate_self]; omega,
              hno1_all fun x hx ↦ by obtain rfl := List.eq_of_mem_replicate hx; simp⟩
          · have hall' : ∀ x ∈ List.replicate c (u, false) ++ [(u, true)],
                x.1 = u ∧ (x.2 = true → ¬ 2 ∣ x.1) := fun x hx ↦ by
              rcases List.mem_append.mp hx with h1 | h2
              · obtain rfl := List.eq_of_mem_replicate h1; simp
              · obtain rfl := List.mem_singleton.mp h2; exact ⟨rfl, fun _ ↦ hu2⟩
            exact ⟨hall', hpw_snoc hu4 c, by rw [hcnt_snoc]; omega, hno1_all hall'⟩
        · rintro ⟨hall, hpw, hcnt, _⟩
          rcases hdecon (fun x hx ↦ by have h := hall x hx; exact ⟨h.1, h.1 ▸ h.2⟩) hpw with
            ⟨c, rfl⟩ | ⟨_, c, rfl⟩
          · rw [List.count_replicate_self] at hcnt; exact Or.inl ⟨c, by omega, rfl⟩
          · rw [hcnt_snoc] at hcnt; exact Or.inr ⟨c, by omega, rfl⟩

private theorem mem_alladiShiftedFinset {W : ℕ} (hW : 1 ≤ W) (M : ℕ) {ls : List (ℕ × Bool)} :
    ls ∈ shiftedFinset (alladiBlockSet W) M ↔
      ls.Pairwise (GenShift Prod.fst fun a ↦ a.2 = true ∨ 4 ∣ a.1) ∧
        (∀ x ∈ ls, 1 ≤ x.1 ∧ x.1 ≤ M ∧ (x.2 = true → ¬ 2 ∣ x.1)) ∧
        (∀ u, ls.count (u, false) ≤ W) ∧ (∀ t, ls ≠ (1, true) :: t) := by
  simpa using mem_shiftedFinset_gen Prod.fst (GenShift Prod.fst fun a ↦ a.2 = true ∨ 4 ∣ a.1)
    (fun _ _ h ↦ ⟨by omega, fun _ ↦ h⟩) (fun _ _ h ↦ h.1) (fun a ↦ a.2 = true → ¬ 2 ∣ a.1)
    (·, false) (fun _ ↦ rfl) (some (1, true)) (fun _ h ↦ by cases h; rfl)
    (alladiBlockSet W) W (fun M bk ↦ mem_alladiBlockSet hW (Nat.succ_pos M)) M (ls := ls)

private noncomputable def alladiUnitFactor (u : ℕ) : QSeries⟦X⟧ :=
  if u = 1 then (1 + PowerSeries.C (qVar ^ 2) * zVar ^ 2) * geomInv qVar
  else if 4 ∣ u then linFac (qVar ^ u)
  else if 2 ∣ u then geomInv (qVar ^ u)
  else linFac (qVar ^ u) * geomInv (qVar ^ u)

private theorem coeff_alladiUnitFactor_one (r : ℕ) :
    (alladiUnitFactor 1).coeff r =
      if r = 0 then 1 else if r = 1 then qVar else qVar ^ r + qVar ^ r := by
  rw [alladiUnitFactor, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  rcases r with _ | _ | k
  · simp
  · have hm : zVar ^ 2 * geomInv qVar = PowerSeries.X * (PowerSeries.X * geomInv qVar) := by
      rw [zVar_def, pow_two, mul_assoc]
    rw [add_mul, one_mul, map_add, mul_assoc, hm, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul, mul_zero, add_zero,
      coeff_geomInv, pow_one]; rfl
  · have hm : PowerSeries.X ^ 2 * geomInv qVar = PowerSeries.X * (PowerSeries.X * geomInv qVar) :=
      by rw [pow_two, mul_assoc]
    have hz2 : (PowerSeries.C (qVar ^ 2) * zVar ^ 2 * geomInv qVar).coeff (k + 2) =
        qVar ^ 2 * qVar ^ k := by
      rw [mul_assoc, PowerSeries.coeff_C_mul, zVar_def, hm, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_succ_X_mul, coeff_geomInv]
    rw [add_mul, one_mul, map_add, coeff_geomInv]
    change qVar ^ (k + 2) + (PowerSeries.C (qVar ^ 2) * zVar ^ 2 * geomInv qVar).coeff (k + 2) =
      if k + 2 = 0 then 1 else if k + 2 = 1 then qVar else qVar ^ (k + 2) + qVar ^ (k + 2)
    rw [hz2, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      ← pow_add, add_comm 2 k]

private theorem coeff_linFac_mul_geomInv (u : QSeries) (r : ℕ) :
    (linFac u * geomInv u).coeff r = if r = 0 then 1 else u ^ r + u ^ r := by
  cases r with
  | zero => simp [linFac_def]
  | succ k =>
    have h2 : (PowerSeries.C u * zVar * geomInv u).coeff (k + 1) = u * u ^ k := by
      rw [mul_assoc, PowerSeries.coeff_C_mul, zVar_def, PowerSeries.coeff_succ_X_mul,
        coeff_geomInv]
    rw [linFac_def, add_mul, one_mul, map_add, h2, coeff_geomInv,
      ite_eq_right_iff.mpr (by omega), ← pow_succ']

private theorem vb_biv_alladiBlock {W u : ℕ} (hW : 1 ≤ W) (hu : 1 ≤ u) :
    VanishesBelow W
      (bivSeries List.length (fun ls ↦ (ls.map Prod.fst).sum) (alladiBlockSet W u) -
        alladiUnitFactor u) := by
  classical
  let wt : List (ℕ × Bool) → ℕ := fun ls ↦ (ls.map Prod.fst).sum
  have hdisj : ∀ S₁ S₂ : Finset ℕ,
      Disjoint (S₁.image fun c ↦ List.replicate c (u, false))
        (S₂.image fun c ↦ List.replicate c (u, false) ++ [(u, true)]) := fun S₁ S₂ ↦
    Finset.disjoint_left.mpr fun l h1 h2 ↦ by
      obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨c₂, _, h2'⟩ := Finset.mem_image.mp h2
      have hcnt := congrArg (·.count (u, true)) h2'
      simp [List.count_append, List.count_replicate] at hcnt
  have hrep : ∀ (S : Finset ℕ) r,
      (bivSeries List.length wt (S.image fun c ↦ List.replicate c (u, false))).coeff r =
      if r ∈ S then (qVar ^ u) ^ r else 0 := fun S r ↦ by
    simpa using coeff_bivSeries_image (fun c ↦ List.replicate c (u, false)) 0 u wt
      (fun _ ↦ by simp) (fun c ↦ by simp [wt, smul_eq_mul, mul_comm]) S r
  have hsnoc : ∀ (S : Finset ℕ) r, (bivSeries List.length wt
        (S.image fun c ↦ List.replicate c (u, false) ++ [(u, true)])).coeff r =
      if 1 ≤ r ∧ r - 1 ∈ S then (qVar ^ u) ^ r else 0 := fun S r ↦
    coeff_bivSeries_image (fun c ↦ List.replicate c (u, false) ++ [(u, true)]) 1 u wt
      (fun _ ↦ by simp) (fun c ↦ by simp [wt, smul_eq_mul]; ring) S r
  intro r; rw [map_sub]; by_cases hrW : r ≤ W
  · suffices h : (bivSeries List.length wt (alladiBlockSet W u)).coeff r =
        (alladiUnitFactor u).coeff r by rw [h, sub_self]; intro d _; simp
    by_cases hu1 : u = 1
    · subst hu1; rw [alladiBlockSet, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        bivSeries_union _ _ (hdisj _ _), map_add, hrep, hsnoc, coeff_alladiUnitFactor_one]
      rcases r with _ | _ | k
      · simp
      · simp [show 1 < W + 1 by omega, show ¬ 1 ≤ 0 by omega]
      · simp [show k + 2 < W + 1 by omega, show 1 ≤ k + 1 ∧ k + 1 ≤ W by omega]
    · by_cases hu4 : 4 ∣ u
      · simp only [alladiBlockSet, hu1, ↓reduceIte, hu4, alladiUnitFactor, coeff_bivSeries,
          linFac_def, zVar_def]
        rcases r with _ | _ | r
        · have hf : ({[], [(u, false)]} : Finset (List (ℕ × Bool))).filter (·.length = 0) =
              {[]} := by
            ext a; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
              List.length_eq_zero_iff]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨Or.inl h, h⟩⟩
          rw [hf, Finset.sum_singleton]; simp [wt]
        · have hf : ({[], [(u, false)]} : Finset (List (ℕ × Bool))).filter (·.length = 1) =
              {[(u, false)]} := by
            ext a; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨h, hl⟩ ↦ h.resolve_left fun h0 ↦ by simp [h0] at hl,
              fun h ↦ ⟨Or.inr h, by simp [h]⟩⟩
          rw [hf, Finset.sum_singleton]; simp [wt]
        · have hf : ({[], [(u, false)]} : Finset (List (ℕ × Bool))).filter
              (·.length = r + 2) = ∅ := by
            ext a; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
              Finset.notMem_empty, iff_false, not_and]; rintro (rfl | rfl) <;> simp
          rw [hf, Finset.sum_empty, map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
            PowerSeries.coeff_X, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
            zero_add, mul_zero]
      · by_cases hu2 : 2 ∣ u
        · simp only [alladiBlockSet, hu1, ↓reduceIte, hu4, hu2, alladiUnitFactor, coeff_geomInv]
          rw [hrep, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h,
            ← pow_mul, mul_comm u r]
        · simp only [alladiBlockSet, hu1, ↓reduceIte, hu4, hu2, alladiUnitFactor]
          rw [bivSeries_union _ _ (hdisj _ _), map_add, hrep, hsnoc, coeff_linFac_mul_geomInv]
          cases r with
          | zero => simp
          | succ k =>
            simp [show k + 1 < W + 1 by omega, show k < W + 1 by omega,
              ← pow_mul, mul_comm u (k + 1)]
  · intro d hd
    have h1 : qValLe W ((bivSeries List.length wt (alladiBlockSet W u)).coeff r) :=
      qValLe_bivSeries_of_wt wt (alladiBlockSet W u) fun ls hmem hlen ↦ by
        have hall := ((mem_alladiBlockSet hW hu).mp hmem).1
        have hmap : ls.map Prod.fst = List.replicate r u :=
          (eq_rep_of_forall_eq fun y hy ↦ by
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact (hall x hx).1).trans
            (by rw [List.length_map, hlen])
        have hwt_ls : wt ls = u * r := by
          dsimp only [wt]; rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm]
        rw [hwt_ls]; nlinarith
    have hq_mul : qValLe W ((qVar ^ u) ^ r) := by rw [← pow_mul]; exact qValLe_qPow (by nlinarith)
    have h2 : ((alladiUnitFactor u).coeff r).coeff d = 0 := by
      by_cases hu1 : u = 1
      · subst hu1; rw [coeff_alladiUnitFactor_one, ite_eq_right_iff.mpr (by omega),
          ite_eq_right_iff.mpr (by omega), map_add, qValLe_qPow (by omega : W ≤ r) d hd, add_zero]
      · by_cases hu4 : 4 ∣ u
        · simp only [alladiUnitFactor, hu1, ↓reduceIte, hu4, linFac_def, zVar_def, map_add,
            PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
          simp [show r ≠ 0 by omega, show r ≠ 1 by omega]
        · by_cases hu2 : 2 ∣ u
          · simp only [alladiUnitFactor, hu1, hu4, hu2, ↓reduceIte, coeff_geomInv]
            exact hq_mul d hd
          · simp only [alladiUnitFactor, hu1, hu4, hu2, ↓reduceIte, coeff_linFac_mul_geomInv]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega : r ≠ 0),
              map_add, hq_mul d hd, add_zero]
    rw [map_sub, h1 d hd, h2, sub_zero]

private noncomputable def alladiFactor (A B C : QSeries) (m : ℕ) : QSeries⟦X⟧ :=
  linFac (A * B * (qVar ^ 4) ^ m) * linFac (A * C * (qVar ^ 4) ^ m) *
    linFac (B * C * (qVar ^ 4) ^ m) *
    geomInv (A * (qVar ^ 4) ^ m) * geomInv (B * (qVar ^ 4) ^ m) * geomInv (C * (qVar ^ 4) ^ m)

private theorem vb_alladiFactor {D : ℕ} {A B C xm : QSeries}
    (h1 : qValLe D (A * B * xm)) (h2 : qValLe D (A * C * xm)) (h3 : qValLe D (B * C * xm))
    (h4 : qValLe D (A * xm)) (h5 : qValLe D (B * xm)) (h6 : qValLe D (C * xm)) :
    VanishesBelow D
      (linFac (A * B * xm) * linFac (A * C * xm) * linFac (B * C * xm) *
        geomInv (A * xm) * geomInv (B * xm) * geomInv (C * xm) - 1) :=
  vb_mul_sub1 (vb_mul_sub1 (vb_mul_sub1 (vb_mul_sub1
    (vb_mul_sub1 (vb_lf h1) (vb_lf h2)) (vb_lf h3)) (vb_gi h4)) (vb_gi h5)) (vb_gi h6)

private theorem vb_alladi_nat (A B C : QSeries) (m : ℕ) :
    VanishesBelow m (alladiFactor A B C m - 1) :=
  let hxm := qValLe_pow_mul (c := 4) (m := m) (by decide)
  vb_alladiFactor (qValLe_mul_l _ hxm) (qValLe_mul_l _ hxm) (qValLe_mul_l _ hxm)
    (qValLe_mul_l _ hxm) (qValLe_mul_l _ hxm) (qValLe_mul_l _ hxm)

private noncomputable def P₃ (A B C : QSeries) : QSeries⟦X⟧ := limProd (alladiFactor A B C)
private noncomputable def alladiAFac (A B C : QSeries) (m : ℕ) : QSeries⟦X⟧ :=
  linFac (A * B * (qVar ^ 4) ^ m) * linFac (A * C * (qVar ^ 4) ^ m) * geomInv (A * (qVar ^ 4) ^ m)
private noncomputable def alladiBCFac (B C : QSeries) (m : ℕ) : QSeries⟦X⟧ :=
  linFac (B * C * (qVar ^ 4) ^ m) * geomInv (B * (qVar ^ 4) ^ m) * geomInv (C * (qVar ^ 4) ^ m)

private theorem vb_alladiA (A B C : QSeries) (m : ℕ) : VanishesBelow m (alladiAFac A B C m - 1) :=
  let hxm := qValLe_pow_mul (c := 4) (m := m) (by decide)
  vb_mul_sub1 (vb_mul_sub1 (vb_lf (qValLe_mul_l _ hxm)) (vb_lf (qValLe_mul_l _ hxm)))
    (vb_gi (qValLe_mul_l _ hxm))

private theorem vb_alladiBC (B C : QSeries) (m : ℕ) : VanishesBelow m (alladiBCFac B C m - 1) :=
  let hxm := qValLe_pow_mul (c := 4) (m := m) (by decide)
  vb_mul_sub1 (vb_mul_sub1 (vb_lf (qValLe_mul_l _ hxm)) (vb_gi (qValLe_mul_l _ hxm)))
    (vb_gi (qValLe_mul_l _ hxm))

private theorem P₃_split_BC (A B C : QSeries) :
    P₃ A B C = limProd (alladiAFac A B C) * limProd (alladiBCFac B C) := by
  dsimp only [P₃]
  rw [show alladiFactor A B C = fun m ↦ alladiAFac A B C m * alladiBCFac B C m from
    funext fun m ↦ by dsimp only [alladiFactor, alladiAFac, alladiBCFac]; ring]
  exact limProd_mul (vb_alladiA A B C) (vb_alladiBC B C)

private noncomputable def xF₃ (A B C : QSeries) : QSeries⟦X⟧ :=
  (PowerSeries.C (qVar ^ 4) + PowerSeries.C (A * B * C) * zVar ^ 2) * P₃ A B C

private noncomputable def xT₃ (A B C : QSeries) : QSeries⟦X⟧ :=
  -PowerSeries.C A * (PowerSeries.C (qVar ^ 4) + PowerSeries.C (B * C) * zVar) * P₃ A B C

private theorem xF₃_telescope (A B C : QSeries) :
    xF₃ A B C - PowerSeries.C (1 + A) * xF₃ (A * qVar ^ 4) B C =
      PowerSeries.rescale (qVar ^ 4) (xT₃ A B C) - zVar * xT₃ A B C := by
  have hshiftA : (1 - PowerSeries.C A * zVar) * P₃ A B C =
      linFac (A * B) * linFac (A * C) * P₃ (A * qVar ^ 4) B C := by
    have hs : (fun m ↦ alladiAFac A B C (m + 1)) = alladiAFac (A * qVar ^ 4) B C :=
      funext fun m ↦ by dsimp only [alladiAFac]; simp only [pow_succ']; ring_nf
    rw [P₃_split_BC A B C, P₃_split_BC (A * qVar ^ 4) B C, ← mul_assoc,
      one_sub_mul_limProd_cons (U := linFac (A * B) * linFac (A * C)) (vb_alladiA A B C)
        (by simp [alladiAFac]), hs, mul_assoc]
  have hresP : linFac (B * C) * PowerSeries.rescale (qVar ^ 4) (P₃ A B C) =
      (1 - PowerSeries.C B * zVar) * (1 - PowerSeries.C C * zVar) * P₃ (A * qVar ^ 4) B C := by
    have hfac : (fun m ↦ PowerSeries.rescale (qVar ^ 4) (alladiFactor A B C m)) =
        fun m ↦ alladiAFac (A * qVar ^ 4) B C m * alladiBCFac B C (m + 1) :=
      funext fun m ↦ by
        dsimp only [alladiFactor, alladiAFac, alladiBCFac]
        simp only [map_mul, rescale_linFac, rescale_geomInv, pow_succ']; ring_nf
    rw [P₃_split_BC (A * qVar ^ 4) B C, limProd_cons (vb_alladiBC B C)]
    dsimp only [P₃]
    rw [rescale_limProd (qVar ^ 4) (vb_alladi_nat A B C), hfac,
      limProd_mul (vb_alladiA (A * qVar ^ 4) B C)
        fun m r d hd ↦ vb_alladiBC B C (m + 1) r d (Nat.lt_succ_of_lt hd)]
    dsimp only [alladiBCFac]; simp only [pow_zero, mul_one]
    set GA := limProd (alladiAFac (A * qVar ^ 4) B C)
    set GBC := limProd (fun m ↦ alladiBCFac B C (m + 1))
    calc linFac (B * C) * (GA * GBC)
        = linFac (B * C) * ((1 - PowerSeries.C B * zVar) * geomInv B) *
            ((1 - PowerSeries.C C * zVar) * geomInv C) * (GA * GBC) := by
          rw [one_sub_mul_geomInv, mul_one, one_sub_mul_geomInv, mul_one]
      _ = (1 - PowerSeries.C B * zVar) * (1 - PowerSeries.C C * zVar) *
            (GA * (linFac (B * C) * geomInv B * geomInv C * GBC)) := by ring
  have h1 : xF₃ A B C + zVar * xT₃ A B C =
      PowerSeries.C (qVar ^ 4) * ((1 - PowerSeries.C A * zVar) * P₃ A B C) := by
    dsimp only [xF₃, xT₃]
    rw [show PowerSeries.C (A * B * C) = PowerSeries.C A * PowerSeries.C (B * C) by
      rw [← map_mul, mul_assoc]]; ring
  have hresT : PowerSeries.rescale (qVar ^ 4) (xT₃ A B C) =
      -PowerSeries.C (A * qVar ^ 4) *
        (linFac (B * C) * PowerSeries.rescale (qVar ^ 4) (P₃ A B C)) := by
    dsimp only [xT₃]; rw [linFac_def]
    rw [neg_mul, neg_mul, map_neg, map_mul, map_mul, map_add, map_mul, rescale_C, rescale_C,
      rescale_C, zVar_def, PowerSeries.rescale_X, map_mul (PowerSeries.C) A (qVar ^ 4)]; ring
  have h2 : PowerSeries.C (1 + A) * xF₃ (A * qVar ^ 4) B C +
      PowerSeries.rescale (qVar ^ 4) (xT₃ A B C) =
      (PowerSeries.C (1 + A) *
          (PowerSeries.C (qVar ^ 4) + PowerSeries.C (A * qVar ^ 4 * B * C) * zVar ^ 2) -
        PowerSeries.C (A * qVar ^ 4) *
          (1 - PowerSeries.C B * zVar) * (1 - PowerSeries.C C * zVar)) *
        P₃ (A * qVar ^ 4) B C := by
    rw [hresT, hresP]; dsimp only [xF₃]; ring
  have hpoly : PowerSeries.C (qVar ^ 4) * (linFac (A * B) * linFac (A * C)) =
      PowerSeries.C (1 + A) *
        (PowerSeries.C (qVar ^ 4) + PowerSeries.C (A * qVar ^ 4 * B * C) * zVar ^ 2) -
      PowerSeries.C (A * qVar ^ 4) *
        (1 - PowerSeries.C B * zVar) * (1 - PowerSeries.C C * zVar) := by
    simp only [linFac_def, map_add, map_one, map_mul]; ring
  rw [hshiftA, ← mul_assoc, hpoly, ← h2] at h1
  exact sub_eq_iff_eq_add.mpr (by linear_combination h1)

private noncomputable def xH₃ (A B C : QSeries) : QSeries := evalTri 4 (xF₃ A B C)

private theorem xH₃_step_all (A B C : QSeries) :
    xH₃ A B C = (1 + A) * (1 + B) * (1 + C) *
      xH₃ (A * qVar ^ 4) (B * qVar ^ 4) (C * qVar ^ 4) := by
  have hA : ∀ X Y Z : QSeries, xH₃ X Y Z = (1 + X) * xH₃ (X * qVar ^ 4) Y Z := fun X Y Z ↦
    evalTri_step_of_telescope (by decide) (1 + X) (xF₃_telescope X Y Z)
  have hAB : ∀ X Y Z, xH₃ X Y Z = xH₃ Y X Z := fun X Y Z ↦ by
    dsimp only [xH₃, xF₃, P₃]
    rw [show alladiFactor X Y Z = alladiFactor Y X Z from funext fun m ↦ by
        dsimp only [alladiFactor]; rw [show X * Y * (qVar ^ 4) ^ m = Y * X * (qVar ^ 4) ^ m by
          ring]; ring,
      show X * Y * Z = Y * X * Z by ring]
  have hBC : ∀ X Y Z, xH₃ X Y Z = xH₃ X Z Y := fun X Y Z ↦ by
    dsimp only [xH₃, xF₃, P₃]
    rw [show alladiFactor X Y Z = alladiFactor X Z Y from funext fun m ↦ by
        dsimp only [alladiFactor]; rw [show Y * Z * (qVar ^ 4) ^ m = Z * Y * (qVar ^ 4) ^ m by
          ring]; ring,
      show X * Y * Z = X * Z * Y by ring]
  calc xH₃ A B C = (1 + A) * xH₃ (A * qVar ^ 4) B C := hA A B C
    _ = (1 + A) * xH₃ B (A * qVar ^ 4) C := by rw [hAB]
    _ = (1 + A) * ((1 + B) * xH₃ (B * qVar ^ 4) (A * qVar ^ 4) C) := by rw [hA B _ C]
    _ = (1 + A) * (1 + B) * xH₃ C (A * qVar ^ 4) (B * qVar ^ 4) := by
        rw [hAB (B * qVar ^ 4), hBC (A * qVar ^ 4), hAB (A * qVar ^ 4) C, ← mul_assoc]
    _ = (1 + A) * (1 + B) * ((1 + C) * xH₃ (C * qVar ^ 4) (A * qVar ^ 4) (B * qVar ^ 4)) := by
        rw [hA C _ _]
    _ = (1 + A) * (1 + B) * (1 + C) * xH₃ (A * qVar ^ 4) (B * qVar ^ 4) (C * qVar ^ 4) := by
        rw [hAB (C * qVar ^ 4), hBC (A * qVar ^ 4), ← mul_assoc]

private theorem coeff_xH₃_eq_regularPartitions (n : ℕ) :
    (xH₃ qVar (qVar ^ 2) (qVar ^ 3)).coeff (n + 4) = ((regularPartitions n 4 2).card : ℤ) := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (coeff_reg_eventually 4 n)
  let M := max (n + 5) (N₀ + 1)
  have hM1 : n + 5 ≤ M := le_max_left _ _
  have hM2 : N₀ ≤ 4 * M := by have := le_max_right (n + 5) (N₀ + 1); omega
  let A := qVar ^ (4 * M + 1); let B := qVar ^ (4 * M + 2); let C := qVar ^ (4 * M + 3)
  have htail : qValLe (n + 5) (xH₃ A B C - qVar ^ 4) := by
    have hv1 : VanishesBelow (n + 5) (xF₃ A B C - PowerSeries.C (qVar ^ 4)) := by
      rw [show xF₃ A B C - PowerSeries.C (qVar ^ 4) =
          PowerSeries.C (qVar ^ 4) * (P₃ A B C - 1) +
            PowerSeries.C (A * B * C) * zVar ^ 2 * P₃ A B C by dsimp only [xF₃]; ring]
      refine vb_add (vb_mul_l _ (vb_limProd_sub1 (vb_alladi_nat A B C) fun m ↦
          vb_alladiFactor
            (qValLe_mul_r (qValLe_mul_r (qValLe_qPow (by omega)) B) _)
            (qValLe_mul_r (qValLe_mul_r (qValLe_qPow (by omega)) C) _)
            (qValLe_mul_r (qValLe_mul_r (qValLe_qPow (by omega)) C) _)
            (qValLe_mul_r (qValLe_qPow (by omega)) _)
            (qValLe_mul_r (qValLe_qPow (by omega)) _)
            (qValLe_mul_r (qValLe_qPow (by omega)) _)))
        fun r d hd ↦ by
          rw [mul_assoc, PowerSeries.coeff_C_mul]
          exact qValLe_mul_r
            (qValLe_mul_r (qValLe_mul_r (qValLe_qPow (by omega)) B) C) _ d hd
    have hC4 : evalTri 4 (PowerSeries.C (qVar ^ 4)) = qVar ^ 4 := by
      rw [← mul_one (PowerSeries.C (qVar ^ 4)), evalTri_C_mul (by decide), evalTri_one, mul_one]
    dsimp only [xH₃]; rw [← hC4, ← evalTri_sub]; exact qValLe_evalTri 4 (n + 5) hv1
  have hcoeff := coeff_iter_reg
    (fun k ↦ xH₃ (qVar ^ (4 * k + 1)) (qVar ^ (4 * k + 2)) (qVar ^ (4 * k + 3)))
    (fun k ↦ ∏ m ∈ Finset.range 3, (1 + qVar ^ (4 * k + (m + 1)))) (qVar ^ 4) (n + 4) M
    (fun k ↦ by
      rw [xH₃_step_all, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one,
        show qVar ^ (4 * k + 1) * qVar ^ 4 = qVar ^ (4 * (k + 1) + 1) by
          rw [← pow_add]; exact congrArg (qVar ^ ·) (by ring),
        show qVar ^ (4 * k + 2) * qVar ^ 4 = qVar ^ (4 * (k + 1) + 2) by
          rw [← pow_add]; exact congrArg (qVar ^ ·) (by ring),
        show qVar ^ (4 * k + 3) * qVar ^ 4 = qVar ^ (4 * (k + 1) + 3) by
          rw [← pow_add]; exact congrArg (qVar ^ ·) (by ring)]) htail
  simp only [mul_zero, zero_add, pow_one] at hcoeff
  rw [hcoeff, mul_comm _ (qVar ^ 4), qVar_def, PowerSeries.coeff_X_pow_mul]
  change ((∏ j ∈ Finset.range M, ∏ m ∈ Finset.range (4 - 1),
      (1 + qVar ^ (4 * j + (m + 1))))).coeff n = _
  rw [prod_regular_mod (c := 4) (by decide) M, hN₀ (4 * M) hM2, coeff_regularPartitionsSeries]

private theorem card_alladiShifted_eq_alladiOverpartitions (n : ℕ) :
    ((shiftedFinset (alladiBlockSet (n + 1)) (4 * (n + 1) + 1)).filter
      fun ls ↦ 4 * tri ls.length + (ls.map Prod.fst).sum = n).card =
      (alladiOverpartitions n).card := by
  let addO : ℕ → ℕ × Bool → ℕ × Bool := fun d a ↦ (a.1 + d, a.2)
  let subO : ℕ → ℕ × Bool → ℕ × Bool := fun d a ↦ (a.1 - d, a.2)
  let str : ℕ × Bool → Prop := fun a ↦ a.2 = true ∨ 4 ∣ a.1
  let oddB : ℕ × Bool → Prop := fun a ↦ a.2 = true → ¬ 2 ∣ a.1
  have hva : ∀ d a, (addO d a).1 = a.1 + d := fun _ _ ↦ rfl
  have hvs : ∀ d a, d ≤ a.1 → (subO d a).1 = a.1 - d := fun _ _ _ ↦ rfl
  have has : ∀ d a, d ≤ a.1 → addO d (subO d a) = a := fun d ⟨p, b⟩ h ↦
    Prod.ext (Nat.sub_add_cancel h) rfl
  have hsta : ∀ d a, 4 ∣ d → (str (addO d a) ↔ str a) := fun d ⟨p, b⟩ hd ↦ by
    simp [str, addO, Nat.dvd_add_left hd]
  have hsts : ∀ d a, 4 ∣ d → d + 1 ≤ a.1 → (str (subO d a) ↔ str a) := fun d ⟨p, b⟩ hd _ ↦ by
    simp only [str, subO]
    exact or_congr Iff.rfl (by rw [← Nat.dvd_add_left hd, Nat.sub_add_cancel (by omega)])
  have hPa : ∀ d a, 4 ∣ d → (oddB (addO d a) ↔ oddB a) := fun d ⟨p, b⟩ hd ↦ by
    have h2d : 2 ∣ d := dvd_trans ⟨2, by ring⟩ hd
    simp only [oddB, addO, Nat.dvd_add_left h2d]
  have hPs : ∀ d a, 4 ∣ d → d + 1 ≤ a.1 → (oddB (subO d a) ↔ oddB a) := fun d ⟨p, b⟩ hd _ ↦ by
    have h2d : 2 ∣ d := dvd_trans ⟨2, by ring⟩ hd
    simp only [oddB, subO]
    exact imp_congr_right fun _ ↦ not_congr
      (by rw [← Nat.dvd_add_left h2d, Nat.sub_add_cancel (by omega)])
  let e1 :
      {ls // ls ∈ (shiftedFinset (alladiBlockSet (n + 1)) (4 * (n + 1) + 1)).filter
        fun ls ↦ 4 * tri ls.length + (ls.map Prod.fst).sum = n} ≃
      {l : List (ℕ × Bool) // l.Pairwise (fun a b ↦ a.1 < b.1) ∧ (∀ a ∈ l, 0 < a.1) ∧
        (l.map Prod.fst).sum = n ∧ (∀ a ∈ l, a.2 = true → 3 ≤ a.1 ∧ ¬ 2 ∣ a.1) ∧
        l.Pairwise AlladiGap} :=
    { toFun := fun ⟨ls, hls⟩ ↦ by
        obtain ⟨hmem, hwt⟩ := Finset.mem_filter.mp hls
        obtain ⟨hpw, hbnd, _, hno1⟩ := (mem_alladiShiftedFinset (by omega) _).mp hmem
        have hpos : ∀ a ∈ ls, 1 ≤ a.1 := fun a ha ↦ (hbnd a ha).1
        have hgap : (shiftAdd addO 4 0 ls).Pairwise AlladiGap :=
          shiftAdd_pw hva hsta (dvd_zero 4) hpw
        have hbar : ∀ a ∈ shiftAdd addO 4 0 ls, a.2 = true → 3 ≤ a.1 ∧ ¬ 2 ∣ a.1 := by
          have hodd := shiftAdd_forall hPa (dvd_zero 4) fun x hx ↦ (hbnd x hx).2.2
          cases ls with
          | nil => simp only [shiftAdd_nil, List.not_mem_nil, false_implies, implies_true]
          | cons y t =>
            rw [shiftAdd_cons]; rintro a ha hb; rcases List.mem_cons.mp ha with rfl | ha'
            · have hy1 := (hbnd y List.mem_cons_self).1
              have hyo := (hbnd y List.mem_cons_self).2.2 hb
              have hne1 : y.1 ≠ 1 := fun hy1' ↦ hno1 t
                (by rcases y with ⟨p, b0⟩; dsimp only at hb hy1'; subst hb hy1'; rfl)
              dsimp only [addO]; omega
            · have := shiftAdd_ge hva 4 t
                (fun z hz ↦ (hbnd z (List.mem_cons_of_mem y hz)).1) a ha'
              exact ⟨by omega, hodd a (List.mem_cons_of_mem _ ha') hb⟩
        exact ⟨shiftAdd addO 4 0 ls, hgap.imp fun h ↦ by have := h.1; omega,
          fun a ha ↦ by have := shiftAdd_ge hva 0 ls hpos a ha; omega,
          by rw [sum_shiftAdd hva]; omega, hbar, hgap⟩
      invFun := fun ⟨l, _, hpos, hsum, hbar, hpw⟩ ↦ by
        obtain ⟨hpw', hpos'', hinv⟩ := shiftSub_pw (c := 4) (by decide)
          (addO := addO) (subO := subO) hvs has hsts hPs
          (dvd_zero 4) hpw fun a ha ↦ ⟨hpos a ha, fun hb ↦ (hbar a ha hb).2⟩
        have hsum' : ((shiftSub subO 4 0 l).map Prod.fst).sum +
            4 * tri (shiftSub subO 4 0 l).length = n := by
          have := congrArg (fun ls : List (ℕ × Bool) ↦ (ls.map Prod.fst).sum) hinv
          rw [sum_shiftAdd hva, mul_zero, add_zero] at this; rw [this, hsum]
        have hlen := length_le_of_tri_sum (by decide) Prod.fst (fun x hx ↦ (hpos'' x hx).1) hsum'
        have hno1 : ∀ t, shiftSub subO 4 0 l ≠ (1, true) :: t := by
          intro t hls; cases l with
          | nil => simp only [shiftSub_nil] at hls; cases hls
          | cons a r =>
            rcases a with ⟨p, b⟩
            simp only [shiftSub_cons, subO, Nat.sub_zero, List.cons.injEq, Prod.mk.injEq] at hls
            obtain ⟨⟨rfl, rfl⟩, _⟩ := hls
            have := (hbar (1, true) List.mem_cons_self rfl).1; omega
        exact ⟨shiftSub subO 4 0 l, Finset.mem_filter.mpr
          ⟨(mem_alladiShiftedFinset (by omega) _).mpr ⟨hpw', fun y hy ↦ ⟨(hpos'' y hy).1, by
              have := List.single_le_sum (fun _ _ ↦ Nat.zero_le _) y.1 (List.mem_map_of_mem hy)
              omega, (hpos'' y hy).2⟩,
            fun u ↦ List.count_le_length.trans (by omega), hno1⟩, by omega⟩⟩
      left_inv := fun ⟨ls, _⟩ ↦ Subtype.ext (shiftSub_shiftAdd (fun d ⟨p, b⟩ ↦
        Prod.ext (Nat.add_sub_cancel p d) rfl) 0 ls)
      right_inv := fun ⟨l, _, hpos, _, hbar, hpw⟩ ↦ Subtype.ext
        ((shiftSub_pw (c := 4) (by decide) hvs has hsts hPs (dvd_zero 4) hpw
          fun a ha ↦ ⟨hpos a ha, fun hb ↦ (hbar a ha hb).2⟩).2.2) }
  let e2 :
      {l : List (ℕ × Bool) // l.Pairwise (fun a b ↦ a.1 < b.1) ∧ (∀ a ∈ l, 0 < a.1) ∧
        (l.map Prod.fst).sum = n ∧ (∀ a ∈ l, a.2 = true → 3 ≤ a.1 ∧ ¬ 2 ∣ a.1) ∧
        l.Pairwise AlladiGap} ≃ {x // x ∈ alladiOverpartitions n} :=
    { toFun := fun ⟨l, hlt, hpos, hsum, hbar, hpw⟩ ↦
        let xSub := (distinctOverpartEquivList n).symm ⟨l, hlt, hpos, hsum⟩
        have hl : (distinctOverpartEquivList n xSub).1 = l :=
          congrArg Subtype.val ((distinctOverpartEquivList n).right_inv ⟨l, hlt, hpos, hsum⟩)
        ⟨xSub.1, mem_alladiOverpartitions.mpr
          (isAlladiOverpartition_iff_pairwise_distinctOverpartEquivList.mpr
            ⟨xSub.2, hl ▸ hbar, hl ▸ hpw⟩)⟩
      invFun := fun ⟨x, hx⟩ ↦
        let hxA := mem_alladiOverpartitions.mp hx
        let l := distinctOverpartEquivList n
          ⟨x, isDistinctOverpartition_of_isAlladiOverpartition hxA⟩
        let hbp := (isAlladiOverpartition_iff_pairwise_distinctOverpartEquivList.mp hxA).2
        ⟨l.1, l.2.1, l.2.2.1, l.2.2.2, hbp.1, hbp.2⟩
      left_inv := fun ⟨l, hlt, hpos, hsum, _, _⟩ ↦ Subtype.ext <| by
        change ((distinctOverpartEquivList n)
          ((distinctOverpartEquivList n).symm ⟨l, hlt, hpos, hsum⟩)).1 = l
        exact congrArg Subtype.val ((distinctOverpartEquivList n).right_inv ⟨l, hlt, hpos, hsum⟩)
      right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
        change ((distinctOverpartEquivList n).symm (distinctOverpartEquivList n
          ⟨x, isDistinctOverpartition_of_isAlladiOverpartition
            (mem_alladiOverpartitions.mp hx)⟩)).1 = x
        exact congrArg Subtype.val ((distinctOverpartEquivList n).left_inv
          ⟨x, isDistinctOverpartition_of_isAlladiOverpartition
            (mem_alladiOverpartitions.mp hx)⟩) }
  rw [← Fintype.card_coe, ← Fintype.card_coe]; exact Fintype.card_congr (e1.trans e2)

private theorem coeff_xH₃_eq_alladiOverpartitions (n : ℕ) :
    (xH₃ qVar (qVar ^ 2) (qVar ^ 3)).coeff (n + 4) = ((alladiOverpartitions n).card : ℤ) := by
  let K := n + 1
  let B := bivSeries List.length (fun ls ↦ (ls.map Prod.fst).sum)
    (shiftedFinset (alladiBlockSet K) (4 * K + 1))
  let F := (1 + PowerSeries.C (qVar ^ 2) * zVar ^ 2) * P₃ qVar (qVar ^ 2) (qVar ^ 3)
  let Q := ∏ m ∈ Finset.range K, alladiFactor qVar (qVar ^ 2) (qVar ^ 3) m
  let M0 := 1 + PowerSeries.C (qVar ^ 2) * zVar ^ 2
  let G := geomInv (qVar * (qVar ^ 4) ^ K)
  have h1 : VanishesBelow K (B - Q * M0 * G) := by
    dsimp only [B, Q, M0, G]
    rw [bivSeries_shiftedFinset Prod.fst (fun ls ↦ (ls.map Prod.fst).sum) rfl
      (fun _ _ ↦ by rw [List.map_append, List.sum_append]) _
      (fun M l hl x hx ↦ ((mem_alladiShiftedFinset (by omega) M).mp hl).2.1 x hx |>.2.1)
      (fun M b hb x hx ↦ ((mem_alladiBlockSet (by omega) (Nat.succ_pos M)).mp hb).1 x hx |>.1)
      (4 * K + 1)]
    have hgroup : ∀ R : ℕ, ∏ m ∈ Finset.range (4 * R + 1), alladiUnitFactor (m + 1) =
        (∏ m ∈ Finset.range R, alladiFactor qVar (qVar ^ 2) (qVar ^ 3) m) *
          (1 + PowerSeries.C (qVar ^ 2) * zVar ^ 2) *
          geomInv (qVar * (qVar ^ 4) ^ R) := fun R ↦ by
      induction R with
      | zero => simp [alladiUnitFactor]
      | succ R ih =>
        rw [show 4 * (R + 1) + 1 = (4 * R + 1) + 4 by ring, Finset.prod_range_add, ih,
          Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
          Finset.prod_range_one, add_zero]
        have hquad :
            alladiUnitFactor (4 * R + 2) * alladiUnitFactor (4 * R + 3) *
              alladiUnitFactor (4 * R + 4) * alladiUnitFactor (4 * R + 5) *
              geomInv (qVar * (qVar ^ 4) ^ R) =
              alladiFactor qVar (qVar ^ 2) (qVar ^ 3) R *
                geomInv (qVar * (qVar ^ 4) ^ (R + 1)) := by
          have h2 : alladiUnitFactor (4 * R + 2) = geomInv (qVar ^ 2 * (qVar ^ 4) ^ R) := by
            simp [alladiUnitFactor, show 4 * R + 2 ≠ 1 by omega, show ¬ 4 ∣ (4 * R + 2) by omega,
              show 2 ∣ (4 * R + 2) from ⟨2 * R + 1, by ring⟩,
              show qVar ^ (4 * R + 2) = qVar ^ 2 * (qVar ^ 4) ^ R by
                rw [add_comm, pow_add, pow_mul]]
          have h3 : alladiUnitFactor (4 * R + 3) =
              linFac (qVar * qVar ^ 2 * (qVar ^ 4) ^ R) * geomInv (qVar ^ 3 * (qVar ^ 4) ^ R) := by
            simp [alladiUnitFactor, show 4 * R + 3 ≠ 1 by omega, show ¬ 4 ∣ (4 * R + 3) by omega,
              show ¬ 2 ∣ (4 * R + 3) by omega,
              show qVar ^ (4 * R + 3) = qVar ^ 3 * (qVar ^ 4) ^ R by
                rw [add_comm, pow_add, pow_mul],
              show qVar ^ 3 * (qVar ^ 4) ^ R = qVar * qVar ^ 2 * (qVar ^ 4) ^ R by ring]
          have h4 : alladiUnitFactor (4 * R + 4) = linFac (qVar * qVar ^ 3 * (qVar ^ 4) ^ R) := by
            simp [alladiUnitFactor, show 4 * R + 4 ≠ 1 by omega,
              show 4 ∣ (4 * R + 4) from ⟨R + 1, by ring⟩,
              show qVar ^ (4 * R + 4) = qVar * qVar ^ 3 * (qVar ^ 4) ^ R by
                rw [add_comm, pow_add, pow_mul]; ring]
          have h5 : alladiUnitFactor (4 * R + 5) =
              linFac (qVar * (qVar ^ 4) ^ (R + 1)) * geomInv (qVar * (qVar ^ 4) ^ (R + 1)) := by
            simp [alladiUnitFactor, show 4 * R + 5 ≠ 1 by omega, show ¬ 4 ∣ (4 * R + 5) by omega,
              show ¬ 2 ∣ (4 * R + 5) by omega,
              show qVar ^ (4 * R + 5) = qVar * (qVar ^ 4) ^ (R + 1) by
                rw [pow_succ', add_comm (4 * R), pow_add, pow_mul]; ring]
          rw [h2, h3, h4, h5, alladiFactor,
            show qVar ^ 2 * qVar ^ 3 * (qVar ^ 4) ^ R = qVar * (qVar ^ 4) ^ (R + 1) by
              rw [pow_succ']; ring]; ring
        set PR := ∏ m ∈ Finset.range R, alladiFactor qVar (qVar ^ 2) (qVar ^ 3) m
        rw [show 4 * R + 1 + 1 = 4 * R + 2 by ring,
          show 4 * R + 1 + 2 = 4 * R + 3 by ring, show 4 * R + 1 + 3 = 4 * R + 4 by ring,
          show 4 * R + 1 + 4 = 4 * R + 5 by ring]
        rw [show PR * (1 + PowerSeries.C (qVar ^ 2) * zVar ^ 2) * geomInv (qVar * (qVar ^ 4) ^ R) *
              (alladiUnitFactor (4 * R + 2) * alladiUnitFactor (4 * R + 3) *
                alladiUnitFactor (4 * R + 4) * alladiUnitFactor (4 * R + 5)) =
            PR * (1 + PowerSeries.C (qVar ^ 2) * zVar ^ 2) *
              (alladiUnitFactor (4 * R + 2) * alladiUnitFactor (4 * R + 3) *
                alladiUnitFactor (4 * R + 4) * alladiUnitFactor (4 * R + 5) *
                geomInv (qVar * (qVar ^ 4) ^ R)) by ring, hquad, Finset.prod_range_succ]; ring
    rw [← hgroup K]; exact vb_prod_sub (Finset.range (4 * K + 1)) _ _ fun m _ ↦
      vb_biv_alladiBlock (by omega) (Nat.succ_pos m)
  have h2 : VanishesBelow K (Q * M0 * G - F) := by
    have hG := vb_gi (qValLe_mul_l qVar (qValLe_pow_mul (c := 4) (m := K) (by decide)))
    have hP : VanishesBelow K (Q - P₃ qVar (qVar ^ 2) (qVar ^ 3)) := by
      rw [show Q - P₃ qVar (qVar ^ 2) (qVar ^ 3) = -(P₃ qVar (qVar ^ 2) (qVar ^ 3) - Q) by ring]
      rw [← zero_sub]; exact vb_sub (fun _ _ _ ↦ rfl)
        (vb_limProd_sub_prod (vb_alladi_nat qVar (qVar ^ 2) (qVar ^ 3)) K)
    rw [show Q * M0 * G - F = Q * M0 * (G - 1) + (Q - P₃ qVar (qVar ^ 2) (qVar ^ 3)) * M0 by
      dsimp only [F, Q, M0, G]; ring]
    exact vb_add (vb_mul_l _ hG) (vb_mul_r hP _)
  have hvb : VanishesBelow K (B - F) := by
    rw [show B - F = (B - Q * M0 * G) + (Q * M0 * G - F) by ring]
    exact vb_add h1 h2
  have hev := qValLe_evalTri 4 K hvb n (Nat.lt_succ_self n)
  rw [evalTri_sub, map_sub, sub_eq_zero] at hev; dsimp only [B] at hev
  rw [coeff_evalTri_bivSeries (by decide) List.length (fun ls ↦ (ls.map Prod.fst).sum) _ n,
    card_alladiShifted_eq_alladiOverpartitions n] at hev
  have hxH : xH₃ qVar (qVar ^ 2) (qVar ^ 3) = qVar ^ 4 * evalTri 4 F := by
    dsimp only [xH₃, xF₃, F]
    rw [show qVar * qVar ^ 2 * qVar ^ 3 = qVar ^ 4 * qVar ^ 2 by ring, map_mul,
      show (PowerSeries.C (qVar ^ 4) + PowerSeries.C (qVar ^ 4) * PowerSeries.C (qVar ^ 2) *
          zVar ^ 2) * P₃ qVar (qVar ^ 2) (qVar ^ 3) =
        PowerSeries.C (qVar ^ 4) * ((1 + PowerSeries.C (qVar ^ 2) * zVar ^ 2) *
          P₃ qVar (qVar ^ 2) (qVar ^ 3)) by ring,
      evalTri_C_mul (by decide)]
  rw [hxH, qVar_def, PowerSeries.coeff_X_pow_mul]; exact hev.symm

/-- Ordinary generating series `∑_{n ≥ 0} #(alladiOverpartitions n) X^n` over a semiring `R`. -/
@[expose]
noncomputable def alladiOverpartitionsSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ((alladiOverpartitions n).card : R)

/-- Definitional unfolding of `Papers.arxiv_2207_12366.alladiOverpartitionsSeries`. -/
theorem alladiOverpartitionsSeries_def (R : Type*) [Semiring R] :
    alladiOverpartitionsSeries R =
      PowerSeries.mk fun n ↦ ((alladiOverpartitions n).card : R) := rfl

@[simp, grind =]
theorem coeff_alladiOverpartitionsSeries (R : Type*) [Semiring R] (n : ℕ) :
    PowerSeries.coeff n (alladiOverpartitionsSeries R) = ((alladiOverpartitions n).card : R) :=
  PowerSeries.coeff_mk _ _

/-- **Theorem 5.2 (Alladi theorem reformulated)**: at every weight `n : ℕ`, the number of
`(4, 2)`-regular partitions of `n` equals the number of overpartitions of `n` satisfying the
reformulated Alladi frequency inequalities. -/
theorem card_regularPartitions_four_two_eq_alladi (n : ℕ) :
    (regularPartitions n 4 2).card = (alladiOverpartitions n).card :=
  Int.ofNat.inj
    ((coeff_xH₃_eq_regularPartitions n).symm.trans (coeff_xH₃_eq_alladiOverpartitions n))

/-- Generating-series equality `regularPartitionsSeries R 4 2 = alladiOverpartitionsSeries R` for
Theorem 5.2 over any semiring `R`. -/
theorem regularPartitionsSeries_four_two_eq_alladiOverpartitionsSeries (R : Type*) [Semiring R] :
    regularPartitionsSeries R 4 2 = alladiOverpartitionsSeries R := by
  ext n; simp [card_regularPartitions_four_two_eq_alladi n]


private instance instDecidableAlladiGap (a b : ℕ × Bool) : Decidable (AlladiGap a b) :=
  inferInstanceAs (Decidable (a.1 + 4 ≤ b.1 ∧ ((a.2 = true ∨ 4 ∣ a.1) → a.1 + 5 ≤ b.1)))


private theorem isAlladiOverpartition_ofOverpartList (n : ℕ) (l : List (ℕ × Bool))
    (hl : ∀ a ∈ l, 0 < a.1) (hs : (l.map Prod.fst).sum = n) (hlt : l.Pairwise fun a b ↦ a.1 < b.1)
    (hbar : ∀ a ∈ l, a.2 = true → 3 ≤ a.1 ∧ ¬ 2 ∣ a.1) (hgap : l.Pairwise AlladiGap) :
    IsAlladiOverpartition (ofOverpartList n l hl hs) := by
  let lSub : {l : List (ℕ × Bool) //
      l.Pairwise (fun a b ↦ a.1 < b.1) ∧ (∀ a ∈ l, 0 < a.1) ∧ (l.map Prod.fst).sum = n} :=
    ⟨l, hlt, hl, hs⟩
  let xSub := (distinctOverpartEquivList n).symm lSub
  have hxval : xSub.1 = ofOverpartList n l hl hs := rfl
  have hlval : (distinctOverpartEquivList n xSub).1 = l :=
    congrArg Subtype.val ((distinctOverpartEquivList n).right_inv lSub)
  rw [← hxval]
  exact isAlladiOverpartition_iff_pairwise_distinctOverpartEquivList.mpr
    ⟨xSub.2, hlval.symm ▸ hbar, hlval.symm ▸ hgap⟩


/-- Concrete non-vacuity witnesses for `IsAlladiOverpartition` at `n = 4` (`[4]`, count `1`) and
`n = 6` (`[6]`, `[1, 5]`, `[1, 5̄]`, count `3`), matching `#(regularPartitions 4 4 2) = 1` and
`#(regularPartitions 6 4 2) = 3`. -/
theorem alladi_witness_four_six :
    IsAlladiOverpartition (ofOverpartList 4 [(4, false)] (by decide) rfl) ∧
      (alladiOverpartitions 4).card = 1 ∧
      IsAlladiOverpartition (ofOverpartList 6 [(6, false)] (by decide) rfl) ∧
      IsAlladiOverpartition (ofOverpartList 6 [(1, false), (5, false)] (by decide) rfl) ∧
      IsAlladiOverpartition (ofOverpartList 6 [(1, false), (5, true)] (by decide) rfl) ∧
      (alladiOverpartitions 6).card = 3 := by
  refine ⟨isAlladiOverpartition_ofOverpartList _ _ _ _ (by decide) (by decide) (by decide), ?_,
    isAlladiOverpartition_ofOverpartList _ _ _ _ (by decide) (by decide) (by decide),
    isAlladiOverpartition_ofOverpartList _ _ _ _ (by decide) (by decide) (by decide),
    isAlladiOverpartition_ofOverpartList _ _ _ _ (by decide) (by decide) (by decide), ?_⟩
  · rw [← card_regularPartitions_four_two_eq_alladi 4, card_regularPartitions_two_eq_countP]
    decide
  · rw [← card_regularPartitions_four_two_eq_alladi 6, card_regularPartitions_two_eq_countP]
    decide

end Papers.arxiv_2207_12366
