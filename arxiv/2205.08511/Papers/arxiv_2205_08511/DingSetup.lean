module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, "A counterexample of two
   Romanov type conjectures", arXiv:2205.08511, https://arxiv.org/abs/2205.08511. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_08511.Defs

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Odd Primes, Odd Primorials, Tower Sets, and Block Index Bounds

Foundational arithmetic and block-index lemmas for Ding's counterexample
(`Papers.arxiv_2205_08511`) to Chen's Romanov-type conjectures:

1. **Odd primes and odd primorials**: monotonicity, parity, squarefreeness, divisibility, and
   primorial identities for `oddPrime` ($p_i$) and `oddPrimorial` ($d_t = \prod_{i=1}^t p_i$).
2. **Tower endpoints and counterexample sets**: strict monotonicity and cast identities for
   `dingTower` ($2^{2^{t^2}}$), pairwise disjointness and positivity of `dingBlock`
   ($\mathscr{B}_t$), and basic properties of `dingSetB` ($\mathscr{B}$) and `dingSetA`
   ($\mathscr{A}$).
3. **Block index and iterated-logarithm bounds**: bracketing, monotonicity, divergence to
   $+\infty$, two-sided $\sqrt{\log \log x}$ bounds, and square-root tower bounds for `dingIndex`
   ($j(x)$).

## Main declarations

* Odd primes & odd primorials: `Papers.arxiv_2205_08511.oddPrime_eq_nth_prime`,
  `Papers.arxiv_2205_08511.oddPrime_prime`, `Papers.arxiv_2205_08511.strictMonoOn_oddPrime`,
  `Papers.arxiv_2205_08511.oddPrime_eq_nth_odd_prime`,
  `Papers.arxiv_2205_08511.oddPrimorial_succ`,
  `Papers.arxiv_2205_08511.squarefree_oddPrimorial`,
  `Papers.arxiv_2205_08511.oddPrime_dvd_oddPrimorial_iff`,
  `Papers.arxiv_2205_08511.two_mul_oddPrimorial_eq_primorial`.
* Tower & counterexample sets: `Papers.arxiv_2205_08511.strictMono_dingTower`,
  `Papers.arxiv_2205_08511.pairwiseDisjoint_dingBlock`,
  `Papers.arxiv_2205_08511.dingSetB_subset_Ici_one`,
  `Papers.arxiv_2205_08511.dingSetB_nonempty`,
  `Papers.arxiv_2205_08511.dingSetA_subset_Ici_one`.
* Block index bounds: `Papers.arxiv_2205_08511.dingIndex_spec`,
  `Papers.arxiv_2205_08511.dingIndex_eq_iff`,
  `Papers.arxiv_2205_08511.dingIndex_dingTower`,
  `Papers.arxiv_2205_08511.tendsto_dingIndex_atTop`,
  `Papers.arxiv_2205_08511.dingIndex_le_two_inv_sqrt_log_two_mul_sqrt_log_log`,
  `Papers.arxiv_2205_08511.sqrt_log_log_lt_dingIndex`,
  `Papers.arxiv_2205_08511.eventually_dingIndex_bounds`,
  `Papers.arxiv_2205_08511.dingTower_dingIndex_sub_one_lt_sqrt`.

## Source correspondence

Corresponds to `main.tex`:
* Lines 110–113 ($p_i, d_t, \mathscr{B}_t, \mathscr{B}, \mathscr{A}$): structural properties of
  `Papers.arxiv_2205_08511.oddPrime`, `Papers.arxiv_2205_08511.oddPrimorial`,
  `Papers.arxiv_2205_08511.dingTower`, `Papers.arxiv_2205_08511.dingBlock`,
  `Papers.arxiv_2205_08511.dingSetB`, `Papers.arxiv_2205_08511.dingSetA`.
*  (lines 114–117): `Papers.arxiv_2205_08511.dingIndex_spec`,
  `Papers.arxiv_2205_08511.dingIndex_eq_iff`.
*  (lines 119–121): `Papers.arxiv_2205_08511.sqrt_log_log_lt_dingIndex`,
  `Papers.arxiv_2205_08511.dingIndex_le_two_inv_sqrt_log_two_mul_sqrt_log_log`,
  `Papers.arxiv_2205_08511.eventually_dingIndex_bounds`.
* Line 128 ($2^{2^{(j-1)^2}} < \sqrt{x}$):
  `Papers.arxiv_2205_08511.dingTower_dingIndex_sub_one_lt_sqrt`.
-/

public section

namespace Papers.arxiv_2205_08511

open Filter Set
open scoped Topology Asymptotics

section OddPrimesAndPrimorial

/-- For $i \ge 1$, `oddPrime i` coincides with `Nat.nth Nat.Prime i`. -/
theorem oddPrime_eq_nth_prime {i : ℕ} (hi : 1 ≤ i) : oddPrime i = Nat.nth Nat.Prime i := by
  rw [oddPrime_def, ite_eq_right (by omega)]

/-- Every `oddPrime i` ($i \in \mathbb{N}$) is prime. -/
theorem oddPrime_prime (i : ℕ) : (oddPrime i).Prime := by
  rcases eq_or_ne i 0 with rfl | hi
  · rw [oddPrime_zero]; exact Nat.prime_three
  · rw [oddPrime_def, ite_eq_right hi]; exact Nat.prime_nth_prime i

/-- Every `oddPrime i` ($i \in \mathbb{N}$) satisfies $2 < \mathrm{oddPrime}(i)$. -/
theorem two_lt_oddPrime (i : ℕ) : 2 < oddPrime i := by
  rcases eq_or_ne i 0 with rfl | hi
  · rw [oddPrime_zero]; decide
  · rw [oddPrime_def, ite_eq_right hi, ← Nat.nth_prime_zero_eq_two]
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (Nat.pos_of_ne_zero hi)

/-- Every `oddPrime i` ($i \in \mathbb{N}$) is odd. -/
theorem oddPrime_odd (i : ℕ) : Odd (oddPrime i) :=
  (oddPrime_prime i).odd_of_ne_two (two_lt_oddPrime i).ne'

/-- `oddPrime` is strictly increasing on $[1, \infty)$. -/
theorem strictMonoOn_oddPrime : StrictMonoOn oddPrime (Set.Ici 1) := by
  intro i hi j hj hij
  rw [oddPrime_eq_nth_prime hi, oddPrime_eq_nth_prime hj]
  exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime) hij

/-- Order-embedding comparison for `oddPrime` on $i, j \ge 1$: `oddPrime i < oddPrime j ↔ i < j`. -/
theorem oddPrime_lt_oddPrime_iff {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    oddPrime i < oddPrime j ↔ i < j :=
  strictMonoOn_oddPrime.lt_iff_lt hi hj

/-- Order-embedding comparison for `oddPrime` on $i, j \ge 1$: `oddPrime i ≤ oddPrime j ↔ i ≤ j`. -/
theorem oddPrime_le_oddPrime_iff {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    oddPrime i ≤ oddPrime j ↔ i ≤ j :=
  strictMonoOn_oddPrime.le_iff_le hi hj

/-- For every $i \in \mathbb{N}$, $i + 2 \le \mathrm{oddPrime}(i)$. -/
theorem add_two_le_oddPrime (i : ℕ) : i + 2 ≤ oddPrime i := by
  rcases eq_or_ne i 0 with rfl | hi
  · rw [oddPrime_zero]; decide
  · rw [oddPrime_def, ite_eq_right hi]; exact Nat.add_two_le_nth_prime i

private lemma infinite_prime_and_odd : {p : ℕ | p.Prime ∧ Odd p}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ oddPrime (k + 1))
    (fun a b hab ↦ ?_) (fun k ↦ ⟨oddPrime_prime (k + 1), oddPrime_odd (k + 1)⟩)
  have hinj := strictMonoOn_oddPrime.injOn (by simp : 1 ≤ a + 1) (by simp : 1 ≤ b + 1) hab
  omega

/-- Exact characterization confirming that for $i \ge 1$, `oddPrime i` is the $i$-th ($1$-indexed)
odd prime, i.e. index $i - 1$ of `Nat.nth (fun p ↦ p.Prime ∧ Odd p)`. -/
theorem oddPrime_eq_nth_odd_prime {i : ℕ} (hi : 1 ≤ i) :
    oddPrime i = Nat.nth (fun p : ℕ ↦ p.Prime ∧ Odd p) (i - 1) := by
  let P : ℕ → Prop := fun p ↦ p.Prime ∧ Odd p
  let f : ℕ → ℕ := fun k ↦ Nat.nth Nat.Prime (k + 1)
  have hdom : {n : ℕ | ∀ hf : Set.Finite (Set.ofPred P), n < hf.toFinset.card} = Set.univ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact fun hf ↦ absurd hf infinite_prime_and_odd
  have hmaps : Set.MapsTo f {n : ℕ | ∀ hf : Set.Finite (Set.ofPred P), n < hf.toFinset.card}
      (Set.ofPred P) := by
    intro k _
    rw [Set.mem_ofPred_eq]
    have hp : (f k).Prime := Nat.prime_nth_prime (k + 1)
    have hgt : 2 < f k := Nat.nth_prime_zero_eq_two ▸
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (Nat.succ_pos k)
    exact ⟨hp, hp.odd_of_ne_two hgt.ne'⟩
  have hsurj : Set.SurjOn f {n : ℕ | ∀ hf : Set.Finite (Set.ofPred P), n < hf.toFinset.card}
      (Set.ofPred P) := by
    rw [hdom]; intro p hp; rw [Set.mem_ofPred_eq] at hp
    obtain ⟨m, -, rfl⟩ := Nat.exists_lt_card_nth_eq hp.1
    have hm0 : m ≠ 0 := by
      rintro rfl; rw [Nat.nth_prime_zero_eq_two] at hp
      exact Nat.not_odd_iff_even.mpr even_two hp.2
    exact ⟨m - 1, Set.mem_univ _, by dsimp [f]; rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)]⟩
  have hmono : StrictMonoOn f
      {n : ℕ | ∀ hf : Set.Finite (Set.ofPred P), n < hf.toFinset.card} := fun a _ b _ hab ↦
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (Nat.add_lt_add_right hab 1)
  have hk := Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn f hsurj hmaps hmono
    (x := i - 1) (by rw [hdom]; exact Set.mem_univ _)
  rw [oddPrime_eq_nth_prime hi, ← Nat.sub_add_cancel hi]
  exact hk

/-- Step recurrence $d_{t+1} = d_t \cdot p_{t+1}$ for `oddPrimorial`. -/
theorem oddPrimorial_succ (t : ℕ) :
    oddPrimorial (t + 1) = oddPrimorial t * oddPrime (t + 1) := by
  have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : t + 1 ∉ Finset.Icc 1 t := by simp only [Finset.mem_Icc]; omega
  rw [oddPrimorial_def, oddPrimorial_def, hIcc, Finset.prod_insert hnot, mul_comm]

/-- Every `oddPrimorial t` is strictly positive. -/
theorem oddPrimorial_pos (t : ℕ) : 0 < oddPrimorial t := by
  rw [oddPrimorial_def]
  exact Finset.prod_pos fun i _ ↦ (oddPrime_prime i).pos

/-- Every `oddPrimorial t` is nonzero. -/
theorem oddPrimorial_ne_zero (t : ℕ) : oddPrimorial t ≠ 0 := (oddPrimorial_pos t).ne'

/-- Every `oddPrimorial t` is odd. -/
theorem oddPrimorial_odd (t : ℕ) : Odd (oddPrimorial t) := by
  induction t with
  | zero => simp
  | succ t ih => rw [oddPrimorial_succ]; exact ih.mul (oddPrime_odd (t + 1))

/-- Every `oddPrimorial t` is squarefree. -/
theorem squarefree_oddPrimorial (t : ℕ) : Squarefree (oddPrimorial t) := by
  rw [oddPrimorial_def]
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun i hi j hj hij ↦ ?_)
    fun i _ ↦ (oddPrime_prime i).squarefree
  rw [Function.onFun, ← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (oddPrime_prime i) (oddPrime_prime j)).mpr fun heq ↦
    hij (strictMonoOn_oddPrime.injOn (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hj).1 heq)

/-- For $i \ge 1$, the $i$-th odd prime divides $d_t$ if and only if $i \le t$. -/
theorem oddPrime_dvd_oddPrimorial_iff {i t : ℕ} (hi : 1 ≤ i) :
    oddPrime i ∣ oddPrimorial t ↔ i ≤ t := by
  rw [oddPrimorial_def, (oddPrime_prime i).prime.dvd_finsetProd_iff]
  refine ⟨fun ⟨k, hk, hdiv⟩ ↦ ?_, fun hit ↦ ⟨i, Finset.mem_Icc.mpr ⟨hi, hit⟩, dvd_rfl⟩⟩
  have hkIcc := Finset.mem_Icc.mp hk
  have heq := (Nat.prime_dvd_prime_iff_eq (oddPrime_prime i) (oddPrime_prime k)).mp hdiv
  have hik : i = k := strictMonoOn_oddPrime.injOn hi hkIcc.1 heq
  omega

/-- Divisibility monotonicity: $s \le t \implies d_s \mid d_t$. -/
theorem dvd_oddPrimorial_of_le {s t : ℕ} (hst : s ≤ t) :
    oddPrimorial s ∣ oddPrimorial t := by
  rw [oddPrimorial_def, oddPrimorial_def]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.Icc_subset_Icc_right hst)

/-- Order monotonicity: $s \le t \implies d_s \le d_t$. -/
theorem oddPrimorial_mono {s t : ℕ} (hst : s ≤ t) : oddPrimorial s ≤ oddPrimorial t :=
  Nat.le_of_dvd (oddPrimorial_pos t) (dvd_oddPrimorial_of_le hst)

/-- For $t \ge 1$, inserting $2$ into the image of `{1, ..., t}` under `oddPrime` yields the full
prime set `Nat.primesLE (oddPrime t)`. -/
theorem insert_two_image_oddPrime_Icc {t : ℕ} (ht : 1 ≤ t) :
    insert 2 ((Finset.Icc 1 t).image oddPrime) = Nat.primesLE (oddPrime t) := by
  ext p
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_Icc, Nat.mem_primesLE]
  constructor
  · rintro (rfl | ⟨i, ⟨hi1, hit⟩, rfl⟩)
    · exact ⟨(two_lt_oddPrime t).le, Nat.prime_two⟩
    · exact ⟨(oddPrime_le_oddPrime_iff hi1 ht).mpr hit, oddPrime_prime i⟩
  · rintro ⟨hle, hp⟩
    rcases eq_or_ne p 2 with rfl | hp2
    · exact Or.inl rfl
    · right
      obtain ⟨k, -, rfl⟩ := Nat.exists_lt_card_nth_eq hp
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ hp2 (h0 ▸ Nat.nth_prime_zero_eq_two)
      rw [← oddPrime_eq_nth_prime hk1] at hle ⊢
      exact ⟨k, ⟨hk1, (oddPrime_le_oddPrime_iff hk1 ht).mp hle⟩, rfl⟩

/-- For $t \ge 1$, multiplying the odd primorial $d_t$ by $2$ recovers the full primorial
`(oddPrime t)#` of all primes $p \le p_t$. -/
theorem two_mul_oddPrimorial_eq_primorial {t : ℕ} (ht : 1 ≤ t) :
    2 * oddPrimorial t = primorial (oddPrime t) := by
  have hnot2 : 2 ∉ (Finset.Icc 1 t).image oddPrime := by
    simp only [Finset.mem_image, not_exists, not_and]; exact fun i _ ↦ (two_lt_oddPrime i).ne'
  have hinj : Set.InjOn oddPrime (Finset.Icc 1 t : Set ℕ) :=
    strictMonoOn_oddPrime.injOn.mono fun i hi ↦ (Finset.mem_Icc.mp hi).1
  rw [primorial_eq_prod_primesLE, ← insert_two_image_oddPrime_Icc ht,
    Finset.prod_insert hnot2, Finset.prod_image hinj, oddPrimorial_def]

end OddPrimesAndPrimorial

section DingSetsAndTower

/-- `dingTower` is strictly increasing on $\mathbb{N}$. -/
theorem strictMono_dingTower : StrictMono dingTower := fun a b hab ↦ by
  rw [dingTower_def, dingTower_def]
  exact Nat.pow_lt_pow_right one_lt_two
    (Nat.pow_lt_pow_right one_lt_two (Nat.pow_lt_pow_left hab (by decide)))

/-- For every $t \in \mathbb{N}$, $2 \le \mathrm{dingTower}(t)$. -/
theorem two_le_dingTower (t : ℕ) : 2 ≤ dingTower t :=
  dingTower_zero ▸ strictMono_dingTower.monotone (Nat.zero_le t)

/-- For $t \ge 1$, $4 \le \mathrm{dingTower}(t)$. -/
theorem four_le_dingTower {t : ℕ} (ht : 1 ≤ t) : 4 ≤ dingTower t :=
  dingTower_one ▸ strictMono_dingTower.monotone ht

/-- Real cast formula `(dingTower t : ℝ) = (2 : ℝ) ^ (2 ^ (t ^ 2))`. -/
theorem cast_dingTower (t : ℕ) : (dingTower t : ℝ) = (2 : ℝ) ^ (2 ^ (t ^ 2)) := by
  rw [dingTower_def, Nat.cast_pow, Nat.cast_ofNat]

/-- Explicit formula for `dingBlock t` when $t \ge 1$. -/
theorem dingBlock_of_one_le {t : ℕ} (ht : 1 ≤ t) :
    dingBlock t = {n : ℕ | oddPrimorial t ∣ n} ∩ Set.Ico (dingTower t) (dingTower (t + 1)) := by
  rw [dingBlock_def, ite_eq_right (by omega)]

/-- Every block `dingBlock t` consists of positive integers. -/
theorem dingBlock_subset_Ici_one (t : ℕ) : dingBlock t ⊆ Set.Ici 1 := fun _ hn ↦ by
  have h4 := four_le_dingTower (mem_dingBlock_iff.mp hn).1
  have hle := (mem_dingBlock_iff.mp hn).2.2.1
  exact Set.mem_Ici.mpr (by omega)

private lemma disjoint_dingBlock_of_lt {s t : ℕ} (hst : s < t) :
    Disjoint (dingBlock s) (dingBlock t) := by
  rw [Set.disjoint_left]
  intro n hns hnt
  rw [mem_dingBlock_iff] at hns hnt
  have hle : dingTower (s + 1) ≤ dingTower t := strictMono_dingTower.monotone hst
  omega

/-- The blocks `dingBlock t` ($t \in \mathbb{N}$) are pairwise disjoint. -/
theorem pairwiseDisjoint_dingBlock : (Set.univ : Set ℕ).PairwiseDisjoint dingBlock :=
  fun _ _ _ _ hne ↦ (lt_or_gt_of_ne hne).elim disjoint_dingBlock_of_lt
    fun hts ↦ (disjoint_dingBlock_of_lt hts).symm

/-- `dingSetB` is contained in the positive integers `[1, ∞)`. -/
theorem dingSetB_subset_Ici_one : dingSetB ⊆ Set.Ici 1 := fun _ hn ↦ by
  obtain ⟨t, _, hnt⟩ := mem_dingSetB_iff.mp hn
  exact dingBlock_subset_Ici_one t hnt

/-- Concrete witness $6 \in \mathscr{B}_1$: $d_1 = 3 \mid 6$ and $4 \le 6 < 65536$. -/
theorem six_mem_dingBlock_one : 6 ∈ dingBlock 1 := by
  rw [mem_dingBlock_iff]; refine ⟨le_rfl, ?_, ?_, ?_⟩ <;> norm_num

/-- `dingSetB` is nonempty (witnessed by $6 \in \mathscr{B}_1$). -/
theorem dingSetB_nonempty : dingSetB.Nonempty :=
  ⟨6, mem_dingSetB_iff.mpr ⟨1, le_rfl, six_mem_dingBlock_one⟩⟩

/-- `dingSetA` is contained in `Set.Ici 1`. -/
theorem dingSetA_subset_Ici_one : dingSetA ⊆ Set.Ici 1 := by
  rw [dingSetA_def]

end DingSetsAndTower

section DingIndexAndBounds

/-- For every $x \in \mathbb{R}$, there exists $k \in \mathbb{N}$ with
$x < \mathrm{dingTower}(k)$. -/
theorem exists_dingTower_gt (x : ℝ) : ∃ k : ℕ, x < (dingTower k : ℝ) := by
  refine ⟨⌊max x 0⌋₊ + 1, ?_⟩
  have hlt : x < ((⌊max x 0⌋₊ + 1 : ℕ) : ℝ) := by
    calc x ≤ max x 0 := le_max_left x 0
      _ < (⌊max x 0⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      _ = ((⌊max x 0⌋₊ + 1 : ℕ) : ℝ) := by push_cast; ring
  exact hlt.trans_le (Nat.cast_le.mpr (strictMono_dingTower.id_le _))

private lemma bddAbove_dingIndex_set (x : ℝ) :
    BddAbove {j : ℕ | 1 ≤ j ∧ (dingTower j : ℝ) ≤ x} := by
  refine ⟨⌊x⌋₊, fun j hj ↦ ?_⟩
  have hx0 : 0 ≤ x := (Nat.cast_nonneg (dingTower j)).trans hj.2
  exact (Nat.le_floor_iff hx0).mpr ((Nat.cast_le.mpr (strictMono_dingTower.id_le j)).trans hj.2)

/-- For $x < 4$, no positive integer $j \ge 1$ satisfies $2^{2^{j^2}} \le x$, so
`dingIndex x = 0`. -/
theorem dingIndex_of_lt_four {x : ℝ} (hx : x < 4) : dingIndex x = 0 := by
  have hempty : {j : ℕ | 1 ≤ j ∧ (dingTower j : ℝ) ≤ x} = ∅ := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hj1 hjle
    have h4 : (4 : ℝ) ≤ (dingTower j : ℝ) := Nat.cast_le.mpr (four_le_dingTower hj1)
    linarith
  rw [dingIndex_def, hempty, csSup_empty]
  rfl

/-- For $x \ge 4$, `1 ≤ dingIndex x`. -/
theorem one_le_dingIndex {x : ℝ} (hx : 4 ≤ x) : 1 ≤ dingIndex x := by
  rw [dingIndex_def]
  exact le_csSup (bddAbove_dingIndex_set x) (by simp [hx])

/-- Lower tower bracketing bound: for $x \ge 4$, `(dingTower (dingIndex x) : ℝ) ≤ x`. -/
theorem dingTower_dingIndex_le {x : ℝ} (hx : 4 ≤ x) : (dingTower (dingIndex x) : ℝ) ≤ x := by
  rw [dingIndex_def]
  exact (Nat.sSup_mem ⟨1, by simp [hx]⟩ (bddAbove_dingIndex_set x)).2

/-- Upper tower bracketing bound: for every $x \in \mathbb{R}$,
`x < (dingTower (dingIndex x + 1) : ℝ)`. -/
theorem lt_dingTower_dingIndex_add_one (x : ℝ) : x < (dingTower (dingIndex x + 1) : ℝ) := by
  by_contra! hle
  have hsup : dingIndex x + 1 ≤ dingIndex x := by
    rw [dingIndex_def] at hle ⊢
    exact le_csSup (bddAbove_dingIndex_set x) ⟨by omega, hle⟩
  omega

/-- Combined bracketing specification for `dingIndex` when $x \ge 4$:
$1 \le j(x)$ and $2^{2^{j(x)^2}} \le x < 2^{2^{(j(x)+1)^2}}$. -/
theorem dingIndex_spec {x : ℝ} (hx : 4 ≤ x) :
    1 ≤ dingIndex x ∧
      (dingTower (dingIndex x) : ℝ) ≤ x ∧
      x < (dingTower (dingIndex x + 1) : ℝ) :=
  ⟨one_le_dingIndex hx, dingTower_dingIndex_le hx, lt_dingTower_dingIndex_add_one x⟩

/-- Uniqueness characterization of `dingIndex`: for $j \ge 1$, `dingIndex x = j` holds if and only
if `dingTower j ≤ x < dingTower (j + 1)`. -/
theorem dingIndex_eq_iff {x : ℝ} {j : ℕ} (hj : 1 ≤ j) :
    dingIndex x = j ↔ (dingTower j : ℝ) ≤ x ∧ x < (dingTower (j + 1) : ℝ) := by
  constructor
  · rintro rfl
    have hx : 4 ≤ x := by by_contra! hlt; have h0 := dingIndex_of_lt_four hlt; omega
    exact ⟨dingTower_dingIndex_le hx, lt_dingTower_dingIndex_add_one x⟩
  · rintro ⟨hle, hlt⟩
    have h4 : (4 : ℝ) ≤ x := (Nat.cast_le.mpr (four_le_dingTower hj)).trans hle
    have h1 : dingIndex x < j + 1 := strictMono_dingTower.lt_iff_lt.mp
      (Nat.cast_lt.mp ((dingTower_dingIndex_le h4).trans_lt hlt))
    have h2 : j < dingIndex x + 1 := strictMono_dingTower.lt_iff_lt.mp
      (Nat.cast_lt.mp (hle.trans_lt (lt_dingTower_dingIndex_add_one x)))
    omega

/-- At `dingTower j` ($j \ge 1$), `dingIndex (dingTower j) = j`. -/
@[simp, grind =]
theorem dingIndex_dingTower {j : ℕ} (hj : 1 ≤ j) : dingIndex (dingTower j : ℝ) = j :=
  (dingIndex_eq_iff hj).mpr ⟨le_rfl, Nat.cast_lt.mpr (strictMono_dingTower (Nat.lt_succ_self j))⟩

/-- `dingIndex` is monotone on $\mathbb{R}$. -/
theorem monotone_dingIndex : Monotone dingIndex := by
  intro x y hxy
  rcases lt_or_ge x 4 with hx | hx
  · rw [dingIndex_of_lt_four hx]; exact Nat.zero_le _
  · have hlt : (dingTower (dingIndex x) : ℝ) < (dingTower (dingIndex y + 1) : ℝ) :=
      ((dingTower_dingIndex_le hx).trans hxy).trans_lt (lt_dingTower_dingIndex_add_one y)
    have hidx : dingIndex x < dingIndex y + 1 :=
      strictMono_dingTower.lt_iff_lt.mp (Nat.cast_lt.mp hlt)
    omega

/-- `dingIndex x` tends to $+\infty$ as $x \to +\infty$. -/
theorem tendsto_dingIndex_atTop : Filter.Tendsto dingIndex Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨(dingTower (max b 1) : ℝ), fun _ hx ↦
    (le_max_left b 1).trans ((dingIndex_dingTower (le_max_right b 1)).symm ▸
      monotone_dingIndex hx)⟩

private lemma log_dingTower_eq (t : ℕ) :
    Real.log (dingTower t : ℝ) = (2 : ℝ) ^ (t ^ 2) * Real.log 2 := by
  rw [cast_dingTower, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat]

private lemma log_log_dingTower_eq (t : ℕ) :
    Real.log (Real.log (dingTower t : ℝ)) =
      ((t : ℝ) ^ 2) * Real.log 2 + Real.log (Real.log 2) := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (t ^ 2) := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [log_dingTower_eq, Real.log_mul hpow_pos.ne' hlog2_pos.ne', Real.log_pow, Nat.cast_pow]

/-- Upper iterated-logarithm bound on `dingIndex`: for every $x \ge 4$,
$j(x) \le 2 (\sqrt{\log 2})^{-1} \sqrt{\log \log x}$. -/
theorem dingIndex_le_two_inv_sqrt_log_two_mul_sqrt_log_log {x : ℝ} (hx : 4 ≤ x) :
    (dingIndex x : ℝ) ≤
      2 * (Real.sqrt (Real.log 2))⁻¹ * Real.sqrt (Real.log (Real.log x)) := by
  let j : ℕ := dingIndex x
  have hj1 : 1 ≤ j := one_le_dingIndex hx
  have hj_real : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj1
  have hlog2_gt : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hexp1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum; exact hsum
  have hexp_neg1 : Real.exp (-1) < (Real.log 2) ^ 2 := by
    rw [Real.exp_neg]
    have hinv : (Real.exp 1)⁻¹ ≤ 2 / 5 :=
      (inv_le_comm₀ (Real.exp_pos 1) (by norm_num)).mpr (by linarith)
    nlinarith
  have hlog_log2_gt : -(1 / 2 : ℝ) < Real.log (Real.log 2) := by
    have hlt := Real.log_lt_log (Real.exp_pos (-1)) hexp_neg1
    rw [Real.log_exp, Real.log_pow] at hlt
    push_cast at hlt; linarith
  have htower_le : (dingTower j : ℝ) ≤ x := dingTower_dingIndex_le hx
  have htower_pos : (0 : ℝ) < (dingTower j : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) (two_le_dingTower j))
  have hlog_tower_pos : 1 < Real.log (dingTower j : ℝ) := by
    rw [log_dingTower_eq]
    have hpow_ge : (2 : ℝ) ≤ (2 : ℝ) ^ (j ^ 2) := by
      have hj2 : 1 ≤ j ^ 2 := by nlinarith
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hj2
    nlinarith
  have hll_le : ((j : ℝ) ^ 2) * Real.log 2 + Real.log (Real.log 2) ≤ Real.log (Real.log x) := by
    rw [← log_log_dingTower_eq]
    exact Real.log_le_log (by linarith) (Real.log_le_log htower_pos htower_le)
  have hsq_le : ((j : ℝ) ^ 2) * Real.log 2 ≤ 4 * Real.log (Real.log x) := by
    have hj2_ge : (1 : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hdiv_le : (j : ℝ) ^ 2 ≤ 4 * (Real.log 2)⁻¹ * Real.log (Real.log x) := by
    rw [← le_div_iff₀ hlog2_pos] at hsq_le
    linarith [show 4 * Real.log (Real.log x) / Real.log 2 =
      4 * (Real.log 2)⁻¹ * Real.log (Real.log x) by ring]
  have hll_nonneg : 0 ≤ Real.log (Real.log x) := by
    have h0 : 0 ≤ ((j : ℝ) ^ 2) * Real.log 2 / 4 := by positivity
    linarith
  have hrhs_nonneg : 0 ≤ 2 * (Real.sqrt (Real.log 2))⁻¹ * Real.sqrt (Real.log (Real.log x)) := by
    positivity
  rw [← Real.sqrt_sq (Nat.cast_nonneg j), ← Real.sqrt_sq hrhs_nonneg]
  refine Real.sqrt_le_sqrt (hdiv_le.trans_eq ?_)
  calc 4 * (Real.log 2)⁻¹ * Real.log (Real.log x)
      = 4 * (Real.sqrt (Real.log 2) ^ 2)⁻¹ * (Real.sqrt (Real.log (Real.log x)) ^ 2) := by
        rw [Real.sq_sqrt hlog2_pos.le, Real.sq_sqrt hll_nonneg]
    _ = (2 * (Real.sqrt (Real.log 2))⁻¹ * Real.sqrt (Real.log (Real.log x))) ^ 2 := by ring

/-- Strict lower iterated-logarithm bound on `dingIndex`: whenever $5 \le j(x)$,
$\sqrt{\log \log x} < j(x)$. -/
theorem sqrt_log_log_lt_dingIndex {x : ℝ} (hj : 5 ≤ dingIndex x) :
    Real.sqrt (Real.log (Real.log x)) < (dingIndex x : ℝ) := by
  let j : ℕ := dingIndex x
  have hx4 : 4 ≤ x := by by_contra! hlt; have h0 := dingIndex_of_lt_four hlt; omega
  have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog2_pos : 0 < Real.log 2 := Real.log_two_gt_d9.trans' (by norm_num)
  have hlog_log2_nonpos : Real.log (Real.log 2) ≤ 0 := Real.log_nonpos hlog2_pos.le (by linarith)
  have hlog4_gt : 1 < Real.log x := by
    have h4 : Real.log 4 ≤ Real.log x := Real.log_le_log (by norm_num) hx4
    have h4eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hll_lt : Real.log (Real.log x) <
      (((j + 1 : ℕ) : ℝ) ^ 2) * Real.log 2 + Real.log (Real.log 2) := by
    rw [← log_log_dingTower_eq (j + 1)]
    exact Real.log_lt_log (by linarith) (Real.log_lt_log (by linarith)
      (lt_dingTower_dingIndex_add_one x))
  have hj_real : (5 : ℝ) ≤ (j : ℝ) := Nat.ofNat_le_cast.mpr hj
  have hsq_lt : Real.log (Real.log x) < (j : ℝ) ^ 2 := by
    push_cast at hll_lt
    have h25 : (((j : ℝ) + 1) ^ 2) * (25 / 36 : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
    have h25_lt : Real.log 2 < 25 / 36 := by linarith
    have hpos_j1 : 0 < ((j : ℝ) + 1) ^ 2 := by positivity
    nlinarith
  exact (Real.sqrt_lt' (by linarith)).mpr hsq_lt

/-- Asymptotic two-sided iterated-logarithm bounds for `dingIndex`: for all sufficiently large $x$,
$\sqrt{\log \log x} < j(x) \le 2 (\sqrt{\log 2})^{-1} \sqrt{\log \log x}$. -/
theorem eventually_dingIndex_bounds :
    ∀ᶠ x : ℝ in Filter.atTop,
      Real.sqrt (Real.log (Real.log x)) < (dingIndex x : ℝ) ∧
        (dingIndex x : ℝ) ≤
          2 * (Real.sqrt (Real.log 2))⁻¹ * Real.sqrt (Real.log (Real.log x)) := by
  filter_upwards [tendsto_dingIndex_atTop.eventually (Filter.eventually_ge_atTop 5),
    Filter.eventually_ge_atTop (4 : ℝ)] with x hj hx4
  exact ⟨sqrt_log_log_lt_dingIndex hj, dingIndex_le_two_inv_sqrt_log_two_mul_sqrt_log_log hx4⟩

/-- For $j \ge 2$, the previous tower endpoint satisfies
$\mathrm{dingTower}(j - 1)^2 < \mathrm{dingTower}(j)$. -/
theorem dingTower_sub_one_sq_lt {j : ℕ} (hj : 2 ≤ j) :
    dingTower (j - 1) ^ 2 < dingTower j := by
  rw [dingTower_def, dingTower_def, ← pow_mul, ← pow_succ]
  refine Nat.pow_lt_pow_right one_lt_two (Nat.pow_lt_pow_right one_lt_two ?_)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hk : 2 + k - 1 = k + 1 := by omega
  rw [hk]; nlinarith

/-- Characterization of $2 \le j(x)$ as $x \ge 65536$. -/
theorem two_le_dingIndex_iff {x : ℝ} : 2 ≤ dingIndex x ↔ 65536 ≤ x := by
  constructor
  · intro hj
    have hx4 : 4 ≤ x := by by_contra! hlt; have h0 := dingIndex_of_lt_four hlt; omega
    have h65536 : (65536 : ℝ) ≤ (dingTower (dingIndex x) : ℝ) := by
      rw [← Nat.cast_ofNat, ← dingTower_two]
      exact Nat.cast_le.mpr (strictMono_dingTower.monotone hj)
    exact h65536.trans (dingTower_dingIndex_le hx4)
  · intro hx
    rw [show (65536 : ℝ) = (dingTower 2 : ℝ) by norm_num] at hx
    exact (dingIndex_dingTower (by decide : 1 ≤ 2)).symm ▸ monotone_dingIndex hx

/-- Square-root bound on the preceding tower endpoint: for every $x \ge 65536$,
$2^{2^{(j(x)-1)^2}} < \sqrt{x}$. -/
theorem dingTower_dingIndex_sub_one_lt_sqrt {x : ℝ} (hx : 65536 ≤ x) :
    (dingTower (dingIndex x - 1) : ℝ) < Real.sqrt x := by
  have hj2 : 2 ≤ dingIndex x := two_le_dingIndex_iff.mpr hx
  have hsq_lt : ((dingTower (dingIndex x - 1) : ℝ)) ^ 2 < x :=
    (by exact_mod_cast dingTower_sub_one_sq_lt hj2 :
      ((dingTower (dingIndex x - 1) : ℝ)) ^ 2 < (dingTower (dingIndex x) : ℝ)).trans_le
      (dingTower_dingIndex_le (by linarith))
  exact Real.lt_sqrt_of_sq_lt hsq_lt

end DingIndexAndBounds

end Papers.arxiv_2205_08511
