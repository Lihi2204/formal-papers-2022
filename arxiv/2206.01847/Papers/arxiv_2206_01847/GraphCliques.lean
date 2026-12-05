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

public import PaperLib.Combinatorics.SimpleGraph.CliqueGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.NumberTheory.PrimeCounting
public import Papers.arxiv_2206_01847.Basic

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Maximal Cliques and Clique Numbers of $G_n$ (Section 4, Part 2)

Formalizes Theorems 4.3 and 4.4 and Corollary 4.5 of Tapanyo, Tongpikul, and Kaewpradit
(`arXiv:2206.01847`) under standard Lean axioms, together with the counterexample at $pq = 10$
and sharp repair for Theorem 4.3.

## Main declarations

* `primesBelowExcluding`, `oddPrimesBelowExcluding`: prime finsets below $n$ excluding $p$ (and
  $q$), defined over Mathlib's `Nat.primesBelow`.
* `cliqueNum_gcdGraph_ten`, `gcdGraph_ten_maximalClique_counterexample`,
  `not_theorem_4_3_maximalClique_formula`, `exists_maximalClique_gcdGraph_prime_mul_prime`,
  `le_cliqueNum_gcdGraph_prime_mul_prime`: counterexample at $p = 2, q = 5$
  ($\omega(G_{10}) = 6 < 7$, with no maximal clique of order $7$), universal Case-1 refutation,
  and repaired maximal clique in $G_{pq}$ of order $m + 4$ for all primes $p < q$ (Theorem 4.3).
* `maximalClique_gcdGraph_two`, `exists_maximalClique_gcdGraph_prime_pow`,
  `exists_maximalClique_gcdGraph_prime_pow_of_ne`, `le_cliqueNum_gcdGraph_prime_pow`: maximal
  clique of order $k + 1 = 2$ in $G_2 = K_2$ and maximal clique of order $m + k$ in $G_{p^k}$
  for $p^k \ge 3$ (Theorem 4.4).
* `exists_clique_gcdGraph`, `exists_clique_gcdGraph_of_two_le`, `le_cliqueNum_gcdGraph`,
  `le_cliqueNum_gcdGraph_primeCounting'`: clique of order $m + 1$ and lower bound
  $\omega(G_n) \ge \pi'(n) + 1$ for all $n \ge 1$ (Corollary 4.5).
* `figure_four_maximal_cliques`: verification of the maximal cliques $K_4 \subseteq G_7$ and
  $K_5 \subseteq G_6$ depicted in Figure 4.
-/

public section

abbrev SimpleGraph.IsMaximalClique {V : Type*} (G : SimpleGraph V) (q : Finset V) :
    Prop :=
  PaperLib.SimpleGraph.IsMaximalClique G q

namespace Papers.arxiv_2206_01847

open SimpleGraph

/-! ### 1. Prime Finsets Below $n$ -/

/-- The finset of primes strictly less than $n$ other than $p$, built on `Nat.primesBelow`. -/
@[expose] def primesBelowExcluding (n p : ℕ) : Finset ℕ :=
  n.primesBelow.erase p

/-- Definitional expansion of `primesBelowExcluding`. -/
theorem primesBelowExcluding_def (n p : ℕ) :
    primesBelowExcluding n p = n.primesBelow.erase p := rfl

@[simp, grind =]
theorem mem_primesBelowExcluding_iff {n p r : ℕ} :
    r ∈ primesBelowExcluding n p ↔ r < n ∧ r.Prime ∧ r ≠ p := by
  simp [primesBelowExcluding, Nat.mem_primesBelow]
  tauto

/-- The finset of primes strictly less than $n$ other than $p$ and $q$, built on
`Nat.primesBelow`. -/
@[expose] def oddPrimesBelowExcluding (n p q : ℕ) : Finset ℕ :=
  (n.primesBelow.erase p).erase q

/-- Definitional expansion of `oddPrimesBelowExcluding`. -/
theorem oddPrimesBelowExcluding_def (n p q : ℕ) :
    oddPrimesBelowExcluding n p q = (n.primesBelow.erase p).erase q := rfl

@[simp, grind =]
theorem mem_oddPrimesBelowExcluding_iff {n p q r : ℕ} :
    r ∈ oddPrimesBelowExcluding n p q ↔ r < n ∧ r.Prime ∧ r ≠ p ∧ r ≠ q := by
  simp [oddPrimesBelowExcluding, Nat.mem_primesBelow]
  tauto

/-! ### 2. Maximal Cliques in $G_{pq}$, $G_{p^k}$, and $G_n$ (Theorems 4.3–4.4, Corollary 4.5) -/

private lemma gcdGraph_adj_of_natCast {n a b : ℕ} (ha : a < n) (hb : b < n)
    (hne : a ≠ b) (hdvd : Nat.gcd a b ∣ n) :
    (gcdGraph n).Adj ((a : ℕ) : ZMod n) ((b : ℕ) : ZMod n) := by
  rw [gcdGraph_adj, ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb]
  refine ⟨fun h ↦ hne ?_, hdvd⟩
  have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv

private lemma natCast_injOn_lt (n : ℕ) :
    Set.InjOn (fun a : ℕ ↦ ((a : ℕ) : ZMod n)) {a | a < n} := by
  intro a ha b hb h
  have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv

private lemma exists_prime_pow_of_forall_prime_dvd_eq {p : ℕ} (hp : p.Prime) :
    ∀ c : ℕ, 0 < c → (∀ r : ℕ, r.Prime → r ∣ c → r = p) → ∃ j : ℕ, c = p ^ j
  | 0, hc, _ => by omega
  | 1, _, _ => ⟨0, by simp⟩
  | c + 2, _, hall => by
    obtain ⟨r, hpr, hrdvd⟩ := Nat.exists_prime_and_dvd (by omega : c + 2 ≠ 1)
    have hrp : r = p := hall r hpr hrdvd
    subst r
    obtain ⟨d, hd⟩ := hrdvd
    have hd_pos : 0 < d := by
      rcases Nat.eq_zero_or_pos d with rfl | hdp
      · simp at hd
      · exact hdp
    have hd_lt : d < c + 2 := by
      have hp2 := hp.two_le
      nlinarith
    obtain ⟨j, rfl⟩ := exists_prime_pow_of_forall_prime_dvd_eq hp d hd_pos
      (fun q hqp hqd ↦ hall q hqp (dvd_trans hqd ⟨p, by rw [hd, Nat.mul_comm]⟩))
    exact ⟨j + 1, by rw [hd, pow_succ']⟩
termination_by c => c

private lemma isMaximalClique_of_forall_insert {V : Type*}
    {G : SimpleGraph V} {C : Finset V} (hne : C.Nonempty) (hclq : G.IsClique C)
    (hmax : ∀ x ∉ C, ¬ G.IsClique (insert x C)) : G.IsMaximalClique C := by
  refine PaperLib.SimpleGraph.IsMaximalClique.iff.mpr ⟨hne, hclq, fun s hs hCs ↦ ?_⟩
  by_contra hne_eq
  obtain ⟨x, hxs, hxC⟩ :=
    Finset.not_subset.mp fun hsub ↦ hne_eq (Finset.Subset.antisymm hsub hCs)
  exact hmax x hxC (hs.subset (Set.insert_subset_iff.mpr ⟨hxs, Finset.coe_subset.mpr hCs⟩))

private lemma clique_gcdGraph_ten_witness :
    (gcdGraph 10).IsClique ({1, 2, 3, 4, 5, 7} : Finset (ZMod 10)) := by
  decide

private def adj10Bool (a b : Fin 10) : Bool :=
  decide (Nat.gcd a.1 b.1 ∣ 10)

private def isClique7Bool (l : List (Fin 10)) : Bool :=
  l.all fun a ↦ l.all fun b ↦ a == b || adj10Bool a b

private def checkNo7Clique10 : Bool :=
  (List.finRange 10).all fun a₀ ↦ (List.finRange 10).all fun a₁ ↦ !(a₀ < a₁) ||
  (List.finRange 10).all fun a₂ ↦ !(a₁ < a₂) || (List.finRange 10).all fun a₃ ↦ !(a₂ < a₃) ||
  (List.finRange 10).all fun a₄ ↦ !(a₃ < a₄) || (List.finRange 10).all fun a₅ ↦ !(a₄ < a₅) ||
  (List.finRange 10).all fun a₆ ↦ !(a₅ < a₆) || !isClique7Bool [a₀, a₁, a₂, a₃, a₄, a₅, a₆]

private lemma checkNo7Clique10_eq_true : checkNo7Clique10 = true := by
  decide

private lemma cliqueFree_seven_gcdGraph_ten :
    (gcdGraph 10).CliqueFree 7 := by
  intro s hs
  let s' : Finset (Fin 10) := Finset.univ.filter fun x : Fin 10 ↦ ((x.1 : ℕ) : ZMod 10) ∈ s
  have hs'_card : s'.card = 7 := by
    rw [← hs.2]
    refine Finset.card_bij (fun (x : Fin 10) _ ↦ ((x.1 : ℕ) : ZMod 10))
      (fun x hx ↦ (Finset.mem_filter.mp hx).2) ?_ ?_
    · intro a _ b _ hab
      have hv := congrArg ZMod.val hab
      rw [ZMod.val_natCast_of_lt a.2, ZMod.val_natCast_of_lt b.2] at hv
      exact Fin.ext hv
    · intro y hy
      exact ⟨⟨y.val, ZMod.val_lt y⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hy⟩,
        by simp⟩
  let l : List (Fin 10) := s'.sort (· ≤ ·)
  have hl_len : l.length = 7 := (s'.length_sort (· ≤ ·)).trans hs'_card
  have hl_sorted : l.Pairwise (· < ·) :=
    ((s'.pairwise_sort (· ≤ ·)).and (s'.sort_nodup (· ≤ ·))).imp fun h ↦ lt_of_le_of_ne h.1 h.2
  have hl_mem : ∀ x ∈ l, ((x.1 : ℕ) : ZMod 10) ∈ s := fun x hx ↦
    (Finset.mem_filter.mp ((s'.mem_sort (· ≤ ·)).mp hx)).2
  rcases l with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | ⟨a₄, _ | ⟨a₅, _ | ⟨a₆, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hl_len
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true] at hl_sorted
  have hclq_bool : isClique7Bool [a₀, a₁, a₂, a₃, a₄, a₅, a₆] = true := by
    rw [isClique7Bool, List.all_eq_true]
    intro a ha
    rw [List.all_eq_true]
    intro b hb
    by_cases hab : a = b
    · simp [hab]
    · simp only [Bool.or_eq_true, beq_iff_eq, adj10Bool, decide_eq_true_eq]
      right
      have hne : ((a.1 : ℕ) : ZMod 10) ≠ ((b.1 : ℕ) : ZMod 10) := by
        intro heq
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt a.2, ZMod.val_natCast_of_lt b.2] at hv
        exact hab (Fin.ext hv)
      have hadj := hs.1 (Finset.mem_coe.mpr (hl_mem a ha)) (Finset.mem_coe.mpr (hl_mem b hb)) hne
      rw [gcdGraph_adj, ZMod.val_natCast_of_lt a.2, ZMod.val_natCast_of_lt b.2] at hadj
      exact hadj.2
  have h := checkNo7Clique10_eq_true
  unfold checkNo7Clique10 at h
  simp only [List.all_eq_true, List.mem_finRange, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  have h1 := ((h a₀ trivial a₁ trivial).resolve_left (not_not.mpr hl_sorted.1.1))
  have h2 := ((h1 a₂ trivial).resolve_left (not_not.mpr hl_sorted.2.1.1))
  have h3 := ((h2 a₃ trivial).resolve_left (not_not.mpr hl_sorted.2.2.1.1))
  have h4 := ((h3 a₄ trivial).resolve_left (not_not.mpr hl_sorted.2.2.2.1.1))
  have h5 := ((h4 a₅ trivial).resolve_left (not_not.mpr hl_sorted.2.2.2.2.1.1))
  have h6 := ((h5 a₆ trivial).resolve_left (not_not.mpr hl_sorted.2.2.2.2.2.1))
  exact absurd hclq_bool (Bool.eq_false_iff.mp h6)

/-- The clique number of $G_{10}$ is $\omega(G_{10}) = 6$, realized by $\{1, 2, 3, 4, 5, 7\}$. -/
theorem cliqueNum_gcdGraph_ten :
    (gcdGraph 10).cliqueNum = 6 := by
  apply le_antisymm
  · by_contra hgt
    have h7 : 7 ≤ (gcdGraph 10).cliqueNum := by omega
    obtain ⟨s, hs⟩ := SimpleGraph.exists_isNClique_cliqueNum (G := gcdGraph 10)
    rw [← hs.2] at h7
    obtain ⟨t, hts, ht7⟩ := Finset.exists_subset_card_eq h7
    exact cliqueFree_seven_gcdGraph_ten t ⟨hs.1.subset hts, ht7⟩
  · have hcard : ({1, 2, 3, 4, 5, 7} : Finset (ZMod 10)).card = 6 := by decide
    simpa [hcard] using clique_gcdGraph_ten_witness.card_le_cliqueNum

/-- Counterexample at $p = 2, q = 5$ ($pq = 10$) to the formula $m + k + 2$ in Theorem 4.3:
here $m = |\{3, 7\}| = 2$ and $k = 3$ is the largest exponent with $2^k < 10$, giving
$m + k + 2 = 7$, whereas $\omega(G_{10}) = 6$ (and $G_{10}$ has no maximal clique of order $7$)
because $\gcd(4, 8) = 4 \nmid 10$. -/
theorem gcdGraph_ten_maximalClique_counterexample :
    (oddPrimesBelowExcluding (2 * 5) 2 5).card = 2 ∧
      2 ^ 3 < 2 * 5 ∧ ¬ (2 ^ 4 < 2 * 5) ∧
      (gcdGraph (2 * 5)).cliqueNum = 6 ∧
      (gcdGraph (2 * 5)).cliqueNum < (oddPrimesBelowExcluding (2 * 5) 2 5).card + 3 + 2 ∧
      ¬ ∃ C : Finset (ZMod (2 * 5)),
        (gcdGraph (2 * 5)).IsMaximalClique C ∧
          C.card = (oddPrimesBelowExcluding (2 * 5) 2 5).card + 3 + 2 := by
  have hm : (oddPrimesBelowExcluding (2 * 5) 2 5).card = 2 := by decide
  have hcn : (gcdGraph (2 * 5)).cliqueNum = 6 := cliqueNum_gcdGraph_ten
  refine ⟨hm, by decide, by decide, hcn, ?_, ?_⟩
  · rw [hcn, hm]
    omega
  · rintro ⟨C, hmax, hcard⟩
    have hle : C.card ≤ (gcdGraph (2 * 5)).cliqueNum :=
      (PaperLib.SimpleGraph.IsMaximalClique.isClique hmax).card_le_cliqueNum
    rw [hcn] at hle
    rw [hm] at hcard
    omega

/-- Universal refutation of the formula $m + k + 2$ in Theorem 4.3 (`main.tex:585-587`),
witnessed at $p = 2, q = 5$ ($m = 2$, $k = 3$). -/
theorem not_theorem_4_3_maximalClique_formula :
    ¬ ∀ p q m k : ℕ, p.Prime → q.Prime → p < q →
      m = (oddPrimesBelowExcluding (p * q) p q).card →
      1 ≤ k → p ^ k < p * q → ¬ p ^ (k + 1) < p * q →
      ∃ C : Finset (ZMod (p * q)),
        (gcdGraph (p * q)).IsMaximalClique C ∧ C.card = m + k + 2 := by
  intro hall
  obtain ⟨hm, hk3, hk4, _, _, hno⟩ := gcdGraph_ten_maximalClique_counterexample
  exact hno (hall 2 5 ((oddPrimesBelowExcluding (2 * 5) 2 5).card) 3
    Nat.prime_two (by decide) (by decide) rfl (by decide) hk3 hk4)

/-- Repaired Theorem 4.3: for any primes $p < q$, $G_{pq}$ has a maximal clique of cardinality
$m + 4$, namely $\{1, p, p^2, q\} \cup P_{pq}$, where $m = |P_{pq}|$. -/
theorem exists_maximalClique_gcdGraph_prime_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) :
    have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
    ∃ C : Finset (ZMod (p * q)),
      (gcdGraph (p * q)).IsMaximalClique C ∧
      (gcdGraph (p * q)).IsClique C ∧
      (∀ x ∉ C, ¬ (gcdGraph (p * q)).IsClique (insert x C)) ∧
      C.card = (oddPrimesBelowExcluding (p * q) p q).card + 4 := by
  dsimp only
  have hne0 : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hp_lt : p < p * q := lt_mul_of_one_lt_right hp.pos (by omega)
  have hq_lt : q < p * q := lt_mul_of_one_lt_left hq.pos (by omega)
  have hp2_lt_pq : p ^ 2 < p * q := by
    rw [sq]
    exact Nat.mul_lt_mul_of_pos_left hpq hp.pos
  have h1_lt : 1 < p * q := lt_trans (by omega : 1 < p) hp_lt
  let S_nat : Finset ℕ :=
    ({1, p, p ^ 2, q} : Finset ℕ) ∪ oddPrimesBelowExcluding (p * q) p q
  have hS_lt : ∀ a ∈ S_nat, a < p * q := by
    intro a ha
    simp only [S_nat, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      mem_oddPrimesBelowExcluding_iff] at ha
    rcases ha with (rfl | rfl | rfl | rfl) | ⟨ha_lt, _⟩
    · exact h1_lt
    · exact hp_lt
    · exact hp2_lt_pq
    · exact hq_lt
    · exact ha_lt
  have hS_card : S_nat.card = (oddPrimesBelowExcluding (p * q) p q).card + 4 := by
    have hdisj : Disjoint ({1, p, p ^ 2, q} : Finset ℕ) (oddPrimesBelowExcluding (p * q) p q) := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      simp only [mem_oddPrimesBelowExcluding_iff] at ha2
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha1
      rcases ha1 with rfl | rfl | rfl | rfl
      · exact Nat.not_prime_one ha2.2.1
      · exact ha2.2.2.1 rfl
      · exact (Nat.Prime.not_prime_pow (by omega : 2 ≤ 2)) ha2.2.1
      · exact ha2.2.2.2 rfl
    rw [Finset.card_union_of_disjoint hdisj, Nat.add_comm]
    congr 1
    have h1p : (1 : ℕ) ≠ p := by omega
    have h1p2 : (1 : ℕ) ≠ p ^ 2 := by nlinarith
    have h1q : (1 : ℕ) ≠ q := by omega
    have hpp2 : p ≠ p ^ 2 := by nlinarith
    have hp2q_ne : p ^ 2 ≠ q := fun h ↦ (Nat.Prime.not_prime_pow (by omega : 2 ≤ 2)) (h ▸ hq)
    simp [h1p, h1p2, h1q, hpp2, hpq.ne, hp2q_ne]
  let C : Finset (ZMod (p * q)) := S_nat.image (fun a : ℕ ↦ ((a : ℕ) : ZMod (p * q)))
  have hC_card : C.card = S_nat.card :=
    Finset.card_image_of_injOn fun a ha b hb h ↦
      natCast_injOn_lt (p * q) (hS_lt a ha) (hS_lt b hb) h
  have hS_pair_dvd : ∀ a ∈ S_nat, ∀ b ∈ S_nat, a ≠ b → Nat.gcd a b ∣ p * q := by
    have h_atom_dvd : ∀ x ∈ S_nat, ∀ y ∈ S_nat, x ≠ y →
        (x = 1 ∨ (x.Prime ∧ x ≠ p ∧ x ≠ q) ∨ x = p ∨ x = p ^ 2 ∨ x = q) →
        Nat.gcd x y ∣ p * q := by
      intro x hx y hy hxy hx_cases
      rcases hx_cases with rfl | ⟨hx_pr, hxp, hxq⟩ | hxp_eq | hxp2_eq | hxq_eq
      · rw [Nat.gcd_one_left]; exact one_dvd _
      · rcases hx_pr.eq_one_or_self_of_dvd (Nat.gcd x y) (Nat.gcd_dvd_left x y) with h1 | hself
        · rw [h1]; exact one_dvd _
        · exfalso
          have hxy_dvd : x ∣ y := hself ▸ Nat.gcd_dvd_right x y
          simp only [S_nat, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            mem_oddPrimesBelowExcluding_iff] at hy
          rcases hy with (rfl | rfl | rfl | rfl) | ⟨_, hy_pr, _, _⟩
          · exact Nat.not_dvd_of_pos_of_lt (by decide) hx_pr.one_lt hxy_dvd
          · exact hxp ((Nat.prime_dvd_prime_iff_eq hx_pr hp).mp hxy_dvd)
          · exact hxp ((Nat.prime_dvd_prime_iff_eq hx_pr hp).mp (hx_pr.dvd_of_dvd_pow hxy_dvd))
          · exact hxq ((Nat.prime_dvd_prime_iff_eq hx_pr hq).mp hxy_dvd)
          · exact hxy ((Nat.prime_dvd_prime_iff_eq hx_pr hy_pr).mp hxy_dvd)
      · subst x; exact dvd_trans (Nat.gcd_dvd_left _ y) (dvd_mul_right p q)
      · subst x
        have hdvd_p2 : Nat.gcd (p ^ 2) y ∣ p ^ 2 := Nat.gcd_dvd_left (p ^ 2) y
        rw [Nat.dvd_prime_pow hp] at hdvd_p2
        rcases hdvd_p2 with ⟨i, hi2, hgcd_eq⟩
        rcases Nat.lt_or_eq_of_le hi2 with hi_lt2 | rfl
        · have hi1 : i ≤ 1 := by omega
          have hdvd_p : p ^ i ∣ p := by
            rcases Nat.eq_zero_or_pos i with rfl | hi_pos
            · simp
            · have : i = 1 := by omega
              subst this; simp
          rw [hgcd_eq]; exact dvd_trans hdvd_p (dvd_mul_right p q)
        · exfalso
          have hp2_dvd_y : p ^ 2 ∣ y := hgcd_eq ▸ Nat.gcd_dvd_right (p ^ 2) y
          simp only [S_nat, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            mem_oddPrimesBelowExcluding_iff] at hy
          rcases hy with (hy1 | hyp | hyp2 | hyq) | ⟨_, hy_pr, hyp, _⟩
          · rw [hy1] at hp2_dvd_y
            exact Nat.not_dvd_of_pos_of_lt (by decide) (by nlinarith) hp2_dvd_y
          · rw [hyp] at hp2_dvd_y
            exact Nat.not_dvd_of_pos_of_lt hp.pos (by nlinarith) hp2_dvd_y
          · exact hxy hyp2.symm
          · rw [hyq] at hp2_dvd_y
            have hp_dvd_q : p ∣ q := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hp2_dvd_y
            exact hpq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hp_dvd_q)
          · have hp_dvd_y : p ∣ y := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hp2_dvd_y
            exact hyp ((Nat.prime_dvd_prime_iff_eq hp hy_pr).mp hp_dvd_y).symm
      · subst x; exact dvd_trans (Nat.gcd_dvd_left _ y) (dvd_mul_left q p)
    intro a ha b hb hab
    have ha_cases : a = 1 ∨ (a.Prime ∧ a ≠ p ∧ a ≠ q) ∨ a = p ∨ a = p ^ 2 ∨ a = q := by
      simp only [S_nat, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        mem_oddPrimesBelowExcluding_iff] at ha
      rcases ha with (rfl | rfl | rfl | rfl) | ⟨_, hpr, hap, haq⟩ <;> simp [*]
    exact h_atom_dvd a ha b hb hab ha_cases
  have hC_clique : (gcdGraph (p * q)).IsClique C := by
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    have hab : a ≠ b := fun h ↦ hxy (by subst h; rfl)
    exact gcdGraph_adj_of_natCast (hS_lt a ha) (hS_lt b hb) hab (hS_pair_dvd a ha b hb hab)
  have hmem_head : ∀ a ∈ ({1, p, p ^ 2, q} : Finset ℕ),
      ((a : ℕ) : ZMod (p * q)) ∈ C := fun a ha ↦
    Finset.mem_image.mpr ⟨a, Finset.mem_union_left _ ha, rfl⟩
  have hmem_odd : ∀ r, r < p * q → r.Prime → r ≠ p → r ≠ q →
      ((r : ℕ) : ZMod (p * q)) ∈ C := fun r hr hpr hrp hrq ↦
    Finset.mem_image.mpr ⟨r, Finset.mem_union_right _
      (mem_oddPrimesBelowExcluding_iff.mpr ⟨hr, hpr, hrp, hrq⟩), rfl⟩
  have h1_mem : ((1 : ℕ) : ZMod (p * q)) ∈ C := hmem_head 1 (by simp)
  have hC_max : ∀ x ∉ C, ¬ (gcdGraph (p * q)).IsClique (insert x C) := by
    intro x hx hclq
    let a := x.val
    have ha_lt : a < p * q := ZMod.val_lt x
    have ha_not_S : a ∉ S_nat := fun haS ↦
      hx (Finset.mem_image.mpr ⟨a, haS, ZMod.natCast_zmod_val x⟩)
    rcases Nat.eq_zero_or_pos a with ha0 | hapos
    · have hx0 : x = 0 := by apply ZMod.val_injective; simp [a, ha0]
      subst hx0
      rcases hp.eq_two_or_odd with rfl | hp_odd
      · rcases eq_or_ne q 3 with rfl | hq3
        · have h5_mem : ((5 : ℕ) : ZMod (2 * 3)) ∈ C :=
            hmem_odd 5 (by decide) (by decide) (by decide) (by decide)
          have hne05 : (0 : ZMod (2 * 3)) ≠ ((5 : ℕ) : ZMod (2 * 3)) := fun h ↦ by
            have := congrArg ZMod.val h
            rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by decide : 5 < 2 * 3)] at this
            omega
          have hadj := hclq (Set.mem_insert 0 (C : Set (ZMod (2 * 3))))
            (Set.mem_insert_of_mem 0 (Finset.mem_coe.mpr h5_mem)) hne05
          rw [gcdGraph_adj, ZMod.val_zero, ZMod.val_natCast_of_lt (by decide : 5 < 2 * 3),
            Nat.gcd_zero_left] at hadj
          omega
        · have h3_mem : ((3 : ℕ) : ZMod (2 * q)) ∈ C :=
            hmem_odd 3 (by omega) (by decide) (by decide) hq3.symm
          have hne03 : (0 : ZMod (2 * q)) ≠ ((3 : ℕ) : ZMod (2 * q)) := fun h ↦ by
            have := congrArg ZMod.val h
            rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega : 3 < 2 * q)] at this
            omega
          have hadj := hclq (Set.mem_insert 0 (C : Set (ZMod (2 * q))))
            (Set.mem_insert_of_mem 0 (Finset.mem_coe.mpr h3_mem)) hne03
          rw [gcdGraph_adj, ZMod.val_zero, ZMod.val_natCast_of_lt (by omega : 3 < 2 * q),
            Nat.gcd_zero_left] at hadj
          have h3_prime : (3 : ℕ).Prime := by decide
          rcases h3_prime.dvd_mul.mp hadj.2 with h32 | h3q
          · omega
          · exact hq3.symm ((Nat.prime_dvd_prime_iff_eq h3_prime hq).mp h3q)
      · have h2_mem : ((2 : ℕ) : ZMod (p * q)) ∈ C :=
          hmem_odd 2 (by nlinarith) Nat.prime_two (by omega) (by omega)
        have hne02 : (0 : ZMod (p * q)) ≠ ((2 : ℕ) : ZMod (p * q)) := fun h ↦ by
          have := congrArg ZMod.val h
          rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by nlinarith : 2 < p * q)] at this
          omega
        have hadj := hclq (Set.mem_insert 0 (C : Set (ZMod (p * q))))
          (Set.mem_insert_of_mem 0 (Finset.mem_coe.mpr h2_mem)) hne02
        rw [gcdGraph_adj, ZMod.val_zero, ZMod.val_natCast_of_lt (by nlinarith : 2 < p * q),
          Nat.gcd_zero_left] at hadj
        have h2pq : 2 ∣ p ∨ 2 ∣ q := Nat.prime_two.dvd_mul.mp hadj.2
        rcases h2pq with h2p | h2q
        · have hp2_eq : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p
          omega
        · have hq2_eq : 2 = q := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2q
          rcases hq.odd_of_ne_two (by omega) with ⟨k, rfl⟩
          omega
    · have ha2 : 2 ≤ a := by
        rcases eq_or_ne a 1 with ha1 | ha1
        · exfalso
          apply hx
          have hx1 : x = 1 := by
            apply ZMod.val_injective (p * q)
            change a = ZMod.val 1
            rw [ha1]
            simpa using (ZMod.val_natCast_of_lt h1_lt).symm
          simpa [hx1] using h1_mem
        · omega
      have h_blocked_by_prime : ∀ r, r.Prime → r ≠ p → r ≠ q → r ∣ a → False := by
        intro r hpr hrp hrq hra
        have hr_le : r ≤ a := Nat.le_of_dvd hapos hra
        have hr_lt : r < p * q := lt_of_le_of_lt hr_le ha_lt
        have hr_mem : ((r : ℕ) : ZMod (p * q)) ∈ C := hmem_odd r hr_lt hpr hrp hrq
        have hne_xr : x ≠ ((r : ℕ) : ZMod (p * q)) := fun h ↦ hx (h ▸ hr_mem)
        have hadj := hclq (Set.mem_insert x (C : Set (ZMod (p * q))))
          (Set.mem_insert_of_mem x (Finset.mem_coe.mpr hr_mem)) hne_xr
        rw [gcdGraph_adj, ZMod.val_natCast_of_lt hr_lt] at hadj
        have hr_gcd : r ∣ Nat.gcd a r := Nat.dvd_gcd hra (dvd_refl r)
        have hr_pq : r ∣ p * q := dvd_trans hr_gcd hadj.2
        rcases hpr.dvd_mul.mp hr_pq with hr_p | hr_q
        · exact hrp ((Nat.prime_dvd_prime_iff_eq hpr hp).mp hr_p)
        · exact hrq ((Nat.prime_dvd_prime_iff_eq hpr hq).mp hr_q)
      by_cases hq_dvd_a : q ∣ a
      · obtain ⟨c, hc_eq⟩ := hq_dvd_a
        have hc_pos : 0 < c := by
          rcases Nat.eq_zero_or_pos c with rfl | hcp
          · simp [hc_eq] at hapos
          · exact hcp
        have hc_lt_p : c < p := by
          rw [hc_eq, Nat.mul_comm] at ha_lt
          exact Nat.lt_of_mul_lt_mul_right ha_lt
        have hc2 : 2 ≤ c := by
          rcases eq_or_ne c 1 with rfl | hc1
          · exfalso
            apply ha_not_S
            rw [hc_eq, mul_one]
            simp [S_nat]
          · omega
        obtain ⟨r, hpr, hrc⟩ := Nat.exists_prime_and_dvd (by omega : c ≠ 1)
        have hr_le : r ≤ c := Nat.le_of_dvd hc_pos hrc
        have hr_lt_p : r < p := lt_of_le_of_lt hr_le hc_lt_p
        exact h_blocked_by_prime r hpr (Nat.ne_of_lt hr_lt_p)
          (Nat.ne_of_lt (lt_trans hr_lt_p hpq)) (hc_eq ▸ dvd_mul_of_dvd_right hrc q)
      · by_cases hp_dvd_a : p ∣ a
        · obtain ⟨c, hc_eq⟩ := hp_dvd_a
          have hc_pos : 0 < c := by
            rcases Nat.eq_zero_or_pos c with rfl | hcp
            · simp [hc_eq] at hapos
            · exact hcp
          have hc_lt_q : c < q :=
            Nat.lt_of_mul_lt_mul_left (hc_eq ▸ ha_lt)
          by_cases h_other_prime : ∃ r, r.Prime ∧ r ≠ p ∧ r ∣ c
          · obtain ⟨r, hpr, hrp, hrc⟩ := h_other_prime
            have hr_le : r ≤ c := Nat.le_of_dvd hc_pos hrc
            have hr_lt_q : r < q := lt_of_le_of_lt hr_le hc_lt_q
            exact h_blocked_by_prime r hpr hrp hr_lt_q.ne
              (hc_eq ▸ dvd_mul_of_dvd_right hrc p)
          · push Not at h_other_prime
            obtain ⟨j, rfl⟩ := exists_prime_pow_of_forall_prime_dvd_eq hp c hc_pos
              (fun r hpr hrd ↦ by_contra fun hrp ↦ h_other_prime r hpr hrp hrd)
            rcases Nat.eq_zero_or_pos j with rfl | hj1
            · apply ha_not_S
              rw [hc_eq, pow_zero, mul_one]
              simp [S_nat]
            · rcases eq_or_ne j 1 with rfl | hj2
              · apply ha_not_S
                have ha_p2 : a = p ^ 2 := by rw [hc_eq, pow_one, sq]
                rw [ha_p2]
                simp [S_nat]
              · have hj_ge2 : 2 ≤ j := by omega
                have hp2_mem : ((p ^ 2 : ℕ) : ZMod (p * q)) ∈ C := hmem_head (p ^ 2) (by simp)
                have hne_xp2 : x ≠ ((p ^ 2 : ℕ) : ZMod (p * q)) := fun h ↦ hx (h ▸ hp2_mem)
                have hadj := hclq (Set.mem_insert x (C : Set (ZMod (p * q))))
                  (Set.mem_insert_of_mem x (Finset.mem_coe.mpr hp2_mem)) hne_xp2
                rw [gcdGraph_adj, ZMod.val_natCast_of_lt hp2_lt_pq] at hadj
                have hp2_dvd_a : p ^ 2 ∣ a := by
                  rw [hc_eq]
                  exact dvd_trans (Nat.pow_dvd_pow p hj_ge2) (dvd_mul_left (p ^ j) p)
                have hp2_gcd : p ^ 2 ∣ Nat.gcd a (p ^ 2) := Nat.dvd_gcd hp2_dvd_a (dvd_refl _)
                have hp2_pq : p ^ 2 ∣ p * q := dvd_trans hp2_gcd hadj.2
                have hp_dvd_q : p ∣ q :=
                  (mul_dvd_mul_iff_left hp.ne_zero).mp (by simpa [sq] using hp2_pq)
                exact hpq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hp_dvd_q)
        · obtain ⟨r, hpr, hra⟩ := Nat.exists_prime_and_dvd (by omega : a ≠ 1)
          have hrp : r ≠ p := fun h ↦ hp_dvd_a (h ▸ hra)
          have hrq : r ≠ q := fun h ↦ hq_dvd_a (h ▸ hra)
          exact h_blocked_by_prime r hpr hrp hrq hra
  exact ⟨C, isMaximalClique_of_forall_insert ⟨_, h1_mem⟩ hC_clique hC_max,
    hC_clique, hC_max, hC_card.trans hS_card⟩

/-- Lower bound $\omega(G_{pq}) \ge m + 4$ for primes $p < q$ (Theorem 4.3). -/
theorem le_cliqueNum_gcdGraph_prime_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) :
    have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
    (oddPrimesBelowExcluding (p * q) p q).card + 4 ≤
      (gcdGraph (p * q)).cliqueNum := by
  have h := exists_maximalClique_gcdGraph_prime_mul_prime hp hq hpq
  dsimp only at h ⊢
  have hfin : Finite (ZMod (p * q)) :=
    Fintype.finite (@ZMod.fintype (p * q) ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩)
  obtain ⟨C, _, hclq, _, hcard⟩ := h
  simpa [hcard] using hclq.card_le_cliqueNum

/-- Boundary case $p = 2, k = 1$ of Theorem 4.4: $G_2 \cong K_2$ has maximal clique $\{0, 1\}$
of order $k + 1 = 2$. -/
theorem maximalClique_gcdGraph_two :
    (gcdGraph 2).IsMaximalClique (Finset.univ : Finset (ZMod 2)) ∧
      (gcdGraph 2).IsClique (Finset.univ : Finset (ZMod 2)) ∧
      (Finset.univ : Finset (ZMod 2)).card = 2 := by
  refine ⟨PaperLib.SimpleGraph.IsMaximalClique.iff.mpr ⟨Finset.univ_nonempty, by decide,
    fun s _ hsub ↦ Finset.Subset.antisymm (Finset.subset_univ s) hsub⟩, by decide, by decide⟩

/-- Theorem 4.4: for a prime $p$ and $k \ge 1$ with $p^k \ge 3$, $G_{p^k}$ has a maximal clique
of order $m + k$, namely $\{1, p, p^2, \dots, p^{k-1}\} \cup \{r < p^k \mid r \text{ prime},
r \neq p\}$. -/
theorem exists_maximalClique_gcdGraph_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hpk3 : 3 ≤ p ^ k) :
    have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    ∃ C : Finset (ZMod (p ^ k)),
      (gcdGraph (p ^ k)).IsMaximalClique C ∧
      (gcdGraph (p ^ k)).IsClique C ∧
      (∀ x ∉ C, ¬ (gcdGraph (p ^ k)).IsClique (insert x C)) ∧
      C.card = (primesBelowExcluding (p ^ k) p).card + k := by
  dsimp only
  have hne0 : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have hp2 := hp.two_le
  let Pows : Finset ℕ := (Finset.range k).image (fun i ↦ p ^ i)
  let S_nat : Finset ℕ := Pows ∪ primesBelowExcluding (p ^ k) p
  have hS_lt : ∀ a ∈ S_nat, a < p ^ k := by
    intro a ha
    simp only [S_nat, Pows, Finset.mem_union, Finset.mem_image, Finset.mem_range,
      mem_primesBelowExcluding_iff] at ha
    rcases ha with ⟨i, hik, rfl⟩ | ⟨ha_lt, _⟩
    · exact Nat.pow_lt_pow_right hp.one_lt hik
    · exact ha_lt
  have hS_card : S_nat.card = (primesBelowExcluding (p ^ k) p).card + k := by
    have hdisj : Disjoint Pows (primesBelowExcluding (p ^ k) p) := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      simp only [Pows, Finset.mem_image, Finset.mem_range] at ha1
      simp only [mem_primesBelowExcluding_iff] at ha2
      obtain ⟨i, _, rfl⟩ := ha1
      rcases eq_or_ne i 0 with rfl | hi0
      · exact Nat.not_prime_one ha2.2.1
      · rcases eq_or_ne i 1 with rfl | hi1
        · exact ha2.2.2 (pow_one p)
        · exact (Nat.Prime.not_prime_pow (by omega : 2 ≤ i)) ha2.2.1
    have hPows_card : Pows.card = k := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Nat.pow_right_inj hp.one_lt).mp h),
        Finset.card_range]
    rw [Finset.card_union_of_disjoint hdisj, hPows_card, Nat.add_comm]
  let C : Finset (ZMod (p ^ k)) := S_nat.image (fun a : ℕ ↦ ((a : ℕ) : ZMod (p ^ k)))
  have hC_card : C.card = S_nat.card :=
    Finset.card_image_of_injOn fun a ha b hb h ↦
      natCast_injOn_lt (p ^ k) (hS_lt a ha) (hS_lt b hb) h
  have hS_pair_dvd : ∀ a ∈ S_nat, ∀ b ∈ S_nat, a ≠ b → Nat.gcd a b ∣ p ^ k := by
    have h_atom : ∀ x ∈ S_nat, ∀ y ∈ S_nat, x ≠ y →
        ((∃ i < k, x = p ^ i) ∨ (x.Prime ∧ x ≠ p)) → Nat.gcd x y ∣ p ^ k := by
      intro x hx y hy hxy hx_cases
      rcases hx_cases with ⟨i, hik, rfl⟩ | ⟨hx_pr, hxp⟩
      · exact dvd_trans (Nat.gcd_dvd_left _ y) (Nat.pow_dvd_pow p (by omega))
      · rcases hx_pr.eq_one_or_self_of_dvd (Nat.gcd x y) (Nat.gcd_dvd_left x y) with h1 | hself
        · rw [h1]; exact one_dvd _
        · exfalso
          have hxy_dvd : x ∣ y := hself ▸ Nat.gcd_dvd_right x y
          simp only [S_nat, Pows, Finset.mem_union, Finset.mem_image, Finset.mem_range,
            mem_primesBelowExcluding_iff] at hy
          rcases hy with ⟨j, _, rfl⟩ | ⟨_, hy_pr, _⟩
          · exact hxp ((Nat.prime_dvd_prime_iff_eq hx_pr hp).mp (hx_pr.dvd_of_dvd_pow hxy_dvd))
          · exact hxy ((Nat.prime_dvd_prime_iff_eq hx_pr hy_pr).mp hxy_dvd)
    intro a ha b hb hab
    have ha_cases : (∃ i < k, a = p ^ i) ∨ (a.Prime ∧ a ≠ p) := by
      simp only [S_nat, Pows, Finset.mem_union, Finset.mem_image, Finset.mem_range,
        mem_primesBelowExcluding_iff] at ha
      rcases ha with ⟨i, hik, rfl⟩ | ⟨_, hpr, hap⟩
      · exact Or.inl ⟨i, hik, rfl⟩
      · exact Or.inr ⟨hpr, hap⟩
    exact h_atom a ha b hb hab ha_cases
  have hC_clique : (gcdGraph (p ^ k)).IsClique C := by
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    have hab : a ≠ b := fun h ↦ hxy (by subst h; rfl)
    exact gcdGraph_adj_of_natCast (hS_lt a ha) (hS_lt b hb) hab (hS_pair_dvd a ha b hb hab)
  have hmem_other : ∀ r, r < p ^ k → r.Prime → r ≠ p → ((r : ℕ) : ZMod (p ^ k)) ∈ C :=
    fun r hr hpr hrp ↦ Finset.mem_image.mpr
      ⟨r, Finset.mem_union_right _ (mem_primesBelowExcluding_iff.mpr ⟨hr, hpr, hrp⟩), rfl⟩
  have h1_mem : ((1 : ℕ) : ZMod (p ^ k)) ∈ C :=
    Finset.mem_image.mpr ⟨1, Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hk, pow_zero p⟩), rfl⟩
  have hC_max : ∀ x ∉ C, ¬ (gcdGraph (p ^ k)).IsClique (insert x C) := by
    intro x hx hclq
    let a := x.val
    have ha_lt : a < p ^ k := ZMod.val_lt x
    have ha_not_S : a ∉ S_nat := fun haS ↦
      hx (Finset.mem_image.mpr ⟨a, haS, ZMod.natCast_zmod_val x⟩)
    rcases Nat.eq_zero_or_pos a with ha0 | hapos
    · have hx0 : x = 0 := by apply ZMod.val_injective; simp [a, ha0]
      subst hx0
      rcases hp.eq_two_or_odd with rfl | hp_odd
      · have hk2 : 2 ≤ k := by
          by_contra hlt
          have : k = 1 := by omega
          subst this
          omega
        have h3_lt : 3 < 2 ^ k :=
          lt_of_lt_of_le (by decide : 3 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hk2)
        have h3_mem : ((3 : ℕ) : ZMod (2 ^ k)) ∈ C :=
          hmem_other 3 h3_lt (by decide) (by decide)
        have hne03 : (0 : ZMod (2 ^ k)) ≠ ((3 : ℕ) : ZMod (2 ^ k)) := fun h ↦ by
          have := congrArg ZMod.val h
          rw [ZMod.val_zero, ZMod.val_natCast_of_lt h3_lt] at this
          omega
        have hadj := hclq (Set.mem_insert 0 (C : Set (ZMod (2 ^ k))))
          (Set.mem_insert_of_mem 0 (Finset.mem_coe.mpr h3_mem)) hne03
        rw [gcdGraph_adj, ZMod.val_zero, ZMod.val_natCast_of_lt h3_lt, Nat.gcd_zero_left] at hadj
        have h3_dvd_2 : 3 ∣ 2 := (by decide : (3 : ℕ).Prime).dvd_of_dvd_pow hadj.2
        omega
      · have h2_mem : ((2 : ℕ) : ZMod (p ^ k)) ∈ C :=
          hmem_other 2 (by omega) Nat.prime_two (by omega)
        have hne02 : (0 : ZMod (p ^ k)) ≠ ((2 : ℕ) : ZMod (p ^ k)) := fun h ↦ by
          have := congrArg ZMod.val h
          rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega : 2 < p ^ k)] at this
          omega
        have hadj := hclq (Set.mem_insert 0 (C : Set (ZMod (p ^ k))))
          (Set.mem_insert_of_mem 0 (Finset.mem_coe.mpr h2_mem)) hne02
        rw [gcdGraph_adj, ZMod.val_zero, ZMod.val_natCast_of_lt (by omega : 2 < p ^ k),
          Nat.gcd_zero_left] at hadj
        have h2p : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow hadj.2
        have hp2_eq : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p
        omega
    · by_cases h_other : ∃ r, r.Prime ∧ r ≠ p ∧ r ∣ a
      · obtain ⟨r, hpr, hrp, hra⟩ := h_other
        have hr_le : r ≤ a := Nat.le_of_dvd hapos hra
        have hr_lt : r < p ^ k := lt_of_le_of_lt hr_le ha_lt
        have hr_mem : ((r : ℕ) : ZMod (p ^ k)) ∈ C := hmem_other r hr_lt hpr hrp
        have hne_xr : x ≠ ((r : ℕ) : ZMod (p ^ k)) := fun h ↦ hx (h ▸ hr_mem)
        have hadj := hclq (Set.mem_insert x (C : Set (ZMod (p ^ k))))
          (Set.mem_insert_of_mem x (Finset.mem_coe.mpr hr_mem)) hne_xr
        rw [gcdGraph_adj, ZMod.val_natCast_of_lt hr_lt] at hadj
        have hr_gcd : r ∣ Nat.gcd a r := Nat.dvd_gcd hra (dvd_refl r)
        have hr_pk : r ∣ p ^ k := dvd_trans hr_gcd hadj.2
        exact hrp ((Nat.prime_dvd_prime_iff_eq hpr hp).mp (hpr.dvd_of_dvd_pow hr_pk))
      · push Not at h_other
        obtain ⟨j, hj⟩ := exists_prime_pow_of_forall_prime_dvd_eq hp a hapos
          (fun r hpr hrd ↦ by_contra fun hrp ↦ h_other r hpr hrp hrd)
        rw [hj] at ha_lt ha_not_S
        have hjk : j < k := (Nat.pow_lt_pow_iff_right hp.one_lt).mp ha_lt
        exact ha_not_S
          (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hjk, rfl⟩))
  exact ⟨C, isMaximalClique_of_forall_insert ⟨_, h1_mem⟩ hC_clique hC_max,
    hC_clique, hC_max, hC_card.trans hS_card⟩

/-- Theorem 4.4 ("Otherwise" branch): for any prime $p$ and $k \ge 1$ with $(p, k) \neq (2, 1)$,
$G_{p^k}$ has a maximal clique of order $m + k$. -/
theorem exists_maximalClique_gcdGraph_prime_pow_of_ne {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hne : ¬ (p = 2 ∧ k = 1)) :
    have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    ∃ C : Finset (ZMod (p ^ k)),
      (gcdGraph (p ^ k)).IsMaximalClique C ∧
      (gcdGraph (p ^ k)).IsClique C ∧
      (∀ x ∉ C, ¬ (gcdGraph (p ^ k)).IsClique (insert x C)) ∧
      C.card = (primesBelowExcluding (p ^ k) p).card + k := by
  have hpk3 : 3 ≤ p ^ k := by
    have hp2 := hp.two_le
    rcases eq_or_ne p 2 with rfl | hp_ne2
    · have hk2 : 2 ≤ k := by omega
      exact le_trans (by decide : 3 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hk2)
    · have hp3 : 3 ≤ p := by omega
      exact le_trans (by simpa using hp3) (Nat.pow_le_pow_right hp.pos hk)
  exact exists_maximalClique_gcdGraph_prime_pow hp hk hpk3

/-- Lower bound $\omega(G_{p^k}) \ge m + k$ for $p^k \ge 3$ (Theorem 4.4). -/
theorem le_cliqueNum_gcdGraph_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hpk3 : 3 ≤ p ^ k) :
    have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    (primesBelowExcluding (p ^ k) p).card + k ≤ (gcdGraph (p ^ k)).cliqueNum := by
  have h := exists_maximalClique_gcdGraph_prime_pow hp hk hpk3
  dsimp only at h ⊢
  have hfin : Finite (ZMod (p ^ k)) :=
    Fintype.finite (@ZMod.fintype (p ^ k) ⟨pow_ne_zero k hp.ne_zero⟩)
  obtain ⟨C, _, hclq, _, hcard⟩ := h
  simpa [hcard] using hclq.card_le_cliqueNum

/-- When $q < p^2$, the largest exponent $k$ with $p^k < pq$ is $k = 2$, so the repaired order
$m + 4$ equals $m + k + 2$ from Theorem 4.3. -/
theorem exists_maximalClique_gcdGraph_prime_mul_prime_of_lt_sq {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hlt : q < p ^ 2) :
    have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
    p ^ 2 < p * q ∧ ¬ p ^ 3 < p * q ∧
      ∃ C : Finset (ZMod (p * q)),
        (gcdGraph (p * q)).IsMaximalClique C ∧
        C.card = (oddPrimesBelowExcluding (p * q) p q).card + 2 + 2 := by
  dsimp only
  have hp2 : p ^ 2 < p * q := by
    rw [sq]
    exact Nat.mul_lt_mul_of_pos_left hpq hp.pos
  have hp3 : ¬ p ^ 3 < p * q := by
    have hp3_eq : p ^ 3 = p * p ^ 2 := by ring
    intro hlt3
    rw [hp3_eq] at hlt3
    have := Nat.lt_of_mul_lt_mul_left hlt3
    omega
  obtain ⟨C, hmax, _, _, hcard⟩ := exists_maximalClique_gcdGraph_prime_mul_prime hp hq hpq
  exact ⟨hp2, hp3, C, hmax, hcard⟩

/-- Corollary 4.5: for every $n \ge 1$, $G_n$ has a clique of cardinality $m + 1$, where
$m = |\{r < n \mid r \text{ prime}\}| = \pi'(n)$ (realized by $\{0\}$ for $n = 1$ and by
$\{1\} \cup \mathrm{primesBelow}(n)$ for $n \ge 2$). -/
theorem exists_clique_gcdGraph (n : ℕ) [NeZero n] :
    ∃ C : Finset (ZMod n), (gcdGraph n).IsClique C ∧ C.card = n.primesBelow.card + 1 := by
  rcases eq_or_ne n 1 with rfl | hn1
  · refine ⟨{0}, by simp, ?_⟩
    simp [Nat.primesBelow_one]
  · have hn : 2 ≤ n := by
      have := NeZero.pos n
      omega
    let S_nat : Finset ℕ := insert 1 n.primesBelow
    have hS_lt : ∀ a ∈ S_nat, a < n := by
      intro a ha
      simp only [S_nat, Finset.mem_insert, Nat.mem_primesBelow] at ha
      rcases ha with rfl | ⟨ha_lt, _⟩
      · omega
      · exact ha_lt
    have hS_card : S_nat.card = n.primesBelow.card + 1 := by
      rw [Finset.card_insert_of_notMem]
      simp [Nat.mem_primesBelow, Nat.not_prime_one]
    let C : Finset (ZMod n) := S_nat.image (fun a : ℕ ↦ ((a : ℕ) : ZMod n))
    have hC_card : C.card = S_nat.card :=
      Finset.card_image_of_injOn fun a ha b hb h ↦ natCast_injOn_lt n (hS_lt a ha) (hS_lt b hb) h
    refine ⟨C, ?_, hC_card.trans hS_card⟩
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    have hab : a ≠ b := fun h ↦ hxy (by subst h; rfl)
    refine gcdGraph_adj_of_natCast (hS_lt a ha) (hS_lt b hb) hab ?_
    simp only [S_nat, Finset.mem_insert, Nat.mem_primesBelow] at ha hb
    rcases ha with rfl | ⟨_, ha_pr⟩
    · rw [Nat.gcd_one_left]; exact one_dvd n
    · rcases hb with rfl | ⟨_, hb_pr⟩
      · rw [Nat.gcd_one_right]; exact one_dvd n
      · have hcop : Nat.Coprime a b :=
          ha_pr.coprime_iff_not_dvd.mpr fun hdvd ↦
            hab ((Nat.prime_dvd_prime_iff_eq ha_pr hb_pr).mp hdvd)
        rw [hcop.gcd_eq_one]
        exact one_dvd n

/-- Corollary 4.5 for $n \ge 2$: $\{1\} \cup \mathrm{primesBelow}(n)$ is a clique in $G_n$
of cardinality $m + 1$. -/
theorem exists_clique_gcdGraph_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    ∃ C : Finset (ZMod n), (gcdGraph n).IsClique C ∧ C.card = n.primesBelow.card + 1 :=
  have : NeZero n := ⟨by omega⟩
  exists_clique_gcdGraph n

/-- Clique number lower bound $\omega(G_n) \ge m + 1$ for all $n \ge 1$ (Corollary 4.5). -/
theorem le_cliqueNum_gcdGraph (n : ℕ) [NeZero n] :
    n.primesBelow.card + 1 ≤ (gcdGraph n).cliqueNum := by
  obtain ⟨C, hclq, hcard⟩ := exists_clique_gcdGraph n
  simpa [hcard] using hclq.card_le_cliqueNum

/-- Clique number lower bound $\omega(G_n) \ge \pi'(n) + 1$ using `Nat.primeCounting'`. -/
theorem le_cliqueNum_gcdGraph_primeCounting' (n : ℕ) [NeZero n] :
    Nat.primeCounting' n + 1 ≤ (gcdGraph n).cliqueNum := by
  rw [← Nat.primesBelow_card_eq_primeCounting']
  exact le_cliqueNum_gcdGraph n

private lemma isMaximalClique_of_exists_not_adj {V : Type*}
    {G : SimpleGraph V} {C : Finset V} (hne : C.Nonempty) (hclq : G.IsClique (C : Set V))
    (hnon : ∀ x ∉ C, ∃ y ∈ C, x ≠ y ∧ ¬ G.Adj x y) : G.IsMaximalClique C :=
  isMaximalClique_of_forall_insert hne hclq fun x hx h ↦ by
    obtain ⟨y, hy, hxy, hnadj⟩ := hnon x hx
    exact hnadj (h (Set.mem_insert x _) (Set.mem_insert_of_mem x (Finset.mem_coe.mpr hy)) hxy)

/-- Verification of Figure 4: $\{1, 2, 3, 5\}$ is a maximal $K_4$ subgraph of $G_7$ and
$\{1, 2, 3, 4, 5\}$ is a maximal $K_5$ subgraph of $G_6$. -/
theorem figure_four_maximal_cliques :
    (gcdGraph 7).IsMaximalClique ({1, 2, 3, 5} : Finset (ZMod 7)) ∧
      ({1, 2, 3, 5} : Finset (ZMod 7)).card = 4 ∧
      (gcdGraph 6).IsMaximalClique ({1, 2, 3, 4, 5} : Finset (ZMod 6)) ∧
      ({1, 2, 3, 4, 5} : Finset (ZMod 6)).card = 5 :=
  ⟨isMaximalClique_of_exists_not_adj (by decide) (by decide) (by decide), by decide,
   isMaximalClique_of_exists_not_adj (by decide) (by decide) (by decide), by decide⟩

end Papers.arxiv_2206_01847
