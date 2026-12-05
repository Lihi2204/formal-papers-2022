module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holly Carter, N. Bradley Fox, "Odd Prime
   Graph Labelings", arXiv:2208.08488, https://arxiv.org/abs/2208.08488. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_08488.Defs

/-!
# Maximal Prime Graphs and Odd Prime Labelings up to Order 50

This module formalizes Section 6 (*Prime vs. Odd Prime Graphs*, ) of Holly Carter
and N. Bradley Fox, *Odd Prime Graph Labelings* (`arXiv:2208.08488v1`), under standard Lean
axioms.

We define the maximal prime graph `Papers.arxiv_2208_08488.maxPrimeGraph n` ($R_n$) on
`Fin n`, prove that every finite prime-labeled graph is isomorphic to a spanning subgraph of
`maxPrimeGraph`, deduce that `SimpleGraph.PrimeImpliesOddPrimeConjecture` holds if and only if
`maxPrimeGraph n` is odd prime for every `n : ℕ`, construct the explicit odd prime labelings of
`maxPrimeGraph n` for all `n ≤ 50`, and conclude that every prime-labeled graph on at most
`50` vertices is odd prime.

## Main declarations

* `Papers.arxiv_2208_08488.maxPrimeGraph`,
  `Papers.arxiv_2208_08488.instDecidableRelMaxPrimeGraphAdj`,
  `Papers.arxiv_2208_08488.isPrimeLabeling_maxPrimeGraph`,
  `Papers.arxiv_2208_08488.isPrimeLabeled_maxPrimeGraph`:
  the maximal prime graph $R_n$ on `Fin n` with `u ~ v ↔ u ≠ v ∧ Nat.Coprime (u + 1) (v + 1)`
  and its canonical prime labeling `u ↦ u + 1`.
* `Papers.arxiv_2208_08488.isPrimeLabeled_iff_exists_iso_le_maxPrimeGraph`,
  `Papers.arxiv_2208_08488.isOddPrime_of_isPrimeLabeled_of_isOddPrime_maxPrimeGraph`,
  `Papers.arxiv_2208_08488.primeImpliesOddPrimeConjecture_iff_forall_maxPrimeGraph`:
  spanning-subgraph characterization of prime-labeled graphs inside $R_n$ and equivalence of
  `SimpleGraph.PrimeImpliesOddPrimeConjecture` with odd primality of every $R_n$.
* `Papers.arxiv_2208_08488.isValidMaxPrimePrefix`,
  `Papers.arxiv_2208_08488.isOddPrimeLabeling_maxPrimeGraph_of_isValidMaxPrimePrefix`,
  `Papers.arxiv_2208_08488.isOddPrime_maxPrimeGraph_of_isValidMaxPrimePrefix`:
  verified Boolean prefix validator for odd prime labelings of $R_n$ across an interval
  `[lo, hi]`.
* `Papers.arxiv_2208_08488.maxPrimeTableRow`,
  `Papers.arxiv_2208_08488.maxPrimeLabelingTable`,
  `Papers.arxiv_2208_08488.isOddPrimeLabeling_maxPrimeLabelingTable`,
  `Papers.arxiv_2208_08488.isOddPrime_maxPrimeGraph_of_le_fifty`,
  `Papers.arxiv_2208_08488.isOddPrime_of_isPrimeLabeled_of_card_le_fifty`:
  explicit odd prime labelings of $R_n$ for all `n ≤ 50` and the theorem that every prime-labeled
  graph of order at most `50` is odd prime.

## Source correspondence

* Section 6, maximal prime graph $R_n$ and reduction of
  : `maxPrimeGraph`, `isPrimeLabeled_maxPrimeGraph`,
  `isPrimeLabeled_iff_exists_iso_le_maxPrimeGraph`,
  `isOddPrime_of_isPrimeLabeled_of_isOddPrime_maxPrimeGraph`,
  `primeImpliesOddPrimeConjecture_iff_forall_maxPrimeGraph`.
* Section 6, odd prime labelings of $R_n$ for $n \le 50$ and :
  `maxPrimeTableRow`, `maxPrimeLabelingTable`, `isOddPrimeLabeling_maxPrimeLabelingTable`,
  `isOddPrime_maxPrimeGraph_of_le_fifty`, `isOddPrime_of_isPrimeLabeled_of_card_le_fifty`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_08488

open SimpleGraph

/-! ### The maximal prime graph `R_n` and spanning-subgraph characterization -/

section MaxPrimeGraph

/-- The *maximal prime graph* $R_n$ on `Fin n` (representing vertices $v_1, \dots, v_n$), in which
distinct vertices `u` and `v` are adjacent if and only if `u.val + 1` and `v.val + 1` are
coprime. -/
def maxPrimeGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ Nat.Coprime (u.val + 1) (v.val + 1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `maxPrimeGraph`. -/
theorem maxPrimeGraph_def (n : ℕ) :
    maxPrimeGraph n =
      { Adj := fun u v ↦ u ≠ v ∧ Nat.Coprime (u.val + 1) (v.val + 1)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

@[simp, grind =]
theorem maxPrimeGraph_adj {n : ℕ} {u v : Fin n} :
    (maxPrimeGraph n).Adj u v ↔ u ≠ v ∧ Nat.Coprime (u.val + 1) (v.val + 1) := by rfl

/-- Decidability of adjacency in `maxPrimeGraph`. -/
instance instDecidableRelMaxPrimeGraphAdj (n : ℕ) : DecidableRel (maxPrimeGraph n).Adj :=
  fun _ _ ↦ decidable_of_iff _ maxPrimeGraph_adj.symm

/-- The canonical 1-indexed vertex numbering `u ↦ u.val + 1` is a prime labeling of
`maxPrimeGraph n`. -/
theorem isPrimeLabeling_maxPrimeGraph (n : ℕ) :
    (maxPrimeGraph n).IsPrimeLabeling (fun u : Fin n ↦ u.val.succPNat) := by
  rw [isPrimeLabeling_iff_injective_and_le]
  refine ⟨?_, ?_, fun _ _ hadj ↦
    PNat.coprime_coe.mp (by simpa [Nat.succPNat_coe] using hadj.2)⟩
  · intro u v h
    have hval := congrArg (fun x : ℕ+ ↦ (x : ℕ)) h
    simp only [Nat.succPNat_coe] at hval
    exact Fin.ext (Nat.succ_inj.mp hval)
  · intro u
    rw [Nat.card_fin, Nat.succPNat_coe]
    exact u.isLt

/-- For every `n : ℕ`, the maximal prime graph `maxPrimeGraph n` admits a prime labeling. -/
theorem isPrimeLabeled_maxPrimeGraph (n : ℕ) : (maxPrimeGraph n).IsPrimeLabeled :=
  isPrimeLabeled_iff.mpr ⟨_, isPrimeLabeling_maxPrimeGraph n⟩

/-- A finite simple graph `G` is prime-labeled if and only if it is isomorphic to a spanning
subgraph of `maxPrimeGraph (Fintype.card V)`. -/
theorem isPrimeLabeled_iff_exists_iso_le_maxPrimeGraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    G.IsPrimeLabeled ↔
      ∃ (H : SimpleGraph (Fin (Fintype.card V))),
        H ≤ maxPrimeGraph (Fintype.card V) ∧ Nonempty (G ≃g H) := by
  constructor
  · intro hG
    rcases isPrimeLabeled_iff.mp hG with ⟨f, hf⟩
    let g : V → Fin (Fintype.card V) := fun v ↦
      ⟨(f v : ℕ) - 1, by
        have hpos := (f v).pos
        have hle := hf.le_card v
        rw [Nat.card_eq_fintype_card] at hle
        omega⟩
    have hg_inj : Function.Injective g := fun u v huv ↦ by
      have hu := (f u).pos
      have hv := (f v).pos
      have hval : (f u : ℕ) - 1 = (f v : ℕ) - 1 := congrArg Fin.val huv
      exact hf.injective (PNat.eq (by omega))
    have hbij : Function.Bijective g :=
      (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, (Fintype.card_fin _).symm⟩
    let e : V ≃ Fin (Fintype.card V) := Equiv.ofBijective g hbij
    have he : ∀ i : Fin (Fintype.card V), (f (e.symm i) : ℕ) = i.val + 1 := fun i ↦ by
      have hge : e (e.symm i) = i := e.apply_symm_apply i
      have hval : (f (e.symm i) : ℕ) - 1 = i.val := congrArg Fin.val hge
      have hpos := (f (e.symm i)).pos
      omega
    let H : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
    have iso : G ≃g H :=
      { toEquiv := e
        map_rel_iff' := by
          intro a b
          simp [H] }
    refine ⟨H, ?_, ⟨iso⟩⟩
    intro i j hij
    refine ⟨H.ne_of_adj hij, ?_⟩
    have hcop : Nat.Coprime (f (e.symm i) : ℕ) (f (e.symm j) : ℕ) :=
      PNat.coprime_coe.mpr (hf.coprime hij)
    simpa [he] using hcop
  · rintro ⟨H, hle, ⟨iso⟩⟩
    exact iso.isPrimeLabeled_iff.mpr ((isPrimeLabeled_maxPrimeGraph (Fintype.card V)).mono hle)

/-- Any prime-labeled graph `G` whose corresponding maximal prime graph
`maxPrimeGraph (Fintype.card V)` is odd prime is itself odd prime. -/
theorem isOddPrime_of_isPrimeLabeled_of_isOddPrime_maxPrimeGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsPrimeLabeled)
    (hR : (maxPrimeGraph (Fintype.card V)).IsOddPrime) :
    G.IsOddPrime := by
  rcases (isPrimeLabeled_iff_exists_iso_le_maxPrimeGraph G).mp hG with ⟨H, hle, ⟨iso⟩⟩
  exact iso.isOddPrime_iff.mpr (hR.of_le hle)

/-- `PrimeImpliesOddPrimeConjecture` holds if and only if `maxPrimeGraph n` is odd prime for
every `n : ℕ`. -/
theorem primeImpliesOddPrimeConjecture_iff_forall_maxPrimeGraph :
    PrimeImpliesOddPrimeConjecture ↔ ∀ n : ℕ, (maxPrimeGraph n).IsOddPrime := by
  rw [primeImpliesOddPrimeConjecture_iff]
  constructor
  · exact fun h n ↦ h n (maxPrimeGraph n) (isPrimeLabeled_maxPrimeGraph n)
  · intro h n G hG
    refine isOddPrime_of_isPrimeLabeled_of_isOddPrime_maxPrimeGraph hG ?_
    rw [Fintype.card_fin]
    exact h n

end MaxPrimeGraph

/-! ### Prefix validator for odd prime labelings of `maxPrimeGraph` -/

section PrefixValidator

/-- Fuel-bounded structural Euclidean GCD returning `0` if `fuel` steps do not reach `0`, avoiding
well-founded recursion during kernel `decide` evaluation. -/
def fuelGcd : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | _ + 1, 0, b => b
  | fuel + 1, a + 1, b => fuelGcd fuel (b % (a + 1)) (a + 1)

private lemma fuelGcd_eq_zero_or_eq_gcd :
    ∀ (fuel a b : ℕ), fuelGcd fuel a b = 0 ∨ fuelGcd fuel a b = Nat.gcd a b
  | 0, _, _ => Or.inl rfl
  | _ + 1, 0, b => Or.inr (Nat.gcd_zero_left b).symm
  | fuel + 1, a + 1, b => by
    rcases fuelGcd_eq_zero_or_eq_gcd fuel (b % (a + 1)) (a + 1) with h0 | hgcd
    · exact Or.inl h0
    · exact Or.inr (hgcd.trans (Nat.gcd_succ a b).symm)

private lemma coprime_of_fuelGcd_eq_one {fuel a b : ℕ} (h : fuelGcd fuel a b = 1) :
    Nat.Coprime a b := by
  rcases fuelGcd_eq_zero_or_eq_gcd fuel a b with h0 | hgcd
  · omega
  · exact Nat.coprime_iff_gcd_eq_one.mpr (hgcd.symm.trans h)

private lemma not_coprime_of_two_le_fuelGcd {fuel a b : ℕ} (h : 2 ≤ fuelGcd fuel a b) :
    ¬ Nat.Coprime a b := by
  rcases fuelGcd_eq_zero_or_eq_gcd fuel a b with h0 | hgcd
  · omega
  · rw [Nat.coprime_iff_gcd_eq_one]
    omega

/-- Checks that every element `x` at 0-based position `idx` in a list suffix is odd and strictly
less than `2 * max lo (idx + 1)`. -/
def checkMaxPrimeEntries (lo : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | idx, x :: xs =>
    (x % 2 == 1) && decide (x < 2 * max lo (idx + 1)) && checkMaxPrimeEntries lo (idx + 1) xs

private lemma checkMaxPrimeEntries_sound {lo : ℕ} :
    ∀ {rest : List ℕ} {idx k : ℕ},
      checkMaxPrimeEntries lo idx rest = true →
      k < rest.length →
      Odd (rest.getD k 0) ∧ rest.getD k 0 < 2 * max lo (idx + k + 1)
  | [], _, _, _, hk => by simp at hk
  | x :: xs, idx, 0, h, _ => by
    simp only [checkMaxPrimeEntries, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have hodd : Odd x := ⟨x / 2, by omega⟩
    simpa using ⟨hodd, h.1.2⟩
  | x :: xs, idx, k + 1, h, hk => by
    simp only [checkMaxPrimeEntries, Bool.and_eq_true] at h
    have hk' : k < xs.length := by simpa using hk
    have ih := checkMaxPrimeEntries_sound h.2 hk'
    have heq : idx + 1 + k + 1 = idx + (k + 1) + 1 := by omega
    rw [heq] at ih
    exact ih

/-- Checks that `x` (at 0-based index `i`) is distinct from every `y` (at 0-based index `j`) in
`ys` and is coprime to `y` whenever `i + 1` and `j + 1` are coprime. -/
def checkMaxPrimePairWith (i x : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | j, y :: ys =>
    (x != y) &&
    (decide (2 ≤ fuelGcd 12 (i + 1) (j + 1)) ||
      ((fuelGcd 12 (i + 1) (j + 1) == 1) && (fuelGcd 12 x y == 1))) &&
    checkMaxPrimePairWith i x (j + 1) ys

private lemma checkMaxPrimePairWith_sound {i x : ℕ} :
    ∀ {ys : List ℕ} {j k : ℕ},
      checkMaxPrimePairWith i x j ys = true →
      k < ys.length →
      x ≠ ys.getD k 0 ∧ (Nat.Coprime (i + 1) (j + k + 1) → Nat.Coprime x (ys.getD k 0))
  | [], _, _, _, hk => by simp at hk
  | y :: ys, j, 0, h, _ => by
    simp only [checkMaxPrimePairWith, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq,
      decide_eq_true_eq] at h
    refine ⟨h.1.1, fun hcop ↦ ?_⟩
    rcases h.1.2 with hge | ⟨_, hxy⟩
    · exact False.elim (not_coprime_of_two_le_fuelGcd (by simpa using hge) (by simpa using hcop))
    · exact coprime_of_fuelGcd_eq_one hxy
  | y :: ys, j, k + 1, h, hk => by
    simp only [checkMaxPrimePairWith, Bool.and_eq_true] at h
    have hk' : k < ys.length := by simpa using hk
    have ih := checkMaxPrimePairWith_sound h.2 hk'
    have heq : j + 1 + k + 1 = j + (k + 1) + 1 := by omega
    rw [heq] at ih
    exact ih

/-- Checks distinctness and coprimality preservation across all pairs in a list suffix starting at
0-based index `i`. -/
def checkMaxPrimeAllPairs : ℕ → List ℕ → Bool
  | _, [] => true
  | i, x :: xs => checkMaxPrimePairWith i x (i + 1) xs && checkMaxPrimeAllPairs (i + 1) xs

private lemma checkMaxPrimeAllPairs_sound :
    ∀ {rest : List ℕ} {idx a b : ℕ},
      checkMaxPrimeAllPairs idx rest = true →
      a < b →
      b < rest.length →
      rest.getD a 0 ≠ rest.getD b 0 ∧
        (Nat.Coprime (idx + a + 1) (idx + b + 1) → Nat.Coprime (rest.getD a 0) (rest.getD b 0))
  | [], _, _, _, _, _, hb => by simp at hb
  | x :: xs, idx, 0, b + 1, h, _, hb => by
    simp only [checkMaxPrimeAllPairs, Bool.and_eq_true] at h
    have hb' : b < xs.length := by simpa using hb
    have hp := checkMaxPrimePairWith_sound h.1 hb'
    have heq1 : idx + 0 + 1 = idx + 1 := by omega
    have heq2 : idx + 1 + b + 1 = idx + (b + 1) + 1 := by omega
    rw [heq2] at hp
    rw [heq1]
    exact hp
  | x :: xs, idx, a + 1, b + 1, h, hab, hb => by
    simp only [checkMaxPrimeAllPairs, Bool.and_eq_true] at h
    have hab' : a < b := by omega
    have hb' : b < xs.length := by simpa using hb
    have ih := checkMaxPrimeAllPairs_sound h.2 hab' hb'
    have heq1 : idx + 1 + a + 1 = idx + (a + 1) + 1 := by omega
    have heq2 : idx + 1 + b + 1 = idx + (b + 1) + 1 := by omega
    rw [heq1, heq2] at ih
    exact ih

/-- Boolean validator checking that `seq` has length `hi` and that for every `n` with
`lo ≤ n ≤ hi`, the `n`-element prefix `i ↦ seq.getD i.val 0` defines an odd prime labeling of
`maxPrimeGraph n`. -/
def isValidMaxPrimePrefix (seq : List ℕ) (lo hi : ℕ) : Bool :=
  (seq.length == hi) && checkMaxPrimeEntries lo 0 seq && checkMaxPrimeAllPairs 0 seq

/-- Definitional unfolding of `isValidMaxPrimePrefix`. -/
theorem isValidMaxPrimePrefix_def (seq : List ℕ) (lo hi : ℕ) :
    isValidMaxPrimePrefix seq lo hi =
      ((seq.length == hi) && checkMaxPrimeEntries lo 0 seq &&
        checkMaxPrimeAllPairs 0 seq) := by rfl

/-- If `isValidMaxPrimePrefix seq lo hi = true`, then for every `n` with `lo ≤ n ≤ hi`, the
`n`-element prefix `i ↦ seq.getD i.val 0` is an odd prime labeling of `maxPrimeGraph n`. -/
theorem isOddPrimeLabeling_maxPrimeGraph_of_isValidMaxPrimePrefix {seq : List ℕ} {lo hi n : ℕ}
    (hvalid : isValidMaxPrimePrefix seq lo hi = true) (hlo : lo ≤ n) (hhi : n ≤ hi) :
    (maxPrimeGraph n).IsOddPrimeLabeling (fun i ↦ seq.getD i.val 0) := by
  rw [isValidMaxPrimePrefix_def] at hvalid
  simp only [Bool.and_eq_true, beq_iff_eq] at hvalid
  rcases hvalid with ⟨⟨hlen, hent⟩, hpairs⟩
  rw [isOddPrimeLabeling_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro u v huv
    dsimp only at huv
    have hu_lt : u.val < seq.length := by have := u.isLt; omega
    have hv_lt : v.val < seq.length := by have := v.isLt; omega
    rcases lt_trichotomy u.val v.val with hlt | heq | hgt
    · exfalso
      exact (checkMaxPrimeAllPairs_sound hpairs hlt hv_lt).1 huv
    · exact Fin.ext heq
    · exfalso
      exact (checkMaxPrimeAllPairs_sound hpairs hgt hu_lt).1 huv.symm
  · intro u
    rw [Fintype.card_fin, mem_oddLabelSet_iff]
    have hu_lt : u.val < seq.length := by have := u.isLt; omega
    have hu := checkMaxPrimeEntries_sound hent hu_lt
    exact ⟨hu.1, lt_of_lt_of_le hu.2 (by have := u.isLt; omega)⟩
  · intro u v hadj
    rw [maxPrimeGraph_adj] at hadj
    have hu_lt : u.val < seq.length := by have := u.isLt; omega
    have hv_lt : v.val < seq.length := by have := v.isLt; omega
    rcases lt_trichotomy u.val v.val with hlt | heq | hgt
    · exact (checkMaxPrimeAllPairs_sound hpairs hlt hv_lt).2 (by simpa using hadj.2)
    · exact False.elim (hadj.1 (Fin.ext heq))
    · exact ((checkMaxPrimeAllPairs_sound hpairs hgt hu_lt).2
        (by simpa using hadj.2.symm)).symm

/-- Soundness of `isValidMaxPrimePrefix`: if `isValidMaxPrimePrefix seq lo hi = true`,
then `maxPrimeGraph n` is odd prime for every `n` in `[lo, hi]`. -/
theorem isOddPrime_maxPrimeGraph_of_isValidMaxPrimePrefix {seq : List ℕ} {lo hi n : ℕ}
    (hvalid : isValidMaxPrimePrefix seq lo hi = true) (hlo : lo ≤ n) (hhi : n ≤ hi) :
    (maxPrimeGraph n).IsOddPrime :=
  isOddPrime_iff.mpr
    ⟨fun i ↦ seq.getD i.val 0,
      isOddPrimeLabeling_maxPrimeGraph_of_isValidMaxPrimePrefix hvalid hlo hhi⟩

end PrefixValidator

/-! ### Explicit odd prime labelings of `maxPrimeGraph n` for `n ≤ 50` -/

section OrderLeFifty

/-- Sequence of odd vertex labels assigned to order `n` (`n ≤ 50`), whose first `n` entries form
an odd prime labeling of `maxPrimeGraph n` (returning `[]` for `n = 0` or `n > 50`). -/
def maxPrimeTableRow (n : ℕ) : List ℕ :=
  if n = 0 then []
  else if n ≤ 4 then [1, 3, 5, 7]
  else if n ≤ 7 then [1, 3, 5, 9, 7, 11, 13]
  else if n ≤ 10 then [1, 3, 5, 9, 7, 15, 11, 13, 17, 19]
  else if n ≤ 12 then [1, 3, 5, 9, 7, 15, 11, 13, 17, 21, 19, 23]
  else if n ≤ 16 then [1, 3, 5, 9, 7, 15, 11, 13, 25, 21, 17, 23, 19, 27, 29, 31]
  else if n ≤ 17 then [1, 3, 5, 9, 7, 15, 11, 27, 25, 21, 13, 17, 19, 33, 23, 29, 31]
  else if n ≤ 22 then [1, 3, 5, 9, 7, 15, 11, 27, 25, 21, 17, 13, 19, 33, 35, 23, 29, 31, 37,
    39, 41, 43]
  else if n ≤ 27 then [1, 3, 5, 9, 7, 15, 11, 27, 25, 21, 13, 45, 17, 33, 35, 19, 23, 29, 31,
    37, 41, 39, 43, 47, 49, 51, 53]
  else if n ≤ 28 then [1, 3, 5, 9, 7, 15, 11, 27, 25, 21, 13, 45, 17, 33, 35, 19, 23, 29, 31,
    41, 55, 39, 37, 43, 49, 51, 47, 53]
  else if n ≤ 31 then [1, 3, 5, 9, 7, 15, 11, 27, 25, 21, 13, 45, 17, 33, 35, 57, 23, 19, 29,
    37, 55, 39, 31, 41, 49, 51, 43, 47, 53, 59, 61]
  else if n ≤ 33 then [1, 3, 5, 9, 7, 15, 11, 27, 25, 21, 13, 45, 17, 33, 35, 57, 23, 19, 29,
    63, 55, 39, 31, 37, 49, 51, 41, 43, 47, 53, 59, 61, 65]
  else if n ≤ 34 then [1, 3, 5, 9, 7, 15, 11, 27, 25, 21, 13, 45, 17, 33, 35, 23, 19, 29, 31,
    63, 55, 39, 37, 41, 49, 51, 43, 47, 53, 59, 61, 67, 65, 57]
  else if n ≤ 37 then [1, 3, 5, 9, 7, 15, 11, 27, 25, 21, 13, 45, 17, 33, 35, 23, 19, 29, 31,
    63, 55, 39, 37, 41, 49, 51, 43, 47, 53, 59, 61, 69, 65, 57, 67, 71, 73]
  else if n ≤ 38 then [1, 3, 5, 9, 7, 15, 11, 27, 25, 21, 13, 45, 17, 33, 35, 23, 19, 75, 29,
    63, 55, 39, 31, 37, 49, 51, 41, 43, 47, 53, 59, 69, 65, 57, 61, 67, 71, 73]
  else if n ≤ 40 then [1, 3, 5, 9, 7, 15, 11, 27, 25, 21, 13, 45, 17, 33, 35, 23, 19, 75, 29,
    63, 55, 39, 31, 37, 49, 51, 41, 43, 47, 53, 59, 69, 65, 57, 77, 61, 67, 71, 73, 79]
  else if n ≤ 42 then [1, 3, 5, 9, 7, 15, 11, 27, 25, 21, 13, 45, 17, 33, 35, 81, 19, 75, 23,
    63, 55, 39, 29, 31, 49, 51, 37, 41, 43, 47, 53, 59, 65, 57, 77, 61, 67, 69, 71, 73, 79, 83]
  else if n ≤ 43 then [1, 3, 5, 9, 7, 15, 11, 27, 25, 21, 13, 45, 17, 33, 35, 81, 19, 75, 23,
    63, 55, 39, 29, 31, 49, 51, 37, 41, 43, 47, 53, 59, 65, 57, 77, 61, 67, 69, 85, 71, 73, 79,
    83]
  else if n ≤ 45 then [1, 3, 5, 9, 7, 15, 11, 27, 25, 21, 13, 45, 17, 33, 35, 81, 19, 75, 23,
    63, 55, 39, 31, 29, 49, 51, 37, 41, 43, 47, 53, 59, 65, 57, 77, 61, 67, 69, 85, 71, 73, 79,
    83, 87, 89]
  else if n ≤ 46 then [1, 3, 5, 9, 7, 15, 11, 27, 25, 21, 29, 45, 17, 33, 35, 81, 19, 75, 23,
    63, 55, 39, 31, 65, 49, 51, 37, 13, 41, 91, 43, 47, 53, 57, 77, 59, 61, 69, 85, 67, 71, 73,
    79, 87, 83, 89]
  else if n ≤ 47 then [1, 3, 5, 9, 7, 15, 11, 27, 25, 21, 29, 45, 17, 33, 35, 81, 19, 75, 23,
    63, 55, 39, 31, 65, 49, 51, 37, 13, 41, 91, 43, 47, 53, 57, 77, 59, 61, 69, 85, 67, 71, 73,
    79, 87, 83, 93, 89]
  else if n ≤ 49 then [1, 3, 5, 9, 7, 15, 11, 27, 25, 21, 29, 45, 17, 33, 35, 81, 59, 75, 23,
    63, 55, 39, 31, 65, 49, 51, 37, 13, 41, 91, 43, 47, 19, 53, 77, 57, 61, 69, 85, 67, 71, 73,
    79, 87, 83, 93, 89, 95, 97]
  else if n ≤ 50 then [1, 3, 5, 9, 7, 15, 11, 27, 25, 21, 29, 45, 17, 33, 35, 81, 59, 75, 23,
    63, 55, 39, 31, 65, 49, 51, 37, 99, 41, 91, 43, 47, 19, 53, 77, 57, 61, 69, 85, 67, 71, 73,
    79, 87, 83, 93, 89, 95, 97, 13]
  else []

/-- Explicit vertex labeling `Fin n → ℕ` assigning to vertex `i` of `maxPrimeGraph n` the `i`-th
entry of `maxPrimeTableRow n` (with fallback `0` if `n > 50`). -/
def maxPrimeLabelingTable (n : ℕ) (i : Fin n) : ℕ :=
  (maxPrimeTableRow n).getD i.val 0

/-- Definitional unfolding of `maxPrimeLabelingTable`. -/
theorem maxPrimeLabelingTable_def (n : ℕ) :
    maxPrimeLabelingTable n = fun i : Fin n ↦ (maxPrimeTableRow n).getD i.val 0 := by rfl

@[simp, grind =]
theorem maxPrimeLabelingTable_apply (n : ℕ) (i : Fin n) :
    maxPrimeLabelingTable n i = (maxPrimeTableRow n).getD i.val 0 := by rfl

private lemma valid_row_0 : isValidMaxPrimePrefix (maxPrimeTableRow 0) 0 0 = true := by decide
private lemma valid_row_4 : isValidMaxPrimePrefix (maxPrimeTableRow 4) 1 4 = true := by decide
private lemma valid_row_7 : isValidMaxPrimePrefix (maxPrimeTableRow 7) 5 7 = true := by decide
private lemma valid_row_10 :
    isValidMaxPrimePrefix (maxPrimeTableRow 10) 8 10 = true := by decide
private lemma valid_row_12 :
    isValidMaxPrimePrefix (maxPrimeTableRow 12) 11 12 = true := by decide
private lemma valid_row_16 :
    isValidMaxPrimePrefix (maxPrimeTableRow 16) 13 16 = true := by decide
private lemma valid_row_17 :
    isValidMaxPrimePrefix (maxPrimeTableRow 17) 17 17 = true := by decide
private lemma valid_row_22 :
    isValidMaxPrimePrefix (maxPrimeTableRow 22) 18 22 = true := by decide
private lemma valid_row_27 :
    isValidMaxPrimePrefix (maxPrimeTableRow 27) 23 27 = true := by decide
private lemma valid_row_28 :
    isValidMaxPrimePrefix (maxPrimeTableRow 28) 28 28 = true := by decide
private lemma valid_row_31 :
    isValidMaxPrimePrefix (maxPrimeTableRow 31) 29 31 = true := by decide
private lemma valid_row_33 :
    isValidMaxPrimePrefix (maxPrimeTableRow 33) 32 33 = true := by decide
private lemma valid_row_34 :
    isValidMaxPrimePrefix (maxPrimeTableRow 34) 34 34 = true := by decide
private lemma valid_row_37 :
    isValidMaxPrimePrefix (maxPrimeTableRow 37) 35 37 = true := by decide
private lemma valid_row_38 :
    isValidMaxPrimePrefix (maxPrimeTableRow 38) 38 38 = true := by decide
private lemma valid_row_40 :
    isValidMaxPrimePrefix (maxPrimeTableRow 40) 39 40 = true := by decide
private lemma valid_row_42 :
    isValidMaxPrimePrefix (maxPrimeTableRow 42) 41 42 = true := by decide
private lemma valid_row_43 :
    isValidMaxPrimePrefix (maxPrimeTableRow 43) 43 43 = true := by decide
private lemma valid_row_45 :
    isValidMaxPrimePrefix (maxPrimeTableRow 45) 44 45 = true := by decide
private lemma valid_row_46 :
    isValidMaxPrimePrefix (maxPrimeTableRow 46) 46 46 = true := by decide
private lemma valid_row_47 :
    isValidMaxPrimePrefix (maxPrimeTableRow 47) 47 47 = true := by decide
private lemma valid_row_49 :
    isValidMaxPrimePrefix (maxPrimeTableRow 49) 48 49 = true := by decide
private lemma valid_row_50 :
    isValidMaxPrimePrefix (maxPrimeTableRow 50) 50 50 = true := by decide

private lemma exists_valid_of_ite {n lo hi : ℕ} {P : Prop} [Decidable P] {a b : List ℕ}
    (ha : P → lo ≤ n ∧ n ≤ hi ∧ isValidMaxPrimePrefix a lo hi = true)
    (hb : ¬ P → ∃ lo' hi', lo' ≤ n ∧ n ≤ hi' ∧ isValidMaxPrimePrefix b lo' hi' = true) :
    ∃ lo' hi', lo' ≤ n ∧ n ≤ hi' ∧
      isValidMaxPrimePrefix (if P then a else b) lo' hi' = true := by
  by_cases h : P
  · simp only [h, ↓reduceIte]; exact ⟨lo, hi, ha h⟩
  · simp only [h, ↓reduceIte]; exact hb h

/-- For every `n ≤ 50`, `maxPrimeLabelingTable n` is a valid odd prime labeling of
`maxPrimeGraph n`. -/
theorem isOddPrimeLabeling_maxPrimeLabelingTable {n : ℕ} (hn : n ≤ 50) :
    (maxPrimeGraph n).IsOddPrimeLabeling (maxPrimeLabelingTable n) := by
  have hrow : ∃ lo hi,
      lo ≤ n ∧ n ≤ hi ∧ isValidMaxPrimePrefix (maxPrimeTableRow n) lo hi = true := by
    rw [maxPrimeTableRow]
    refine exists_valid_of_ite (fun _ ↦ ⟨by omega, by omega, valid_row_0⟩) fun _ ↦ ?_
    refine exists_valid_of_ite (fun _ ↦ ⟨by omega, by omega, valid_row_4⟩) fun _ ↦ ?_
    refine exists_valid_of_ite (fun _ ↦ ⟨by omega, by omega, valid_row_7⟩) fun _ ↦ ?_
    refine exists_valid_of_ite (fun _ ↦ ⟨by omega, by omega, valid_row_10⟩) fun _ ↦ ?_
    refine exists_valid_of_ite (fun _ ↦ ⟨by omega, by omega, valid_row_12⟩) fun _ ↦ ?_
    refine exists_valid_of_ite (fun _ ↦ ⟨by omega, by omega, valid_row_16⟩) fun _ ↦ ?_
    refine exists_valid_of_ite (fun _ ↦ ⟨by omega, by omega, valid_row_17⟩) fun _ ↦ ?_
    refine exists_valid_of_ite (fun _ ↦ ⟨by omega, by omega, valid_row_22⟩) fun _ ↦ ?_
    refine exists_valid_of_ite (fun _ ↦ ⟨by omega, by omega, valid_row_27⟩) fun _ ↦ ?_
    refine exists_valid_of_ite (fun _ ↦ ⟨by omega, by omega, valid_row_28⟩) fun _ ↦ ?_
    refine exists_valid_of_ite (fun _ ↦ ⟨by omega, by omega, valid_row_31⟩) fun _ ↦ ?_
    refine exists_valid_of_ite (fun _ ↦ ⟨by omega, by omega, valid_row_33⟩) fun _ ↦ ?_
    refine exists_valid_of_ite (fun _ ↦ ⟨by omega, by omega, valid_row_34⟩) fun _ ↦ ?_
    refine exists_valid_of_ite (fun _ ↦ ⟨by omega, by omega, valid_row_37⟩) fun _ ↦ ?_
    refine exists_valid_of_ite (fun _ ↦ ⟨by omega, by omega, valid_row_38⟩) fun _ ↦ ?_
    refine exists_valid_of_ite (fun _ ↦ ⟨by omega, by omega, valid_row_40⟩) fun _ ↦ ?_
    refine exists_valid_of_ite (fun _ ↦ ⟨by omega, by omega, valid_row_42⟩) fun _ ↦ ?_
    refine exists_valid_of_ite (fun _ ↦ ⟨by omega, by omega, valid_row_43⟩) fun _ ↦ ?_
    refine exists_valid_of_ite (fun _ ↦ ⟨by omega, by omega, valid_row_45⟩) fun _ ↦ ?_
    refine exists_valid_of_ite (fun _ ↦ ⟨by omega, by omega, valid_row_46⟩) fun _ ↦ ?_
    refine exists_valid_of_ite (fun _ ↦ ⟨by omega, by omega, valid_row_47⟩) fun _ ↦ ?_
    refine exists_valid_of_ite (fun _ ↦ ⟨by omega, by omega, valid_row_49⟩) fun _ ↦ ?_
    refine exists_valid_of_ite (fun _ ↦ ⟨by omega, by omega, valid_row_50⟩) fun _ ↦ ?_
    omega
  rcases hrow with ⟨lo, hi, hlo, hhi, hv⟩
  rw [maxPrimeLabelingTable_def]
  exact isOddPrimeLabeling_maxPrimeGraph_of_isValidMaxPrimePrefix hv hlo hhi

/-- For every `n ≤ 50`, the maximal prime graph `maxPrimeGraph n` is odd prime. -/
theorem isOddPrime_maxPrimeGraph_of_le_fifty {n : ℕ} (hn : n ≤ 50) :
    (maxPrimeGraph n).IsOddPrime :=
  isOddPrime_iff.mpr ⟨maxPrimeLabelingTable n, isOddPrimeLabeling_maxPrimeLabelingTable hn⟩

/-- Every prime-labeled finite simple graph on at most `50` vertices is odd prime. -/
theorem isOddPrime_of_isPrimeLabeled_of_card_le_fifty {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsPrimeLabeled) (hcard : Fintype.card V ≤ 50) :
    G.IsOddPrime :=
  isOddPrime_of_isPrimeLabeled_of_isOddPrime_maxPrimeGraph hG
    (isOddPrime_maxPrimeGraph_of_le_fifty hcard)

end OrderLeFifty

end Papers.arxiv_2208_08488
