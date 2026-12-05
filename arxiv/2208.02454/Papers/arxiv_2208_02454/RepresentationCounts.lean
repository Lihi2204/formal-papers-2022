module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanathat Dechakulkamjorn, Nithi
   Rungtanapirom, "An algebraic approach to count the number of representations of an integer by
   the quadratic form $x^2+ay^2$ for certain values of $a$", arXiv:2208.02454 (v1,
   arXiv:2208.02454v1), https://arxiv.org/abs/2208.02454. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Papers.arxiv_2208_02454.CubicCriterion
public import Papers.arxiv_2208_02454.Defs
public import Papers.arxiv_2208_02454.Eisenstein
public import Papers.arxiv_2208_02454.LargeHeegner
public import Papers.arxiv_2208_02454.NormCount
public import TauCeti.NumberTheory.BinaryQuadraticForm.Basic
public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol

/-!
# Main Representation-Count Theorem A, Carrier Bridges, and Benchmarks

Assembles under standard Lean axioms the Introduction summary Theorem A (`thmABC` I–V) of
`arXiv:2208.02454v1`, canonical carrier bridges to `TauCeti.BinaryQuadraticForm`, Legendre
quadratic residues, and `ZMod` cubic residues, joint non-vacuity checks across all regimes
($a \in \{1, 2, 3, 7, 11, 19, 27\}$), and complete coordinate-swap verification for Example 3.7.

## Main declarations (`Papers.«arxiv-2208.02454»`)

* Carrier bridges: `mem_quadFormSolutions_iff_binaryQuadraticForm_eval`,
  `kroneckerSym_eq_one_iff_quadraticResidue_of_odd_prime`,
  `nonRepresentableQRPart_eq_prod_quadraticResidue`, `nonCubicResidueSplitPart_eq_prod_zmod`.
* Theorem A (`thmABC` I–V): `theoremA_partI`, `theoremA_partII`, `theoremA_partIII`,
  `theoremA_partIV`, `theoremA_partV`, `theoremA`.
* Non-vacuity and Example 3.7 erratum benchmarks: `ncard_quadFormSolutions_four_three`,
  `ncard_quadFormSolutions_seven_three`, `quadFormSolutions_five_three_eq_empty`,
  `ncard_quadFormSolutions_twelve_eleven`, `ncard_quadFormSolutions_fifteen_eleven`,
  `quadFormSolutions_three_eleven_eq_empty`, `ncard_quadFormSolutions_twentyThree_nineteen`,
  `quadFormSolutions_five_nineteen_eq_empty`, `ncard_quadFormSolutions_thirtySix_twentySeven`,
  `quadFormSolutions_six_twentySeven_eq_empty`, `ncard_quadFormSolutions_twentyEight_twentySeven`,
  `ncard_quadFormSolutions_thirtyOne_twentySeven`, `quadFormSolutions_seven_twentySeven_eq_empty`,
  and `not_mem_quadFormSolutions_437805_11_displayed_pairs`.

## Source correspondence (`main.tex`, `arXiv:2208.02454v1`)

* Section 1 (`thmABC`, L591–633): `theoremA_partI`, `theoremA_partII`, `theoremA_partIII`,
  `theoremA_partIV`, `theoremA_partV`, `theoremA`.
* Section 3.2 (`thm:Xan-11`, L779) & Section 4 (`thm:Xan-27`, L892):
  `nonRepresentableQRPart_eq_prod_quadraticResidue`, `nonCubicResidueSplitPart_eq_prod_zmod`.
* Example 3.7 (L791): `not_mem_quadFormSolutions_437805_11_displayed_pairs`.
-/

public section

namespace Papers.arxiv_2208_02454

/-! ### Part 1: Canonical carrier and residue bridges -/

section Bridges

/-- Membership in `quadFormSolutions n a` coincides with evaluation of the diagonal
`TauCeti.BinaryQuadraticForm ℤ` form `⟨1, 0, a⟩` at `(x, y)` equaling `n`. -/
theorem mem_quadFormSolutions_iff_binaryQuadraticForm_eval {n a : ℕ} {p : ℤ × ℤ} :
    p ∈ quadFormSolutions n a ↔
      (⟨1, 0, (a : ℤ)⟩ : TauCeti.BinaryQuadraticForm ℤ).eval p.1 p.2 = (n : ℤ) := by
  rw [mem_quadFormSolutions, TauCeti.BinaryQuadraticForm.eval_mk]
  ring_nf

/-- For an odd prime `a` and natural number `q`, `TauCeti.kroneckerSym (q : ℤ) a = 1` holds if
and only if `q` is a nonzero quadratic residue modulo `a`. -/
theorem kroneckerSym_eq_one_iff_quadraticResidue_of_odd_prime {a q : ℕ} (ha : a.Prime)
    (ha2 : a ≠ 2) :
    TauCeti.kroneckerSym (q : ℤ) a = 1 ↔ (q : ZMod a) ≠ 0 ∧ IsSquare (q : ZMod a) := by
  have : Fact a.Prime := ⟨ha⟩
  change TauCeti.kroneckerSym (q : ℤ) (a : ℕ) = 1 ↔ _
  rw [TauCeti.kroneckerSym_eq_legendreSym (q : ℤ) a ha2]
  by_cases hq0 : ((q : ℤ) : ZMod a) = 0
  · have hq0' : (q : ZMod a) = 0 := by simpa using hq0
    have hleg0 : legendreSym a (q : ℤ) = 0 := (legendreSym.eq_zero_iff a (q : ℤ)).mpr hq0
    simp [hq0', hleg0]
  · have hq0' : (q : ZMod a) ≠ 0 := by simpa using hq0
    rw [legendreSym.eq_one_iff a hq0]
    exact ⟨fun hs ↦ ⟨hq0', by simpa using hs⟩, fun ⟨_, hs⟩ ↦ by simpa using hs⟩

private lemma prime_of_heegner_ge_eleven' {a : ℕ} (ha : a ∈ TauCeti.heegnerNumbers)
    (ha11 : 11 ≤ a) : a.Prime := by
  rw [TauCeti.mem_heegnerNumbers] at ha
  rcases ha with rfl | rfl | rfl | rfl | h
  · omega
  · omega
  · omega
  · omega
  · rcases h with rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide
    · rw [Nat.prime_def_lt']
      refine ⟨by decide, fun m hm _ ⟨k, hk⟩ ↦ ?_⟩
      rcases (by by_contra! h; nlinarith : m ≤ 12 ∨ k ≤ 12) with h | h
      · interval_cases m <;> omega
      · interval_cases k <;> omega

/-- For any Heegner number `a ≥ 11`, `nonRepresentableQRPart n a` equals the product over prime
factors `q ∣ n` that are nonzero quadratic residues modulo `a` and not representable as
`x ^ 2 + a * y ^ 2` over `ℤ`. -/
theorem nonRepresentableQRPart_eq_prod_quadraticResidue (n : ℕ) {a : ℕ}
    (ha : a ∈ TauCeti.heegnerNumbers) (ha11 : 11 ≤ a)
    [DecidablePred (fun q : ℕ ↦ ((q : ZMod a) ≠ 0 ∧ IsSquare (q : ZMod a)) ∧
      ¬ (∃ x y : ℤ, (q : ℤ) = x ^ 2 + (a : ℤ) * y ^ 2))] :
    nonRepresentableQRPart n a =
      ∏ q ∈ n.primeFactors.filter (fun q : ℕ ↦
        ((q : ZMod a) ≠ 0 ∧ IsSquare (q : ZMod a)) ∧
          ¬ (∃ x y : ℤ, (q : ℤ) = x ^ 2 + (a : ℤ) * y ^ 2)),
        q ^ n.factorization q := by
  classical
  have ha_prime : a.Prime := prime_of_heegner_ge_eleven' ha ha11
  have ha2 : a ≠ 2 := by omega
  rw [nonRepresentableQRPart_def]
  refine Finset.prod_congr (Finset.ext fun q ↦ ?_) fun _ _ ↦ rfl
  simp only [Finset.mem_filter,
    kroneckerSym_eq_one_iff_quadraticResidue_of_odd_prime ha_prime ha2]

/-- `nonCubicResidueSplitPart n` equals the product over prime factors `q ∣ n` with
`q ≡ 1 (mod 3)` such that `2` is not a cubic residue in `ZMod q`. -/
theorem nonCubicResidueSplitPart_eq_prod_zmod (n : ℕ)
    [DecidablePred (fun q : ℕ ↦ q % 3 = 1 ∧ ¬ (∃ x : ZMod q, x ^ 3 = 2))] :
    nonCubicResidueSplitPart n =
      ∏ q ∈ n.primeFactors.filter (fun q : ℕ ↦ q % 3 = 1 ∧ ¬ (∃ x : ZMod q, x ^ 3 = 2)),
        q ^ n.factorization q := by
  classical
  rw [nonCubicResidueSplitPart_def]
  refine Finset.prod_congr (Finset.ext fun q ↦ ?_) fun _ _ ↦ rfl
  rw [Finset.mem_filter, Finset.mem_filter]
  refine and_congr_right fun hq ↦ and_congr_right fun hq3 ↦ not_congr ?_
  have hqp := Nat.prime_of_mem_primeFactors hq
  exact isCubicResidueMod_two_prime_iff hqp (by omega)

end Bridges

/-! ### Part 2: Introduction Summary Theorem A (`thmABC` I–V) -/

section TheoremA

/-- Theorem A, Part (I): representation counts for `x ^ 2 + y ^ 2 = n` and
`x ^ 2 + 2 * y ^ 2 = n` (`n ≠ 0`). -/
theorem theoremA_partI {n : ℕ} (hn : n ≠ 0) :
    ((quadFormSolutions n 1).ncard : ℤ) =
        4 * ∑ c ∈ n.divisors, TauCeti.kroneckerSym (-4) c ∧
      ((quadFormSolutions n 2).ncard : ℤ) =
        2 * ∑ c ∈ n.divisors, TauCeti.kroneckerSym (-2) c :=
  ⟨ncard_quadFormSolutions_one hn, ncard_quadFormSolutions_two hn⟩

/-- Theorem A, Part (II): representation counts for `x ^ 2 + 3 * y ^ 2 = n` (`n ≠ 0`) for even
and odd `n`. -/
theorem theoremA_partII {n : ℕ} (hn : n ≠ 0) :
    (Even n → ((quadFormSolutions n 3).ncard : ℤ) =
        6 * ∑ c ∈ n.divisors, TauCeti.kroneckerSym c 3) ∧
      (Odd n → ((quadFormSolutions n 3).ncard : ℤ) =
        2 * ∑ c ∈ n.divisors, TauCeti.kroneckerSym c 3) :=
  ⟨fun he ↦ ncard_quadFormSolutions_three_of_even hn he,
   fun ho ↦ ncard_quadFormSolutions_three_of_odd ho⟩

/-- Theorem A, Part (III): representation counts for `x ^ 2 + 7 * y ^ 2 = n` (`n ≠ 0`) when
`4 ∣ n`, when `n` is even with `¬ 4 ∣ n`, and when `n` is odd. -/
theorem theoremA_partIII {n : ℕ} (hn : n ≠ 0) :
    (4 ∣ n → ((quadFormSolutions n 7).ncard : ℤ) =
        2 * ∑ c ∈ (n / 4).divisors, TauCeti.kroneckerSym c 7) ∧
      (Even n → ¬ 4 ∣ n → quadFormSolutions n 7 = ∅) ∧
      (Odd n → ((quadFormSolutions n 7).ncard : ℤ) =
        2 * ∑ c ∈ n.divisors, TauCeti.kroneckerSym c 7) :=
  ⟨fun hn4 ↦ ncard_quadFormSolutions_seven_of_four_dvd hn hn4,
   fun he hn4 ↦ quadFormSolutions_seven_eq_empty_of_even_of_not_four_dvd he hn4,
   fun ho ↦ ncard_quadFormSolutions_seven_of_odd ho⟩

/-- Theorem A, Part (IV): for every Heegner number `a ≥ 11`, `|X(n, a)| = |Y(n, a)|` when `n`
is even, and `|X(n, a)| = (1 / 3) * (1 + 2 * (τ(n_q) / 3) / τ(n_q)) * |Y(n, a)|` when `n` is
odd. -/
theorem theoremA_partIV {n a : ℕ} [NeZero a] (ha : a ∈ TauCeti.heegnerNumbers) (ha11 : 11 ≤ a) :
    (Even n → (quadFormSolutions n a).ncard = (normSolutions n a).ncard) ∧
      (Odd n → ((quadFormSolutions n a).ncard : ℚ) =
        (1 / 3 : ℚ) *
          (1 + 2 * ((TauCeti.kroneckerSym
              (ArithmeticFunction.sigma 0 (nonRepresentableQRPart n a)) 3 : ℚ) /
            (ArithmeticFunction.sigma 0 (nonRepresentableQRPart n a) : ℚ))) *
          ((normSolutions n a).ncard : ℚ)) :=
  ⟨fun he ↦ ncard_quadFormSolutions_eq_ncard_normSolutions_of_heegner_ge_eleven_of_even ha ha11 he,
   fun ho ↦ ncard_quadFormSolutions_of_heegner_ge_eleven_of_odd ha ha11 ho⟩

/-- Theorem A, Part (V): representation counts for `x ^ 2 + 27 * y ^ 2 = n` when `3 ∣ n`, when
`¬ 3 ∣ n` and `Even n`, and when `Nat.Coprime 6 n`. -/
theorem theoremA_partV (n : ℕ) :
    ((3 ∣ n → (quadFormSolutions n 27).Nonempty → 9 ∣ n) ∧
        (9 ∣ n → (quadFormSolutions n 27).ncard = (quadFormSolutions (n / 9) 3).ncard)) ∧
      (¬ 3 ∣ n → Even n → ((quadFormSolutions n 27).ncard : ℚ) =
        (1 / 3 : ℚ) * ((quadFormSolutions n 3).ncard : ℚ)) ∧
      (Nat.Coprime 6 n → ((quadFormSolutions n 27).ncard : ℚ) =
        (1 / 3 : ℚ) * (1 + 2 * ((TauCeti.kroneckerSym
            (ArithmeticFunction.sigma 0 (nonCubicResidueSplitPart n)) 3 : ℚ) /
          (ArithmeticFunction.sigma 0 (nonCubicResidueSplitPart n) : ℚ))) *
          ((quadFormSolutions n 3).ncard : ℚ)) :=
  ⟨⟨fun hn3 hne ↦ nine_dvd_of_three_dvd_of_nonempty_quadFormSolutions_twentySeven hn3 hne,
    fun hn9 ↦ ncard_quadFormSolutions_twentySeven_of_nine_dvd hn9⟩,
   fun hn3 he ↦ ncard_quadFormSolutions_twentySeven_of_not_three_dvd_of_even hn3 he,
   fun hcop ↦ ncard_quadFormSolutions_twentySeven_of_coprime_six hcop⟩

/-- Main Introduction Theorem A (`thmABC`, I–V) combining all representation-count formulas for
`x ^ 2 + a * y ^ 2 = n` with `n ≠ 0` across `a ∈ {1, 2}`, `a = 3`, `a = 7`, Heegner `a ≥ 11`,
and `a = 27`. -/
theorem theoremA {n a : ℕ} [NeZero a] (hn : n ≠ 0) (ha : a ∈ TauCeti.heegnerNumbers)
    (ha11 : 11 ≤ a) :
    (((quadFormSolutions n 1).ncard : ℤ) =
        4 * ∑ c ∈ n.divisors, TauCeti.kroneckerSym (-4) c ∧
      ((quadFormSolutions n 2).ncard : ℤ) =
        2 * ∑ c ∈ n.divisors, TauCeti.kroneckerSym (-2) c) ∧
    ((Even n → ((quadFormSolutions n 3).ncard : ℤ) =
        6 * ∑ c ∈ n.divisors, TauCeti.kroneckerSym c 3) ∧
      (Odd n → ((quadFormSolutions n 3).ncard : ℤ) =
        2 * ∑ c ∈ n.divisors, TauCeti.kroneckerSym c 3)) ∧
    ((4 ∣ n → ((quadFormSolutions n 7).ncard : ℤ) =
        2 * ∑ c ∈ (n / 4).divisors, TauCeti.kroneckerSym c 7) ∧
      (Even n → ¬ 4 ∣ n → quadFormSolutions n 7 = ∅) ∧
      (Odd n → ((quadFormSolutions n 7).ncard : ℤ) =
        2 * ∑ c ∈ n.divisors, TauCeti.kroneckerSym c 7)) ∧
    ((Even n → (quadFormSolutions n a).ncard = (normSolutions n a).ncard) ∧
      (Odd n → ((quadFormSolutions n a).ncard : ℚ) =
        (1 / 3 : ℚ) *
          (1 + 2 * ((TauCeti.kroneckerSym
              (ArithmeticFunction.sigma 0 (nonRepresentableQRPart n a)) 3 : ℚ) /
            (ArithmeticFunction.sigma 0 (nonRepresentableQRPart n a) : ℚ))) *
          ((normSolutions n a).ncard : ℚ))) ∧
    (((3 ∣ n → (quadFormSolutions n 27).Nonempty → 9 ∣ n) ∧
        (9 ∣ n → (quadFormSolutions n 27).ncard = (quadFormSolutions (n / 9) 3).ncard)) ∧
      (¬ 3 ∣ n → Even n → ((quadFormSolutions n 27).ncard : ℚ) =
        (1 / 3 : ℚ) * ((quadFormSolutions n 3).ncard : ℚ)) ∧
      (Nat.Coprime 6 n → ((quadFormSolutions n 27).ncard : ℚ) =
        (1 / 3 : ℚ) * (1 + 2 * ((TauCeti.kroneckerSym
            (ArithmeticFunction.sigma 0 (nonCubicResidueSplitPart n)) 3 : ℚ) /
          (ArithmeticFunction.sigma 0 (nonCubicResidueSplitPart n) : ℚ))) *
          ((quadFormSolutions n 3).ncard : ℚ))) :=
  ⟨theoremA_partI hn, theoremA_partII hn, theoremA_partIII hn, theoremA_partIV ha ha11,
    theoremA_partV n⟩

end TheoremA

/-! ### Part 3: Concrete non-vacuity benchmarks and Example 3.7 erratum disproof -/

section BenchmarksAndErrata

private lemma kroneckerSym_eq_one_mod_prime {a q : ℕ} (ha : a.Prime) (ha2 : a ≠ 2)
    (r : ZMod a) (hq : (q : ZMod a) ≠ 0) (hr : r * r = (q : ZMod a)) :
    TauCeti.kroneckerSym (q : ℤ) a = 1 :=
  (kroneckerSym_eq_one_iff_quadraticResidue_of_odd_prime ha ha2).mpr ⟨hq, r, hr.symm⟩

private lemma kroneckerSym_int_three_of_mod_eq_one {k : ℤ} (hk : k % 3 = 1) :
    TauCeti.kroneckerSym k 3 = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  change TauCeti.kroneckerSym k (3 : ℕ) = 1
  rw [TauCeti.kroneckerSym_eq_legendreSym k 3 (by decide), legendreSym.mod 3 k,
    show k % (3 : ℕ) = 1 from hk]
  simp

private lemma kroneckerSym_int_three_of_mod_eq_two {k : ℤ} (hk : k % 3 = 2) :
    TauCeti.kroneckerSym k 3 = -1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  change TauCeti.kroneckerSym k (3 : ℕ) = -1
  rw [TauCeti.kroneckerSym_eq_legendreSym k 3 (by decide), legendreSym.mod 3 k,
    show k % (3 : ℕ) = 2 from hk]
  rw [legendreSym.at_two (by decide)]
  decide

private lemma kroneckerSym_two_mod_three_eq_eight {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3) :
    TauCeti.kroneckerSym 2 p = -1 := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  rw [TauCeti.kroneckerSym_eq_jacobiSym 2 hodd, jacobiSym.at_two hodd,
    ZMod.χ₈_nat_eq_if_mod_eight, ite_eq_right (by omega : p % 2 ≠ 0),
    ite_eq_right (by omega : ¬ (p % 8 = 1 ∨ p % 8 = 7))]

/-- Benchmark for `a = 3`, even `n`: `(2, 0) ∈ X(4, 3)` and `|X(4, 3)| = 6`. -/
theorem ncard_quadFormSolutions_four_three :
    (2, 0) ∈ quadFormSolutions 4 3 ∧ (quadFormSolutions 4 3).ncard = 6 := by
  have h := ncard_quadFormSolutions_three_of_even (n := 4) (by decide) (by decide)
  have hdiv : (4 : ℕ).divisors = {1, 2, 4} := by decide
  rw [hdiv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Nat.cast_one, Nat.cast_ofNat, Nat.cast_ofNat, TauCeti.kroneckerSym_one_left,
    kroneckerSym_int_three_of_mod_eq_two (k := 2) (by decide),
    kroneckerSym_int_three_of_mod_eq_one (k := 4) (by decide)] at h
  exact ⟨mem_quadFormSolutions.mpr (by norm_num),
    by exact_mod_cast (by linarith : ((quadFormSolutions 4 3).ncard : ℤ) = 6)⟩

/-- Benchmark for `a = 3`, odd `n`: `(2, 1) ∈ X(7, 3)` and `|X(7, 3)| = 4`. -/
theorem ncard_quadFormSolutions_seven_three :
    (2, 1) ∈ quadFormSolutions 7 3 ∧ (quadFormSolutions 7 3).ncard = 4 := by
  have h := ncard_quadFormSolutions_three_of_odd (n := 7) (by decide)
  have hdiv : (7 : ℕ).divisors = {1, 7} := by decide
  rw [hdiv, Finset.sum_insert (by decide), Finset.sum_singleton, Nat.cast_one, Nat.cast_ofNat,
    TauCeti.kroneckerSym_one_left,
    kroneckerSym_int_three_of_mod_eq_one (k := 7) (by decide)] at h
  exact ⟨mem_quadFormSolutions.mpr (by norm_num),
    by exact_mod_cast (by linarith : ((quadFormSolutions 7 3).ncard : ℤ) = 4)⟩

/-- Empty benchmark for `a = 3`, odd `n`: `X(5, 3) = ∅` and `|X(5, 3)| = 0`. -/
theorem quadFormSolutions_five_three_eq_empty :
    quadFormSolutions 5 3 = ∅ ∧ (quadFormSolutions 5 3).ncard = 0 := by
  have h := ncard_quadFormSolutions_three_of_odd (n := 5) (by decide)
  have hdiv : (5 : ℕ).divisors = {1, 5} := by decide
  rw [hdiv, Finset.sum_insert (by decide), Finset.sum_singleton, Nat.cast_one, Nat.cast_ofNat,
    TauCeti.kroneckerSym_one_left,
    kroneckerSym_int_three_of_mod_eq_two (k := 5) (by decide)] at h
  have h0 : (quadFormSolutions 5 3).ncard = 0 := by
    exact_mod_cast (by linarith : ((quadFormSolutions 5 3).ncard : ℤ) = 0)
  exact ⟨(Set.ncard_eq_zero (finite_quadFormSolutions 5 3)).mp h0, h0⟩

/-- Benchmark for `a = 11`, even `n`: `(1, 1) ∈ X(12, 11)` and `|X(12, 11)| = |Y(12, 11)| = 4`. -/
theorem ncard_quadFormSolutions_twelve_eleven :
    (1, 1) ∈ quadFormSolutions 12 11 ∧
      (quadFormSolutions 12 11).ncard = (normSolutions 12 11).ncard ∧
      (quadFormSolutions 12 11).ncard = 4 := by
  have ha11 : 11 ∈ TauCeti.heegnerNumbers := TauCeti.mem_heegnerNumbers.mpr (by decide)
  have hxy := ncard_quadFormSolutions_eq_ncard_normSolutions_of_heegner_ge_eleven_of_even
    (n := 12) ha11 (by decide) (by decide)
  have hy := ncard_normSolutions_eq_mul_sum_divisors_of_mod_four_eq_three ha11 (n := 12)
    (by decide) (by decide)
  have hdiv : (12 : ℕ).divisors = {1, 2, 3, 4, 6, 12} := by decide
  have hk2 : TauCeti.kroneckerSym 2 11 = -1 :=
    kroneckerSym_two_mod_three_eq_eight (by decide) (by decide)
  have hk3 : TauCeti.kroneckerSym 3 11 = 1 :=
    kroneckerSym_eq_one_mod_prime (by decide) (by decide) 5 (by decide) (by decide)
  have hk4 : TauCeti.kroneckerSym 4 11 = 1 := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num, TauCeti.kroneckerSym_pow_left, hk2]; norm_num
  have hk6 : TauCeti.kroneckerSym 6 11 = -1 := by
    rw [show (6 : ℤ) = 2 * 3 by norm_num, TauCeti.kroneckerSym_mul_left (by decide) (by decide),
      hk2, hk3]; norm_num
  have hk12 : TauCeti.kroneckerSym 12 11 = 1 := by
    rw [show (12 : ℤ) = 2 * 6 by norm_num, TauCeti.kroneckerSym_mul_left (by decide) (by decide),
      hk2, hk6]; norm_num
  rw [natCard_units_ringOfIntegers_neg (TauCeti.squarefree_of_mem_heegnerNumbers ha11),
    show (if (11 : ℕ) = 1 then 4 else if (11 : ℕ) = 3 then 6 else 2) = 2 from rfl, hdiv,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hy
  change ((normSolutions 12 11).ncard : ℤ) = 2 * (TauCeti.kroneckerSym 1 11 +
    (TauCeti.kroneckerSym 2 11 + (TauCeti.kroneckerSym 3 11 + (TauCeti.kroneckerSym 4 11 +
      (TauCeti.kroneckerSym 6 11 + TauCeti.kroneckerSym 12 11))))) at hy
  rw [TauCeti.kroneckerSym_one_left, hk2, hk3, hk4, hk6, hk12] at hy
  have hy4 : (normSolutions 12 11).ncard = 4 := by
    exact_mod_cast (by linarith : ((normSolutions 12 11).ncard : ℤ) = 4)
  exact ⟨mem_quadFormSolutions.mpr (by norm_num), hxy, hxy.trans hy4⟩

private lemma small_ne_sq_add_eleven_mul_sq' {q : ℤ} (hq : q = 3 ∨ q = 5) (x y : ℤ) :
    q ≠ x ^ 2 + 11 * y ^ 2 := fun h ↦ by
  rcases hq with rfl | rfl <;>
  · have ⟨_, _⟩ : -1 ≤ y ∧ y ≤ 1 := by constructor <;> nlinarith [sq_nonneg x]
    have ⟨_, _⟩ : -3 ≤ x ∧ x ≤ 3 := by constructor <;> nlinarith [sq_nonneg y]
    interval_cases y <;> interval_cases x <;> omega

/-- Benchmark for `a = 11`, odd `n`: `(2, 1) ∈ X(15, 11)` and `|X(15, 11)| = 4`. -/
theorem ncard_quadFormSolutions_fifteen_eleven :
    (2, 1) ∈ quadFormSolutions 15 11 ∧ (quadFormSolutions 15 11).ncard = 4 := by
  classical
  have ha11 : 11 ∈ TauCeti.heegnerNumbers := TauCeti.mem_heegnerNumbers.mpr (by decide)
  have h := ncard_quadFormSolutions_of_heegner_ge_eleven_of_odd (n := 15) (a := 11)
    ha11 (by decide) (by decide)
  have hpf15 : (15 : ℕ).primeFactors = {3, 5} := by
    rw [show (15 : ℕ) = 3 * 5 by norm_num, Nat.primeFactors_mul (by decide) (by decide),
      Nat.Prime.primeFactors (by decide), Nat.Prime.primeFactors (by decide)]
    decide
  have hfac15 : (15 : ℕ).factorization = Finsupp.single 3 1 + Finsupp.single 5 1 := by
    rw [show (15 : ℕ) = 3 * 5 by norm_num, Nat.factorization_mul (by decide) (by decide),
      Nat.Prime.factorization (by decide), Nat.Prime.factorization (by decide)]
  have hk3 : TauCeti.kroneckerSym 3 11 = 1 :=
    kroneckerSym_eq_one_mod_prime (by decide) (by decide) 5 (by decide) (by decide)
  have hk5 : TauCeti.kroneckerSym 5 11 = 1 := kroneckerSym_five_eleven
  have hnq : nonRepresentableQRPart 15 11 = 15 := by
    rw [nonRepresentableQRPart_eq_prod, show ((11 : ℕ) : ℤ) = 11 by rfl, hpf15,
      show ({3, 5} : Finset ℕ).filter (fun q : ℕ ↦
        TauCeti.kroneckerSym (q : ℤ) 11 = 1 ∧
          ¬ (∃ x y : ℤ, (q : ℤ) = x ^ 2 + (11 : ℤ) * y ^ 2)) = {3, 5} from by
      ext q; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨And.left, fun hq ↦ ⟨hq, ?_⟩⟩
      rcases hq with rfl | rfl
      · exact ⟨hk3, fun ⟨x, y, hxy⟩ ↦ small_ne_sq_add_eleven_mul_sq' (Or.inl rfl) x y hxy⟩
      · exact ⟨hk5, fun ⟨x, y, hxy⟩ ↦ small_ne_sq_add_eleven_mul_sq' (Or.inr rfl) x y hxy⟩]
    rw [Finset.prod_insert (by decide), Finset.prod_singleton, hfac15]
    norm_num
  have hsig15 : ArithmeticFunction.sigma 0 15 = 4 := by
    have hs := (ArithmeticFunction.isMultiplicative_sigma (k := 0)).map_mul_of_coprime
      (by decide : Nat.Coprime 3 5)
    have hs3 : ArithmeticFunction.sigma 0 3 = 2 := by
      simpa using ArithmeticFunction.sigma_zero_apply_prime_pow (by decide : Nat.Prime 3) (i := 1)
    have hs5 : ArithmeticFunction.sigma 0 5 = 2 := by
      simpa using ArithmeticFunction.sigma_zero_apply_prime_pow (by decide : Nat.Prime 5) (i := 1)
    rw [hs, hs3, hs5]
    norm_num
  have hy := ncard_normSolutions_eq_mul_sum_divisors_of_mod_four_eq_three ha11 (n := 15)
    (by decide) (by decide)
  have hdiv15 : (15 : ℕ).divisors = {1, 3, 5, 15} := by decide
  have hk15 : TauCeti.kroneckerSym 15 11 = 1 := by
    rw [show (15 : ℤ) = 3 * 5 by norm_num, TauCeti.kroneckerSym_mul_left (by decide) (by decide),
      hk3, hk5]; norm_num
  rw [natCard_units_ringOfIntegers_neg (TauCeti.squarefree_of_mem_heegnerNumbers ha11),
    show (if (11 : ℕ) = 1 then 4 else if (11 : ℕ) = 3 then 6 else 2) = 2 from rfl, hdiv15,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton] at hy
  change ((normSolutions 15 11).ncard : ℤ) = 2 * (TauCeti.kroneckerSym 1 11 +
    (TauCeti.kroneckerSym 3 11 + (TauCeti.kroneckerSym 5 11 +
      TauCeti.kroneckerSym 15 11))) at hy
  rw [TauCeti.kroneckerSym_one_left, hk3, hk5, hk15] at hy
  have hy8 : (normSolutions 15 11).ncard = 8 := by
    exact_mod_cast (by linarith : ((normSolutions 15 11).ncard : ℤ) = 8)
  rw [hnq, hsig15, hy8, show ((4 : ℕ) : ℤ) = 4 by rfl,
    kroneckerSym_int_three_of_mod_eq_one (k := 4) (by decide)] at h
  exact ⟨mem_quadFormSolutions.mpr (by norm_num),
    Nat.cast_injective (R := ℚ) (by norm_num at h ⊢; exact h)⟩

/-- Empty benchmark for `a = 11`, odd `n`: `X(3, 11) = ∅` and `|X(3, 11)| = 0`. -/
theorem quadFormSolutions_three_eleven_eq_empty :
    quadFormSolutions 3 11 = ∅ ∧ (quadFormSolutions 3 11).ncard = 0 := by
  classical
  have ha11 : 11 ∈ TauCeti.heegnerNumbers := TauCeti.mem_heegnerNumbers.mpr (by decide)
  have h := ncard_quadFormSolutions_of_heegner_ge_eleven_of_odd (n := 3) (a := 11)
    ha11 (by decide) (by decide)
  have hk3 : TauCeti.kroneckerSym 3 11 = 1 :=
    kroneckerSym_eq_one_mod_prime (by decide) (by decide) 5 (by decide) (by decide)
  have hnq : nonRepresentableQRPart 3 11 = 3 := by
    rw [nonRepresentableQRPart_eq_prod, Nat.Prime.primeFactors (by decide : Nat.Prime 3),
      Finset.filter_true_of_mem (fun q hq ↦ by
        rw [Finset.mem_singleton.mp hq]
        exact ⟨hk3, fun ⟨x, y, hxy⟩ ↦ small_ne_sq_add_eleven_mul_sq' (Or.inl rfl) x y hxy⟩),
      Finset.prod_singleton, Nat.Prime.factorization (by decide : Nat.Prime 3)]
    simp
  have hsig3 : ArithmeticFunction.sigma 0 3 = 2 := by
    simpa using ArithmeticFunction.sigma_zero_apply_prime_pow (by decide : Nat.Prime 3) (i := 1)
  rw [hnq, hsig3, show ((2 : ℕ) : ℤ) = 2 by rfl,
    kroneckerSym_int_three_of_mod_eq_two (k := 2) (by decide)] at h
  have h0 : (quadFormSolutions 3 11).ncard = 0 :=
    Nat.cast_injective (R := ℚ) (h.trans (by norm_num : _ = (0 : ℚ)))
  exact ⟨(Set.ncard_eq_zero (finite_quadFormSolutions 3 11)).mp h0, h0⟩

/-- Positive benchmark for `a = 19`, odd `n`: `(2, 1) ∈ X(23, 19)` and `|X(23, 19)| = 4`. -/
theorem ncard_quadFormSolutions_twentyThree_nineteen :
    (2, 1) ∈ quadFormSolutions 23 19 ∧ (quadFormSolutions 23 19).ncard = 4 := by
  classical
  have ha19 : 19 ∈ TauCeti.heegnerNumbers := TauCeti.mem_heegnerNumbers.mpr (by decide)
  have h := ncard_quadFormSolutions_of_heegner_ge_eleven_of_odd (n := 23) (a := 19)
    ha19 (by decide) (by decide)
  have hnq : nonRepresentableQRPart 23 19 = 1 := by
    rw [nonRepresentableQRPart_eq_prod, Nat.Prime.primeFactors (by decide : Nat.Prime 23),
      Finset.filter_false_of_mem (fun q hq hbad ↦ by
        rw [Finset.mem_singleton.mp hq] at hbad
        exact hbad.2 ⟨2, 1, by norm_num⟩),
      Finset.prod_empty]
  have hsig1 : ArithmeticFunction.sigma 0 1 = 1 := by simp
  have hy := ncard_normSolutions_eq_mul_sum_divisors_of_mod_four_eq_three ha19 (n := 23)
    (by decide) (by decide)
  have hk23 : TauCeti.kroneckerSym 23 19 = 1 :=
    kroneckerSym_eq_one_mod_prime (by decide) (by decide) 2 (by decide) (by decide)
  rw [natCard_units_ringOfIntegers_neg (TauCeti.squarefree_of_mem_heegnerNumbers ha19),
    show (if (19 : ℕ) = 1 then 4 else if (19 : ℕ) = 3 then 6 else 2) = 2 from rfl,
    Nat.Prime.divisors (by decide : Nat.Prime 23), Finset.sum_pair (by decide)] at hy
  change ((normSolutions 23 19).ncard : ℤ) =
    2 * (TauCeti.kroneckerSym 1 19 + TauCeti.kroneckerSym 23 19) at hy
  rw [TauCeti.kroneckerSym_one_left, hk23] at hy
  have hy4 : (normSolutions 23 19).ncard = 4 := by
    exact_mod_cast (by linarith : ((normSolutions 23 19).ncard : ℤ) = 4)
  rw [hnq, hsig1, hy4, Nat.cast_one, TauCeti.kroneckerSym_one_left] at h
  exact ⟨mem_quadFormSolutions.mpr (by norm_num),
    Nat.cast_injective (R := ℚ) (h.trans (by norm_num : _ = (4 : ℚ)))⟩

/-- Empty benchmark for `a = 19`, odd `n`: `X(5, 19) = ∅` and `|X(5, 19)| = 0`. -/
theorem quadFormSolutions_five_nineteen_eq_empty :
    quadFormSolutions 5 19 = ∅ ∧ (quadFormSolutions 5 19).ncard = 0 := by
  classical
  have ha19 : 19 ∈ TauCeti.heegnerNumbers := TauCeti.mem_heegnerNumbers.mpr (by decide)
  have h := ncard_quadFormSolutions_of_heegner_ge_eleven_of_odd (n := 5) (a := 19)
    ha19 (by decide) (by decide)
  have hk5 : TauCeti.kroneckerSym 5 19 = 1 :=
    kroneckerSym_eq_one_mod_prime (by decide) (by decide) 9 (by decide) (by decide)
  have hne5 : ¬ ∃ x y : ℤ, (5 : ℤ) = x ^ 2 + (19 : ℤ) * y ^ 2 := fun ⟨x, y, hxy⟩ ↦ by
    have hy0 : y = 0 := by nlinarith [sq_nonneg x]
    subst hy0; have ⟨_, _⟩ : -2 ≤ x ∧ x ≤ 2 := by constructor <;> nlinarith
    interval_cases x <;> omega
  have hnq : nonRepresentableQRPart 5 19 = 5 := by
    rw [nonRepresentableQRPart_eq_prod, Nat.Prime.primeFactors (by decide : Nat.Prime 5),
      Finset.filter_true_of_mem (fun q hq ↦ by rw [Finset.mem_singleton.mp hq]; exact ⟨hk5, hne5⟩),
      Finset.prod_singleton, Nat.Prime.factorization (by decide : Nat.Prime 5)]
    simp
  have hsig5 : ArithmeticFunction.sigma 0 5 = 2 := by
    simpa using ArithmeticFunction.sigma_zero_apply_prime_pow (by decide : Nat.Prime 5) (i := 1)
  rw [hnq, hsig5, show ((2 : ℕ) : ℤ) = 2 by rfl,
    kroneckerSym_int_three_of_mod_eq_two (k := 2) (by decide)] at h
  have h0 : (quadFormSolutions 5 19).ncard = 0 :=
    Nat.cast_injective (R := ℚ) (h.trans (by norm_num : _ = (0 : ℚ)))
  exact ⟨(Set.ncard_eq_zero (finite_quadFormSolutions 5 19)).mp h0, h0⟩

/-- Benchmark for `a = 27`, `9 ∣ n`: `(3, 1) ∈ X(36, 27)` and `|X(36, 27)| = 6`. -/
theorem ncard_quadFormSolutions_thirtySix_twentySeven :
    (3, 1) ∈ quadFormSolutions 36 27 ∧ (quadFormSolutions 36 27).ncard = 6 := by
  have h := ncard_quadFormSolutions_twentySeven_of_nine_dvd (n := 36) (by decide)
  rw [show (36 / 9 : ℕ) = 4 by decide, ncard_quadFormSolutions_four_three.2] at h
  exact ⟨mem_quadFormSolutions.mpr (by norm_num), h⟩

/-- Empty benchmark for `a = 27`, `3 ∣ n` and `¬ 9 ∣ n`: `X(6, 27) = ∅` and `|X(6, 27)| = 0`. -/
theorem quadFormSolutions_six_twentySeven_eq_empty :
    quadFormSolutions 6 27 = ∅ ∧ (quadFormSolutions 6 27).ncard = 0 := by
  have hnot : ¬ (quadFormSolutions 6 27).Nonempty := fun hne ↦
    absurd (nine_dvd_of_three_dvd_of_nonempty_quadFormSolutions_twentySeven (n := 6)
      (by decide) hne) (by decide)
  rw [Set.not_nonempty_iff_eq_empty] at hnot
  exact ⟨hnot, by rw [hnot, Set.ncard_empty]⟩

/-- Benchmark for `a = 27`, `¬ 3 ∣ n` and even `n`: `(1, 1) ∈ X(28, 27)` and
`|X(28, 27)| = 4`. -/
theorem ncard_quadFormSolutions_twentyEight_twentySeven :
    (1, 1) ∈ quadFormSolutions 28 27 ∧ (quadFormSolutions 28 27).ncard = 4 := by
  have h27 := ncard_quadFormSolutions_twentySeven_of_not_three_dvd_of_even (n := 28)
    (by decide) (by decide)
  have h3 := ncard_quadFormSolutions_three_of_even (n := 28) (by decide) (by decide)
  have hdiv : (28 : ℕ).divisors = {1, 2, 4, 7, 14, 28} := by decide
  rw [hdiv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    Nat.cast_one, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat,
    TauCeti.kroneckerSym_one_left,
    kroneckerSym_int_three_of_mod_eq_two (k := 2) (by decide),
    kroneckerSym_int_three_of_mod_eq_one (k := 4) (by decide),
    kroneckerSym_int_three_of_mod_eq_one (k := 7) (by decide),
    kroneckerSym_int_three_of_mod_eq_two (k := 14) (by decide),
    kroneckerSym_int_three_of_mod_eq_one (k := 28) (by decide)] at h3
  have hx3 : (quadFormSolutions 28 3).ncard = 12 := by
    exact_mod_cast (by linarith : ((quadFormSolutions 28 3).ncard : ℤ) = 12)
  rw [hx3] at h27
  exact ⟨mem_quadFormSolutions.mpr (by norm_num),
    Nat.cast_injective (R := ℚ) (h27.trans (by norm_num : _ = (4 : ℚ)))⟩

/-- Benchmark for `a = 27`, `gcd(6, n) = 1`: `(2, 1) ∈ X(31, 27)` and `|X(31, 27)| = 4`. -/
theorem ncard_quadFormSolutions_thirtyOne_twentySeven :
    (2, 1) ∈ quadFormSolutions 31 27 ∧ (quadFormSolutions 31 27).ncard = 4 := by
  classical
  have h27 := ncard_quadFormSolutions_twentySeven_of_coprime_six (n := 31) (by decide)
  have hnq : nonCubicResidueSplitPart 31 = 1 := by
    rw [nonCubicResidueSplitPart_def, Nat.Prime.primeFactors (by decide : Nat.Prime 31),
      Finset.filter_false_of_mem (fun q hq hbad ↦ by
        rw [Finset.mem_singleton.mp hq] at hbad
        exact hbad.2 isCubicResidueMod_two_thirtyOne),
      Finset.prod_empty]
  have hsig1 : ArithmeticFunction.sigma 0 1 = 1 := by simp
  have h3 := ncard_quadFormSolutions_three_of_odd (n := 31) (by decide)
  rw [Nat.Prime.divisors (by decide : Nat.Prime 31), Finset.sum_pair (by decide), Nat.cast_one,
    Nat.cast_ofNat, TauCeti.kroneckerSym_one_left,
    kroneckerSym_int_three_of_mod_eq_one (k := 31) (by decide)] at h3
  have hx3 : (quadFormSolutions 31 3).ncard = 4 := by
    exact_mod_cast (by linarith : ((quadFormSolutions 31 3).ncard : ℤ) = 4)
  rw [hnq, hsig1, hx3, Nat.cast_one, TauCeti.kroneckerSym_one_left] at h27
  exact ⟨mem_quadFormSolutions.mpr (by norm_num),
    Nat.cast_injective (R := ℚ) (h27.trans (by norm_num : _ = (4 : ℚ)))⟩

/-- Empty benchmark for `a = 27`, `gcd(6, n) = 1`: `X(7, 27) = ∅` and `|X(7, 27)| = 0`. -/
theorem quadFormSolutions_seven_twentySeven_eq_empty :
    quadFormSolutions 7 27 = ∅ ∧ (quadFormSolutions 7 27).ncard = 0 := by
  classical
  have h27 := ncard_quadFormSolutions_twentySeven_of_coprime_six (n := 7) (by decide)
  have hnq : nonCubicResidueSplitPart 7 = 7 := by
    rw [nonCubicResidueSplitPart_def, Nat.Prime.primeFactors (by decide : Nat.Prime 7),
      Finset.filter_true_of_mem (fun q hq ↦ by
        rw [Finset.mem_singleton.mp hq]
        exact ⟨by decide, not_isCubicResidueMod_two_seven⟩),
      Finset.prod_singleton, Nat.Prime.factorization (by decide : Nat.Prime 7)]
    simp
  have hsig7 : ArithmeticFunction.sigma 0 7 = 2 := by
    simpa using ArithmeticFunction.sigma_zero_apply_prime_pow (by decide : Nat.Prime 7) (i := 1)
  rw [hnq, hsig7, show ((2 : ℕ) : ℤ) = 2 by rfl,
    kroneckerSym_int_three_of_mod_eq_two (k := 2) (by decide)] at h27
  have h0 : (quadFormSolutions 7 27).ncard = 0 :=
    Nat.cast_injective (R := ℚ) (h27.trans (by norm_num : _ = (0 : ℚ)))
  exact ⟨(Set.ncard_eq_zero (finite_quadFormSolutions 7 27)).mp h0, h0⟩

/-- Full Example 3.7 erratum disproof (`arXiv:2208.02454v1`, line 791): every sign variant of
the six displayed pairs `(±78, ±609)`, `(±114, ±543)`, `(±126, ±513)`, `(±166, ±367)`,
`(±182, ±271)`, `(±198, ±81)` fails `x ^ 2 + 11 * y ^ 2 = 437805`, whereas the swapped pairs
all belong to `quadFormSolutions 437805 11`. -/
theorem not_mem_quadFormSolutions_437805_11_displayed_pairs :
    (∀ p : ℤ × ℤ,
      ((p.1.natAbs = 78 ∧ p.2.natAbs = 609) ∨
        (p.1.natAbs = 114 ∧ p.2.natAbs = 543) ∨
        (p.1.natAbs = 126 ∧ p.2.natAbs = 513) ∨
        (p.1.natAbs = 166 ∧ p.2.natAbs = 367) ∨
        (p.1.natAbs = 182 ∧ p.2.natAbs = 271) ∨
        (p.1.natAbs = 198 ∧ p.2.natAbs = 81)) →
      p ∉ quadFormSolutions 437805 11) ∧
    ((609, 78) ∈ quadFormSolutions 437805 11 ∧
      (543, 114) ∈ quadFormSolutions 437805 11 ∧
      (513, 126) ∈ quadFormSolutions 437805 11 ∧
      (367, 166) ∈ quadFormSolutions 437805 11 ∧
      (271, 182) ∈ quadFormSolutions 437805 11 ∧
      (81, 198) ∈ quadFormSolutions 437805 11) := by
  refine ⟨fun ⟨x, y⟩ hmem hsol ↦ ?_, by simp [mem_quadFormSolutions]⟩
  rw [mem_quadFormSolutions] at hsol
  rw [← Int.natAbs_sq x, ← Int.natAbs_sq y] at hsol
  rcases hmem with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
    · rw [hx, hy] at hsol; norm_num at hsol

end BenchmarksAndErrata

end Papers.arxiv_2208_02454
