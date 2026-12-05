module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trajan Hammonds, Seoyoung Kim, Steven J.
   Miller, Arjun Nigam, Kyle Onghai, Dishant Saikia, Lalit M. Sharma, "$k$-Diophantine
   $m$-tuples in Finite Fields", arXiv:2201.06232v1, https://arxiv.org/abs/2201.06232. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2201_06232.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Papers.arxiv_2201_06232.GaussEllipticSum

/-!
# Asymptotic Formula for $k$-Diophantine $k$-Tuples over $\mathbb{F}_p$

This module formalizes under standard Lean axioms the asymptotic formula for the number $N_k(p)$
of $k$-Diophantine $k$-tuples in $\mathbb{F}_p$ as the prime $p \to \infty$, together with all
intermediate zero-locus and character-sum estimates, quantitative $O(p^{k - 1})$ error bounds, and
the $k = 0$ boundary oscillation analysis showing sharpness of $1 \le k$.

## Main declarations

- `Papers.arxiv_2201_06232.primeAtTopFilter`,
  `Papers.arxiv_2201_06232.primeAtTopFilter_neBot`,
  `Papers.arxiv_2201_06232.eventually_primeAtTopFilter`:
  the filter of primes tending to infinity and its `NeBot` instance via Euclid's infinitude of
  primes.
- `Papers.arxiv_2201_06232.card_filter_prod_add_one_eq_zero`,
  `Papers.arxiv_2201_06232.card_distinctNonzeroTuples_prod_add_one_eq_zero_le_descFactorial`,
  `Papers.arxiv_2201_06232.card_distinctNonzeroTuples_prod_add_one_eq_zero_le`:
  exact unrestricted zero-locus count $(p - 1)^{k - 1}$ and distinct-nonzero zero-locus upper
  bounds for $\prod_{i = 1}^k a_i + 1 = 0$ in $(\mathbb{Z}/p\mathbb{Z})^k$.
- `Papers.arxiv_2201_06232.abs_sum_quadraticChar_distinctNonzeroTuples_le_descFactorial`,
  `Papers.arxiv_2201_06232.abs_sum_quadraticChar_distinctNonzeroTuples_le_sqrt`,
  `Papers.arxiv_2201_06232.sum_quadraticChar_distinctNonzeroTuples_le_sqrt`:
  sharp linear-cancellation bound $k (p - 1)^{\underline{k - 1}}$ and unconditional bound
  $p^{k - 1} \sqrt{p}$ for the quadratic character sum over distinct nonzero $k$-tuples.
- `Papers.arxiv_2201_06232.sumModifiedQuadChar`,
  `Papers.arxiv_2201_06232.sumModifiedQuadChar_isBigO`,
  `Papers.arxiv_2201_06232.sumModifiedQuadChar_isLittleO`:
  modified quadratic character sum over distinct nonzero $k$-tuples and its $O(p^{k - 1})$ and
  $o(p^k)$ estimates along `primeAtTopFilter`.
- `Papers.arxiv_2201_06232.abs_numKDiophantineKTuples_sub_le`,
  `Papers.arxiv_2201_06232.numKDiophantineKTuples_sub_isBigO`,
  `Papers.arxiv_2201_06232.numKDiophantineKTuples_sub_isLittleO`,
  `Papers.arxiv_2201_06232.numKDiophantineKTuples_isEquivalent`,
  `Papers.arxiv_2201_06232.tendsto_numKDiophantineKTuples_div`:
  quantitative $O(p^{k - 1})$ error bound, $o(p^k)$ error bound, asymptotic equivalence
  $N_k(p) \sim p^k / (k! \cdot 2)$, and normalized ratio limit $N_k(p) / p^k \to 1 / (k! \cdot 2)$
  for $1 \le k$.
- `Papers.arxiv_2201_06232.numKDiophantineKTuples_zero_of_prime`,
  `Papers.arxiv_2201_06232.frequently_numKDiophantineKTuples_zero_eq_one`,
  `Papers.arxiv_2201_06232.frequently_numKDiophantineKTuples_zero_eq_zero`,
  `Papers.arxiv_2201_06232.not_exists_tendsto_numKDiophantineKTuples_zero`,
  `Papers.arxiv_2201_06232.not_numKDiophantineKTuples_zero_isEquivalent`:
  oscillation of $N_0(p) \in \{0, 1\}$ modulo $8$, nonexistence of a limit for $N_0(p)$, and
  failure of $N_0(p) \sim p^0 / (0! \cdot 2)$.

## Source correspondence

- `Diophantine_m_tuples_in_finite_fields10.tex.tex`
  (`arXiv:2201.06232v1`):
  - Section 1, Theorem 1.6 (lines 200--207) and Section 3.3
    (lines 610--629): `numKDiophantineKTuples_sub_isBigO`, `numKDiophantineKTuples_sub_isLittleO`,
    `numKDiophantineKTuples_isEquivalent`, `tendsto_numKDiophantineKTuples_div`.
  - Section 3.3, character-sum estimate (line 622):
    `abs_sum_quadraticChar_distinctNonzeroTuples_le_descFactorial`,
    `abs_sum_quadraticChar_distinctNonzeroTuples_le_sqrt`,
    `sum_quadraticChar_distinctNonzeroTuples_le_sqrt`.
  - Section 3.3, zero-locus estimate (line 624):
    `card_filter_prod_add_one_eq_zero`,
    `card_distinctNonzeroTuples_prod_add_one_eq_zero_le_descFactorial`,
    `card_distinctNonzeroTuples_prod_add_one_eq_zero_le`.
  - Section 3.3, modified character-sum estimate (lines 620, 627):
    `sumModifiedQuadChar`, `sumModifiedQuadChar_isBigO`, `sumModifiedQuadChar_isLittleO`.
-/

public section

open scoped Asymptotics

namespace Papers.arxiv_2201_06232

/-! ### 1. Prime-at-infinity filter and non-vacuity -/

/-- The filter of prime numbers tending to infinity:
`Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime}`. -/
def primeAtTopFilter : Filter ℕ :=
  Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime}

/-- Defining formula for `primeAtTopFilter`. -/
theorem primeAtTopFilter_def :
    primeAtTopFilter = Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime} := by
  rw [primeAtTopFilter]

/-- Membership characterization for `primeAtTopFilter`: a set contains all sufficiently large
primes if and only if it belongs to `primeAtTopFilter`. -/
@[simp, grind =]
theorem mem_primeAtTopFilter_iff {S : Set ℕ} :
    S ∈ primeAtTopFilter ↔ ∃ N : ℕ, ∀ p ≥ N, p.Prime → p ∈ S := by
  rw [primeAtTopFilter_def, Filter.mem_inf_principal, Filter.mem_atTop_sets]
  rfl

/-- Eventual truth characterization along `primeAtTopFilter`. -/
@[simp, grind =]
theorem eventually_primeAtTopFilter_iff {P : ℕ → Prop} :
    (∀ᶠ p in primeAtTopFilter, P p) ↔ ∃ N : ℕ, ∀ p ≥ N, p.Prime → P p :=
  mem_primeAtTopFilter_iff

/-- Sufficient condition for a predicate `P` to hold eventually along `primeAtTopFilter`. -/
theorem eventually_primeAtTopFilter {P : ℕ → Prop}
    (h : ∃ N : ℕ, ∀ p ≥ N, p.Prime → P p) :
    ∀ᶠ p in primeAtTopFilter, P p :=
  eventually_primeAtTopFilter_iff.mpr h

/-- By Euclid's infinitude of primes, `primeAtTopFilter` is nontrivial (`NeBot`), ensuring all
asymptotic statements along `primeAtTopFilter` are non-vacuous. -/
instance primeAtTopFilter_neBot : primeAtTopFilter.NeBot := by
  rw [Filter.neBot_iff]
  intro hbot
  obtain ⟨N, hN⟩ := mem_primeAtTopFilter_iff.mp (Filter.empty_mem_iff_bot.mpr hbot)
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes N
  exact hN p hpN hp

/-- Along `primeAtTopFilter`, `p` is eventually prime and strictly greater than `2`. -/
theorem eventually_prime_and_ne_two_primeAtTopFilter :
    ∀ᶠ p in primeAtTopFilter, p.Prime ∧ p ≠ 2 :=
  eventually_primeAtTopFilter ⟨3, fun _ hp3 hp ↦ ⟨hp, by omega⟩⟩

/-! ### 2. Zero-locus cardinality and distinct-nonzero bounds -/

private lemma card_filter_prod_add_one_eq_zero_field (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {k : ℕ} (hk : 1 ≤ k) :
    (Finset.univ.filter fun a : Fin k → F ↦ ∏ i, a i + 1 = 0).card =
      (Fintype.card F - 1) ^ (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel]
  let U := Finset.univ.erase (0 : F)
  let B : Finset (Fin m → F) := Fintype.piFinset fun _ : Fin m ↦ U
  have hB_card : B.card = (Fintype.card F - 1) ^ m := by
    rw [Fintype.card_piFinset_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
      Finset.card_univ]
  rw [← hB_card]
  symm
  refine Finset.card_bij (fun b _ ↦ Fin.snoc b (-(∏ j, b j)⁻¹)) ?_ ?_ ?_
  · intro b hb
    have hb0 : ∀ j, b j ≠ 0 := fun j ↦ (Finset.mem_erase.mp (Fintype.mem_piFinset.mp hb j)).1
    have hP : (∏ j, b j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hb0 j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [mul_neg, mul_inv_cancel₀ hP, neg_add_cancel]
  · intro b₁ _ b₂ _ hEq
    ext j
    have hj := congrFun hEq j.castSucc
    simpa only [Fin.snoc_castSucc] using hj
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    have hprod_eq : ∏ i, a i = -1 := eq_neg_of_add_eq_zero_left ha
    have hprod_ne : ∏ i, a i ≠ 0 := by
      rw [hprod_eq]
      exact neg_ne_zero.mpr one_ne_zero
    have ha0 : ∀ i, a i ≠ 0 := fun i ↦
      (Finset.prod_ne_zero_iff.mp hprod_ne) i (Finset.mem_univ i)
    let b : Fin m → F := Fin.init a
    have hbB : b ∈ B := Fintype.mem_piFinset.mpr fun j ↦
      Finset.mem_erase.mpr ⟨ha0 j.castSucc, Finset.mem_univ _⟩
    have hP : (∏ j, b j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ ha0 j.castSucc
    have hlast : a (Fin.last m) = -(∏ j, b j)⁻¹ := by
      rw [Fin.prod_univ_castSucc] at hprod_eq
      change (∏ j, b j) * a (Fin.last m) = -1 at hprod_eq
      calc a (Fin.last m) = (∏ j, b j)⁻¹ * ((∏ j, b j) * a (Fin.last m)) := by
            rw [inv_mul_cancel_left₀ hP]
        _ = (∏ j, b j)⁻¹ * (-1) := by rw [hprod_eq]
        _ = -(∏ j, b j)⁻¹ := by ring
    refine ⟨b, hbB, ?_⟩
    rw [← hlast]
    exact Fin.snoc_init_self a

/-- Exact unrestricted zero-locus identity over $\mathbb{Z}/p\mathbb{Z}$: for any prime $p$ and
$1 \le k$, there are $(p - 1)^{k - 1}$ ordered tuples $a \in (\mathbb{Z}/p\mathbb{Z})^k$ satisfying
$\prod_i a_i + 1 = 0$. -/
theorem card_filter_prod_add_one_eq_zero {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k) :
    (Finset.univ.filter fun a : Fin k → ZMod p ↦ ∏ i, a i + 1 = 0).card = (p - 1) ^ (k - 1) := by
  rw [card_filter_prod_add_one_eq_zero_field (ZMod p) hk, ZMod.card]

/-- Sharp distinct-nonzero zero-locus bound over $\mathbb{Z}/p\mathbb{Z}$: for any prime $p$ and
$1 \le k$, at most $(p - 1)^{\underline{k - 1}}$ ordered tuples of distinct nonzero elements satisfy
$\prod_i a_i + 1 = 0$. -/
theorem card_distinctNonzeroTuples_prod_add_one_eq_zero_le_descFactorial {p : ℕ} [Fact p.Prime]
    {k : ℕ} (hk : 1 ≤ k) :
    ((distinctNonzeroTuples (ZMod p) k).filter fun a ↦ ∏ i, a i + 1 = 0).card ≤
      (p - 1).descFactorial (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hcard : (distinctNonzeroTuples (ZMod p) m).card = (p - 1).descFactorial m := by
    rw [card_distinctNonzeroTuples, ZMod.card]
  rw [Nat.add_sub_cancel, ← hcard]
  refine Finset.card_le_card_of_injOn Fin.init ?_ ?_
  · intro a ha
    obtain ⟨ha_mem, _⟩ := Finset.mem_filter.mp ha
    obtain ⟨ha0, hainj⟩ := mem_distinctNonzeroTuples.mp ha_mem
    refine mem_distinctNonzeroTuples.mpr ⟨fun j ↦ ha0 j.castSucc, fun i j hij ↦ ?_⟩
    exact Fin.castSucc_inj.mp (hainj hij)
  · intro a₁ ha₁ a₂ ha₂ hinit
    obtain ⟨ha₁_mem, hz₁⟩ := Finset.mem_filter.mp ha₁
    obtain ⟨_, hz₂⟩ := Finset.mem_filter.mp ha₂
    obtain ⟨ha₁0, _⟩ := mem_distinctNonzeroTuples.mp ha₁_mem
    have hP : (∏ j : Fin m, Fin.init a₁ j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ ha₁0 j.castSucc
    have heq₁ : (∏ j : Fin m, Fin.init a₁ j) * a₁ (Fin.last m) = -1 := by
      have := eq_neg_of_add_eq_zero_left hz₁
      rwa [Fin.prod_univ_castSucc] at this
    have heq₂ : (∏ j : Fin m, Fin.init a₁ j) * a₂ (Fin.last m) = -1 := by
      have := eq_neg_of_add_eq_zero_left hz₂
      rw [Fin.prod_univ_castSucc] at this
      change (∏ j : Fin m, Fin.init a₂ j) * a₂ (Fin.last m) = -1 at this
      rwa [← hinit] at this
    have hlast : a₁ (Fin.last m) = a₂ (Fin.last m) :=
      mul_left_cancel₀ hP (heq₁.trans heq₂.symm)
    rw [← Fin.snoc_init_self a₁, ← Fin.snoc_init_self a₂, hinit, hlast]

/-- Distinct-nonzero zero-locus upper bound $(p - 1)^{k - 1}$ over $\mathbb{Z}/p\mathbb{Z}$ for any
prime $p$ and $1 \le k$. -/
theorem card_distinctNonzeroTuples_prod_add_one_eq_zero_le {p : ℕ} [Fact p.Prime] {k : ℕ}
    (hk : 1 ≤ k) :
    ((distinctNonzeroTuples (ZMod p) k).filter fun a ↦ ∏ i, a i + 1 = 0).card ≤
      (p - 1) ^ (k - 1) :=
  (card_distinctNonzeroTuples_prod_add_one_eq_zero_le_descFactorial hk).trans
    (Nat.descFactorial_le_pow (p - 1) (k - 1))

/-! ### 3. Character-sum bounds over distinct nonzero $k$-tuples -/

private lemma injective_snoc_iff_aux {α : Type*} {m : ℕ} {b : Fin m → α} {x : α} :
    Function.Injective (Fin.snoc b x) ↔ Function.Injective b ∧ ∀ i, b i ≠ x := by
  constructor
  · intro hinj
    refine ⟨fun i j hij ↦ Fin.castSucc_inj.mp ?_, fun i hbx ↦ Fin.castSucc_ne_last i ?_⟩
    · apply hinj
      simpa [Fin.snoc_castSucc] using hij
    · apply hinj
      simpa [Fin.snoc_castSucc, Fin.snoc_last] using hbx
  · rintro ⟨hbinj, hbx⟩ u v huv
    induction u using Fin.lastCases with
    | last =>
      induction v using Fin.lastCases with
      | last => rfl
      | cast j =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at huv
        exact (hbx j huv.symm).elim
    | cast i =>
      induction v using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_castSucc, Fin.snoc_last] at huv
        exact (hbx i huv).elim
      | cast j =>
        simp only [Fin.snoc_castSucc] at huv
        exact congrArg Fin.castSucc (hbinj huv)

private lemma abs_quadraticChar_le_one {F : Type*} [Field F] [Fintype F] [DecidableEq F] (x : F) :
    |quadraticChar F x| ≤ 1 := by
  by_cases hx : x = 0
  · subst hx
    simp
  · have hsq : quadraticChar F x ^ 2 = 1 := by
      rw [← map_pow, quadraticChar_sq_one' hx]
    rcases sq_eq_one_iff.mp hsq with h1 | h1 <;> simp [h1]

private lemma abs_sum_quadraticChar_distinctNonzeroTuples_field_le {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2) {k : ℕ} (hk : 1 ≤ k) :
    |∑ a ∈ distinctNonzeroTuples F k, quadraticChar F (∏ i, a i + 1)| ≤
      (k : ℤ) * ((Fintype.card F - 1).descFactorial (k - 1) : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel]
  let B : (Fin m → F) → Finset F := fun b ↦ insert 0 (Finset.univ.image b)
  let G : (Fin m → F) → Finset F := fun b ↦ Finset.univ \ B b
  have hsum_sigma :
      (∑ a ∈ distinctNonzeroTuples F (m + 1), quadraticChar F (∏ i, a i + 1)) =
        ∑ b ∈ distinctNonzeroTuples F m,
          ∑ x ∈ G b, quadraticChar F ((∏ j, b j) * x + 1) := by
    have hsig :
        (∑ p ∈ (distinctNonzeroTuples F m).sigma G,
          quadraticChar F ((∏ j, p.1 j) * p.2 + 1)) =
        ∑ b ∈ distinctNonzeroTuples F m,
          ∑ x ∈ G b, quadraticChar F ((∏ j, b j) * x + 1) :=
      Finset.sum_sigma (distinctNonzeroTuples F m) G
        (fun p ↦ quadraticChar F ((∏ j, p.1 j) * p.2 + 1))
    rw [← hsig]
    refine Finset.sum_bij (fun a _ ↦ ⟨Fin.init a, a (Fin.last m)⟩) ?_ ?_ ?_ ?_
    · intro a ha
      obtain ⟨ha0, hainj⟩ := mem_distinctNonzeroTuples.mp ha
      rw [← Fin.snoc_init_self a] at hainj
      obtain ⟨hinit_inj, hne_last⟩ := injective_snoc_iff_aux.mp hainj
      rw [Finset.mem_sigma, mem_distinctNonzeroTuples]
      refine ⟨⟨fun j ↦ ha0 j.castSucc, hinit_inj⟩, ?_⟩
      simp only [G, B, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_image, not_or, not_exists]
      exact ⟨ha0 (Fin.last m), fun j hj ↦ hne_last j hj⟩
    · intro a₁ _ a₂ _ hEq
      have h1 : Fin.init a₁ = Fin.init a₂ := congrArg Sigma.fst hEq
      have h2 : a₁ (Fin.last m) = a₂ (Fin.last m) := eq_of_heq (Sigma.ext_iff.mp hEq).2
      rw [← Fin.snoc_init_self a₁, ← Fin.snoc_init_self a₂, h1, h2]
    · rintro ⟨b, x⟩ hbx
      rw [Finset.mem_sigma, mem_distinctNonzeroTuples] at hbx
      obtain ⟨⟨hb0, hbinj⟩, hxG⟩ := hbx
      simp only [G, B, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_image, not_or, not_exists] at hxG
      refine ⟨Fin.snoc b x, mem_distinctNonzeroTuples.mpr ⟨?_, ?_⟩, ?_⟩
      · intro u
        induction u using Fin.lastCases with
        | last => simpa using hxG.1
        | cast j => simpa using hb0 j
      · exact injective_snoc_iff_aux.mpr ⟨hbinj, hxG.2⟩
      · simp [Fin.init_snoc, Fin.snoc_last]
    · intro a _
      rw [Fin.prod_univ_castSucc]
      rfl
  rw [hsum_sigma]
  have hfib_le : ∀ b ∈ distinctNonzeroTuples F m,
      |∑ x ∈ G b, quadraticChar F ((∏ j, b j) * x + 1)| ≤ ((m + 1 : ℕ) : ℤ) := by
    intro b hb
    obtain ⟨hb0, _⟩ := mem_distinctNonzeroTuples.mp hb
    have hP : (∏ j, b j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hb0 j
    have hlin : ∑ x : F, quadraticChar F ((∏ j, b j) * x + 1) = 0 :=
      sum_quadraticChar_linear hF hP 1
    have hsdiff := Finset.sum_sdiff (s₁ := B b) (s₂ := Finset.univ) (Finset.subset_univ (B b))
      (f := fun x ↦ quadraticChar F ((∏ j, b j) * x + 1))
    have hneg : ∑ x ∈ G b, quadraticChar F ((∏ j, b j) * x + 1) =
        -∑ x ∈ B b, quadraticChar F ((∏ j, b j) * x + 1) :=
      eq_neg_of_add_eq_zero_left (hsdiff.trans hlin)
    have hcard_B : (B b).card ≤ m + 1 :=
      (Finset.card_insert_le 0 _).trans (Nat.add_le_add_right
        (Finset.card_image_le.trans (by simp)) 1)
    calc |∑ x ∈ G b, quadraticChar F ((∏ j, b j) * x + 1)|
        = |∑ x ∈ B b, quadraticChar F ((∏ j, b j) * x + 1)| := by rw [hneg, abs_neg]
      _ ≤ ∑ x ∈ B b, |quadraticChar F ((∏ j, b j) * x + 1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ B b, (1 : ℤ) := Finset.sum_le_sum fun x _ ↦ abs_quadraticChar_le_one _
      _ = ((B b).card : ℤ) := by simp
      _ ≤ ((m + 1 : ℕ) : ℤ) := Nat.cast_le.mpr hcard_B
  calc |∑ b ∈ distinctNonzeroTuples F m, ∑ x ∈ G b, quadraticChar F ((∏ j, b j) * x + 1)|
      ≤ ∑ b ∈ distinctNonzeroTuples F m,
          |∑ x ∈ G b, quadraticChar F ((∏ j, b j) * x + 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b ∈ distinctNonzeroTuples F m, ((m + 1 : ℕ) : ℤ) := Finset.sum_le_sum hfib_le
    _ = ((m + 1 : ℕ) : ℤ) * ((Fintype.card F - 1).descFactorial m : ℤ) := by
        rw [Finset.sum_const, card_distinctNonzeroTuples, nsmul_eq_mul, mul_comm]

/-- Sharp linear-cancellation bound for the quadratic character sum over distinct nonzero $k$-tuples
in $\mathbb{Z}/p\mathbb{Z}$ for any odd prime $p \ne 2$ and $1 \le k$. -/
theorem abs_sum_quadraticChar_distinctNonzeroTuples_le_descFactorial {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) {k : ℕ} (hk : 1 ≤ k) :
    |∑ a ∈ distinctNonzeroTuples (ZMod p) k, quadraticChar (ZMod p) (∏ i, a i + 1)| ≤
      (k : ℤ) * ((p - 1).descFactorial (k - 1) : ℤ) := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  simpa [ZMod.card] using abs_sum_quadraticChar_distinctNonzeroTuples_field_le hchar hk

private lemma four_pow_mul_descFactorial_sq_le {p m : ℕ} (hmp : m + 1 < p) :
    (4 : ℤ) ^ m * (((p - 1).descFactorial m : ℕ) : ℤ) ^ 2 ≤
      (2 * (p : ℤ) - (m + 1 : ℤ)) ^ (2 * m) := by
  have hdesc_cast : (((p - 1).descFactorial m : ℕ) : ℤ) =
      ∏ i ∈ Finset.range m, ((p : ℤ) - 1 - (i : ℤ)) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi_lt : i < m := Finset.mem_range.mp hi
    omega
  have hrefl : ∏ i ∈ Finset.range m, ((p : ℤ) - 1 - (i : ℤ)) =
      ∏ i ∈ Finset.range m, ((p : ℤ) - (m : ℤ) + (i : ℤ)) := by
    rw [← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi_lt : i < m := Finset.mem_range.mp hi
    omega
  have hlhs : (4 : ℤ) ^ m * (((p - 1).descFactorial m : ℕ) : ℤ) ^ 2 =
      ∏ i ∈ Finset.range m, (4 * ((p : ℤ) - 1 - (i : ℤ)) * ((p : ℤ) - (m : ℤ) + (i : ℤ))) := by
    have hsq_eq : (((p - 1).descFactorial m : ℕ) : ℤ) ^ 2 =
        (∏ i ∈ Finset.range m, ((p : ℤ) - 1 - (i : ℤ))) *
          (∏ i ∈ Finset.range m, ((p : ℤ) - (m : ℤ) + (i : ℤ))) := by
      rw [sq, hdesc_cast]
      exact congrArg (_ * ·) hrefl
    have h4 : (4 : ℤ) ^ m = ∏ _i ∈ Finset.range m, (4 : ℤ) := by simp
    rw [hsq_eq, h4, ← mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have hrhs : (2 * (p : ℤ) - (m + 1 : ℤ)) ^ (2 * m) =
      ∏ _i ∈ Finset.range m, (2 * (p : ℤ) - (m + 1 : ℤ)) ^ 2 := by
    rw [Finset.prod_const, Finset.card_range, ← pow_mul]
  rw [hlhs, hrhs]
  refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) (fun i _ ↦ ?_)
  · have hi_lt : i < m := Finset.mem_range.mp hi
    have hu : 0 ≤ (p : ℤ) - 1 - (i : ℤ) := by omega
    have hv : 0 ≤ (p : ℤ) - (m : ℤ) + (i : ℤ) := by omega
    positivity
  · have hdiff : (2 * (p : ℤ) - (m + 1 : ℤ)) ^ 2 -
        4 * ((p : ℤ) - 1 - (i : ℤ)) * ((p : ℤ) - (m : ℤ) + (i : ℤ)) =
        ((m : ℤ) - 1 - 2 * (i : ℤ)) ^ 2 := by ring
    nlinarith [sq_nonneg ((m : ℤ) - 1 - 2 * (i : ℤ))]

private lemma binomial_odd_cubic_lower {A B : ℤ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∀ {m : ℕ}, 1 ≤ m →
      A ^ (2 * m + 1) + (2 * (m : ℤ) + 1) * A ^ (2 * m) * B +
        (m : ℤ) * (2 * (m : ℤ) + 1) * A ^ (2 * m - 1) * B ^ 2 ≤ (A + B) ^ (2 * m + 1) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    change A ^ 3 + 3 * A ^ 2 * B + 1 * 3 * A ^ 1 * B ^ 2 ≤ (A + B) ^ 3
    have hB3 : 0 ≤ B ^ 3 := pow_nonneg hB 3
    nlinarith
  | succ n hn ih =>
    have hstep_exp : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by omega
    have hsub_exp : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
    have h2n : 2 * n = (2 * n - 1) + 1 := by omega
    have h2n1 : 2 * n + 1 = (2 * n - 1) + 2 := by omega
    have h2n2 : 2 * (n + 1) = (2 * n - 1) + 3 := by omega
    have h2n3 : 2 * (n + 1) + 1 = (2 * n - 1) + 4 := by omega
    have hmul :
        (A ^ (2 * n + 1) + (2 * (n : ℤ) + 1) * A ^ (2 * n) * B +
          (n : ℤ) * (2 * (n : ℤ) + 1) * A ^ (2 * n - 1) * B ^ 2) * (A + B) ^ 2 ≤
        (A + B) ^ (2 * (n + 1) + 1) := by
      rw [hstep_exp, pow_add (A + B)]
      exact mul_le_mul_of_nonneg_right ih (sq_nonneg _)
    refine le_trans ?_ hmul
    set X : ℤ := A ^ (2 * n - 1)
    have hX : 0 ≤ X := pow_nonneg hA _
    have hlhs_eq :
        A ^ (2 * (n + 1) + 1) + (2 * ((n + 1 : ℕ) : ℤ) + 1) * A ^ (2 * (n + 1)) * B +
          ((n + 1 : ℕ) : ℤ) * (2 * ((n + 1 : ℕ) : ℤ) + 1) * A ^ (2 * (n + 1) - 1) * B ^ 2 =
        X * (A ^ 4 + (2 * (n : ℤ) + 3) * A ^ 3 * B +
          ((n : ℤ) + 1) * (2 * (n : ℤ) + 3) * A ^ 2 * B ^ 2) := by
      rw [hsub_exp, h2n3, h2n2, h2n1]
      simp only [pow_add, Nat.cast_add, Nat.cast_one]
      dsimp [X]
      ring
    have hrhs_eq :
        (A ^ (2 * n + 1) + (2 * (n : ℤ) + 1) * A ^ (2 * n) * B +
          (n : ℤ) * (2 * (n : ℤ) + 1) * A ^ (2 * n - 1) * B ^ 2) * (A + B) ^ 2 =
        X * (A ^ 4 + (2 * (n : ℤ) + 3) * A ^ 3 * B +
          ((n : ℤ) + 1) * (2 * (n : ℤ) + 3) * A ^ 2 * B ^ 2 +
          (2 * (n : ℤ) + 1) * (2 * (n : ℤ) + 1) * A * B ^ 3 +
          (n : ℤ) * (2 * (n : ℤ) + 1) * B ^ 4) := by
      rw [h2n1, h2n]
      simp only [pow_add, pow_one]
      dsimp [X]
      ring
    rw [hlhs_eq, hrhs_eq]
    refine mul_le_mul_of_nonneg_left ?_ hX
    have hextra : 0 ≤ (2 * (n : ℤ) + 1) * (2 * (n : ℤ) + 1) * A * B ^ 3 +
        (n : ℤ) * (2 * (n : ℤ) + 1) * B ^ 4 := by positivity
    linarith

private lemma mul_descFactorial_sq_le_pow_two_mul_sub_one {p k : ℕ} (hk : 2 ≤ k) (hkp : k < p) :
    (k * (p - 1).descFactorial (k - 1)) ^ 2 ≤ p ^ (2 * k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hm : 1 ≤ m := by omega
  have h2m1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  rw [Nat.add_sub_cancel, h2m1]
  suffices hZ : (((m + 1) * (p - 1).descFactorial m : ℕ) : ℤ) ^ 2 ≤ (p : ℤ) ^ (2 * m + 1) by
    exact_mod_cast hZ
  let A : ℤ := 2 * (p : ℤ) - (m + 1 : ℤ)
  let B : ℤ := (m + 1 : ℤ)
  have hA : 0 ≤ A := by dsimp [A]; omega
  have hB : 0 ≤ B := by dsimp [B]; omega
  have hstep1 : (4 : ℤ) ^ m * (((p - 1).descFactorial m : ℕ) : ℤ) ^ 2 ≤ A ^ (2 * m) :=
    four_pow_mul_descFactorial_sq_le hkp
  have hbin := binomial_odd_cubic_lower hA hB hm
  have hstep2 : 2 * B ^ 2 * A ^ (2 * m) ≤ (A + B) ^ (2 * m + 1) := by
    refine le_trans ?_ hbin
    set X : ℤ := A ^ (2 * m - 1)
    have hX : 0 ≤ X := pow_nonneg hA _
    have h2m : 2 * m = (2 * m - 1) + 1 := by omega
    have h2m_succ : 2 * m + 1 = (2 * m - 1) + 2 := by omega
    have hlhs : 2 * B ^ 2 * A ^ (2 * m) = X * (2 * B ^ 2 * A) := by
      rw [h2m, pow_add, pow_one]
      dsimp [X]
      ring
    have hrhs : A ^ (2 * m + 1) + (2 * (m : ℤ) + 1) * A ^ (2 * m) * B +
        (m : ℤ) * (2 * (m : ℤ) + 1) * A ^ (2 * m - 1) * B ^ 2 =
        X * (A ^ 2 + (2 * (m : ℤ) + 1) * A * B + (m : ℤ) * (2 * (m : ℤ) + 1) * B ^ 2) := by
      rw [h2m_succ, h2m]
      simp only [pow_add, pow_one]
      dsimp [X]
      ring
    rw [hlhs, hrhs]
    refine mul_le_mul_of_nonneg_left ?_ hX
    have hid : A ^ 2 + (2 * (m : ℤ) + 1) * A * B + (m : ℤ) * (2 * (m : ℤ) + 1) * B ^ 2 -
        2 * B ^ 2 * A =
        (A - B) ^ 2 + A * B + ((m : ℤ) * (2 * (m : ℤ) + 1) - 1) * B ^ 2 := by
      dsimp [B]
      ring
    have hm_pos : 0 ≤ (m : ℤ) * (2 * (m : ℤ) + 1) - 1 := by nlinarith
    have hpos_sum : 0 ≤ (A - B) ^ 2 + A * B + ((m : ℤ) * (2 * (m : ℤ) + 1) - 1) * B ^ 2 :=
      add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hA hB)) (mul_nonneg hm_pos (sq_nonneg B))
    linarith
  have hAB : (A + B) ^ (2 * m + 1) = 2 * (4 : ℤ) ^ m * (p : ℤ) ^ (2 * m + 1) := by
    have hsum : A + B = 2 * (p : ℤ) := by dsimp [A, B]; ring
    have hpow2 : (2 : ℤ) ^ (2 * m + 1) = 2 * (4 : ℤ) ^ m := by
      rw [pow_succ', show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [hsum, mul_pow, hpow2]
  have hscaled : 2 * (4 : ℤ) ^ m * (((m + 1) * (p - 1).descFactorial m : ℕ) : ℤ) ^ 2 ≤
      2 * (4 : ℤ) ^ m * (p : ℤ) ^ (2 * m + 1) := by
    calc 2 * (4 : ℤ) ^ m * (((m + 1) * (p - 1).descFactorial m : ℕ) : ℤ) ^ 2
        = 2 * B ^ 2 * ((4 : ℤ) ^ m * (((p - 1).descFactorial m : ℕ) : ℤ) ^ 2) := by
            push_cast; dsimp [B]; ring
      _ ≤ 2 * B ^ 2 * A ^ (2 * m) :=
          mul_le_mul_of_nonneg_left hstep1 (by positivity)
      _ ≤ (A + B) ^ (2 * m + 1) := hstep2
      _ = 2 * (4 : ℤ) ^ m * (p : ℤ) ^ (2 * m + 1) := hAB
  have hpos_factor : (0 : ℤ) < 2 * (4 : ℤ) ^ m := by positivity
  exact le_of_mul_le_mul_left hscaled hpos_factor

/-- Unconditional character-sum bound over distinct nonzero $k$-tuples in $\mathbb{Z}/p\mathbb{Z}$
for every odd prime $p \ne 2$ and $1 \le k$:
$\left|\sum'_{a} \left(\frac{\prod_i a_i + 1}{p}\right)\right| \le p^{k - 1} \sqrt{p}$. -/
theorem abs_sum_quadraticChar_distinctNonzeroTuples_le_sqrt {p : ℕ} [hp : Fact p.Prime]
    (hp2 : p ≠ 2) {k : ℕ} (hk : 1 ≤ k) :
    |(∑ a ∈ distinctNonzeroTuples (ZMod p) k, quadraticChar (ZMod p) (∏ i, a i + 1) : ℝ)| ≤
      (p : ℝ) ^ (k - 1) * Real.sqrt p := by
  have hp_pos : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  by_cases hkp : p ≤ k
  · have hcard : (distinctNonzeroTuples (ZMod p) k).card = 0 := by
      rw [card_distinctNonzeroTuples, ZMod.card]
      exact Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty, abs_zero]
    positivity
  · push Not at hkp
    have hsharp := abs_sum_quadraticChar_distinctNonzeroTuples_le_descFactorial hp2 hk
    have hsharpR :
        |(∑ a ∈ distinctNonzeroTuples (ZMod p) k, quadraticChar (ZMod p) (∏ i, a i + 1) : ℝ)| ≤
          ((k * (p - 1).descFactorial (k - 1) : ℕ) : ℝ) := by
      rw [← Int.cast_sum, ← Int.cast_abs]
      exact_mod_cast hsharp
    refine hsharpR.trans ?_
    rcases eq_or_lt_of_le hk with rfl | hk2
    · simp only [Nat.sub_self, Nat.descFactorial_zero, mul_one, Nat.cast_one, pow_zero, one_mul]
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_le
      simpa using Real.sqrt_le_sqrt hp1
    · have hsq_nat := mul_descFactorial_sq_le_pow_two_mul_sub_one hk2 hkp
      have hsq_real : (((k * (p - 1).descFactorial (k - 1) : ℕ) : ℝ)) ^ 2 ≤
          ((p : ℝ) ^ (k - 1) * Real.sqrt p) ^ 2 := by
        have hrhs_sq : ((p : ℝ) ^ (k - 1) * Real.sqrt p) ^ 2 = (p : ℝ) ^ (2 * k - 1) := by
          rw [mul_pow, Real.sq_sqrt hp_pos, ← pow_mul, ← pow_succ,
            show (k - 1) * 2 + 1 = 2 * k - 1 by omega]
        rw [hrhs_sq]
        exact_mod_cast hsq_nat
      have hlhs_nn : (0 : ℝ) ≤ ((k * (p - 1).descFactorial (k - 1) : ℕ) : ℝ) := Nat.cast_nonneg _
      have hrhs_nn : (0 : ℝ) ≤ (p : ℝ) ^ (k - 1) * Real.sqrt p := by positivity
      nlinarith

/-- One-sided character-sum upper bound $\sum'_{a} \left(\frac{\prod_i a_i + 1}{p}\right) \le
p^{k - 1} \sqrt{p}$ for every odd prime $p \ne 2$ and $1 \le k$. -/
theorem sum_quadraticChar_distinctNonzeroTuples_le_sqrt {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {k : ℕ} (hk : 1 ≤ k) :
    (∑ a ∈ distinctNonzeroTuples (ZMod p) k, quadraticChar (ZMod p) (∏ i, a i + 1) : ℝ) ≤
      (p : ℝ) ^ (k - 1) * Real.sqrt p :=
  (le_abs_self _).trans (abs_sum_quadraticChar_distinctNonzeroTuples_le_sqrt hp2 hk)

/-! ### 4. Modified quadratic character sum big-$O$ and little-$o$ bounds -/

/-- Sum $\sum'_{a} \left(\frac{\prod_i a_i + 1}{p}\right)'$ of the modified quadratic character
over ordered distinct nonzero $k$-tuples in $\mathbb{Z}/p\mathbb{Z}$ for prime $p$ (returning $0$
when $p$ is composite or $\le 1$, where $\mathbb{Z}/p\mathbb{Z}$ is not a field). -/
noncomputable def sumModifiedQuadChar (k p : ℕ) : ℤ := by
  classical
  exact if hp : p.Prime then
    let _ : Fact p.Prime := ⟨hp⟩
    ∑ a ∈ distinctNonzeroTuples (ZMod p) k, modifiedQuadChar (ZMod p) (∏ i, a i + 1)
  else 0

/-- Defining `dite` formula for `sumModifiedQuadChar`. -/
theorem sumModifiedQuadChar_def (k p : ℕ) [Decidable p.Prime] :
    sumModifiedQuadChar k p =
      if hp : p.Prime then
        let _ : Fact p.Prime := ⟨hp⟩
        ∑ a ∈ distinctNonzeroTuples (ZMod p) k, modifiedQuadChar (ZMod p) (∏ i, a i + 1)
      else 0 := by
  rw [sumModifiedQuadChar]
  split_ifs <;> rfl

/-- At any prime $p$, `sumModifiedQuadChar k p` unfolds directly to the sum of `modifiedQuadChar`
over `distinctNonzeroTuples (ZMod p) k`. -/
@[simp, grind =]
theorem sumModifiedQuadChar_of_prime (k p : ℕ) [hp : Fact p.Prime] :
    sumModifiedQuadChar k p =
      ∑ a ∈ distinctNonzeroTuples (ZMod p) k, modifiedQuadChar (ZMod p) (∏ i, a i + 1) := by
  classical
  simp [sumModifiedQuadChar, hp.out]

/-- Sharp integer bound for the modified quadratic character sum at any odd prime $p \ne 2$ and
$1 \le k$: $\left|\sum'_{a} \left(\frac{\prod_i a_i + 1}{p}\right)'\right| \le
(k + 1) (p - 1)^{\underline{k - 1}}$. -/
theorem abs_sum_modifiedQuadChar_le_descFactorial {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {k : ℕ}
    (hk : 1 ≤ k) :
    |∑ a ∈ distinctNonzeroTuples (ZMod p) k, modifiedQuadChar (ZMod p) (∏ i, a i + 1)| ≤
      ((k + 1 : ℕ) : ℤ) * ((p - 1).descFactorial (k - 1) : ℤ) := by
  rw [sum_modifiedQuadChar_eq_add]
  have h1 := abs_sum_quadraticChar_distinctNonzeroTuples_le_descFactorial hp2 hk
  have h2 : (((distinctNonzeroTuples (ZMod p) k).filter fun a ↦ ∏ i, a i + 1 = 0).card : ℤ) ≤
      ((p - 1).descFactorial (k - 1) : ℤ) :=
    Nat.cast_le.mpr (card_distinctNonzeroTuples_prod_add_one_eq_zero_le_descFactorial hk)
  have h2_abs :
      |(((distinctNonzeroTuples (ZMod p) k).filter fun a ↦ ∏ i, a i + 1 = 0).card : ℤ)| ≤
        ((p - 1).descFactorial (k - 1) : ℤ) := by
    rwa [abs_of_nonneg (Nat.cast_nonneg _)]
  calc |(∑ a ∈ distinctNonzeroTuples (ZMod p) k, quadraticChar (ZMod p) (∏ i, a i + 1)) +
          (((distinctNonzeroTuples (ZMod p) k).filter fun a ↦ ∏ i, a i + 1 = 0).card : ℤ)|
      ≤ |∑ a ∈ distinctNonzeroTuples (ZMod p) k, quadraticChar (ZMod p) (∏ i, a i + 1)| +
          |(((distinctNonzeroTuples (ZMod p) k).filter fun a ↦ ∏ i, a i + 1 = 0).card : ℤ)| :=
        abs_add_le _ _
    _ ≤ (k : ℤ) * ((p - 1).descFactorial (k - 1) : ℤ) + ((p - 1).descFactorial (k - 1) : ℤ) :=
        add_le_add h1 h2_abs
    _ = ((k + 1 : ℕ) : ℤ) * ((p - 1).descFactorial (k - 1) : ℤ) := by push_cast; ring

private lemma descFactorial_pred_le_pow (p m : ℕ) : (p - 1).descFactorial m ≤ p ^ m :=
  (Nat.descFactorial_le_pow (p - 1) m).trans (Nat.pow_le_pow_left (Nat.sub_le p 1) m)

private lemma pow_sub_one_isLittleO_pow {k : ℕ} (hk : 1 ≤ k) :
    (fun p : ℕ ↦ (p : ℝ) ^ (k - 1)) =o[primeAtTopFilter] (fun p : ℕ ↦ (p : ℝ) ^ k) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine eventually_primeAtTopFilter ⟨max N 1, fun p hp _ ↦ ?_⟩
  have hpN : (N : ℝ) ≤ p := by exact_mod_cast (le_max_left N 1).trans hp
  have h1_lt : 1 / ε < (p : ℝ) := hN.trans_le hpN
  have h1_le : 1 ≤ ε * (p : ℝ) := by
    have := (div_lt_iff₀ hε).mp h1_lt
    linarith [mul_comm (p : ℝ) ε]
  have hp_pow_nn : (0 : ℝ) ≤ (p : ℝ) ^ (k - 1) := by positivity
  rw [Real.norm_of_nonneg hp_pow_nn, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ k)]
  calc (p : ℝ) ^ (k - 1) = 1 * (p : ℝ) ^ (k - 1) := (one_mul _).symm
    _ ≤ (ε * (p : ℝ)) * (p : ℝ) ^ (k - 1) := mul_le_mul_of_nonneg_right h1_le hp_pow_nn
    _ = ε * ((p : ℝ) ^ (k - 1) * (p : ℝ)) := by ring
    _ = ε * (p : ℝ) ^ k := by rw [← pow_succ, Nat.sub_add_cancel hk]

/-- Quantitative $O(p^{k - 1})$ estimate for the modified quadratic character sum over distinct
nonzero $k$-tuples along `primeAtTopFilter` ($1 \le k$). -/
theorem sumModifiedQuadChar_isBigO {k : ℕ} (hk : 1 ≤ k) :
    (fun p : ℕ ↦ (sumModifiedQuadChar k p : ℝ)) =O[primeAtTopFilter]
      (fun p : ℕ ↦ (p : ℝ) ^ (k - 1)) := by
  refine Asymptotics.IsBigO.of_bound (k + 1 : ℝ) ?_
  filter_upwards [eventually_prime_and_ne_two_primeAtTopFilter] with p ⟨hp, hp2⟩
  let _ : Fact p.Prime := ⟨hp⟩
  rw [sumModifiedQuadChar_of_prime, Real.norm_eq_abs,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ (k - 1))]
  have hbound := abs_sum_modifiedQuadChar_le_descFactorial hp2 hk
  have hpow : (p - 1).descFactorial (k - 1) ≤ p ^ (k - 1) :=
    descFactorial_pred_le_pow p (k - 1)
  have hZ : |∑ a ∈ distinctNonzeroTuples (ZMod p) k, modifiedQuadChar (ZMod p) (∏ i, a i + 1)| ≤
      ((k + 1 : ℕ) : ℤ) * ((p ^ (k - 1) : ℕ) : ℤ) :=
    hbound.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hpow) (Nat.cast_nonneg _))
  rw [← Int.cast_abs]
  calc ((|∑ a ∈ distinctNonzeroTuples (ZMod p) k,
            modifiedQuadChar (ZMod p) (∏ i, a i + 1)| : ℤ) : ℝ)
      ≤ (((k + 1 : ℕ) : ℤ) * ((p ^ (k - 1) : ℕ) : ℤ) : ℤ) := by exact_mod_cast hZ
    _ = (k + 1 : ℝ) * (p : ℝ) ^ (k - 1) := by push_cast; ring

/-- Little-$o$ estimate $\sum'_{a} \left(\frac{\prod_i a_i + 1}{p}\right)' = o(p^k)$ along
`primeAtTopFilter` ($1 \le k$). -/
theorem sumModifiedQuadChar_isLittleO {k : ℕ} (hk : 1 ≤ k) :
    (fun p : ℕ ↦ (sumModifiedQuadChar k p : ℝ)) =o[primeAtTopFilter]
      (fun p : ℕ ↦ (p : ℝ) ^ k) :=
  (sumModifiedQuadChar_isBigO hk).trans_isLittleO (pow_sub_one_isLittleO_pow hk)

/-! ### 5. Asymptotic formula for $N_k(p)$ ($1 \le k$) -/

private lemma pow_sub_descFactorial_pred_bounds (p : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ (p : ℝ) ^ k - ((p - 1).descFactorial k : ℝ) ∧
      (p : ℝ) ^ k - ((p - 1).descFactorial k : ℝ) ≤
        ((k : ℝ) * ((k : ℝ) + 1) / 2) * (p : ℝ) ^ (k - 1) := by
  refine ⟨sub_nonneg.mpr ?_, ?_⟩
  · exact_mod_cast descFactorial_pred_le_pow p k
  · induction k, hk using Nat.le_induction with
    | base =>
      cases p with
      | zero => simp
      | succ p' =>
        simp only [pow_one, Nat.add_sub_cancel, Nat.descFactorial_one, Nat.cast_add, Nat.cast_one,
          Nat.sub_self, pow_zero]
        ring_nf
        exact le_rfl
    | succ n hn ih =>
      rw [Nat.add_sub_cancel]
      cases p with
      | zero =>
        rw [Nat.zero_sub, Nat.descFactorial_succ]
        push_cast
        rw [zero_pow (by omega), zero_pow (by omega)]
        simp
      | succ p' =>
        set P : ℝ := ((p' + 1 : ℕ) : ℝ)
        set D : ℝ := ((p'.descFactorial n : ℕ) : ℝ)
        have hP_nn : 0 ≤ P := Nat.cast_nonneg _
        have hD_nn : 0 ≤ D := Nat.cast_nonneg _
        have hD_le : D ≤ P ^ n := by
          dsimp [D, P]
          exact_mod_cast descFactorial_pred_le_pow (p' + 1) n
        have hsub_ge : P - ((n + 1 : ℕ) : ℝ) ≤ ((p' - n : ℕ) : ℝ) := by
          dsimp [P]
          by_cases hnp : n ≤ p'
          · rw [Nat.cast_sub hnp]
            push_cast
            linarith
          · push Not at hnp
            rw [Nat.sub_eq_zero_of_le hnp.le]
            push_cast
            have : (p' : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnp
            linarith
        have hdesc_succ : (((p' + 1 - 1).descFactorial (n + 1) : ℕ) : ℝ) ≥
            (P - ((n + 1 : ℕ) : ℝ)) * D := by
          rw [Nat.add_sub_cancel, Nat.descFactorial_succ, Nat.cast_mul]
          exact mul_le_mul_of_nonneg_right hsub_ge hD_nn
        have hmul_ih : P * (P ^ n - D) ≤ ((n : ℝ) * ((n : ℝ) + 1) / 2) * P ^ n := by
          have h1 := mul_le_mul_of_nonneg_left ih hP_nn
          have hpow : P * P ^ (n - 1) = P ^ n := by
            rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hn]
          calc P * (P ^ n - D)
              ≤ P * (((n : ℝ) * ((n : ℝ) + 1) / 2) * P ^ (n - 1)) := h1
            _ = ((n : ℝ) * ((n : ℝ) + 1) / 2) * (P * P ^ (n - 1)) := by ring
            _ = ((n : ℝ) * ((n : ℝ) + 1) / 2) * P ^ n := by rw [hpow]
        calc P ^ (n + 1) - (((p' + 1 - 1).descFactorial (n + 1) : ℕ) : ℝ)
            ≤ P * P ^ n - (P - ((n + 1 : ℕ) : ℝ)) * D := by
              rw [pow_succ']
              linarith
          _ = P * (P ^ n - D) + ((n + 1 : ℕ) : ℝ) * D := by ring
          _ ≤ ((n : ℝ) * ((n : ℝ) + 1) / 2) * P ^ n + ((n + 1 : ℕ) : ℝ) * P ^ n :=
              add_le_add hmul_ih (mul_le_mul_of_nonneg_left hD_le (Nat.cast_nonneg _))
          _ = ((((n + 1 : ℕ) : ℝ)) * ((((n + 1 : ℕ) : ℝ)) + 1) / 2) * P ^ n := by
              push_cast; ring

/-- Explicit quantitative error bound for $N_k(p) - p^k / (k! \cdot 2)$ valid for every odd prime
$p \ne 2$ and every $1 \le k$. -/
theorem abs_numKDiophantineKTuples_sub_le {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {k : ℕ}
    (hk : 1 ≤ k) :
    |(numKDiophantineKTuples k p : ℝ) - (p : ℝ) ^ k / ((k.factorial : ℝ) * 2)| ≤
      ((((k : ℝ) + 1) * ((k : ℝ) + 2)) / (4 * (k.factorial : ℝ))) * (p : ℝ) ^ (k - 1) := by
  have hkf_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hdenom_pos : (0 : ℝ) < (k.factorial : ℝ) * 2 := by positivity
  have hcnt_Z := two_mul_factorial_mul_numKDiophantineKTuples k p hp2
  rw [Finset.sum_add_distrib, Finset.sum_const, card_distinctNonzeroTuples, ZMod.card,
    nsmul_eq_mul, mul_one] at hcnt_Z
  have hcnt_R : ((k.factorial : ℝ) * 2) * (numKDiophantineKTuples k p : ℝ) =
      ((p - 1).descFactorial k : ℝ) +
        (∑ a ∈ distinctNonzeroTuples (ZMod p) k,
          modifiedQuadChar (ZMod p) (∏ i, a i + 1) : ℝ) := by
    have hcast : ((2 * k.factorial * numKDiophantineKTuples k p : ℤ) : ℝ) =
        ((((p - 1).descFactorial k : ℤ) +
          ∑ a ∈ distinctNonzeroTuples (ZMod p) k,
            modifiedQuadChar (ZMod p) (∏ i, a i + 1) : ℤ) : ℝ) :=
      congrArg Int.cast hcnt_Z
    push_cast at hcast
    linarith
  have hdiff :
      (numKDiophantineKTuples k p : ℝ) - (p : ℝ) ^ k / ((k.factorial : ℝ) * 2) =
        ((((p - 1).descFactorial k : ℝ) - (p : ℝ) ^ k) +
          (∑ a ∈ distinctNonzeroTuples (ZMod p) k,
            modifiedQuadChar (ZMod p) (∏ i, a i + 1) : ℝ)) / ((k.factorial : ℝ) * 2) := by
    rw [eq_div_iff hdenom_pos.ne', sub_mul, div_mul_cancel₀ _ hdenom_pos.ne']
    linarith
  obtain ⟨hmain_nn, hmain_le⟩ := pow_sub_descFactorial_pred_bounds p hk
  have hmain_abs : |((p - 1).descFactorial k : ℝ) - (p : ℝ) ^ k| ≤
      ((k : ℝ) * ((k : ℝ) + 1) / 2) * (p : ℝ) ^ (k - 1) := by
    rw [abs_sub_comm, abs_of_nonneg hmain_nn]
    exact hmain_le
  have hmod_Z := abs_sum_modifiedQuadChar_le_descFactorial hp2 hk
  have hpow : (p - 1).descFactorial (k - 1) ≤ p ^ (k - 1) :=
    descFactorial_pred_le_pow p (k - 1)
  have hmod_abs :
      |(∑ a ∈ distinctNonzeroTuples (ZMod p) k,
          modifiedQuadChar (ZMod p) (∏ i, a i + 1) : ℝ)| ≤
        ((k : ℝ) + 1) * (p : ℝ) ^ (k - 1) := by
    have hZ2 : |∑ a ∈ distinctNonzeroTuples (ZMod p) k,
        modifiedQuadChar (ZMod p) (∏ i, a i + 1)| ≤
        ((k + 1 : ℕ) : ℤ) * ((p ^ (k - 1) : ℕ) : ℤ) :=
      hmod_Z.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hpow) (Nat.cast_nonneg _))
    rw [← Int.cast_sum, ← Int.cast_abs]
    calc ((|∑ a ∈ distinctNonzeroTuples (ZMod p) k,
              modifiedQuadChar (ZMod p) (∏ i, a i + 1)| : ℤ) : ℝ)
        ≤ (((k + 1 : ℕ) : ℤ) * ((p ^ (k - 1) : ℕ) : ℤ) : ℤ) := by exact_mod_cast hZ2
      _ = ((k : ℝ) + 1) * (p : ℝ) ^ (k - 1) := by push_cast; ring
  rw [hdiff, abs_div, abs_of_pos hdenom_pos, div_le_iff₀ hdenom_pos]
  calc |(((p - 1).descFactorial k : ℝ) - (p : ℝ) ^ k) +
          (∑ a ∈ distinctNonzeroTuples (ZMod p) k,
            modifiedQuadChar (ZMod p) (∏ i, a i + 1) : ℝ)|
      ≤ |((p - 1).descFactorial k : ℝ) - (p : ℝ) ^ k| +
          |(∑ a ∈ distinctNonzeroTuples (ZMod p) k,
            modifiedQuadChar (ZMod p) (∏ i, a i + 1) : ℝ)| := abs_add_le _ _
    _ ≤ ((k : ℝ) * ((k : ℝ) + 1) / 2) * (p : ℝ) ^ (k - 1) +
          ((k : ℝ) + 1) * (p : ℝ) ^ (k - 1) := add_le_add hmain_abs hmod_abs
    _ = (((k : ℝ) + 1) * ((k : ℝ) + 2) / (4 * (k.factorial : ℝ)) * (p : ℝ) ^ (k - 1)) *
          ((k.factorial : ℝ) * 2) := by
        field_simp [hkf_pos.ne']
        ring

/-- Quantitative $O(p^{k - 1})$ error estimate for the number $N_k(p)$ of $k$-Diophantine
$k$-tuples in $\mathbb{F}_p$ ($1 \le k$):
$N_k(p) - \frac{p^k}{k! \cdot 2} = O(p^{k - 1})$ along `primeAtTopFilter`. -/
theorem numKDiophantineKTuples_sub_isBigO {k : ℕ} (hk : 1 ≤ k) :
    (fun p : ℕ ↦ (numKDiophantineKTuples k p : ℝ) - (p : ℝ) ^ k / ((k.factorial : ℝ) * 2))
      =O[primeAtTopFilter] (fun p : ℕ ↦ (p : ℝ) ^ (k - 1)) := by
  refine Asymptotics.IsBigO.of_bound
    ((((k : ℝ) + 1) * ((k : ℝ) + 2)) / (4 * (k.factorial : ℝ))) ?_
  filter_upwards [eventually_prime_and_ne_two_primeAtTopFilter] with p ⟨hp, hp2⟩
  let _ : Fact p.Prime := ⟨hp⟩
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ (k - 1))]
  exact abs_numKDiophantineKTuples_sub_le hp2 hk

/-- Little-$o$ asymptotic formula for the number $N_k(p)$ of $k$-Diophantine $k$-tuples in
$\mathbb{F}_p$ ($1 \le k$):
$N_k(p) - \frac{p^k}{k! \cdot 2} = o(p^k)$ along `primeAtTopFilter`. -/
theorem numKDiophantineKTuples_sub_isLittleO {k : ℕ} (hk : 1 ≤ k) :
    (fun p : ℕ ↦ (numKDiophantineKTuples k p : ℝ) - (p : ℝ) ^ k / ((k.factorial : ℝ) * 2))
      =o[primeAtTopFilter] (fun p : ℕ ↦ (p : ℝ) ^ k) :=
  (numKDiophantineKTuples_sub_isBigO hk).trans_isLittleO (pow_sub_one_isLittleO_pow hk)

/-- Asymptotic equivalence $N_k(p) \sim \frac{p^k}{k! \cdot 2}$ along `primeAtTopFilter` for
$1 \le k$. -/
theorem numKDiophantineKTuples_isEquivalent {k : ℕ} (hk : 1 ≤ k) :
    (fun p : ℕ ↦ (numKDiophantineKTuples k p : ℝ)) ~[primeAtTopFilter]
      (fun p : ℕ ↦ (p : ℝ) ^ k / ((k.factorial : ℝ) * 2)) := by
  rw [Asymptotics.IsEquivalent]
  have hkf_ne : (((k.factorial : ℝ) * 2))⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)) two_ne_zero)
  have h := (numKDiophantineKTuples_sub_isLittleO hk).const_mul_right hkf_ne
  refine h.congr' Filter.EventuallyEq.rfl (Filter.Eventually.of_forall fun p ↦ ?_)
  ring

/-- Normalized ratio limit $\lim_{p \to \infty} \frac{N_k(p)}{p^k} = \frac{1}{k! \cdot 2}$ along
`primeAtTopFilter` for $1 \le k$. -/
theorem tendsto_numKDiophantineKTuples_div {k : ℕ} (hk : 1 ≤ k) :
    Filter.Tendsto (fun p : ℕ ↦ (numKDiophantineKTuples k p : ℝ) / (p : ℝ) ^ k)
      primeAtTopFilter (nhds (1 / ((k.factorial : ℝ) * 2))) := by
  have hdiv0 := (numKDiophantineKTuples_sub_isLittleO hk).tendsto_div_nhds_zero
  have hsum := hdiv0.add (tendsto_const_nhds (x := 1 / ((k.factorial : ℝ) * 2)))
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_prime_and_ne_two_primeAtTopFilter] with p ⟨hp, _⟩
  have hpk_ne : (p : ℝ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hkf_ne : (k.factorial : ℝ) * 2 ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)) two_ne_zero
  field_simp [hpk_ne, hkf_ne]
  ring

/-! ### 6. Sharpness of $1 \le k$: boundary behavior at $k = 0$ -/

/-- Over any commutative ring $R$, a finite subset $S \subseteq R$ is a $0$-Diophantine $0$-tuple if
and only if $S = \emptyset$ and $2 = 1 + 1$ is a square in $R$. -/
@[grind =]
theorem isKDiophantineTuple_zero_iff {R : Type*} [CommRing R] {S : Finset R} :
    IsKDiophantineTuple 0 0 S ↔ S = ∅ ∧ IsSquare (2 : R) := by
  rw [isKDiophantineTuple_self_iff, Finset.card_eq_zero]
  constructor
  · rintro ⟨_, rfl, hsq⟩
    rw [Finset.prod_empty, one_add_one_eq_two] at hsq
    exact ⟨rfl, hsq⟩
  · rintro ⟨rfl, hsq⟩
    rw [Finset.prod_empty, one_add_one_eq_two]
    exact ⟨Finset.notMem_empty 0, rfl, hsq⟩

/-- For any finite commutative ring $R$, the number of $0$-Diophantine $0$-tuples in $R$ is $1$ if
$2$ is a square in $R$ and $0$ otherwise. -/
theorem diophantineTupleCount_zero (R : Type*) [CommRing R] [Fintype R]
    [Decidable (IsSquare (2 : R))] :
    diophantineTupleCount R 0 0 = if IsSquare (2 : R) then 1 else 0 := by
  classical
  rw [diophantineTupleCount_def]
  by_cases hsq : IsSquare (2 : R)
  · have hfilter : (Finset.univ.filter fun S : Finset R ↦ IsKDiophantineTuple 0 0 S) = {∅} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isKDiophantineTuple_zero_iff, hsq,
        and_true, Finset.mem_singleton]
    rw [hfilter, Finset.card_singleton, ite_eq_left_iff.mpr fun h ↦ (h hsq).elim]
  · have hfilter : (Finset.univ.filter fun S : Finset R ↦ IsKDiophantineTuple 0 0 S) = ∅ := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, isKDiophantineTuple_zero_iff, hsq,
        and_false, Finset.notMem_empty]
    rw [hfilter, Finset.card_empty, ite_eq_right_iff.mpr fun h ↦ (hsq h).elim]

/-- For every odd prime $p \ne 2$, $N_0(p) = 1$ when $p \equiv \pm 1 \pmod 8$ and $N_0(p) = 0$
when $p \equiv \pm 3 \pmod 8$. -/
theorem numKDiophantineKTuples_zero_of_prime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    numKDiophantineKTuples 0 p = if p % 8 = 1 ∨ p % 8 = 7 then 1 else 0 := by
  classical
  rw [numKDiophantineKTuples_def, diophantineTupleCount_zero]
  simp only [ZMod.exists_sq_eq_two_iff hp2]

private def oddPartFactorial : ℕ → ℕ
  | 0 => 1
  | n + 1 => if (n + 1) % 2 = 1 then (n + 1) * oddPartFactorial n else oddPartFactorial n

private lemma oddPartFactorial_mod_two : ∀ n : ℕ, oddPartFactorial n % 2 = 1
  | 0 => rfl
  | n + 1 => by
    unfold oddPartFactorial
    split_ifs with h
    · rw [Nat.mul_mod, h, oddPartFactorial_mod_two n]
    · exact oddPartFactorial_mod_two n

private lemma dvd_oddPartFactorial {d : ℕ} (hd : d % 2 = 1) :
    ∀ {n : ℕ}, d ≤ n → d ∣ oddPartFactorial n
  | 0, hdn => by omega
  | n + 1, hdn => by
    unfold oddPartFactorial
    rcases eq_or_lt_of_le hdn with rfl | hlt
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hd).elim]
      exact dvd_mul_right (n + 1) _
    · have ih := dvd_oddPartFactorial hd (Nat.lt_succ_iff.mp hlt)
      split_ifs
      · exact dvd_mul_of_dvd_right ih _
      · exact ih

private lemma mod_eight_of_prime_factors_pm_one :
    ∀ m : ℕ, 1 ≤ m → (∀ p : ℕ, p.Prime → p ∣ m → p % 8 = 1 ∨ p % 8 = 7) →
      m % 8 = 1 ∨ m % 8 = 7 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm1 hfac
    rcases eq_or_lt_of_le hm1 with rfl | hgt1
    · exact Or.inl rfl
    · let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime hgt1.ne'
      have hpm : p ∣ m := Nat.minFac_dvd m
      let q := m / p
      have hmq : m = p * q := (Nat.mul_div_cancel' hpm).symm
      have hq_lt : q < m := Nat.div_lt_self (by omega) hp.one_lt
      have hq_ge1 : 1 ≤ q := by
        rcases Nat.eq_zero_or_pos q with hq0 | hq_pos
        · rw [hq0, mul_zero] at hmq
          omega
        · exact hq_pos
      have hp8 : p % 8 = 1 ∨ p % 8 = 7 := hfac p hp hpm
      have hq8 : q % 8 = 1 ∨ q % 8 = 7 :=
        ih q hq_lt hq_ge1 fun r hr hrad ↦ hfac r hr (hrad.trans ⟨p, by rw [hmq, mul_comm]⟩)
      rw [hmq, Nat.mul_mod]
      rcases hp8 with hp8 | hp8 <;> rcases hq8 with hq8 | hq8 <;> rw [hp8, hq8] <;> decide

/-- Infinitely many primes satisfy $N_0(p) = 1$ ($p \equiv \pm 1 \pmod 8$). -/
theorem frequently_numKDiophantineKTuples_zero_eq_one :
    ∃ᶠ p in primeAtTopFilter, numKDiophantineKTuples 0 p = 1 := by
  rw [Filter.Frequently, eventually_primeAtTopFilter_iff]
  push Not
  intro N
  let n := max N 3
  let M := 2 * (n.factorial) ^ 2 - 1
  have hfac_ge : 6 ≤ n.factorial :=
    (by decide : 6 ≤ (3 : ℕ).factorial).trans (Nat.factorial_le (le_max_right N 3))
  have hsq_ge : 36 ≤ n.factorial ^ 2 := by nlinarith
  have hM_gt1 : 1 < M := by dsimp [M]; omega
  let p := M.minFac
  have hp : p.Prime := Nat.minFac_prime hM_gt1.ne'
  have hpM : p ∣ M := Nat.minFac_dvd M
  have hp_gt_n : n < p := by
    by_contra hle
    push Not at hle
    have hpn : p ∣ n.factorial := Nat.dvd_factorial hp.pos hle
    have hp2n : p ∣ 2 * (n.factorial) ^ 2 := by
      rw [sq, ← mul_assoc]
      exact dvd_mul_of_dvd_right hpn _
    have hsum : M + 1 = 2 * (n.factorial) ^ 2 := by dsimp [M]; omega
    have hp1 : p ∣ 1 := (Nat.dvd_add_right hpM).mp (hsum ▸ hp2n)
    exact hp.not_dvd_one hp1
  have hp2 : p ≠ 2 := by omega
  let _ : Fact p.Prime := ⟨hp⟩
  have hsq2 : IsSquare (2 : ZMod p) := by
    refine ⟨2 * (n.factorial : ZMod p), ?_⟩
    have hM0 : (M : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff M p).mpr hpM
    have hM1 : ((M + 1 : ℕ) : ZMod p) = 1 := by simp [hM0]
    have hsum : M + 1 = 2 * (n.factorial) ^ 2 := by dsimp [M]; omega
    rw [hsum] at hM1
    push_cast at hM1
    calc (2 : ZMod p) = 2 * 1 := (mul_one 2).symm
      _ = 2 * (2 * (n.factorial : ZMod p) ^ 2) := by rw [hM1]
      _ = (2 * (n.factorial : ZMod p)) * (2 * (n.factorial : ZMod p)) := by ring
  refine ⟨p, (le_max_left N 3).trans hp_gt_n.le, hp, ?_⟩
  classical
  rw [numKDiophantineKTuples_def, diophantineTupleCount_zero,
    ite_eq_left_iff.mpr fun h ↦ (h hsq2).elim]

/-- Infinitely many primes satisfy $N_0(p) = 0$ ($p \equiv \pm 3 \pmod 8$). -/
theorem frequently_numKDiophantineKTuples_zero_eq_zero :
    ∃ᶠ p in primeAtTopFilter, numKDiophantineKTuples 0 p = 0 := by
  rw [Filter.Frequently, eventually_primeAtTopFilter_iff]
  push Not
  intro N
  let n := max N 3
  let Q := oddPartFactorial n
  let M := 2 * Q ^ 2 + 1
  have hQ_odd : Q % 2 = 1 := oddPartFactorial_mod_two n
  have hM_mod8 : M % 8 = 3 := by
    obtain ⟨t, ht⟩ : ∃ t, Q = 2 * t + 1 := ⟨Q / 2, by omega⟩
    have hM_eq : M = 8 * (t * (t + 1)) + 3 := by dsimp [M]; rw [ht]; ring
    omega
  have hnot_all : ¬ ∀ p : ℕ, p.Prime → p ∣ M → p % 8 = 1 ∨ p % 8 = 7 := by
    intro hall
    have := mod_eight_of_prime_factors_pm_one M (by dsimp [M]; omega) hall
    omega
  push Not at hnot_all
  obtain ⟨p, hp, hpM, hp1, hp7⟩ := hnot_all
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · exfalso
      have : M % 2 = 0 := Nat.mod_eq_zero_of_dvd hpM
      omega
    · exact hodd
  have hp_gt_n : n < p := by
    by_contra hle
    push Not at hle
    have hpQ : p ∣ Q := dvd_oddPartFactorial hp_odd hle
    have hp2Q : p ∣ 2 * Q ^ 2 := by
      rw [sq, ← mul_assoc]
      exact dvd_mul_of_dvd_right hpQ _
    have hp1_dvd : p ∣ 1 := (Nat.dvd_add_right hp2Q).mp hpM
    exact hp.not_dvd_one hp1_dvd
  let _ : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  refine ⟨p, (le_max_left N 3).trans hp_gt_n.le, hp, ?_⟩
  rw [numKDiophantineKTuples_zero_of_prime hp2]
  simp [hp1, hp7]

/-- Because $N_0(p)$ takes both values $0$ and $1$ infinitely often along `primeAtTopFilter`,
$N_0(p)$ has no limit in $\mathbb{R}$ as the prime $p \to \infty$. -/
theorem not_exists_tendsto_numKDiophantineKTuples_zero :
    ¬ ∃ c : ℝ, Filter.Tendsto (fun p : ℕ ↦ (numKDiophantineKTuples 0 p : ℝ))
        primeAtTopFilter (nhds c) := by
  rintro ⟨c, htend⟩
  have hfreq0 : ∃ᶠ p in primeAtTopFilter, (numKDiophantineKTuples 0 p : ℝ) = 0 :=
    frequently_numKDiophantineKTuples_zero_eq_zero.mono fun _ hp ↦ by simp [hp]
  have hfreq1 : ∃ᶠ p in primeAtTopFilter, (numKDiophantineKTuples 0 p : ℝ) = 1 :=
    frequently_numKDiophantineKTuples_zero_eq_one.mono fun _ hp ↦ by simp [hp]
  have hc0 : c = 0 := tendsto_nhds_unique_of_frequently_eq htend tendsto_const_nhds hfreq0
  have hc1 : c = 1 := tendsto_nhds_unique_of_frequently_eq htend tendsto_const_nhds hfreq1
  linarith

/-- Sharpness of $1 \le k$: at $k = 0$, $N_0(p)$ is not asymptotically equivalent to
$\frac{p^0}{0! \cdot 2} = \frac{1}{2}$ along `primeAtTopFilter` (in fact $N_0(p)$ oscillates
infinitely often between $0$ and $1$ and has no limit). -/
theorem not_numKDiophantineKTuples_zero_isEquivalent :
    ¬ ((fun p : ℕ ↦ (numKDiophantineKTuples 0 p : ℝ)) ~[primeAtTopFilter]
        (fun p : ℕ ↦ (p : ℝ) ^ 0 / ((Nat.factorial 0 : ℝ) * 2))) := by
  intro heq
  have hconst : (fun p : ℕ ↦ (p : ℝ) ^ 0 / ((Nat.factorial 0 : ℝ) * 2)) =
      Function.const ℕ (1 / 2 : ℝ) := by
    ext p
    norm_num
  rw [hconst] at heq
  exact not_exists_tendsto_numKDiophantineKTuples_zero ⟨1 / 2, heq.tendsto_const⟩

end Papers.arxiv_2201_06232
