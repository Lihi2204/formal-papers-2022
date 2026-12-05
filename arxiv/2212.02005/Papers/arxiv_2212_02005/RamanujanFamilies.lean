module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ján Mináč, Lyle Muller, Tung T. Nguyen,
   Nguyễn Duy Tân, "On the Paley graph of a quadratic character", arXiv:2212.02005,
   https://arxiv.org/abs/2212.02005. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02005.Ramanujan

import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Infinitude of Prime-Pair Families of Ramanujan Generalized Paley Graphs

Formalization of Remark 4.4 of Ján Mináč, Lyle Muller, Tung T. Nguyen, and Nguyễn Duy Tân,
"On the Paley graph of a quadratic character" (`arXiv:2212.02005v2`,
`paley_graph_v2.tex`, lines 638–658), establishing unconditionally
under standard Lean axioms that all three two-prime families of Theorem 4.3 — Families (4), (5),
and (7) — contain infinitely many prime pairs and infinitely many Ramanujan generalized Paley
graphs `P_Δ`.

## Proof strategy

While the source paper invokes the prime number theorem for arithmetic progressions, each of the
three two-prime infinitude claims admits a completely elementary unconditional proof using
Dirichlet's theorem on primes in arithmetic progressions (`Nat.infinite_setOfPred_prime_and_modEq`),
Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`), and Fermat's Little Theorem
(`Nat.ModEq.pow_card_sub_one_eq_one`):

1. **Family (4)** (`D = 4 p₁ p₂`, `p₁ p₂ ≡ 3 (mod 4)`, `p₁ < p₂ ≤ 4 p₁ - 5`):
   for any `N`, choose a prime `q ≥ max N 5` with `q ≡ 1 (mod 4)` and take the smallest prime
   `p₂ > q` with `p₂ ≡ 3 (mod 4)`. The largest prime `p₁ ∈ [q, p₂)` satisfies `p₁ ≡ 1 (mod 4)`,
   and Bertrand's postulate yields a prime `b ∈ (p₁, 2 p₁]`, forcing `p₂ ≤ b ≤ 2 p₁ ≤ 4 p₁ - 5`.
2. **Family (5)** (`D = 8 p₁ p₂`, `2 < p₁ < p₂ ≤ 2 p₁ - 3`):
   if no such prime pair existed with `p₁ ≥ M := max N 5`, then starting from a prime `q₀ ≥ M`
   and repeatedly applying Bertrand's postulate would force every term `q k = 2^k (q₀ - 1) + 1`
   to be prime. At `k = q₀ - 1`, Fermat's Little Theorem yields `q₀ ∣ q (q₀ - 1)` with
   `q₀ < q (q₀ - 1)`, contradicting primality.
3. **Family (7)** (`D = p₁ p₂`, `p₁ p₂ ≡ 1 (mod 4)`, `p₁ < p₂ ≤ 8 p₁ - 9`):
   choose a prime `p₁ ≥ max N 5`, a Bertrand prime `p₂ ∈ (p₁, 2 p₁]`, and a Bertrand prime
   `p₃ ∈ (p₂, 2 p₂]`. By pigeonhole on residues modulo `4`, two of `{p₁, p₂, p₃}` are congruent
   modulo `4`, giving `(a * b) % 4 = 1` and `b ≤ 4 a ≤ 8 a - 9`.

## Main declarations

- `Papers.arxiv_2212_02005.infinite_prime_pairs_family4`,
  `Papers.arxiv_2212_02005.infinite_ramanujan_paleyGraph_family4`
- `Papers.arxiv_2212_02005.infinite_prime_pairs_family5`,
  `Papers.arxiv_2212_02005.infinite_ramanujan_paleyGraph_family5`
- `Papers.arxiv_2212_02005.infinite_prime_pairs_family7`,
  `Papers.arxiv_2212_02005.infinite_ramanujan_paleyGraph_family7`

## Source correspondence

- `paley_graph_v2.tex` (Remark 4.4, lines 638–658):
  - Family (4) (`D = 4 p₁ p₂`, lines 639–655): `infinite_prime_pairs_family4`,
    `infinite_ramanujan_paleyGraph_family4`.
  - Family (5) (`D = 8 p₁ p₂`, line 657): `infinite_prime_pairs_family5`,
    `infinite_ramanujan_paleyGraph_family5`.
  - Family (7) (`D = p₁ p₂`, line 657): `infinite_prime_pairs_family7`,
    `infinite_ramanujan_paleyGraph_family7`.
-/

public section

namespace Papers.arxiv_2212_02005

private lemma infinite_pairs_of_unbounded {P : ℕ → ℕ → Prop}
    (h : ∀ N : ℕ, ∃ p₁ p₂ : ℕ, N ≤ p₁ ∧ P p₁ p₂) :
    {x : ℕ × ℕ | P x.1 x.2}.Infinite := by
  intro hfin
  have hinf : (Prod.fst '' {x : ℕ × ℕ | P x.1 x.2}).Infinite :=
    Set.infinite_of_forall_exists_gt fun N ↦ by
      obtain ⟨p₁, p₂, hp₁, hP⟩ := h (N + 1)
      exact ⟨p₁, ⟨(p₁, p₂), hP, rfl⟩, by omega⟩
  exact hinf (hfin.image Prod.fst)

private lemma isFundamentalDiscr_of_four_mul_sf {m : ℕ} (hsf : Squarefree m)
    (hmod : m % 4 = 2 ∨ m % 4 = 3) : (4 * (m : ℤ)).IsFundamentalDiscr :=
  Int.isFundamentalDiscr_iff_squarefree.mpr <|
    Or.inr ⟨by omega, by
      have hdiv : (4 * (m : ℤ)) / 4 = (m : ℤ) := by omega
      rw [hdiv]
      exact Int.squarefree_natAbs.mp (by rw [Int.natAbs_natCast]; exact hsf), by omega⟩

private lemma isFundamentalDiscr_four_mul_prime_mul_prime {p₁ p₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hmod : (p₁ * p₂) % 4 = 3) (hlt : p₁ < p₂) :
    (4 * (p₁ : ℤ) * (p₂ : ℤ)).IsFundamentalDiscr := by
  have hcop : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr (by omega)
  have hsf : Squarefree (p₁ * p₂) :=
    (Nat.squarefree_mul hcop).mpr ⟨hp₁.squarefree, hp₂.squarefree⟩
  have h := isFundamentalDiscr_of_four_mul_sf hsf (Or.inr hmod)
  rwa [show (4 * ((p₁ * p₂ : ℕ) : ℤ)) = 4 * (p₁ : ℤ) * (p₂ : ℤ) by push_cast; ring] at h

private lemma isFundamentalDiscr_eight_mul_prime_mul_prime {p₁ p₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₁_gt2 : 2 < p₁) (hlt : p₁ < p₂) :
    (8 * (p₁ : ℤ) * (p₂ : ℤ)).IsFundamentalDiscr := by
  have hp₁_odd : Odd p₁ := hp₁.odd_of_ne_two (by omega)
  have hp₂_odd : Odd p₂ := hp₂.odd_of_ne_two (by omega)
  have hprod_odd : Odd (p₁ * p₂) := hp₁_odd.mul hp₂_odd
  have hcop12 : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr (by omega)
  have hsf12 : Squarefree (p₁ * p₂) :=
    (Nat.squarefree_mul hcop12).mpr ⟨hp₁.squarefree, hp₂.squarefree⟩
  have hsf : Squarefree (2 * (p₁ * p₂)) :=
    (Nat.squarefree_mul (Nat.coprime_two_left.mpr hprod_odd)).mpr ⟨Nat.prime_two.squarefree, hsf12⟩
  have hmod : (2 * (p₁ * p₂)) % 4 = 2 := by obtain ⟨t, ht⟩ := hprod_odd; omega
  have h := isFundamentalDiscr_of_four_mul_sf hsf (Or.inl hmod)
  rwa [show (4 * ((2 * (p₁ * p₂) : ℕ) : ℤ)) = 8 * (p₁ : ℤ) * (p₂ : ℤ) by push_cast; ring] at h

private lemma isFundamentalDiscr_prime_mul_prime {p₁ p₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hmod : (p₁ * p₂) % 4 = 1) (hlt : p₁ < p₂) :
    ((p₁ : ℤ) * (p₂ : ℤ)).IsFundamentalDiscr := by
  have hcop : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr (by omega)
  have hsf : Squarefree (p₁ * p₂) :=
    (Nat.squarefree_mul hcop).mpr ⟨hp₁.squarefree, hp₂.squarefree⟩
  have hcast : (p₁ : ℤ) * (p₂ : ℤ) = ((p₁ * p₂ : ℕ) : ℤ) := by push_cast; rfl
  refine Int.isFundamentalDiscr_iff_squarefree.mpr (Or.inl ⟨?_, ?_⟩)
  · rw [hcast]; omega
  · rw [hcast]; exact Int.squarefree_natAbs.mp (by rw [Int.natAbs_natCast]; exact hsf)

private lemma mul_prime_bounds (c : ℕ) {p₁ p₂ : ℕ} {a : ℤ} (hc : 1 ≤ c)
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₁_ge : a.toNat + 1 ≤ p₁) :
    1 < (c : ℤ) * (p₁ : ℤ) * (p₂ : ℤ) ∧
    ((c : ℤ) * (p₁ : ℤ) * (p₂ : ℤ)).natAbs = c * p₁ * p₂ ∧
    a < (c : ℤ) * (p₁ : ℤ) * (p₂ : ℤ) := by
  have hcZ : (1 : ℤ) ≤ (c : ℤ) := by exact_mod_cast hc
  have hp₁Z : (2 : ℤ) ≤ (p₁ : ℤ) := by exact_mod_cast hp₁.two_le
  have hp₂Z : (2 : ℤ) ≤ (p₂ : ℤ) := by exact_mod_cast hp₂.two_le
  have h1 : a < ((a.toNat + 1 : ℕ) : ℤ) := by omega
  have h2 : ((a.toNat + 1 : ℕ) : ℤ) ≤ (p₁ : ℤ) := by exact_mod_cast hp₁_ge
  have hp₁_le : (p₁ : ℤ) ≤ (c : ℤ) * (p₁ : ℤ) := le_mul_of_one_le_left (by omega) hcZ
  have hcp₁_le : (c : ℤ) * (p₁ : ℤ) ≤ (c : ℤ) * (p₁ : ℤ) * (p₂ : ℤ) :=
    le_mul_of_one_le_right (by omega) (by omega)
  refine ⟨by omega, ?_, by omega⟩
  have hcast : (c : ℤ) * (p₁ : ℤ) * (p₂ : ℤ) = ((c * p₁ * p₂ : ℕ) : ℤ) := by push_cast; ring
  rw [hcast, Int.natAbs_natCast]

/-! ### 1. Family (4): `D = 4 p₁ p₂`, `p₁ p₂ ≡ 3 (mod 4)`, `p₁ < p₂ ≤ 4 p₁ - 5` -/

section Family4

private lemma exists_prime_pair_family4 (N : ℕ) :
    ∃ p₁ p₂ : ℕ, N ≤ p₁ ∧ p₁.Prime ∧ p₂.Prime ∧ (p₁ * p₂) % 4 = 3 ∧
      p₁ < p₂ ∧ p₂ ≤ 4 * p₁ - 5 := by
  classical
  set M := max N 5
  have hM5 : 5 ≤ M := le_max_right N 5
  have hMN : N ≤ M := le_max_left N 5
  have hdir1 := Nat.infinite_setOfPred_prime_and_modEq (q := 4) (a := 1) (by decide) (by decide)
  obtain ⟨q, ⟨hq_prime, hq_mod⟩, hq_not⟩ := hdir1.exists_notMem_finset (Finset.range (M + 1))
  have hq_ge : M ≤ q := by
    have : ¬ q < M + 1 := by simpa [Finset.mem_range] using hq_not
    omega
  have hq_mod4 : q % 4 = 1 := by simpa [Nat.ModEq] using hq_mod
  have hdir3 := Nat.infinite_setOfPred_prime_and_modEq (q := 4) (a := 3) (by decide) (by decide)
  obtain ⟨r, ⟨hr_prime, hr_mod⟩, hr_not⟩ := hdir3.exists_notMem_finset (Finset.range (q + 1))
  have hr_gt : q < r := by
    have : ¬ r < q + 1 := by simpa [Finset.mem_range] using hr_not
    omega
  have hr_mod4 : r % 4 = 3 := by simpa [Nat.ModEq] using hr_mod
  have hex : ∃ m : ℕ, q < m ∧ m.Prime ∧ m % 4 = 3 := ⟨r, hr_gt, hr_prime, hr_mod4⟩
  let p₂ := Nat.find hex
  obtain ⟨hp₂_gt, hp₂_prime, hp₂_mod4⟩ := Nat.find_spec hex
  have hp₂_min : ∀ m < p₂, ¬ (q < m ∧ m.Prime ∧ m % 4 = 3) := fun m hm ↦ Nat.find_min hex hm
  let S : Finset ℕ := (Finset.Ico q p₂).filter Nat.Prime
  have hq_mem : q ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hp₂_gt⟩, hq_prime⟩
  let p₁ := S.max' ⟨q, hq_mem⟩
  have hp₁_mem : p₁ ∈ S := Finset.max'_mem S ⟨q, hq_mem⟩
  have hp₁_Ico : q ≤ p₁ ∧ p₁ < p₂ := Finset.mem_Ico.mp (Finset.mem_filter.mp hp₁_mem).1
  have hp₁_prime : p₁.Prime := (Finset.mem_filter.mp hp₁_mem).2
  have hp₁_odd : Odd p₁ := hp₁_prime.odd_of_ne_two (by omega)
  have hp₁_mod4 : p₁ % 4 = 1 := by
    obtain ⟨t, ht⟩ := hp₁_odd
    rcases eq_or_lt_of_le hp₁_Ico.1 with hqp | hq_lt
    · rw [← hqp]; exact hq_mod4
    · have hne3 : p₁ % 4 ≠ 3 := fun h3 ↦ hp₂_min p₁ hp₁_Ico.2 ⟨hq_lt, hp₁_prime, h3⟩
      omega
  have hprod_mod : (p₁ * p₂) % 4 = 3 := by
    rw [Nat.mul_mod, hp₁_mod4, hp₂_mod4]
  obtain ⟨b, hb_prime, hb_gt, hb_le⟩ := Nat.exists_prime_lt_and_le_two_mul p₁ hp₁_prime.ne_zero
  have hp₂_le_b : p₂ ≤ b := by
    by_contra! hb_lt
    have hb_mem : b ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hb_lt⟩, hb_prime⟩
    have hble : b ≤ p₁ := Finset.le_max' S b hb_mem
    omega
  exact ⟨p₁, p₂, by omega, hp₁_prime, hp₂_prime, hprod_mod, hp₁_Ico.2, by omega⟩

/-- Infinitely many prime pairs `(p₁, p₂)` satisfy `p₁ p₂ ≡ 3 (mod 4)` and `p₁ < p₂ ≤ 4 p₁ - 5`. -/
theorem infinite_prime_pairs_family4 :
    {x : ℕ × ℕ | x.1.Prime ∧ x.2.Prime ∧ (x.1 * x.2) % 4 = 3 ∧
      x.1 < x.2 ∧ x.2 ≤ 4 * x.1 - 5}.Infinite :=
  infinite_pairs_of_unbounded exists_prime_pair_family4

/-- Infinitely many positive fundamental discriminants `Δ = 4 p₁ p₂` with `p₁ p₂ ≡ 3 (mod 4)`
and `p₁ < p₂ ≤ 4 p₁ - 5` yield Ramanujan generalized Paley graphs `P_Δ`. -/
theorem infinite_ramanujan_paleyGraph_family4 :
    {Δ : ℤ | ∃ (p₁ p₂ : ℕ), p₁.Prime ∧ p₂.Prime ∧ (p₁ * p₂) % 4 = 3 ∧ p₁ < p₂ ∧
      p₂ ≤ 4 * p₁ - 5 ∧ Δ = 4 * (p₁ : ℤ) * (p₂ : ℤ) ∧
      ∃ (hΔ : Δ.IsFundamentalDiscr) (hΔ1 : 1 < Δ),
        have : NeZero Δ.natAbs := hΔ.neZero_natAbs
        (paleyGraph Δ hΔ hΔ1).IsRamanujanGraph}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun a ↦ ?_
  obtain ⟨p₁, p₂, hp₁_ge, hp₁, hp₂, hmod, hlt, hle⟩ :=
    exists_prime_pair_family4 (a.toNat + 1)
  have hΔ := isFundamentalDiscr_four_mul_prime_mul_prime hp₁ hp₂ hmod hlt
  obtain ⟨hΔ1, hnatAbs, ha_lt⟩ := mul_prime_bounds 4 (by decide) hp₁ hp₂ hp₁_ge
  simp only [Nat.cast_ofNat] at hΔ1 hnatAbs ha_lt
  exact ⟨4 * (p₁ : ℤ) * (p₂ : ℤ),
    ⟨p₁, p₂, hp₁, hp₂, hmod, hlt, hle, rfl, hΔ, hΔ1,
      (isRamanujanGraph_paleyGraph_iff_classification hΔ hΔ1).mpr
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨p₁, p₂, hp₁, hp₂, hmod, hlt, hle, hnatAbs⟩))))⟩,
    ha_lt⟩

end Family4

/-! ### 2. Family (5): `D = 8 p₁ p₂`, `2 < p₁ < p₂ ≤ 2 p₁ - 3` -/

section Family5

private lemma exists_prime_pair_family5 (N : ℕ) :
    ∃ p₁ p₂ : ℕ, N ≤ p₁ ∧ p₁.Prime ∧ p₂.Prime ∧ 2 < p₁ ∧ p₁ < p₂ ∧ p₂ ≤ 2 * p₁ - 3 := by
  set M := max N 5
  have hM5 : 5 ≤ M := le_max_right N 5
  have hMN : N ≤ M := le_max_left N 5
  by_contra hno
  push Not at hno
  obtain ⟨q₀, hq₀_ge, hq₀_prime⟩ := Nat.exists_infinite_primes M
  have hq₀_odd : Odd q₀ := hq₀_prime.odd_of_ne_two (by omega)
  let q : ℕ → ℕ := fun k ↦ 2 ^ k * (q₀ - 1) + 1
  have hq_rec : ∀ k, q (k + 1) = 2 * q k - 1 := fun k ↦ by
    dsimp only [q]
    have hpow : 2 ^ (k + 1) * (q₀ - 1) = 2 * (2 ^ k * (q₀ - 1)) := by ring
    omega
  have hq_all : ∀ k, (q k).Prime ∧ M ≤ q k := by
    intro k
    induction k with
    | zero =>
      have h0 : q 0 = q₀ := by dsimp only [q]; omega
      rw [h0]
      exact ⟨hq₀_prime, hq₀_ge⟩
    | succ k ih =>
      obtain ⟨hk_prime, hk_ge⟩ := ih
      obtain ⟨r, hr_prime, hr_gt, hr_le⟩ :=
        Nat.exists_prime_lt_and_le_two_mul (q k) hk_prime.ne_zero
      have hr_gt_bound : 2 * q k - 3 < r :=
        hno (q k) r (by omega) hk_prime hr_prime (by omega) hr_gt
      have hr_ne_even1 : r ≠ 2 * q k := by
        intro h
        have h2r : 2 ∣ r := ⟨q k, h⟩
        have hr2 : r = 2 := ((Nat.dvd_prime hr_prime).mp h2r).resolve_left (by decide) |>.symm
        omega
      have hr_ne_even2 : r ≠ 2 * q k - 2 := by
        intro h
        have h2r : 2 ∣ r := ⟨q k - 1, by omega⟩
        have hr2 : r = 2 := ((Nat.dvd_prime hr_prime).mp h2r).resolve_left (by decide) |>.symm
        omega
      have hr_eq : r = q (k + 1) := by rw [hq_rec]; omega
      rw [← hr_eq]
      exact ⟨hr_prime, by omega⟩
  have hprime_last : (q (q₀ - 1)).Prime := (hq_all (q₀ - 1)).1
  have hflt : 2 ^ (q₀ - 1) ≡ 1 [MOD q₀] :=
    Nat.ModEq.pow_card_sub_one_eq_one hq₀_prime (Nat.coprime_two_left.mpr hq₀_odd)
  have hmod0 : q (q₀ - 1) ≡ 0 [MOD q₀] := by
    dsimp only [q]
    calc 2 ^ (q₀ - 1) * (q₀ - 1) + 1
        ≡ 1 * (q₀ - 1) + 1 [MOD q₀] := (hflt.mul_right (q₀ - 1)).add_right 1
      _ = q₀ := by omega
      _ ≡ 0 [MOD q₀] := Nat.modEq_zero_iff_dvd.mpr dvd_rfl
  have hdvd : q₀ ∣ q (q₀ - 1) := Nat.modEq_zero_iff_dvd.mp hmod0
  have h2pow : 2 ≤ 2 ^ (q₀ - 1) := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (q₀ - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hq0_lt : q₀ < q (q₀ - 1) := by
    dsimp only [q]
    have hmul : 2 * (q₀ - 1) ≤ 2 ^ (q₀ - 1) * (q₀ - 1) := Nat.mul_le_mul_right (q₀ - 1) h2pow
    omega
  rcases (Nat.dvd_prime hprime_last).mp hdvd with h1 | heq <;> omega

/-- Infinitely many prime pairs `(p₁, p₂)` satisfy `2 < p₁ < p₂ ≤ 2 p₁ - 3`. -/
theorem infinite_prime_pairs_family5 :
    {x : ℕ × ℕ | x.1.Prime ∧ x.2.Prime ∧ 2 < x.1 ∧ x.1 < x.2 ∧ x.2 ≤ 2 * x.1 - 3}.Infinite :=
  infinite_pairs_of_unbounded exists_prime_pair_family5

/-- Infinitely many positive fundamental discriminants `Δ = 8 p₁ p₂` with `2 < p₁ < p₂ ≤ 2 p₁ - 3`
yield Ramanujan generalized Paley graphs `P_Δ`. -/
theorem infinite_ramanujan_paleyGraph_family5 :
    {Δ : ℤ | ∃ (p₁ p₂ : ℕ), p₁.Prime ∧ p₂.Prime ∧ 2 < p₁ ∧ p₁ < p₂ ∧
      p₂ ≤ 2 * p₁ - 3 ∧ Δ = 8 * (p₁ : ℤ) * (p₂ : ℤ) ∧
      ∃ (hΔ : Δ.IsFundamentalDiscr) (hΔ1 : 1 < Δ),
        have : NeZero Δ.natAbs := hΔ.neZero_natAbs
        (paleyGraph Δ hΔ hΔ1).IsRamanujanGraph}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun a ↦ ?_
  obtain ⟨p₁, p₂, hp₁_ge, hp₁, hp₂, hp₁_gt2, hlt, hle⟩ :=
    exists_prime_pair_family5 (a.toNat + 1)
  have hΔ := isFundamentalDiscr_eight_mul_prime_mul_prime hp₁ hp₂ hp₁_gt2 hlt
  obtain ⟨hΔ1, hnatAbs, ha_lt⟩ := mul_prime_bounds 8 (by decide) hp₁ hp₂ hp₁_ge
  simp only [Nat.cast_ofNat] at hΔ1 hnatAbs ha_lt
  exact ⟨8 * (p₁ : ℤ) * (p₂ : ℤ),
    ⟨p₁, p₂, hp₁, hp₂, hp₁_gt2, hlt, hle, rfl, hΔ, hΔ1,
      (isRamanujanGraph_paleyGraph_iff_classification hΔ hΔ1).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨p₁, p₂, hp₁, hp₂, hp₁_gt2, hlt, hle, hnatAbs⟩)))))⟩,
    ha_lt⟩

end Family5

/-! ### 3. Family (7): `D = p₁ p₂`, `p₁ p₂ ≡ 1 (mod 4)`, `p₁ < p₂ ≤ 8 p₁ - 9` -/

section Family7

private lemma exists_prime_pair_family7 (N : ℕ) :
    ∃ p₁ p₂ : ℕ, N ≤ p₁ ∧ p₁.Prime ∧ p₂.Prime ∧ (p₁ * p₂) % 4 = 1 ∧
      p₁ < p₂ ∧ p₂ ≤ 8 * p₁ - 9 := by
  set M := max N 5
  have hM5 : 5 ≤ M := le_max_right N 5
  have hMN : N ≤ M := le_max_left N 5
  obtain ⟨p₁, hp₁_ge, hp₁⟩ := Nat.exists_infinite_primes M
  obtain ⟨p₂, hp₂, hp₁₂_lt, hp₂_le⟩ := Nat.exists_prime_lt_and_le_two_mul p₁ hp₁.ne_zero
  obtain ⟨p₃, hp₃, hp₂₃_lt, hp₃_le⟩ := Nat.exists_prime_lt_and_le_two_mul p₂ hp₂.ne_zero
  have h1 : p₁ % 4 = 1 ∨ p₁ % 4 = 3 := by
    obtain ⟨k, hk⟩ := hp₁.odd_of_ne_two (by omega); omega
  have h2 : p₂ % 4 = 1 ∨ p₂ % 4 = 3 := by
    obtain ⟨k, hk⟩ := hp₂.odd_of_ne_two (by omega); omega
  have h3 : p₃ % 4 = 1 ∨ p₃ % 4 = 3 := by
    obtain ⟨k, hk⟩ := hp₃.odd_of_ne_two (by omega); omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact ⟨p₁, p₂, by omega, hp₁, hp₂, by rw [Nat.mul_mod, h1, h2], hp₁₂_lt, by omega⟩
  · rcases h3 with h3 | h3
    · exact ⟨p₁, p₃, by omega, hp₁, hp₃, by rw [Nat.mul_mod, h1, h3], by omega, by omega⟩
    · exact ⟨p₂, p₃, by omega, hp₂, hp₃, by rw [Nat.mul_mod, h2, h3], hp₂₃_lt, by omega⟩
  · rcases h3 with h3 | h3
    · exact ⟨p₂, p₃, by omega, hp₂, hp₃, by rw [Nat.mul_mod, h2, h3], hp₂₃_lt, by omega⟩
    · exact ⟨p₁, p₃, by omega, hp₁, hp₃, by rw [Nat.mul_mod, h1, h3], by omega, by omega⟩
  · exact ⟨p₁, p₂, by omega, hp₁, hp₂, by rw [Nat.mul_mod, h1, h2], hp₁₂_lt, by omega⟩

/-- Infinitely many prime pairs `(p₁, p₂)` satisfy `p₁ p₂ ≡ 1 (mod 4)` and `p₁ < p₂ ≤ 8 p₁ - 9`. -/
theorem infinite_prime_pairs_family7 :
    {x : ℕ × ℕ | x.1.Prime ∧ x.2.Prime ∧ (x.1 * x.2) % 4 = 1 ∧
      x.1 < x.2 ∧ x.2 ≤ 8 * x.1 - 9}.Infinite :=
  infinite_pairs_of_unbounded exists_prime_pair_family7

/-- Infinitely many positive fundamental discriminants `Δ = p₁ p₂` with `p₁ p₂ ≡ 1 (mod 4)`
and `p₁ < p₂ ≤ 8 p₁ - 9` yield Ramanujan generalized Paley graphs `P_Δ`. -/
theorem infinite_ramanujan_paleyGraph_family7 :
    {Δ : ℤ | ∃ (p₁ p₂ : ℕ), p₁.Prime ∧ p₂.Prime ∧ (p₁ * p₂) % 4 = 1 ∧ p₁ < p₂ ∧
      p₂ ≤ 8 * p₁ - 9 ∧ Δ = (p₁ : ℤ) * (p₂ : ℤ) ∧
      ∃ (hΔ : Δ.IsFundamentalDiscr) (hΔ1 : 1 < Δ),
        have : NeZero Δ.natAbs := hΔ.neZero_natAbs
        (paleyGraph Δ hΔ hΔ1).IsRamanujanGraph}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun a ↦ ?_
  obtain ⟨p₁, p₂, hp₁_ge, hp₁, hp₂, hmod, hlt, hle⟩ :=
    exists_prime_pair_family7 (a.toNat + 1)
  have hΔ := isFundamentalDiscr_prime_mul_prime hp₁ hp₂ hmod hlt
  obtain ⟨hΔ1, hnatAbs, ha_lt⟩ := mul_prime_bounds 1 le_rfl hp₁ hp₂ hp₁_ge
  simp only [Nat.cast_one, one_mul] at hΔ1 hnatAbs ha_lt
  exact ⟨(p₁ : ℤ) * (p₂ : ℤ),
    ⟨p₁, p₂, hp₁, hp₂, hmod, hlt, hle, rfl, hΔ, hΔ1,
      (isRamanujanGraph_paleyGraph_iff_classification hΔ hΔ1).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨p₁, p₂, hp₁, hp₂, hmod, hlt, hle, hnatAbs⟩))))))⟩,
    ha_lt⟩

end Family7

end Papers.arxiv_2212_02005
