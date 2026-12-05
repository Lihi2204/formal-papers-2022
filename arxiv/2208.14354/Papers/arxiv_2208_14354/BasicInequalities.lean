module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Sibbertsen, Timm Lampert, Karsten
   Müller, Michael Taktikos, "Roth's Theorem implies a Weakened Version of the ABC Conjecture
   for Special Cases", arXiv:2208.14354 (v1), https://arxiv.org/abs/2208.14354. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.FLT.Basic
public import Papers.arxiv_2208_14354.Defs

import TauCeti.NumberTheory.DiophantineApproximation.Roth.Theorem

/-!
# Basic Inequalities for Weakened ABC and Resulting Equations

Foundational equivalences, Fermat's Last Theorem deduction from `WEABCAt 1 1`, rational-form
Roth bounds, algebraic/irrationality properties of `k ^ (1 / s)`, convergent positivity,
comparison between `secondQuality` and `firstQuality`, and the `limsup` characterization of
`WNEABCForRoot` from `arXiv:2208.14354v1` (§§2–3).

## Main declarations

* `Papers.arxiv_2208_14354.abcConjectureStrict_iff_tauCeti`: equivalence between
  `AbcConjectureStrict` and `TauCeti.AbcConjecture`.
* `Papers.arxiv_2208_14354.weabcAt_one_one_implies_fermat_coprime` and
  `Papers.arxiv_2208_14354.weabcAt_one_one_implies_fermatLastTheoremFor`: `WEABCAt 1 1`
  implies Fermat's Last Theorem for exponents `n ≥ 6`.
* `Papers.arxiv_2208_14354.roth_theorem_rational_bound` and
  `Papers.arxiv_2208_14354.roth_theorem_irrational_bound`: strict lower bounds on
  `|a - p / q|` in terms of `q ^ (2 + ε)` derived from `TauCeti`'s Roth theorem.
* `Papers.arxiv_2208_14354.rootVal_pow_self`, `Papers.arxiv_2208_14354.one_le_rootVal`,
  `Papers.arxiv_2208_14354.one_lt_rootVal`, `Papers.arxiv_2208_14354.rootVal_isAlgebraic`,
  `Papers.arxiv_2208_14354.rootVal_irrational_iff`: properties of `k ^ (1 / s)`.
* `Papers.arxiv_2208_14354.one_le_convNum_of_one_le`,
  `Papers.arxiv_2208_14354.discriminantTerm_ne_zero`,
  `Papers.arxiv_2208_14354.two_le_resultingBaseProd`,
  `Papers.arxiv_2208_14354.two_le_resultingSum`: positivity and nonvanishing for convergents
  and resulting equations.
* `Papers.arxiv_2208_14354.secondQuality_le_firstQuality`: `secondQuality ≤ firstQuality`.
* `Papers.arxiv_2208_14354.tendsto_resultingBaseProd_atTop` and
  `Papers.arxiv_2208_14354.wneabcForRoot_iff_limsup_secondQuality_le_one`: characterization of
  `WNEABCForRoot s k` via `limsup (secondQuality s k) ≤ 1`.
-/

public section

namespace Papers.arxiv_2208_14354

open Filter

private theorem pairwise_coprime_add_iff {a b c : ℕ} (hb : 0 < b) (habc : a + b = c) :
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ↔ a.Coprime b := by
  subst habc
  simp only [Set.pairwise_insert_of_symm, Set.pairwise_singleton,
    Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, true_and,
    Nat.coprime_self_add_right, Nat.coprime_add_self_right]
  grind [Nat.coprime_comm]

/-- The strict positive-integer ABC conjecture (`AbcConjectureStrict`) is equivalent to
`TauCeti.AbcConjecture`. -/
theorem abcConjectureStrict_iff_tauCeti : AbcConjectureStrict ↔ TauCeti.AbcConjecture := by
  rw [abcConjectureStrict_iff, TauCeti.abcConjecture_iff_nat]
  refine forall₂_congr fun ε hε ↦ ⟨fun ⟨K, hK⟩ ↦ ⟨K, fun a b c ha hb hab habc ↦ ?_⟩,
    fun ⟨C, hC⟩ ↦ ⟨C + 1, fun a b c ha hb _ hpair habc ↦ ?_⟩⟩
  · have hstrict := hK a b c ha hb (by omega) ((pairwise_coprime_add_iff hb habc).mpr hab) habc
    rw [rad_def] at hstrict
    exact hstrict.le
  · have hle := hC a b c ha hb ((pairwise_coprime_add_iff hb habc).mp hpair) habc
    rw [rad_def]
    have hr : (0 : ℝ) < ((UniqueFactorizationMonoid.radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.radical_pos _)) _
    exact hle.trans_lt (mul_lt_mul_of_pos_right (lt_add_one C) hr)

/-- `WEABCAt 1 1` rules out coprime positive solutions to `x ^ n + y ^ n = z ^ n` for all
`n ≥ 6`. -/
theorem weabcAt_one_one_implies_fermat_coprime :
    WEABCAt 1 1 → ∀ n ≥ 6, ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z →
      Nat.gcd x (Nat.gcd y z) = 1 → x ^ n + y ^ n ≠ z ^ n := by
  intro hwe n hn x y z hx hy hz hgcd heq
  have hn0 : n ≠ 0 := by omega
  have hxy : x.Coprime y := Nat.coprime_of_dvd fun p hp hpx hpy ↦ by
    have hpz : p ∣ z := hp.dvd_of_dvd_pow
      (heq ▸ dvd_add (dvd_pow hpx hn0) (dvd_pow hpy hn0))
    exact hp.not_dvd_one (hgcd ▸ Nat.dvd_gcd hpx (Nat.dvd_gcd hpy hpz))
  have hxz : x.Coprime z := Nat.coprime_of_dvd fun p hp hpx hpz ↦ by
    have hpy : p ∣ y := hp.dvd_of_dvd_pow
      ((Nat.dvd_add_right (dvd_pow hpx hn0)).mp (heq ▸ dvd_pow hpz hn0))
    exact hp.not_dvd_one (hgcd ▸ Nat.dvd_gcd hpx (Nat.dvd_gcd hpy hpz))
  have hyz : y.Coprime z := Nat.coprime_of_dvd fun p hp hpy hpz ↦ by
    have hpx : p ∣ x := hp.dvd_of_dvd_pow
      ((Nat.dvd_add_left (dvd_pow hpy hn0)).mp (heq ▸ dvd_pow hpz hn0))
    exact hp.not_dvd_one (hgcd ▸ Nat.dvd_gcd hpx (Nat.dvd_gcd hpy hpz))
  have hlt := (weabcAt_iff 1 1).mp hwe x y z n n n hx hy hz (by omega) (by omega) (by omega)
    ⟨hxy, hyz, hxz⟩ heq
  have hlt_nat : z ^ n < (x * y * z) ^ 2 := by
    rw [one_mul, show (1 + 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      ← Nat.cast_pow] at hlt
    exact_mod_cast hlt
  have hxz_lt : x < z := by
    by_contra! hzx
    have : z ^ n ≤ x ^ n := Nat.pow_le_pow_left hzx n
    have : 0 < y ^ n := Nat.pow_pos hy
    omega
  have hyz_lt : y < z := by
    by_contra! hzy
    have : z ^ n ≤ y ^ n := Nat.pow_le_pow_left hzy n
    have : 0 < x ^ n := Nat.pow_pos hx
    omega
  have hprod_le : (x * y * z) ^ 2 ≤ z ^ 6 := by
    have h1 : x * y * z ≤ z * z * z :=
      Nat.mul_le_mul (Nat.mul_le_mul hxz_lt.le hyz_lt.le) le_rfl
    calc (x * y * z) ^ 2 ≤ (z * z * z) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = z ^ 6 := by ring
  have hz1 : 1 < z := by
    by_contra! hz_le
    obtain rfl : z = 1 := by omega
    have hxn : 1 ≤ x ^ n := Nat.one_le_pow n x hx
    have hyn : 1 ≤ y ^ n := Nat.one_le_pow n y hy
    rw [one_pow] at heq
    omega
  have hpow_le : z ^ 6 ≤ z ^ n := Nat.pow_le_pow_right hz hz1.le |> fun _ ↦
    Nat.pow_le_pow_right (by omega) hn
  omega

/-- `WEABCAt 1 1` implies `FermatLastTheoremFor n` for all `n ≥ 6`. -/
theorem weabcAt_one_one_implies_fermatLastTheoremFor :
    WEABCAt 1 1 → ∀ n ≥ 6, FermatLastTheoremFor n := by
  intro hwe n hn
  refine fermatLastTheoremWith_of_fermatLastTheoremWith_coprime fun x y z hx hy hz hgcd ↦ ?_
  have hgcd' : Nat.gcd x (Nat.gcd y z) = 1 := by
    refine Nat.eq_one_of_dvd_one (hgcd ▸ Finset.dvd_gcd fun w hw ↦ ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact Nat.gcd_dvd_left _ _
    · exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
    · exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  exact weabcAt_one_one_implies_fermat_coprime hwe n hn x y z
    (Nat.pos_of_ne_zero hx) (Nat.pos_of_ne_zero hy) (Nat.pos_of_ne_zero hz) hgcd'

/-- Strict rational-approximation form of Roth's theorem: for any real algebraic number `a`
and `ε > 0`, there is `K > 0` such that `K / q ^ (2 + ε) < |a - p / q|` whenever `q > 0`
and `p / q ≠ a`. -/
theorem roth_theorem_rational_bound :
    ∀ {a : ℝ}, IsAlgebraic ℚ a → ∀ {ε : ℝ}, 0 < ε →
      ∃ K : ℝ, 0 < K ∧ ∀ p q : ℕ, 0 < q → (p : ℝ) / q ≠ a →
        K / (q : ℝ) ^ (2 + ε) < |a - (p : ℝ) / q| := by
  intro a ha ε hε
  obtain ⟨c, hc, hroth⟩ := ha.exists_pos_mul_mulHeight₁_rpow_neg_le_abs_sub
    (by linarith : (2 : ℝ) < 2 + ε)
  set M : ℝ := |a| + 1
  have hM1 : 1 ≤ M := by linarith [abs_nonneg a]
  have hM0 : 0 < M := by linarith
  set K : ℝ := min (1 / 2) ((c / 2) * M ^ (-(2 + ε)))
  have hK0 : 0 < K := lt_min (by norm_num) (mul_pos (half_pos hc) (Real.rpow_pos_of_pos hM0 _))
  refine ⟨K, hK0, fun p q hq hne ↦ ?_⟩
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpow : 0 < (q : ℝ) ^ (2 + ε) := Real.rpow_pos_of_pos hqR _
  by_cases hfar : 1 ≤ |a - (p : ℝ) / q|
  · have hqpow1 : 1 ≤ (q : ℝ) ^ (2 + ε) := Real.one_le_rpow hq1 (by linarith)
    calc K / (q : ℝ) ^ (2 + ε) ≤ K / 1 := div_le_div_of_nonneg_left hK0.le one_pos hqpow1
      _ = K := div_one K
      _ ≤ 1 / 2 := min_le_left _ _
      _ < 1 := by norm_num
      _ ≤ |a - (p : ℝ) / q| := hfar
  · rw [not_le] at hfar
    have hp_le : (p : ℝ) ≤ M * q := by
      have hdiv : (p : ℝ) / q ≤ M := by
        calc (p : ℝ) / q ≤ |(p : ℝ) / q| := le_abs_self _
          _ = |(p : ℝ) / q - a + a| := by ring_nf
          _ ≤ |(p : ℝ) / q - a| + |a| := abs_add_le _ _
          _ = |a - (p : ℝ) / q| + |a| := by rw [abs_sub_comm]
          _ ≤ 1 + |a| := by linarith
          _ = M := add_comm 1 |a|
      exact (div_le_iff₀ hqR).mp hdiv
    have hq_le : (q : ℝ) ≤ M * q := le_mul_of_one_le_left hqR.le hM1
    set ξ : ℚ := (p : ℚ) / q
    have hξR : (ξ : ℝ) = (p : ℝ) / q := by simp [ξ]
    have hξne : (ξ : ℝ) ≠ a := by rwa [hξR]
    have hcross : ξ.num * (q : ℤ) = (p : ℤ) * ξ.den := by
      have hrat : (ξ.num : ℚ) / ξ.den = (p : ℚ) / q := by
        simpa [ξ] using Rat.num_div_den ξ
      have hden0 : (ξ.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ξ.pos.ne'
      have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      rw [div_eq_div_iff hden0 hq0] at hrat
      exact_mod_cast hrat
    have hcrossAbs : ξ.num.natAbs * q = p * ξ.den := by
      have := congrArg Int.natAbs hcross
      simpa [Int.natAbs_mul] using this
    have hden_le : ξ.den ≤ q := by
      refine Nat.le_of_dvd hq ?_
      exact ξ.reduced.symm.dvd_of_dvd_mul_left ⟨p, hcrossAbs.trans (mul_comm p ξ.den)⟩
    have hnum_le : ξ.num.natAbs ≤ p := by
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · simp [ξ]
      · refine Nat.le_of_dvd hp ?_
        exact ξ.reduced.dvd_of_dvd_mul_right ⟨q, hcrossAbs.symm⟩
    have hH_le : Height.mulHeight₁ ξ ≤ M * q := by
      rw [Rat.mulHeight₁_eq_max]
      push_cast
      exact max_le ((Nat.cast_le.mpr hnum_le).trans hp_le) ((Nat.cast_le.mpr hden_le).trans hq_le)
    have hKlt : K < c * M ^ (-(2 + ε)) := by
      have hcM : 0 < c * M ^ (-(2 + ε)) := mul_pos hc (Real.rpow_pos_of_pos hM0 _)
      calc K ≤ (c / 2) * M ^ (-(2 + ε)) := min_le_right _ _
        _ = (c * M ^ (-(2 + ε))) / 2 := by ring
        _ < c * M ^ (-(2 + ε)) := half_lt_self hcM
    calc K / (q : ℝ) ^ (2 + ε)
        < (c * M ^ (-(2 + ε))) / (q : ℝ) ^ (2 + ε) := div_lt_div_of_pos_right hKlt hqpow
      _ = c * (M * q) ^ (-(2 + ε)) := by
          rw [Real.mul_rpow hM0.le hqR.le, Real.rpow_neg hqR.le, div_eq_mul_inv, mul_assoc]
      _ ≤ c * Height.mulHeight₁ ξ ^ (-(2 + ε)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (Height.mulHeight₁_pos ξ) hH_le (by linarith)) hc.le
      _ ≤ |(ξ : ℝ) - a| := hroth ξ hξne
      _ = |a - (p : ℝ) / q| := by rw [abs_sub_comm, hξR]

/-- Strict rational-approximation form of Roth's theorem for irrational real algebraic
numbers. -/
theorem roth_theorem_irrational_bound :
    ∀ {a : ℝ}, IsAlgebraic ℚ a → Irrational a → ∀ {ε : ℝ}, 0 < ε →
      ∃ K : ℝ, 0 < K ∧ ∀ p q : ℕ, 0 < q → K / (q : ℝ) ^ (2 + ε) < |a - (p : ℝ) / q| := by
  intro a ha hirr ε hε
  obtain ⟨K, hK, hbound⟩ := roth_theorem_rational_bound ha hε
  refine ⟨K, hK, fun p q hq ↦ hbound p q hq ?_⟩
  have hne := hirr.ne_rat ((p : ℚ) / q)
  push_cast at hne
  exact hne.symm

/-- For `1 ≤ s`, raising `rootVal s k` to the `s`-th power yields `k`. -/
theorem rootVal_pow_self {s k : ℕ} (hs : 1 ≤ s) : rootVal s k ^ s = k := by
  rw [rootVal_def, one_div]
  exact Real.rpow_inv_natCast_pow (Nat.cast_nonneg k) (by omega)

/-- For `1 ≤ k`, `1 ≤ rootVal s k`. -/
theorem one_le_rootVal {s k : ℕ} (hk : 1 ≤ k) : 1 ≤ rootVal s k := by
  rw [rootVal_def]
  exact Real.one_le_rpow (by exact_mod_cast hk) (by positivity)

/-- For `1 ≤ s` and `2 ≤ k`, `1 < rootVal s k`. -/
theorem one_lt_rootVal {s k : ℕ} (hs : 1 ≤ s) (hk : 2 ≤ k) : 1 < rootVal s k := by
  rw [rootVal_def]
  exact Real.one_lt_rpow (by exact_mod_cast hk) (by positivity)

/-- Every `s`-th root `rootVal s k` with `1 ≤ s` is algebraic over `ℚ`. -/
theorem rootVal_isAlgebraic {s k : ℕ} (hs : 1 ≤ s) : IsAlgebraic ℚ (rootVal s k) := by
  refine ⟨Polynomial.X ^ s - Polynomial.C (k : ℚ), ?_, ?_⟩
  · intro h0
    have hc := congrArg (fun p : Polynomial ℚ ↦ p.coeff s) h0
    simp [show s ≠ 0 by omega] at hc
  · simp [rootVal_pow_self hs]

/-- For `1 ≤ s`, `rootVal s k` is irrational if and only if `k` is not an `s`-th power of a
natural number. -/
theorem rootVal_irrational_iff {s k : ℕ} (hs : 1 ≤ s) :
    Irrational (rootVal s k) ↔ ¬ ∃ m : ℕ, m ^ s = k := by
  constructor
  · intro hirr ⟨m, hm⟩
    have hpow : rootVal s k ^ s = (m : ℝ) ^ s := by
      rw [rootVal_pow_self hs, ← hm, Nat.cast_pow]
    have heq : rootVal s k = (m : ℝ) :=
      (pow_left_inj₀ (by rw [rootVal_def]; positivity) (Nat.cast_nonneg m) (by omega)).mp hpow
    exact hirr.ne_nat m heq
  · intro hnot
    refine irrational_nrt_of_notint_nrt s k (by exact_mod_cast rootVal_pow_self hs) ?_ hs
    rintro ⟨y, hy⟩
    have hy0 : 0 ≤ y := by
      have : (0 : ℝ) ≤ y := hy ▸ (by rw [rootVal_def]; positivity)
      exact_mod_cast this
    refine hnot ⟨y.toNat, ?_⟩
    have hcast : ((y.toNat ^ s : ℕ) : ℝ) = k := by
      rw [Nat.cast_pow, ← Int.cast_natCast, Int.toNat_of_nonneg hy0, ← hy, rootVal_pow_self hs]
    exact_mod_cast hcast

private theorem one_le_convergent_of_one_le :
    ∀ n : ℕ, ∀ {ξ : ℝ}, 1 ≤ ξ → (1 : ℚ) ≤ ξ.convergent n
  | 0, ξ, hξ => by
      rw [Real.convergent_zero]
      exact_mod_cast Int.le_floor.mpr (by exact_mod_cast hξ)
  | n + 1, ξ, hξ => by
      rw [Real.convergent_succ]
      have hfl : (1 : ℚ) ≤ ⌊ξ⌋ := by exact_mod_cast Int.le_floor.mpr (by exact_mod_cast hξ)
      by_cases hfr : Int.fract ξ = 0
      · simp [hfr, hfl]
      · have hfr_pos : 0 < Int.fract ξ := (Int.fract_nonneg ξ).lt_of_ne' hfr
        have hinv : 1 ≤ (Int.fract ξ)⁻¹ := (one_le_inv₀ hfr_pos).mpr (Int.fract_lt_one ξ).le
        have hrec := one_le_convergent_of_one_le n hinv
        have hpos : (0 : ℚ) < ((Int.fract ξ)⁻¹.convergent n)⁻¹ :=
          inv_pos.mpr (zero_lt_one.trans_le hrec)
        linarith

/-- For `1 ≤ ξ`, every convergent numerator `convNum ξ n` is at least `1`. -/
theorem one_le_convNum_of_one_le {ξ : ℝ} (hξ : 1 ≤ ξ) (n : ℕ) : 1 ≤ convNum ξ n := by
  rw [convNum_def]
  have h1 : (1 : ℚ) ≤ ξ.convergent n := one_le_convergent_of_one_le n hξ
  have hq0 : (0 : ℚ) < (ξ.convergent n).den := Nat.cast_pos.mpr (ξ.convergent n).pos
  have hmul : ((ξ.convergent n).den : ℚ) ≤ (ξ.convergent n).num := by
    have := mul_le_mul_of_nonneg_right h1 hq0.le
    rwa [one_mul, Rat.mul_den_eq_num] at this
  have hden_le : ((ξ.convergent n).den : ℤ) ≤ (ξ.convergent n).num := by exact_mod_cast hmul
  have hden1 : (1 : ℤ) ≤ (ξ.convergent n).den := by exact_mod_cast (ξ.convergent n).pos
  exact hden1.trans hden_le

/-- For `1 ≤ ξ`, every convergent numerator `convNum ξ n` is positive. -/
theorem convNum_pos_of_one_le {ξ : ℝ} (hξ : 1 ≤ ξ) (n : ℕ) : 0 < convNum ξ n :=
  lt_of_lt_of_le zero_lt_one (one_le_convNum_of_one_le hξ n)

/-- When `1 ≤ s` and `rootVal s k` is irrational, `discriminantTerm s k n ≠ 0` for all `n`. -/
theorem discriminantTerm_ne_zero {s k : ℕ} (hs : 1 ≤ s) (hirr : Irrational (rootVal s k))
    (n : ℕ) : discriminantTerm s k n ≠ 0 := by
  intro hd
  rw [discriminantTerm_def, sub_eq_zero] at hd
  have hq : 0 < convDen (rootVal s k) n := convDen_pos (rootVal s k) n
  have hdR : (k : ℝ) * (convDen (rootVal s k) n : ℝ) ^ s =
      (convNum (rootVal s k) n : ℝ) ^ s := by
    exact_mod_cast hd
  have hqR : (convDen (rootVal s k) n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  set r : ℚ := (rootVal s k).convergent n
  have hrR : (r : ℝ) = (convNum (rootVal s k) n : ℝ) / (convDen (rootVal s k) n : ℝ) := by
    rw [convNum_def, convDen_def, Rat.cast_def]
  have hr_pow : |(r : ℝ)| ^ s = (k : ℝ) := by
    rw [← abs_pow, hrR, div_pow, ← hdR, mul_div_cancel_right₀ _ (pow_ne_zero s hqR),
      abs_of_nonneg (Nat.cast_nonneg k)]
  have hpow : |(r : ℝ)| ^ s = rootVal s k ^ s := by rw [hr_pow, rootVal_pow_self hs]
  have heq : |(r : ℝ)| = rootVal s k :=
    (pow_left_inj₀ (abs_nonneg _) (by rw [rootVal_def]; positivity) (by omega)).mp hpow
  exact hirr.ne_rat |r| (by simpa [Rat.cast_abs] using heq.symm)

/-- For `1 ≤ s`, `2 ≤ k`, and irrational `rootVal s k`, `2 ≤ resultingBaseProd s k n`. -/
theorem two_le_resultingBaseProd {s k : ℕ} (hs : 1 ≤ s) (hk : 2 ≤ k)
    (hirr : Irrational (rootVal s k)) (n : ℕ) : 2 ≤ resultingBaseProd s k n := by
  rw [resultingBaseProd_def]
  have hd : 1 ≤ (discriminantTerm s k n).natAbs :=
    Int.natAbs_pos.mpr (discriminantTerm_ne_zero hs hirr n)
  have hq : 1 ≤ convDen (rootVal s k) n := convDen_pos (rootVal s k) n
  have hp : 1 ≤ (convNum (rootVal s k) n).natAbs := by
    have h1 := one_le_convNum_of_one_le (one_le_rootVal (s := s) (k := k) (by omega)) n
    omega
  calc 2 = 1 * 1 * 2 * 1 := by norm_num
    _ ≤ (discriminantTerm s k n).natAbs * convDen (rootVal s k) n * k *
        (convNum (rootVal s k) n).natAbs := by gcongr

/-- For `1 ≤ s`, `2 ≤ k`, and irrational `rootVal s k`, `2 ≤ resultingSum s k n`. -/
theorem two_le_resultingSum {s k : ℕ} (hs : 1 ≤ s) (hk : 2 ≤ k)
    (hirr : Irrational (rootVal s k)) (n : ℕ) : 2 ≤ resultingSum s k n := by
  rw [resultingSum_def]
  have hq : 1 ≤ convDen (rootVal s k) n := convDen_pos (rootVal s k) n
  have hkq : 2 ≤ k * convDen (rootVal s k) n ^ s := by
    calc 2 ≤ k * 1 ^ s := by simpa using hk
      _ ≤ k * convDen (rootVal s k) n ^ s := by gcongr
  split_ifs with hpos
  · exact hkq
  · have hne := discriminantTerm_ne_zero hs hirr n
    have hlt : discriminantTerm s k n < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
    rw [discriminantTerm_def, sub_lt_zero] at hlt
    have hp_pos : 0 < convNum (rootVal s k) n :=
      convNum_pos_of_one_le (one_le_rootVal (s := s) (k := k) (by omega)) n
    have hp_eq : ((convNum (rootVal s k) n).natAbs : ℤ) = convNum (rootVal s k) n :=
      Int.natAbs_of_nonneg hp_pos.le
    have hlt_nat : k * convDen (rootVal s k) n ^ s < (convNum (rootVal s k) n).natAbs ^ s := by
      rw [← Int.ofNat_lt, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, hp_eq]
      exact hlt
    omega

/-- The second quality of the `n`-th resulting equation is at most the first quality of its
triple `(a, b, c)`. -/
theorem secondQuality_le_firstQuality {s k : ℕ} (hs : 1 ≤ s) (hk : 2 ≤ k)
    (hirr : Irrational (rootVal s k)) (n : ℕ) :
    secondQuality s k n ≤
      firstQuality (resultingTriple s k n).1.natAbs (resultingTriple s k n).2.1.natAbs
        (resultingTriple s k n).2.2.natAbs := by
  set t := resultingTriple s k n
  set p := convNum (rootVal s k) n
  set q := convDen (rootVal s k) n
  set d := discriminantTerm s k n
  have hp_pos : 0 < p := convNum_pos_of_one_le (one_le_rootVal (s := s) (k := k) (by omega)) n
  have hq_pos : 0 < q := convDen_pos (rootVal s k) n
  have hd_ne : d ≠ 0 := discriminantTerm_ne_zero hs hirr n
  have hc_eq : t.2.2.natAbs = resultingSum s k n := by
    rw [show t = resultingTriple s k n from rfl, resultingTriple_def, resultingSum_def]
    split_ifs with hpos <;> simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  have habc_eq : t.1.natAbs * t.2.1.natAbs * t.2.2.natAbs =
      d.natAbs * p.natAbs ^ s * (k * q ^ s) := by
    rw [show t = resultingTriple s k n from rfl, resultingTriple_def]
    split_ifs with hpos
    · simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      rfl
    · simp only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      ring
  have hrad_dvd : rad (t.1.natAbs * t.2.1.natAbs * t.2.2.natAbs) ∣
      resultingBaseProd s k n := by
    rw [rad_def, habc_eq, resultingBaseProd_def]
    have h1 : UniqueFactorizationMonoid.radical (d.natAbs * p.natAbs ^ s * (k * q ^ s)) ∣
        UniqueFactorizationMonoid.radical d.natAbs *
          UniqueFactorizationMonoid.radical (p.natAbs ^ s) *
          (UniqueFactorizationMonoid.radical k * UniqueFactorizationMonoid.radical (q ^ s)) := by
      exact UniqueFactorizationMonoid.radical_mul_dvd.trans
        (mul_dvd_mul UniqueFactorizationMonoid.radical_mul_dvd
          UniqueFactorizationMonoid.radical_mul_dvd)
    have h2 : UniqueFactorizationMonoid.radical d.natAbs *
          UniqueFactorizationMonoid.radical (p.natAbs ^ s) *
          (UniqueFactorizationMonoid.radical k * UniqueFactorizationMonoid.radical (q ^ s)) ∣
        d.natAbs * p.natAbs * (k * q) := by
      refine mul_dvd_mul (mul_dvd_mul UniqueFactorizationMonoid.radical_dvd_self
          (UniqueFactorizationMonoid.radical_pow_dvd.trans
            UniqueFactorizationMonoid.radical_dvd_self))
        (mul_dvd_mul UniqueFactorizationMonoid.radical_dvd_self
          (UniqueFactorizationMonoid.radical_pow_dvd.trans
            UniqueFactorizationMonoid.radical_dvd_self))
    have h3 : d.natAbs * p.natAbs * (k * q) = d.natAbs * q * k * p.natAbs := by ring
    exact h1.trans (h3 ▸ h2)
  have hbase_le : 2 ≤ resultingBaseProd s k n := two_le_resultingBaseProd hs hk hirr n
  have hsum_le : 2 ≤ resultingSum s k n := two_le_resultingSum hs hk hirr n
  have hrad_le : rad (t.1.natAbs * t.2.1.natAbs * t.2.2.natAbs) ≤ resultingBaseProd s k n :=
    Nat.le_of_dvd (by omega) hrad_dvd
  have h2_rad : 2 ≤ rad (t.1.natAbs * t.2.1.natAbs * t.2.2.natAbs) := by
    rw [rad_def, Nat.two_le_radical_iff, habc_eq]
    have hd1 : 1 ≤ d.natAbs := Int.natAbs_pos.mpr hd_ne
    have hp1 : 1 ≤ p.natAbs ^ s := one_le_pow₀ (by omega)
    have hkq2 : 2 ≤ k * q ^ s := by
      have hq1 : 1 ≤ q ^ s := one_le_pow₀ hq_pos
      calc 2 ≤ k * 1 := by omega
        _ ≤ k * q ^ s := Nat.mul_le_mul_left k hq1
    calc 2 = 1 * 1 * 2 := by norm_num
      _ ≤ d.natAbs * p.natAbs ^ s * (k * q ^ s) := by gcongr
  have hlog_rad_pos : 0 < Real.log ((rad (t.1.natAbs * t.2.1.natAbs * t.2.2.natAbs) : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < rad _))
  have hlog_rad_le : Real.log ((rad (t.1.natAbs * t.2.1.natAbs * t.2.2.natAbs) : ℕ) : ℝ) ≤
      Real.log (resultingBaseProd s k n : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < rad _)) (by exact_mod_cast hrad_le)
  have hlog_sum_nonneg : 0 ≤ Real.log (resultingSum s k n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ resultingSum s k n))
  rw [secondQuality_def, firstQuality_def, hc_eq]
  rw [hc_eq] at hlog_rad_pos hlog_rad_le
  exact div_le_div_of_nonneg_left hlog_sum_nonneg hlog_rad_pos hlog_rad_le

/-- The base product `resultingBaseProd s k n` tends to infinity as `n → ∞`. -/
theorem tendsto_resultingBaseProd_atTop {s k : ℕ} (hs : 1 ≤ s) (hk : 2 ≤ k)
    (hirr : Irrational (rootVal s k)) :
    Tendsto (fun n ↦ resultingBaseProd s k n) atTop atTop := by
  refine tendsto_atTop_mono (fun n ↦ ?_) (Real.tendsto_den_convergent hirr)
  rw [resultingBaseProd_def, convDen_def]
  have hd : 1 ≤ (discriminantTerm s k n).natAbs :=
    Int.natAbs_pos.mpr (discriminantTerm_ne_zero hs hirr n)
  have hp : 1 ≤ (convNum (rootVal s k) n).natAbs := by
    have h1 := one_le_convNum_of_one_le (one_le_rootVal (s := s) (k := k) (by omega)) n
    omega
  calc ((rootVal s k).convergent n).den
      = 1 * ((rootVal s k).convergent n).den * 1 * 1 := by ring
    _ ≤ (discriminantTerm s k n).natAbs * ((rootVal s k).convergent n).den * k *
        (convNum (rootVal s k) n).natAbs := by
        gcongr
        omega

/-- For `2 ≤ s`, `2 ≤ k`, and irrational `rootVal s k`, `WNEABCForRoot s k` holds if and only
if `limsup (ENNReal.ofReal (secondQuality s k n)) ≤ 1`. -/
theorem wneabcForRoot_iff_limsup_secondQuality_le_one {s k : ℕ} (hs : 2 ≤ s) (hk : 2 ≤ k)
    (hirr : Irrational (rootVal s k)) :
    WNEABCForRoot s k ↔
      limsup (fun n ↦ ENNReal.ofReal (secondQuality s k n)) atTop ≤ 1 := by
  have hs1 : 1 ≤ s := by omega
  have hbase_pos (n : ℕ) : (0 : ℝ) < resultingBaseProd s k n := by
    exact_mod_cast (by have := two_le_resultingBaseProd hs1 hk hirr n; omega :
      0 < resultingBaseProd s k n)
  have hsum_pos (n : ℕ) : (0 : ℝ) < resultingSum s k n := by
    exact_mod_cast (by have := two_le_resultingSum hs1 hk hirr n; omega :
      0 < resultingSum s k n)
  have hlog_base_pos (n : ℕ) : 0 < Real.log (resultingBaseProd s k n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by have := two_le_resultingBaseProd hs1 hk hirr n; omega :
      1 < resultingBaseProd s k n))
  constructor
  · intro hwne
    rw [limsup_le_iff]
    intro y hy
    rcases eq_or_ne y ⊤ with rfl | hy_top
    · exact Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
    have hy1 : 1 < y.toReal := by
      have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hy_top).mpr hy
      simpa using this
    set ε : ℝ := y.toReal - 1
    have hε : 0 < ε := by simp only [ε]; linarith
    obtain ⟨K, hK, hKbound⟩ := (wneabcForRoot_iff s k).mp hwne (ε / 2) (half_pos hε)
    have hKbound' := (wneabcForRootAt_iff s k (ε / 2) K).mp hKbound
    have htend : Tendsto (fun n ↦ (ε / 2) * Real.log (resultingBaseProd s k n : ℝ))
        atTop atTop :=
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp
        (tendsto_resultingBaseProd_atTop hs1 hk hirr)).const_mul_atTop (half_pos hε)
    filter_upwards [htend.eventually_ge_atTop (Real.log K)] with n hn
    have hpow : (resultingSum s k n : ℝ) < K * (resultingBaseProd s k n : ℝ) ^ (1 + ε / 2) :=
      hKbound' n
    have hlog : Real.log (resultingSum s k n : ℝ) <
        Real.log K + (1 + ε / 2) * Real.log (resultingBaseProd s k n : ℝ) := by
      have h1 := Real.log_lt_log (hsum_pos n) hpow
      rwa [Real.log_mul hK.ne' (Real.rpow_pos_of_pos (hbase_pos n) _).ne',
        Real.log_rpow (hbase_pos n)] at h1
    have hqual : secondQuality s k n < 1 + ε := by
      rw [secondQuality_def, div_lt_iff₀ (hlog_base_pos n)]
      linarith
    have hy_eq : ENNReal.ofReal (1 + ε) = y := by
      have : 1 + ε = y.toReal := by simp only [ε]; ring
      rw [this, ENNReal.ofReal_toReal hy_top]
    rw [← hy_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hqual
  · intro hlim
    rw [wneabcForRoot_iff]
    intro ε hε
    have h1y : (1 : ENNReal) < ENNReal.ofReal (1 + ε) := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    have hev : ∀ᶠ n in atTop, ENNReal.ofReal (secondQuality s k n) < ENNReal.ofReal (1 + ε) :=
      eventually_lt_of_limsup_lt (hlim.trans_lt h1y) (by isBoundedDefault)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    set K : ℝ := 1 + ∑ i ∈ Finset.range N,
      (resultingSum s k i : ℝ) / (resultingBaseProd s k i : ℝ) ^ (1 + ε)
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.range N,
        (resultingSum s k i : ℝ) / (resultingBaseProd s k i : ℝ) ^ (1 + ε) :=
      Finset.sum_nonneg fun i _ ↦ div_nonneg (hsum_pos i).le
        (Real.rpow_pos_of_pos (hbase_pos i) _).le
    have hK1 : 1 ≤ K := by simp only [K]; linarith
    refine ⟨K, by linarith, (wneabcForRootAt_iff s k ε K).mpr fun n ↦ ?_⟩
    have hpow_pos : 0 < (resultingBaseProd s k n : ℝ) ^ (1 + ε) :=
      Real.rpow_pos_of_pos (hbase_pos n) _
    rcases le_or_gt N n with hn | hn
    · have hlt_ofReal := hN n hn
      have hqual : secondQuality s k n < 1 + ε :=
        (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hlt_ofReal
      rw [secondQuality_def, div_lt_iff₀ (hlog_base_pos n)] at hqual
      have hlog : Real.log (resultingSum s k n : ℝ) <
          Real.log ((resultingBaseProd s k n : ℝ) ^ (1 + ε)) := by
        rwa [Real.log_rpow (hbase_pos n)]
      have h1 : (resultingSum s k n : ℝ) < (resultingBaseProd s k n : ℝ) ^ (1 + ε) :=
        (Real.log_lt_log_iff (hsum_pos n) hpow_pos).mp hlog
      calc (resultingSum s k n : ℝ)
          < 1 * (resultingBaseProd s k n : ℝ) ^ (1 + ε) := by simpa using h1
        _ ≤ K * (resultingBaseProd s k n : ℝ) ^ (1 + ε) := by gcongr
    · have hmem : n ∈ Finset.range N := Finset.mem_range.mpr hn
      have hterm : (resultingSum s k n : ℝ) / (resultingBaseProd s k n : ℝ) ^ (1 + ε) ≤
          ∑ i ∈ Finset.range N,
            (resultingSum s k i : ℝ) / (resultingBaseProd s k i : ℝ) ^ (1 + ε) :=
        Finset.single_le_sum (fun i _ ↦ div_nonneg (hsum_pos i).le
          (Real.rpow_pos_of_pos (hbase_pos i) _).le) hmem
      have hdiv : (resultingSum s k n : ℝ) / (resultingBaseProd s k n : ℝ) ^ (1 + ε) < K := by
        simp only [K]
        linarith
      exact (div_lt_iff₀ hpow_pos).mp hdiv

end Papers.arxiv_2208_14354

end
