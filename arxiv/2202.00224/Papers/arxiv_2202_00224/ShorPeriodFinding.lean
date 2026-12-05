module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arman Rasoodl Faridi, Faraz Masood, Ali
   Haider Thabet Shamsan, Mohammad Luqman, Monir Yahya Salmony, "Blockchain in the Quantum
   World", arXiv:2202.00224, https://arxiv.org/abs/2202.00224, DOI:
   https://doi.org/10.14569/IJACSA.2022.0130167. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.ZMod.CRTUnits
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Shor's Reduction of Integer Factoring to Period Finding

Formalizes the number-theoretic core of Shor's factoring reduction from Section III.B
(lines 204–215, Equation (4)) of Faridi et al., *"Blockchain in the Quantum World"*
(`arXiv:2202.00224`), under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2202_00224.modPowFunc`: the modular exponentiation map `g(x) = f^x mod Z`.
* `Papers.arxiv_2202_00224.IsShorGoodUnit`: predicate on a unit `u ∈ (ZMod Z)ˣ` asserting that
  its multiplicative order `M = orderOf u` is even and `u^(M / 2) ≠ -1`.

## Main results

* `gcd_factor_or_coprime`: sharp dichotomy for `0 < f < Z` — either `gcd(f, Z)` is already a
  nontrivial divisor of `Z`, or `gcd(f, Z) = 1`.
* `not_dvd_and_not_coprime_example`: counterexample `(f = 6, Z = 15)` to the literal prose wording
  that `f ∤ Z` implies `gcd(f, Z) = 1`.
* `modPowFunc_add_orderOf`: Equation (4), `g(x + M) = g(x)` for `M = orderOf (f : ZMod Z)`.
* `modPowFunc_eq_iff_modEq`: `M = orderOf (f : ZMod Z)` is the exact minimal positive period of
  `g(x) = f^x mod Z`.
* `shor_nontrivial_factors`: when `Z > 1`, `gcd(f, Z) = 1`, `M = orderOf (f : ZMod Z)` is even,
  and `Z ∤ f^(M/2) + 1`, both `gcd(f^(M/2) + 1, Z)` and `gcd(f^(M/2) - 1, Z)` are strictly
  nontrivial divisors of `Z` whose product is divisible by `Z`.
* `shor_good_units_at_least_half`: for any odd `Z = p^e * b` with `p` an odd prime, `e ≥ 1`,
  `b > 1` odd, and `Nat.Coprime (p ^ e) b`, at least half of all units in `(ZMod Z)ˣ` are
  Shor-good (grounding Section III.B line 206's remark that the even-order nontrivial square-root
  condition is likely).
* `shor_witness_15`: concrete non-degenerate joint witness (`Z = 15, f = 2, M = 4`).
-/

public section

namespace Papers.arxiv_2202_00224

/-- Modular exponentiation function `g(x) = f^x mod Z` (Section III.B, line 208). -/
def modPowFunc (f Z x : ℕ) : ℕ :=
  f ^ x % Z

/-- Sharp GCD dichotomy for `0 < f < Z`: either `gcd(f, Z)` already gives a strictly nontrivial
factor of `Z`, or `f` and `Z` are coprime. -/
theorem gcd_factor_or_coprime {f Z : ℕ} (hf0 : 0 < f) (hfZ : f < Z) :
    (1 < Nat.gcd f Z ∧ Nat.gcd f Z < Z ∧ Nat.gcd f Z ∣ Z) ∨ Nat.Coprime f Z := by
  by_cases h1 : Nat.gcd f Z = 1
  · exact Or.inr h1
  · left
    have hpos : 0 < Nat.gcd f Z := Nat.gcd_pos_of_pos_left Z hf0
    have hle : Nat.gcd f Z ≤ f := Nat.gcd_le_left Z hf0
    exact ⟨by omega, lt_of_le_of_lt hle hfZ, Nat.gcd_dvd_right f Z⟩

/-- Counterexample to the literal prose slip on line 206 ("if `f` is not a factor of `Z`,
`gcd(f, Z)` must equal one"): for `f = 6` and `Z = 15`, `6 ∤ 15` yet `gcd(6, 15) = 3 ≠ 1`. -/
theorem not_dvd_and_not_coprime_example :
    0 < 6 ∧ 6 < 15 ∧ ¬ (6 ∣ 15) ∧ Nat.gcd 6 15 ≠ 1 := by
  decide

/-- Helper: `orderOf (f : ZMod Z)` is positive whenever `Nat.Coprime f Z` and `1 < Z`. -/
private theorem orderOf_zmod_pos {f Z : ℕ} (hZ : 1 < Z) (hcop : Nat.Coprime f Z) :
    0 < orderOf (f : ZMod Z) := by
  have : NeZero Z := ⟨by omega⟩
  have hu : IsUnit (f : ZMod Z) := (ZMod.isUnit_iff_coprime f Z).mpr hcop
  exact orderOf_pos_iff.mpr hu.isOfFinOrder

/-- **Equation (4)** (lines 210–214): `M = orderOf (f : ZMod Z)` is positive and satisfies
`g(x + M) = g(x)` for `g(x) = f^x mod Z`. -/
theorem modPowFunc_add_orderOf {f Z : ℕ} (hZ : 1 < Z) (hcop : Nat.Coprime f Z) (x : ℕ) :
    0 < orderOf (f : ZMod Z) ∧
      modPowFunc f Z (x + orderOf (f : ZMod Z)) = modPowFunc f Z x := by
  have : NeZero Z := ⟨by omega⟩
  refine ⟨orderOf_zmod_pos hZ hcop, ?_⟩
  have hEq : ((f ^ (x + orderOf (f : ZMod Z)) : ℕ) : ZMod Z) = ((f ^ x : ℕ) : ZMod Z) := by
    push_cast
    rw [pow_add, pow_orderOf_eq_one, mul_one]
  have hval := congrArg ZMod.val hEq
  rw [ZMod.val_natCast, ZMod.val_natCast] at hval
  exact hval

/-- Exact period characterization: for `Z > 1` and `Nat.Coprime f Z`, `g(x) = g(y)` if and only if
`x ≡ y [MOD M]`, where `M = orderOf (f : ZMod Z)`. -/
theorem modPowFunc_eq_iff_modEq {f Z : ℕ} (hZ : 1 < Z) (hcop : Nat.Coprime f Z) (x y : ℕ) :
    modPowFunc f Z x = modPowFunc f Z y ↔ x ≡ y [MOD orderOf (f : ZMod Z)] := by
  have : NeZero Z := ⟨by omega⟩
  have hunit : IsUnit (f : ZMod Z) := (ZMod.isUnit_iff_coprime f Z).mpr hcop
  obtain ⟨u, hu⟩ := hunit
  have hval : modPowFunc f Z x = modPowFunc f Z y ↔
      ((f : ZMod Z) ^ x) = ((f : ZMod Z) ^ y) := by
    constructor
    · intro h
      rw [modPowFunc, modPowFunc] at h
      have h' : ((f ^ x % Z : ℕ) : ZMod Z) = ((f ^ y % Z : ℕ) : ZMod Z) := by rw [h]
      simpa [ZMod.natCast_mod] using h'
    · intro h
      have h' : ((f ^ x : ℕ) : ZMod Z) = ((f ^ y : ℕ) : ZMod Z) := by
        simpa using h
      have hval' := congrArg ZMod.val h'
      rw [ZMod.val_natCast, ZMod.val_natCast] at hval'
      exact hval'
  rw [hval, ← hu, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, Units.val_inj,
    orderOf_units, pow_eq_pow_iff_modEq]

/-- In particular, `M = orderOf (f : ZMod Z)` is the least positive integer satisfying
`g(x + M) = g(x)` for all `x`. -/
theorem orderOf_is_minimal_period {f Z : ℕ} (hZ : 1 < Z) (hcop : Nat.Coprime f Z) :
    0 < orderOf (f : ZMod Z) ∧
      (∀ x, modPowFunc f Z (x + orderOf (f : ZMod Z)) = modPowFunc f Z x) ∧
      ∀ k : ℕ, 0 < k → (∀ x, modPowFunc f Z (x + k) = modPowFunc f Z x) →
        orderOf (f : ZMod Z) ≤ k := by
  refine ⟨orderOf_zmod_pos hZ hcop, fun x ↦ (modPowFunc_add_orderOf hZ hcop x).2, ?_⟩
  intro k hk hper
  have h0 : modPowFunc f Z k = modPowFunc f Z 0 := by
    simpa using hper 0
  have hmod : k ≡ 0 [MOD orderOf (f : ZMod Z)] := (modPowFunc_eq_iff_modEq hZ hcop k 0).mp h0
  exact Nat.le_of_dvd hk (Nat.modEq_zero_iff_dvd.mp hmod)

/-- **Shor's nontrivial factoring theorem** (Section III.B, line 206): for `Z > 1`,
`Nat.Coprime f Z`, even order `M = orderOf (f : ZMod Z)`, and `Z ∤ f^(M/2) + 1`, both
`gcd(f^(M/2) + 1, Z)` and `gcd(f^(M/2) - 1, Z)` are strictly nontrivial divisors of `Z`, and `Z`
divides their product. -/
theorem shor_nontrivial_factors {f Z : ℕ} (hZ : 1 < Z) (hcop : Nat.Coprime f Z)
    (heven : Even (orderOf (f : ZMod Z)))
    (hnot : ¬ Z ∣ f ^ (orderOf (f : ZMod Z) / 2) + 1) :
    (1 < Nat.gcd (f ^ (orderOf (f : ZMod Z) / 2) + 1) Z ∧
      Nat.gcd (f ^ (orderOf (f : ZMod Z) / 2) + 1) Z < Z ∧
      Nat.gcd (f ^ (orderOf (f : ZMod Z) / 2) + 1) Z ∣ Z) ∧
    (1 < Nat.gcd (f ^ (orderOf (f : ZMod Z) / 2) - 1) Z ∧
      Nat.gcd (f ^ (orderOf (f : ZMod Z) / 2) - 1) Z < Z ∧
      Nat.gcd (f ^ (orderOf (f : ZMod Z) / 2) - 1) Z ∣ Z) ∧
    Z ∣ Nat.gcd (f ^ (orderOf (f : ZMod Z) / 2) - 1) Z *
      Nat.gcd (f ^ (orderOf (f : ZMod Z) / 2) + 1) Z := by
  have : NeZero Z := ⟨by omega⟩
  set M := orderOf (f : ZMod Z) with hM_def
  set k := M / 2 with hk_def
  have hMpos : 0 < M := orderOf_zmod_pos hZ hcop
  have h2k : 2 * k = M := by
    obtain ⟨r, hr⟩ := heven
    omega
  have hkpos : 0 < k := by omega
  have hklt : k < M := by omega
  have hfpos : 0 < f := by
    by_contra hf0
    have hfzero : f = 0 := by omega
    rw [hfzero, Nat.coprime_zero_left] at hcop
    omega
  have hpowpos : 1 ≤ f ^ k := Nat.one_le_pow k f hfpos
  -- Step 1: `Z ∣ (f^k - 1) * (f^k + 1)` since `f^(2k) = f^M ≡ 1 (mod Z)`.
  have hdvd_prod : Z ∣ (f ^ k - 1) * (f ^ k + 1) := by
    have hmul : (f ^ k - 1) * (f ^ k + 1) = f ^ M - 1 := by
      zify [hpowpos, Nat.one_le_pow M f hfpos]
      rw [← h2k, mul_comm 2 k, pow_mul]
      ring
    rw [hmul]
    have hmod : ((f ^ M : ℕ) : ZMod Z) = (1 : ZMod Z) := by
      push_cast
      exact pow_orderOf_eq_one (f : ZMod Z)
    have hcast : ((f ^ M - 1 : ℕ) : ZMod Z) = 0 := by
      rw [Nat.cast_sub (Nat.one_le_pow M f hfpos), hmod, Nat.cast_one, sub_self]
    exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
  -- Step 2: `Z ∤ f^k - 1` by minimality of `M = orderOf (f : ZMod Z)`.
  have hnot_sub : ¬ Z ∣ f ^ k - 1 := by
    intro hdvd
    have hcast : ((f ^ k - 1 : ℕ) : ZMod Z) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [Nat.cast_sub hpowpos, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at hcast
    have hle : M ≤ k := orderOf_le_of_pow_eq_one hkpos hcast
    omega
  -- Step 3: Both gcds lie strictly between `1` and `Z`, and `Z` divides their product.
  have hg1_dvd : Nat.gcd (f ^ k + 1) Z ∣ Z := Nat.gcd_dvd_right _ _
  have hg2_dvd : Nat.gcd (f ^ k - 1) Z ∣ Z := Nat.gcd_dvd_right _ _
  have hg1_le : Nat.gcd (f ^ k + 1) Z ≤ Z := Nat.le_of_dvd (by omega) hg1_dvd
  have hg2_le : Nat.gcd (f ^ k - 1) Z ≤ Z := Nat.le_of_dvd (by omega) hg2_dvd
  have hg1_lt : Nat.gcd (f ^ k + 1) Z < Z := by
    refine lt_of_le_of_ne hg1_le fun heq ↦ hnot ?_
    rw [← heq]
    exact Nat.gcd_dvd_left _ _
  have hg2_lt : Nat.gcd (f ^ k - 1) Z < Z := by
    refine lt_of_le_of_ne hg2_le fun heq ↦ hnot_sub ?_
    rw [← heq]
    exact Nat.gcd_dvd_left _ _
  have hg1_gt : 1 < Nat.gcd (f ^ k + 1) Z := by
    have hpos : 0 < Nat.gcd (f ^ k + 1) Z := Nat.gcd_pos_of_pos_right _ (by omega)
    by_contra hle1
    have hcop1 : Nat.Coprime Z (f ^ k + 1) := by
      rw [Nat.coprime_comm]
      exact Nat.le_antisymm (by omega) hpos
    exact hnot_sub (hcop1.dvd_of_dvd_mul_right hdvd_prod)
  have hg2_gt : 1 < Nat.gcd (f ^ k - 1) Z := by
    have hpos : 0 < Nat.gcd (f ^ k - 1) Z := Nat.gcd_pos_of_pos_right _ (by omega)
    by_contra hle1
    have hcop2 : Nat.Coprime Z (f ^ k - 1) := by
      rw [Nat.coprime_comm]
      exact Nat.le_antisymm (by omega) hpos
    exact hnot (hcop2.dvd_of_dvd_mul_left hdvd_prod)
  have hprod_dvd : Z ∣ Nat.gcd (f ^ k - 1) Z * Nat.gcd (f ^ k + 1) Z := by
    set d₁ := Nat.gcd (f ^ k - 1) Z
    have hd₁_pos : 0 < d₁ := by omega
    obtain ⟨m, hm⟩ := hg2_dvd
    obtain ⟨a, ha⟩ := Nat.gcd_dvd_left (f ^ k - 1) Z
    have hcop_am : Nat.Coprime a m := by
      have hgcd : d₁ * Nat.gcd a m = d₁ * 1 := by
        calc
          d₁ * Nat.gcd a m = Nat.gcd (d₁ * a) (d₁ * m) := (Nat.gcd_mul_left d₁ a m).symm
          _ = d₁ := by rw [← ha, ← hm]
          _ = d₁ * 1 := (mul_one d₁).symm
      exact Nat.eq_of_mul_eq_mul_left hd₁_pos hgcd
    have hm_dvd_prod : m ∣ a * (f ^ k + 1) := by
      rw [hm, ha, mul_assoc] at hdvd_prod
      exact (mul_dvd_mul_iff_left hd₁_pos.ne').mp hdvd_prod
    have hm_dvd_add : m ∣ f ^ k + 1 := hcop_am.symm.dvd_of_dvd_mul_left hm_dvd_prod
    have hm_dvd_Z : m ∣ Z := ⟨d₁, by rw [hm, mul_comm]⟩
    have hm_dvd_g1 : m ∣ Nat.gcd (f ^ k + 1) Z := Nat.dvd_gcd hm_dvd_add hm_dvd_Z
    nth_rw 1 [hm]
    exact Nat.mul_dvd_mul_left d₁ hm_dvd_g1
  exact ⟨⟨hg1_gt, hg1_lt, hg1_dvd⟩, ⟨hg2_gt, hg2_lt, hg2_dvd⟩, hprod_dvd⟩

/-- Concrete non-degenerate witness for `shor_nontrivial_factors` with `Z = 15`, `f = 2`, `M = 4`,
recovering nontrivial factors `5` and `3`. -/
theorem shor_witness_15 :
    1 < 15 ∧ Nat.Coprime 2 15 ∧ Even (orderOf (2 : ZMod 15)) ∧
      ¬ (15 ∣ 2 ^ (orderOf (2 : ZMod 15) / 2) + 1) ∧
      Nat.gcd (2 ^ (orderOf (2 : ZMod 15) / 2) + 1) 15 = 5 ∧
      Nat.gcd (2 ^ (orderOf (2 : ZMod 15) / 2) - 1) 15 = 3 := by
  have hord : orderOf (2 : ZMod 15) = 4 := by
    have hpos : 0 < orderOf (2 : ZMod 15) := orderOf_zmod_pos (by norm_num) (by decide)
    have h4 : (2 : ZMod 15) ^ 4 = 1 := by decide
    have hle : orderOf (2 : ZMod 15) ≤ 4 := orderOf_le_of_pow_eq_one (by norm_num) h4
    have hpow := pow_orderOf_eq_one (2 : ZMod 15)
    interval_cases h : orderOf (2 : ZMod 15)
    · exact absurd hpow (by decide)
    · exact absurd hpow (by decide)
    · exact absurd hpow (by decide)
    · rfl
  rw [hord]
  decide

/-! ### Quantitative Good-Base Lower Bound ("which is very likely", line 206) -/

/-- A unit `u ∈ (ZMod Z)ˣ` is *Shor-good* if its multiplicative order `M = orderOf u` is even and
`u^(M / 2) ≠ -1` in `(ZMod Z)ˣ`. -/
def IsShorGoodUnit {Z : ℕ} (u : (ZMod Z)ˣ) : Prop :=
  Even (orderOf u) ∧ u ^ (orderOf u / 2) ≠ (-1 : (ZMod Z)ˣ)

/-- In a finite cyclic group `G` of even cardinality, for every `k : ℕ`, at most half the elements
have 2-adic valuation of their order equal to `k`. -/
private theorem two_mul_card_orderOf_val2_eq_le {G : Type*} [Group G] [Fintype G] [IsCyclic G]
    (heven : Even (Fintype.card G)) (k : ℕ) :
    2 * (Finset.univ.filter fun g : G ↦ (orderOf g).factorization 2 = k).card ≤
      Fintype.card G := by
  classical
  obtain ⟨m, hm⟩ := heven
  have hcard : Fintype.card G = 2 * m := by omega
  have hpos : 0 < Fintype.card G := Fintype.card_pos
  have hm_pos : 0 < m := by omega
  obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := G)
  have horda : orderOf a = Fintype.card G := by
    rw [orderOf_eq_card_of_forall_mem_zpowers ha, Nat.card_eq_fintype_card]
  set e : Fin (Fintype.card G) ≃ G :=
    Equiv.ofBijective (fun i : Fin (Fintype.card G) ↦ a ^ i.val) (by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, by simp⟩
      intro i j hij
      have hmod : i.val ≡ j.val [MOD orderOf a] := pow_eq_pow_iff_modEq.mp hij
      rw [horda] at hmod
      exact Fin.ext (by
        rw [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hmod
        exact hmod))
  set r := (Fintype.card G).factorization 2
  have hr_pos : 0 < r := by
    have h2dvd : 2 ∣ Fintype.card G := ⟨m, hcard⟩
    exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two hpos.ne' h2dvd
  have hval_odd : ∀ i : Fin (Fintype.card G),
      ((orderOf (e i)).factorization 2 = r ↔ Odd i.val) := by
    intro i
    have hord_i : orderOf (a ^ i.val) = Fintype.card G / Nat.gcd (Fintype.card G) i.val := by
      rw [orderOf_pow, horda]
    change (orderOf (a ^ i.val)).factorization 2 = r ↔ Odd i.val
    rw [hord_i]
    have hgcd_dvd : Nat.gcd (Fintype.card G) i.val ∣ Fintype.card G := Nat.gcd_dvd_left _ _
    have hgcd_pos : 0 < Nat.gcd (Fintype.card G) i.val := Nat.gcd_pos_of_pos_left _ hpos
    rw [Nat.factorization_div hgcd_dvd, Finsupp.tsub_apply]
    have hle : (Nat.gcd (Fintype.card G) i.val).factorization 2 ≤ r :=
      (Nat.factorization_le_iff_dvd hgcd_pos.ne' hpos.ne').mpr hgcd_dvd 2
    constructor
    · intro hEq
      have hzero : (Nat.gcd (Fintype.card G) i.val).factorization 2 = 0 := by omega
      have hndvd : ¬ 2 ∣ Nat.gcd (Fintype.card G) i.val := by
        intro hd
        have := Nat.Prime.factorization_pos_of_dvd Nat.prime_two hgcd_pos.ne' hd
        omega
      rw [Nat.dvd_gcd_iff] at hndvd
      have hndvd_i : ¬ 2 ∣ i.val := fun hi ↦ hndvd ⟨⟨m, hcard⟩, hi⟩
      exact Nat.not_even_iff_odd.mp (fun ⟨t, ht⟩ ↦ hndvd_i ⟨t, by omega⟩)
    · intro hodd
      have hndvd : ¬ 2 ∣ Nat.gcd (Fintype.card G) i.val := by
        intro hd
        have hi : 2 ∣ i.val := hd.trans (Nat.gcd_dvd_right _ _)
        obtain ⟨t, ht⟩ := hodd
        omega
      have hzero : (Nat.gcd (Fintype.card G) i.val).factorization 2 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hndvd
      omega
  have hcard_eq : (Finset.univ.filter fun g : G ↦ (orderOf g).factorization 2 = k).card =
      (Finset.univ.filter fun i : Fin (Fintype.card G) ↦
        (orderOf (e i)).factorization 2 = k).card := by
    refine Finset.card_bij (fun g _ ↦ e.symm g) ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      simpa using hg
    · intro g₁ _ g₂ _ h
      exact e.symm.injective h
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨e i, by simp [hi], by simp⟩
  rw [hcard_eq]
  have hodd_card : (Finset.univ.filter fun i : Fin (Fintype.card G) ↦ Odd i.val).card = m := by
    have hcard_fin : (Finset.univ : Finset (Fin m)).card = m := by simp
    rw [← hcard_fin]
    refine Finset.card_bij (fun (i : Fin (Fintype.card G)) _ ↦ (⟨i.val / 2, by omega⟩ : Fin m))
      ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i hi j hj hij
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      obtain ⟨ki, hki⟩ := hi
      obtain ⟨kj, hkj⟩ := hj
      have hdiv : i.val / 2 = j.val / 2 := congrArg Fin.val hij
      exact Fin.ext (by omega)
    · intro t _
      refine ⟨⟨2 * t.val + 1, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨t.val, rfl⟩
      · exact Fin.ext (by dsimp; omega)
  have heven_card :
      (Finset.univ.filter fun i : Fin (Fintype.card G) ↦ ¬ Odd i.val).card = m := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (Fintype.card G)))) (p := fun i ↦ Odd i.val)
    rw [hodd_card, Finset.card_univ, Fintype.card_fin] at hsum
    omega
  by_cases hkr : k = r
  · subst hkr
    have hsub : (Finset.univ.filter fun i : Fin (Fintype.card G) ↦
        (orderOf (e i)).factorization 2 = r) ⊆
        Finset.univ.filter fun i : Fin (Fintype.card G) ↦ Odd i.val := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact (hval_odd i).mp hi
    have hle := (Finset.card_le_card hsub).trans_eq hodd_card
    omega
  · have hsub : (Finset.univ.filter fun i : Fin (Fintype.card G) ↦
        (orderOf (e i)).factorization 2 = k) ⊆
        Finset.univ.filter fun i : Fin (Fintype.card G) ↦ ¬ Odd i.val := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      intro hodd
      exact hkr (hi.symm.trans ((hval_odd i).mpr hodd))
    have hle := (Finset.card_le_card hsub).trans_eq heven_card
    omega

/-- **Quantitative Shor good-base lower bound**: for any odd `Z = p^e * b` with `p` an odd prime,
`e ≥ 1`, `b > 1` odd, and `Nat.Coprime (p ^ e) b`, at least half of all units in `(ZMod Z)ˣ`
satisfy `IsShorGoodUnit` (grounding Section III.B, line 206). -/
theorem shor_good_units_at_least_half {p e b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e)
    (hb : 1 < b) (hbodd : Odd b) (hcop : Nat.Coprime (p ^ e) b) :
    Nat.card (ZMod (p ^ e * b))ˣ ≤
      2 * Set.ncard {u : (ZMod (p ^ e * b))ˣ | IsShorGoodUnit u} := by
  classical
  have : NeZero (p ^ e) := ⟨(pow_pos hp.pos e).ne'⟩
  have : NeZero b := ⟨by omega⟩
  have : NeZero (p ^ e * b) := ⟨mul_ne_zero (pow_pos hp.pos e).ne' (by omega)⟩
  set eCRT : (ZMod (p ^ e * b))ˣ ≃* (ZMod (p ^ e))ˣ × (ZMod b)ˣ :=
    ZMod.unitsChineseRemainder hcop
  have hpge3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hpe_gt2 : 2 < p ^ e := by
    calc
      2 < 3 := by norm_num
      _ ≤ p ^ 1 := by simpa using hpge3
      _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
  have hb_gt2 : 2 < b := by
    obtain ⟨t, ht⟩ := hbodd
    omega
  have h1ne_neg1_pe : (1 : (ZMod (p ^ e))ˣ) ≠ -1 := by
    intro h
    have hv : (1 : ZMod (p ^ e)) = -1 := congrArg Units.val h
    have h2 : ((2 : ℕ) : ZMod (p ^ e)) = 0 := by
      calc
        ((2 : ℕ) : ZMod (p ^ e)) = 1 + 1 := by norm_num
        _ = 1 + (-1) := by nth_rw 2 [hv]
        _ = 0 := add_neg_cancel 1
    have hdvd : p ^ e ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (p ^ e)).mp h2
    have hle : p ^ e ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have h1ne_neg1_b : (1 : (ZMod b)ˣ) ≠ -1 := by
    intro h
    have hv : (1 : ZMod b) = -1 := congrArg Units.val h
    have h2 : ((2 : ℕ) : ZMod b) = 0 := by
      calc
        ((2 : ℕ) : ZMod b) = 1 + 1 := by norm_num
        _ = 1 + (-1) := by nth_rw 2 [hv]
        _ = 0 := add_neg_cancel 1
    have hdvd : b ∣ 2 := (ZMod.natCast_eq_zero_iff 2 b).mp h2
    have hle : b ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  -- Any unit `u` whose CRT components have unequal 2-adic order valuations is Shor-good.
  have hgood_of_val2_ne : ∀ u : (ZMod (p ^ e * b))ˣ,
      (orderOf (eCRT u).1).factorization 2 ≠ (orderOf (eCRT u).2).factorization 2 →
      IsShorGoodUnit u := by
    intro u hne
    set u₁ := (eCRT u).1
    set u₂ := (eCRT u).2
    have hord_u : orderOf u = Nat.lcm (orderOf u₁) (orderOf u₂) := by
      rw [← MulEquiv.orderOf_eq eCRT u, Prod.orderOf]
    have hpos1 : 0 < orderOf u₁ := orderOf_pos u₁
    have hpos2 : 0 < orderOf u₂ := orderOf_pos u₂
    have hlcm_pos : 0 < Nat.lcm (orderOf u₁) (orderOf u₂) := Nat.lcm_pos hpos1 hpos2
    have hval_lcm : (orderOf u).factorization 2 =
        max ((orderOf u₁).factorization 2) ((orderOf u₂).factorization 2) := by
      rw [hord_u, Nat.factorization_lcm hpos1.ne' hpos2.ne', Finsupp.sup_apply]
    have hval_pos : 0 < (orderOf u).factorization 2 := by
      rw [hval_lcm]
      omega
    have heven_u : Even (orderOf u) := by
      have h2dvd : 2 ∣ orderOf u :=
        (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (hord_u ▸ hlcm_pos.ne')).mpr
          (by omega)
      obtain ⟨m, hm⟩ := h2dvd
      exact ⟨m, by omega⟩
    refine ⟨heven_u, ?_⟩
    intro hneg
    have hneg_crt : eCRT (u ^ (orderOf u / 2)) = eCRT (-1) := congrArg eCRT hneg
    rw [map_pow] at hneg_crt
    have hneg1 : eCRT (-1) = (-1, -1) := by
      refine Prod.ext (Units.ext ?_) (Units.ext ?_)
      · change ((ZMod.chineseRemainder hcop) (-1)).1 = (-1 : ZMod (p ^ e))
        rw [map_neg, map_one]
        rfl
      · change ((ZMod.chineseRemainder hcop) (-1)).2 = (-1 : ZMod b)
        rw [map_neg, map_one]
        rfl
    rw [hneg1] at hneg_crt
    have h2half : 2 * (orderOf u / 2) = orderOf u := by
      obtain ⟨m, hm⟩ := heven_u
      omega
    have hval_half : (orderOf u / 2).factorization 2 + 1 = (orderOf u).factorization 2 := by
      have hhalf_pos : 0 < orderOf u / 2 := by omega
      have := congrArg (fun n : ℕ ↦ n.factorization 2) h2half
      rw [Nat.factorization_mul (by norm_num) hhalf_pos.ne', Finsupp.add_apply,
        Nat.Prime.factorization_self Nat.prime_two] at this
      omega
    have hfact2_of_ne : ∀ q : ℕ, q ≠ 2 → (2 : ℕ).factorization q = 0 := fun q hq ↦ by
      rw [Nat.Prime.factorization Nat.prime_two, Finsupp.single_eq_of_ne hq]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdvd1 : orderOf u₁ ∣ orderOf u / 2 := by
        have hhalf_pos : 0 < orderOf u / 2 := by omega
        rw [← Nat.factorization_le_iff_dvd hpos1.ne' hhalf_pos.ne']
        intro q
        by_cases hq : q = 2
        · subst hq
          rw [hval_lcm, max_eq_right hlt.le] at hval_half
          omega
        · have hd1 : orderOf u₁ ∣ orderOf u := hord_u ▸ Nat.dvd_lcm_left _ _
          have hle1 := (Nat.factorization_le_iff_dvd hpos1.ne' (hord_u ▸ hlcm_pos.ne')).mpr hd1 q
          have hqeq : (orderOf u).factorization q = (orderOf u / 2).factorization q := by
            nth_rw 1 [← h2half]
            rw [Nat.factorization_mul (by norm_num) hhalf_pos.ne', Finsupp.add_apply,
              hfact2_of_ne q hq, zero_add]
          omega
      have hu1_eq : u₁ ^ (orderOf u / 2) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd1
      have hfst : u₁ ^ (orderOf u / 2) = -1 := congrArg Prod.fst hneg_crt
      exact h1ne_neg1_pe (hu1_eq.symm.trans hfst)
    · have hdvd2 : orderOf u₂ ∣ orderOf u / 2 := by
        have hhalf_pos : 0 < orderOf u / 2 := by omega
        rw [← Nat.factorization_le_iff_dvd hpos2.ne' hhalf_pos.ne']
        intro q
        by_cases hq : q = 2
        · subst hq
          rw [hval_lcm, max_eq_left hgt.le] at hval_half
          omega
        · have hd2 : orderOf u₂ ∣ orderOf u := hord_u ▸ Nat.dvd_lcm_right _ _
          have hle2 := (Nat.factorization_le_iff_dvd hpos2.ne' (hord_u ▸ hlcm_pos.ne')).mpr hd2 q
          have hqeq : (orderOf u).factorization q = (orderOf u / 2).factorization q := by
            nth_rw 1 [← h2half]
            rw [Nat.factorization_mul (by norm_num) hhalf_pos.ne', Finsupp.add_apply,
              hfact2_of_ne q hq, zero_add]
          omega
      have hu2_eq : u₂ ^ (orderOf u / 2) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd2
      have hsnd : u₂ ^ (orderOf u / 2) = -1 := congrArg Prod.snd hneg_crt
      exact h1ne_neg1_b (hu2_eq.symm.trans hsnd)
  -- Bound pairs with equal 2-adic valuations via cyclic `(ZMod (p^e))ˣ`.
  have : IsCyclic (ZMod (p ^ e))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 e
  have heven_pe : Even (Fintype.card (ZMod (p ^ e))ˣ) := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow hp (by omega)]
    have hpodd : Odd p := hp.odd_of_ne_two hp2
    obtain ⟨t, ht⟩ := hpodd
    refine ⟨p ^ (e - 1) * t, ?_⟩
    have hp1 : p - 1 = 2 * t := by omega
    rw [hp1]
    ring
  set badPairs := Finset.univ.filter fun xy : (ZMod (p ^ e))ˣ × (ZMod b)ˣ ↦
    (orderOf xy.1).factorization 2 = (orderOf xy.2).factorization 2
  have hbad_bound : 2 * badPairs.card ≤ Fintype.card ((ZMod (p ^ e))ˣ × (ZMod b)ˣ) := by
    have hcard_bad : badPairs.card =
        ∑ y : (ZMod b)ˣ,
          (Finset.univ.filter fun x : (ZMod (p ^ e))ˣ ↦
            (orderOf x).factorization 2 = (orderOf y).factorization 2).card := by
      simp only [badPairs, Finset.card_filter, Fintype.sum_prod_type_right]
    rw [hcard_bad, Finset.mul_sum, Fintype.card_prod]
    calc
      ∑ y : (ZMod b)ˣ,
          2 * (Finset.univ.filter fun x : (ZMod (p ^ e))ˣ ↦
            (orderOf x).factorization 2 = (orderOf y).factorization 2).card
          ≤ ∑ _y : (ZMod b)ˣ, Fintype.card (ZMod (p ^ e))ˣ :=
        Finset.sum_le_sum fun y _ ↦
          two_mul_card_orderOf_val2_eq_le heven_pe ((orderOf y).factorization 2)
      _ = Fintype.card (ZMod (p ^ e))ˣ * Fintype.card (ZMod b)ˣ := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hbad_units_card :
      (Finset.univ.filter fun u : (ZMod (p ^ e * b))ˣ ↦
        (orderOf (eCRT u).1).factorization 2 = (orderOf (eCRT u).2).factorization 2).card =
      badPairs.card := by
    refine Finset.card_bij (fun u _ ↦ eCRT u) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, badPairs] at hu ⊢
      exact hu
    · intro u₁ _ u₂ _ h
      exact eCRT.injective h
    · intro xy hxy
      simp only [badPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
      exact ⟨eCRT.symm xy, by simp [hxy], by simp⟩
  have hcard_eq : Fintype.card (ZMod (p ^ e * b))ˣ =
      Fintype.card ((ZMod (p ^ e))ˣ × (ZMod b)ˣ) :=
    Fintype.card_congr eCRT.toEquiv
  have hsub : (Finset.univ.filter fun u : (ZMod (p ^ e * b))ˣ ↦
      (orderOf (eCRT u).1).factorization 2 ≠ (orderOf (eCRT u).2).factorization 2) ⊆
      (Finset.univ.filter fun u : (ZMod (p ^ e * b))ˣ ↦ IsShorGoodUnit u) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact hgood_of_val2_ne u hu
  have hcompl := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (ZMod (p ^ e * b))ˣ))
    (p := fun u ↦ (orderOf (eCRT u).1).factorization 2 = (orderOf (eCRT u).2).factorization 2)
  rw [Finset.card_univ, hbad_units_card] at hcompl
  have hgood_ge : (Finset.univ.filter fun u : (ZMod (p ^ e * b))ˣ ↦
      ¬ ((orderOf (eCRT u).1).factorization 2 = (orderOf (eCRT u).2).factorization 2)).card ≤
      (Finset.univ.filter fun u : (ZMod (p ^ e * b))ˣ ↦ IsShorGoodUnit u).card :=
    Finset.card_le_card hsub
  rw [Nat.card_eq_fintype_card]
  have hncard : Set.ncard {u : (ZMod (p ^ e * b))ˣ | IsShorGoodUnit u} =
      (Finset.univ.filter fun u : (ZMod (p ^ e * b))ˣ ↦ IsShorGoodUnit u).card := by
    have hset : ({u : (ZMod (p ^ e * b))ˣ | IsShorGoodUnit u} : Set (ZMod (p ^ e * b))ˣ) =
        ((Finset.univ.filter fun u : (ZMod (p ^ e * b))ˣ ↦ IsShorGoodUnit u :
          Finset (ZMod (p ^ e * b))ˣ) : Set (ZMod (p ^ e * b))ˣ) := by
      ext u
      simp
    rw [hset, Set.ncard_coe_finset]
  rw [hncard]
  omega

end Papers.arxiv_2202_00224
