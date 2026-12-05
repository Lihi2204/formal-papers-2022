module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Bianca Sosnovski,
"Semi-Primitive Roots and the Discrete Logarithm Modulo 2^k", arXiv:2211.09163 (v1),
https://arxiv.org/abs/2211.09163. Original paper copyright (c) 2022 Bianca Sosnovski,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.SemiPrimitiveRoot.Basic
public import PaperLib.NumberTheory.ArithmeticFunction.SemiPrimitiveRoot.TwoPow
public import Papers.arxiv_2211_09163.Defs
public import Papers.arxiv_2211_09163.ModularArithmetic

/-!
# Exponential Triple Representation and Section 2 Semi-Primitive Root Enumerations

Exponential triple representation `(s, p, e)`, discrete logarithm `dlg h k x` modulo `2 ^ k`,
and Section 2 semi-primitive root enumerations and change-of-base results from Bianca Sosnovski,
*Semi-Primitive Roots and the Discrete Logarithm Modulo 2^k* (`arXiv:2211.09163v1`), proved under
standard Lean axioms inside `namespace Papers.arxiv_2211_09163`.

## Source correspondence

References `main.tex` (`arXiv:2211.09163v1`):
* Section 1 (, lines 96–100) and Section 2 (, lines
  138–141): `IsDlgTriple`, `dlg` existence/minimality, odd characterizations,
  `exists_even_odd_isDlgTriple_of_pos_of_lt`, `dlg_eq_dlg_div_two_pow_mod_of_pos_of_lt`,
  `dlg_le_dlg_div_two_pow_of_pos_of_lt`, `dlg_eq_dlg_div_two_pow_iff_lt`, and
  `unitsTwoPowSemiPrimitiveEquiv_snd_eq_dlg`.
* Section 2 (, Theorem 1, Corollary 2 , lines 114–133):
  `exists_isSemiPrimitiveRoot_of_mulEquiv`, `exists_isSemiPrimitiveRootMod_of_mulEquiv`,
  `exists_mulEquiv_units_two_pow`, `isComplement'_zpowers_neg_one_two_pow`,
  `isComplement'_zpowers_neg_one_two_pow_of_three_lt`, signed power enumerations in general bases
  and bases `5` and `3`, `isSemiPrimitiveRootMod_iff_exists_pm_three_odd_pow`,
  `dlg_cast_eq_div_dlg_three`, `dlg_cast_div_two_pow_eq_div_dlg_three_of_pos_of_lt`, and
  `dlg_cast_eq_div_dlg_three_mod_of_pos_of_lt`.

## Formalization notes

* On even `0 < x < 2 ^ k` with `p := padicValNat 2 x ≥ 1` and `u := x / 2 ^ p`, the triple
  exponent `e` in `IsDlgTriple h k x s p e` is only constrained modulo `2 ^ (k - 2 - p)` (not
  unique: `counterexample_isDlgTriple_nonunique_even`), so the minimal exponent `dlg h k x` equals
  `dlg h k u % 2 ^ (k - 2 - p)` (`dlg_eq_dlg_div_two_pow_mod_of_pos_of_lt`) rather than `dlg h k u`
  (`counterexample_dlg_eq_dlg_div_two_pow` at `k = 4, h = 3, x = 14`). Likewise, the change-of-base
  formula holds modulo `2 ^ (k - 2)` on the odd part `u`
  (`dlg_cast_div_two_pow_eq_div_dlg_three_of_pos_of_lt`) and modulo `2 ^ (k - 2 - p)` on `dlg _ k x`
  (`dlg_cast_eq_div_dlg_three_mod_of_pos_of_lt`), rather than modulo `2 ^ (k - 2)` on even `x`
  (`counterexample_dlg_cast_eq_div_dlg_three_even` at `k = 4, β = 5, x = 10`).
-/

public section

namespace Papers.arxiv_2211_09163

open ZMod Multiplicative PaperLib.ZMod

/-! ### 1. Exponential Triple Representation `IsDlgTriple` and Discrete Logarithm `dlg` -/

/-- Congruence invariance of `IsDlgTriple` in the represented integer `x`. -/
theorem isDlgTriple_congr {h : ℤ} {k : ℕ} {x y : ℤ} (hxy : modTwoPow k x = modTwoPow k y)
    {s p e : ℕ} :
    IsDlgTriple h k x s p e ↔ IsDlgTriple h k y s p e := by
  rw [isDlgTriple_def, isDlgTriple_def, hxy]

/-- If `x` admits some exponential triple, `dlg h k x` is itself realized by an exponential
triple. -/
theorem exists_isDlgTriple_of_exists {h : ℤ} {k : ℕ} {x : ℤ}
    (hex : ∃ s p e, IsDlgTriple h k x s p e) :
    ∃ s p, IsDlgTriple h k x s p (dlg h k x) := by
  classical
  have hex' : ∃ e, ∃ s p, IsDlgTriple h k x s p e := by
    obtain ⟨s, p, e, ht⟩ := hex; exact ⟨e, s, p, ht⟩
  have hdlg : dlg h k x = Nat.find hex' := by rw [dlg_def]; simp only [dite_eq_left hex']
  rw [hdlg]; exact Nat.find_spec hex'

/-- Minimality of `dlg h k x`: for every triple `IsDlgTriple h k x s p e`, `dlg h k x ≤ e`. -/
theorem dlg_le_of_isDlgTriple {h : ℤ} {k : ℕ} {x : ℤ} {s p e : ℕ}
    (ht : IsDlgTriple h k x s p e) :
    dlg h k x ≤ e := by
  classical
  have hex' : ∃ e', ∃ s' p', IsDlgTriple h k x s' p' e' := ⟨e, s, p, ht⟩
  have hdlg : dlg h k x = Nat.find hex' := by rw [dlg_def]; simp only [dite_eq_left hex']
  rw [hdlg]; exact Nat.find_min' hex' ⟨s, p, ht⟩

/-- Whenever `x` admits an exponential triple, `dlg h k x < 2 ^ (k - 2)`. -/
theorem dlg_lt_of_exists {h : ℤ} {k : ℕ} {x : ℤ} (hex : ∃ s p e, IsDlgTriple h k x s p e) :
    dlg h k x < 2 ^ (k - 2) := by
  obtain ⟨s, p, ht⟩ := exists_isDlgTriple_of_exists hex
  exact (isDlgTriple_def.mp ht).2.2.1

/-- `dlg h k x` depends only on the low-order `k`-bit residue `modTwoPow k x`. -/
theorem dlg_congr {h : ℤ} {k : ℕ} {x y : ℤ} (hxy : modTwoPow k x = modTwoPow k y) :
    dlg h k x = dlg h k y := by
  classical
  have hiff : ∀ e, (∃ s p, IsDlgTriple h k x s p e) ↔ (∃ s p, IsDlgTriple h k y s p e) :=
    fun e ↦ exists_congr fun s ↦ exists_congr fun p ↦ isDlgTriple_congr hxy
  rw [dlg_def, dlg_def]
  by_cases hex : ∃ e, ∃ s p, IsDlgTriple h k x s p e
  · have hey : ∃ e, ∃ s p, IsDlgTriple h k y s p e := by
      obtain ⟨e, he⟩ := hex; exact ⟨e, (hiff e).mp he⟩
    simp only [dite_eq_left hex, dite_eq_left hey]
    exact Nat.find_congr' fun {e} ↦ hiff e
  · have hey : ¬ ∃ e, ∃ s p, IsDlgTriple h k y s p e := fun ⟨e, he⟩ ↦ hex ⟨e, (hiff e).mpr he⟩
    simp only [dite_eq_right hex, dite_eq_right hey]

@[simp, grind =]
theorem dlg_modTwoPow (h : ℤ) (k : ℕ) (x : ℤ) : dlg h k (modTwoPow k x) = dlg h k x :=
  dlg_congr (modTwoPow_self k x)

private lemma modTwoPow_neg_congr {k : ℕ} {x y : ℤ} (h : modTwoPow k x = modTwoPow k y) :
    modTwoPow k (-x) = modTwoPow k (-y) := by
  rw [modTwoPow_neg, modTwoPow_neg, h]

private lemma isCoprime_two_pow_of_odd_int (k : ℕ) {m : ℤ} (hm : Odd m) :
    IsCoprime m (2 ^ k : ℕ) := by
  obtain ⟨q, rfl⟩ := hm
  have h2 : IsCoprime (2 * q + 1 : ℤ) (2 : ℤ) := ⟨1, -q, by ring⟩
  simpa using h2.pow_right (n := k)

private lemma odd_of_isSemiPrimitiveRootMod_two_pow {k : ℕ} {h : ℤ} (hk : 1 ≤ k)
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) : Odd h :=
  hspr.odd_of_even (even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega)))

/-- If `(h : ZMod n) ≠ -1`, then the canonical unit `hspr.unit` of `IsSemiPrimitiveRootMod h n`
satisfies `hspr.unit ≠ -1`. -/
theorem IsSemiPrimitiveRootMod.unit_ne_neg_one {n : ℕ} {h : ℤ}
    (hspr : IsSemiPrimitiveRootMod h n) (hne : (h : ZMod n) ≠ -1) :
    hspr.unit ≠ -1 := fun heq ↦
  hne (by simpa using congrArg Units.val heq)

private lemma intCast_ne_neg_one_of_three_lt {k : ℕ} {h : ℤ} (hk : 3 < k)
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) : (h : ZMod (2 ^ k)) ≠ -1 := by
  intro hneg
  have hu : hspr.unit = -1 := by
    apply Units.ext
    rw [hspr.coe_unit, hneg, Units.val_neg, Units.val_one]
  exact hspr.isSemiPrimitiveRoot_unit.ne_neg_one_of_three_lt hk hu

/-- For `1 ≤ k` and `Odd A`, any exponential triple for `A` modulo `2 ^ k` necessarily has
`p = 0`. -/
theorem isDlgTriple_iff_of_odd {h A : ℤ} {k : ℕ} (hk : 1 ≤ k) (hA : Odd A)
    {s p e : ℕ} :
    IsDlgTriple h k A s p e ↔
      p = 0 ∧ s < 2 ∧ e < 2 ^ (k - 2) ∧ modTwoPow k A = modTwoPow k ((-1 : ℤ) ^ s * h ^ e) := by
  rw [isDlgTriple_def]
  constructor
  · rintro ⟨hs, _, he, hmod⟩
    have hp0 : p = 0 := by
      by_contra hp_ne
      have hodd_lhs : Odd (modTwoPow k A) := (odd_modTwoPow_iff hk A).mpr hA
      rw [hmod, odd_modTwoPow_iff hk] at hodd_lhs
      have hev_rhs : Even ((-1 : ℤ) ^ s * (2 : ℤ) ^ p * h ^ e) := by
        rw [even_iff_two_dvd]
        refine ⟨(-1 : ℤ) ^ s * (2 : ℤ) ^ (p - 1) * h ^ e, ?_⟩
        conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
        ring
      exact (Int.not_even_iff_odd.mpr hodd_lhs) hev_rhs
    subst hp0
    simp only [pow_zero, mul_one] at hmod
    exact ⟨rfl, hs, he, hmod⟩
  · rintro ⟨rfl, hs, he, hmod⟩
    exact ⟨hs, Nat.two_pow_pos k, he, by simpa using hmod⟩

/-- **Unique signed discrete logarithm factorization on odd integers**: for `3 ≤ k`,
`IsSemiPrimitiveRootMod h (2 ^ k)`, `(h : ZMod (2 ^ k)) ≠ -1`, and `Odd A`, there exists a unique
pair `(s, e) : ℕ × ℕ` with `s < 2`, `e < 2 ^ (k - 2)`, and
`modTwoPow k A = modTwoPow k ((-1 : ℤ) ^ s * h ^ e)`. -/
theorem existsUnique_sign_exp_of_odd {k : ℕ} {h A : ℤ} (hk : 3 ≤ k)
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1) (hA : Odd A) :
    ∃! se : ℕ × ℕ, se.1 < 2 ∧ se.2 < 2 ^ (k - 2) ∧
      modTwoPow k A = modTwoPow k ((-1 : ℤ) ^ se.1 * h ^ se.2) := by
  have hcopA : IsCoprime A ((2 ^ k : ℕ) : ℤ) := isCoprime_two_pow_of_odd_int k hA
  set uA : (ZMod (2 ^ k))ˣ := unitOfIsCoprime A hcopA
  have hu_ne : hspr.unit ≠ -1 := IsSemiPrimitiveRootMod.unit_ne_neg_one hspr hne
  obtain ⟨p, hp_eq, hp_uniq⟩ :=
    existsUnique_sign_exp_two_pow hk hspr.isSemiPrimitiveRoot_unit hu_ne uA
  have hrel : ∀ s e : ℕ,
      (uA = (-1) ^ s * hspr.unit ^ e) ↔
        modTwoPow k A = modTwoPow k ((-1 : ℤ) ^ s * h ^ e) := fun s e ↦ by
    rw [Units.ext_iff, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one, coe_unitOfIsCoprime, hspr.coe_unit, modTwoPow_eq_iff_zmod_eq]
    push_cast
    rfl
  refine ⟨(p.1.val, p.2.val), ⟨p.1.isLt, p.2.isLt, (hrel p.1.val p.2.val).mp hp_eq⟩, ?_⟩
  rintro ⟨s, e⟩ ⟨hs, he, hse⟩
  have hfin : (⟨s, hs⟩, ⟨e, he⟩) = p := hp_uniq (⟨s, hs⟩, ⟨e, he⟩) ((hrel s e).mpr hse)
  exact Prod.ext (congrArg (fun q : Fin 2 × Fin (2 ^ (k - 2)) ↦ q.1.val) hfin)
    (congrArg (fun q : Fin 2 × Fin (2 ^ (k - 2)) ↦ q.2.val) hfin)

/-- Every integer `x : ℤ` admits an exponential triple `(s, p, e)` modulo `2 ^ k` whenever `3 ≤ k`
and `h` is a semi-primitive root modulo `2 ^ k` with `(h : ZMod (2 ^ k)) ≠ -1` (including
`x ≡ 0 (mod 2^k)` via `p = k < 2 ^ k`). -/
theorem exists_isDlgTriple {k : ℕ} {h : ℤ} (hk : 3 ≤ k)
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1) (x : ℤ) :
    ∃ s p e, IsDlgTriple h k x s p e := by
  set r := modTwoPow k x
  rcases eq_or_ne r 0 with hr0 | hr_ne
  · refine ⟨0, k, 0, isDlgTriple_def.mpr ⟨by decide, Nat.lt_two_pow_self,
      Nat.two_pow_pos (k - 2), ?_⟩⟩
    have h0 : modTwoPow k x = 0 := hr0
    rw [h0, pow_zero, pow_zero, one_mul, mul_one, modTwoPow_two_pow_self]
  · set p := padicValNat 2 r
    set u := r.divMaxPow 2
    have hru : 2 ^ p * u = r := by
      rw [show p = multiplicity 2 r from Nat.padicValNat_def]
      exact Nat.pow_multiplicity_mul_divMaxPow 2 r
    have hu_not_dvd : ¬ 2 ∣ u := Nat.not_dvd_divMaxPow Nat.one_lt_two hr_ne
    have hu_odd : Odd (u : ℤ) := by
      rw [Int.odd_natCast, ← Nat.not_even_iff_odd, even_iff_two_dvd]
      exact hu_not_dvd
    have hp_lt_k : p < k := by
      have h2p_le : 2 ^ p ≤ r := Nat.le_of_dvd (Nat.pos_of_ne_zero hr_ne) ⟨u, hru.symm⟩
      have hr_lt : r < 2 ^ k := modTwoPow_lt k x
      exact (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp (lt_of_le_of_lt h2p_le hr_lt)
    have hp_lt : p < 2 ^ k := lt_trans hp_lt_k Nat.lt_two_pow_self
    obtain ⟨⟨s, e⟩, ⟨hs, he, hse⟩, -⟩ := existsUnique_sign_exp_of_odd hk hspr hne hu_odd
    refine ⟨s, p, e, isDlgTriple_def.mpr ⟨hs, hp_lt, he, ?_⟩⟩
    have hmod_r : modTwoPow k x = modTwoPow k (r : ℤ) := (modTwoPow_self k x).symm
    rw [hmod_r, ← hru]
    push_cast
    rw [modTwoPow_eq_iff_zmod_eq] at hse ⊢
    push_cast at hse ⊢
    rw [hse]
    ring

/-- Unconditional existence of an exponential triple for `3 < k` (without `hne`). -/
theorem exists_isDlgTriple_of_three_lt {k : ℕ} {h : ℤ} (hk : 3 < k)
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (x : ℤ) :
    ∃ s p e, IsDlgTriple h k x s p e :=
  exists_isDlgTriple (by omega) hspr (intCast_ne_neg_one_of_three_lt hk hspr) x

/-- For `3 ≤ k` and `h` a semi-primitive root modulo `2 ^ k` with `(h : ZMod (2 ^ k)) ≠ -1`,
`dlg h k x` is realized by an exponential triple `(s, p, dlg h k x)`. -/
theorem exists_isDlgTriple_dlg {k : ℕ} {h : ℤ} (hk : 3 ≤ k)
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1) (x : ℤ) :
    ∃ s p, IsDlgTriple h k x s p (dlg h k x) :=
  exists_isDlgTriple_of_exists (exists_isDlgTriple hk hspr hne x)

/-- Upper bound `dlg h k x < 2 ^ (k - 2)` for `3 ≤ k`. -/
theorem dlg_lt {k : ℕ} {h : ℤ} (hk : 3 ≤ k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k))
    (hne : (h : ZMod (2 ^ k)) ≠ -1) (x : ℤ) :
    dlg h k x < 2 ^ (k - 2) :=
  dlg_lt_of_exists (exists_isDlgTriple hk hspr hne x)

/-- Unconditional upper bound `dlg h k x < 2 ^ (k - 2)` for `3 < k`. -/
theorem dlg_lt_of_three_lt {k : ℕ} {h : ℤ} (hk : 3 < k)
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (x : ℤ) :
    dlg h k x < 2 ^ (k - 2) :=
  dlg_lt (by omega) hspr (intCast_ne_neg_one_of_three_lt hk hspr) x

/-- Unique even-odd exponential triple factorization on nonzero `k`-bit integers: for `3 ≤ k` and
`0 < x < 2 ^ k`, factoring `p := padicValNat 2 x` (`p < k < 2 ^ k`) and `u := x / 2 ^ p` (`Odd u`),
there exists a unique `(s, e)` with `s < 2` and `e < 2 ^ (k - 2)` such that
`u = modTwoPow k ((-1 : ℤ) ^ s * h ^ e)` (and `IsDlgTriple h k x s p e` holds), and every triple
`IsDlgTriple h k x s' p' e'` has `p' = p`. -/
theorem exists_even_odd_isDlgTriple_of_pos_of_lt {k : ℕ} {h : ℤ} (hk : 3 ≤ k)
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1)
    {x : ℕ} (hx0 : 0 < x) (hx : x < 2 ^ k) :
    let p := padicValNat 2 x
    let u := x / 2 ^ p
    p < k ∧ Odd u ∧ x = 2 ^ p * u ∧
      (∃! se : ℕ × ℕ, se.1 < 2 ∧ se.2 < 2 ^ (k - 2) ∧
        u = modTwoPow k ((-1 : ℤ) ^ se.1 * h ^ se.2) ∧
        IsDlgTriple h k x se.1 p se.2) ∧
      ∀ s' p' e', IsDlgTriple h k x s' p' e' → p' = p := by
  intro p u
  have hx_ne : x ≠ 0 := hx0.ne'
  have hmul_div : 2 ^ p * x.divMaxPow 2 = x := by
    rw [show p = multiplicity 2 x from Nat.padicValNat_def]
    exact Nat.pow_multiplicity_mul_divMaxPow 2 x
  have hu_eq : u = x.divMaxPow 2 := by
    dsimp [u]
    conv_lhs => rw [← hmul_div]
    exact Nat.mul_div_right _ (Nat.two_pow_pos p)
  have hu_not_dvd : ¬ 2 ∣ u := hu_eq ▸ Nat.not_dvd_divMaxPow Nat.one_lt_two hx_ne
  have hu_odd : Odd u := Nat.not_even_iff_odd.mp (even_iff_two_dvd.not.mpr hu_not_dvd)
  have hx_eq : x = 2 ^ p * u := by rw [hu_eq, hmul_div]
  have hp_lt_k : p < k := by
    have hle : 2 ^ p ≤ x := Nat.le_of_dvd hx0 ⟨u, hx_eq⟩
    exact (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp (lt_of_le_of_lt hle hx)
  have hu_lt : u < 2 ^ k := by
    have hle : u ≤ x := Nat.div_le_self x (2 ^ p)
    exact lt_of_le_of_lt hle hx
  have hu_mod : modTwoPow k u = u := modTwoPow_of_lt hu_lt
  obtain ⟨⟨s, e⟩, ⟨hs, he, hse⟩, hse_uniq⟩ :=
    existsUnique_sign_exp_of_odd hk hspr hne ((Int.odd_natCast u).mpr hu_odd)
  have hmk_triple : ∀ s₁ e₁ : ℕ, s₁ < 2 → e₁ < 2 ^ (k - 2) →
      modTwoPow k u = modTwoPow k ((-1 : ℤ) ^ s₁ * h ^ e₁) → IsDlgTriple h k x s₁ p e₁ :=
    fun s₁ e₁ hs₁ he₁ hmod₁ ↦ by
      refine isDlgTriple_def.mpr ⟨hs₁, lt_trans hp_lt_k Nat.lt_two_pow_self, he₁, ?_⟩
      rw [hx_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_two, modTwoPow_eq_iff_zmod_eq]
      have hz := (modTwoPow_eq_iff_zmod_eq k u _).mp hmod₁
      push_cast at hz ⊢
      rw [hz]
      ring
  have hex_uniq : ∃! se : ℕ × ℕ, se.1 < 2 ∧ se.2 < 2 ^ (k - 2) ∧
      u = modTwoPow k ((-1 : ℤ) ^ se.1 * h ^ se.2) ∧
      IsDlgTriple h k x se.1 p se.2 := by
    refine ⟨(s, e), ⟨hs, he, hu_mod ▸ hse, hmk_triple s e hs he hse⟩, ?_⟩
    rintro ⟨s₁, e₁⟩ ⟨hs₁, he₁, hu₁, -⟩
    exact hse_uniq (s₁, e₁) ⟨hs₁, he₁, hu_mod.trans hu₁⟩
  refine ⟨hp_lt_k, hu_odd, hx_eq, hex_uniq, ?_⟩
  intro s' p' e' ht'
  obtain ⟨-, -, -, hmod'⟩ := isDlgTriple_def.mp ht'
  have hh_odd : Odd h := odd_of_isSemiPrimitiveRootMod_two_pow (by omega) hspr
  have hw_odd : Odd ((-1 : ℤ) ^ s' * h ^ e') := Odd.mul (by
    rcases Nat.even_or_odd s' with hev | hodd
    · rw [hev.neg_one_pow]; exact odd_one
    · rw [hodd.neg_one_pow]; exact odd_neg_one) (Odd.pow hh_odd)
  have hcong := (modTwoPow_eq_iff_modEq k x _).mp hmod'
  rw [Int.modEq_iff_dvd] at hcong
  obtain ⟨q, hq⟩ := hcong
  by_contra hne_p
  rcases lt_or_gt_of_ne hne_p with hlt | hgt
  · have hp'_le : p' + 1 ≤ p := hlt
    have hdvd1 : ((2 ^ (p' + 1) : ℕ) : ℤ) ∣ (x : ℤ) := by
      rw [hx_eq]
      exact Int.ofNat_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow 2 hp'_le) u)
    have hdvd2 : ((2 ^ (p' + 1) : ℕ) : ℤ) ∣ ((2 ^ k : ℕ) : ℤ) * q :=
      dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr (pow_dvd_pow 2 (by omega : p' + 1 ≤ k))) q
    have hdvd_rhs : ((2 ^ (p' + 1) : ℕ) : ℤ) ∣ (-1 : ℤ) ^ s' * (2 : ℤ) ^ p' * h ^ e' := by
      have heq_rhs : (-1 : ℤ) ^ s' * (2 : ℤ) ^ p' * h ^ e' = (x : ℤ) + ((2 ^ k : ℕ) : ℤ) * q := by
        push_cast at hq ⊢; linarith
      rw [heq_rhs]
      exact dvd_add hdvd1 hdvd2
    have hdvd_w : (2 : ℤ) ∣ (-1 : ℤ) ^ s' * h ^ e' := by
      have hrewrite : (-1 : ℤ) ^ s' * (2 : ℤ) ^ p' * h ^ e' =
          (2 : ℤ) ^ p' * ((-1 : ℤ) ^ s' * h ^ e') := by ring
      rw [hrewrite, Nat.cast_pow, Nat.cast_two, pow_succ] at hdvd_rhs
      exact (Int.mul_dvd_mul_iff_left (pow_ne_zero p' (by decide))).mp hdvd_rhs
    exact (Int.not_even_iff_odd.mpr hw_odd) (even_iff_two_dvd.mpr hdvd_w)
  · have hp_le : p + 1 ≤ p' := hgt
    have hdvd_rhs : ((2 ^ (p + 1) : ℕ) : ℤ) ∣ (-1 : ℤ) ^ s' * (2 : ℤ) ^ p' * h ^ e' := by
      refine ⟨(-1 : ℤ) ^ s' * (2 : ℤ) ^ (p' - (p + 1)) * h ^ e', ?_⟩
      push_cast
      conv_lhs => rw [show p' = (p + 1) + (p' - (p + 1)) by omega, pow_add]
      ring
    have hdvd2 : ((2 ^ (p + 1) : ℕ) : ℤ) ∣ ((2 ^ k : ℕ) : ℤ) * q :=
      dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr (pow_dvd_pow 2 (by omega : p + 1 ≤ k))) q
    have hdvd_x : ((2 ^ (p + 1) : ℕ) : ℤ) ∣ (x : ℤ) := by
      have heq_x : (x : ℤ) = (-1 : ℤ) ^ s' * (2 : ℤ) ^ p' * h ^ e' - ((2 ^ k : ℕ) : ℤ) * q := by
        push_cast at hq ⊢; linarith
      rw [heq_x]
      exact dvd_sub hdvd_rhs hdvd2
    have hdvd_u : 2 ∣ u := by
      have hdvd_nat : 2 ^ (p + 1) ∣ 2 ^ p * u := hx_eq ▸ Int.ofNat_dvd.mp hdvd_x
      rw [pow_succ] at hdvd_nat
      exact (Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos p)).mp hdvd_nat
    exact hu_not_dvd hdvd_u

/-- **Characterization of `dlg h k A = e` for odd `A`**: for `3 ≤ k`, `h` a semi-primitive root
modulo `2 ^ k` with `(h : ZMod (2 ^ k)) ≠ -1`, and `Odd A`, `dlg h k A = e` holds if and only if
`e < 2 ^ (k - 2)` and `|A|_{2^k}` equals either `|h ^ e|_{2^k}` or `|-(h ^ e)|_{2^k}`. -/
theorem dlg_eq_iff_of_odd {k : ℕ} {h A : ℤ} (hk : 3 ≤ k)
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1) (hA : Odd A)
    {e : ℕ} :
    dlg h k A = e ↔
      e < 2 ^ (k - 2) ∧
        (modTwoPow k A = modTwoPow k (h ^ e) ∨ modTwoPow k A = modTwoPow k (-(h ^ e))) := by
  obtain ⟨⟨s₀, e₀⟩, ⟨hs₀, he₀, hse₀⟩, huniq⟩ :=
    existsUnique_sign_exp_of_odd hk hspr hne hA
  have hdlg_eq_e₀ : dlg h k A = e₀ := by
    obtain ⟨s', p', ht'⟩ := exists_isDlgTriple_dlg hk hspr hne A
    obtain ⟨-, hs', he', hmod'⟩ := (isDlgTriple_iff_of_odd (by omega) hA).mp ht'
    have heq := huniq (s', dlg h k A) ⟨hs', he', hmod'⟩
    exact congrArg Prod.snd heq
  rw [hdlg_eq_e₀]
  constructor
  · rintro rfl
    refine ⟨he₀, ?_⟩
    have hs01 : s₀ = 0 ∨ s₀ = 1 := by omega
    rcases hs01 with rfl | rfl
    · left; simpa using hse₀
    · right; simpa using hse₀
  · rintro ⟨he, hpm⟩
    rcases hpm with hpos | hneg
    · have heq := huniq (0, e) ⟨Nat.zero_lt_two, he, by simpa using hpos⟩
      exact (congrArg Prod.snd heq).symm
    · have heq := huniq (1, e) ⟨Nat.one_lt_two, he, by simpa using hneg⟩
      exact (congrArg Prod.snd heq).symm

/-- Unconditional characterization of `dlg h k A = e` on odd `A` for `3 < k` (without `hne`). -/
theorem dlg_eq_iff_of_odd_of_three_lt {k : ℕ} {h A : ℤ} (hk : 3 < k)
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hA : Odd A) {e : ℕ} :
    dlg h k A = e ↔
      e < 2 ^ (k - 2) ∧
        (modTwoPow k A = modTwoPow k (h ^ e) ∨ modTwoPow k A = modTwoPow k (-(h ^ e))) :=
  dlg_eq_iff_of_odd (by omega) hspr (intCast_ne_neg_one_of_three_lt hk hspr) hA

/-- Every odd integer `A` satisfies either `|A|_{2^k} = |h ^ (dlg h k A)|_{2^k}` or
`|A|_{2^k} = |-(h ^ (dlg h k A))|_{2^k}`. -/
theorem modTwoPow_eq_pow_dlg_or_neg {k : ℕ} {h A : ℤ} (hk : 3 ≤ k)
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1) (hA : Odd A) :
    modTwoPow k A = modTwoPow k (h ^ dlg h k A) ∨
      modTwoPow k A = modTwoPow k (-(h ^ dlg h k A)) :=
  ((dlg_eq_iff_of_odd hk hspr hne hA).mp rfl).2

/-- Negation invariance of `dlg` on odd integers: `dlg h k (-A) = dlg h k A`. -/
theorem dlg_neg_of_odd {k : ℕ} {h A : ℤ} (hk : 3 ≤ k)
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1) (hA : Odd A) :
    dlg h k (-A) = dlg h k A := by
  have hnegA : Odd (-A) := hA.neg
  rw [dlg_eq_iff_of_odd hk hspr hne hnegA]
  refine ⟨dlg_lt hk hspr hne A, ?_⟩
  rcases modTwoPow_eq_pow_dlg_or_neg hk hspr hne hA with hpos | hneg
  · right
    exact modTwoPow_neg_congr hpos
  · left
    have h1 := modTwoPow_neg_congr hneg
    simpa only [neg_neg] using h1

/-- Evaluation of `dlg` on a positive power `h ^ e` with `e < 2 ^ (k - 2)`. -/
@[simp, grind =]
theorem dlg_pow_of_lt {k : ℕ} {h : ℤ} (hk : 3 ≤ k)
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1)
    {e : ℕ} (he : e < 2 ^ (k - 2)) :
    dlg h k (h ^ e) = e := by
  have hh_odd : Odd (h ^ e) := Odd.pow (odd_of_isSemiPrimitiveRootMod_two_pow (by omega) hspr)
  exact (dlg_eq_iff_of_odd hk hspr hne hh_odd).mpr ⟨he, Or.inl rfl⟩

/-- Evaluation of `dlg` on a negated power `-(h ^ e)` with `e < 2 ^ (k - 2)`. -/
@[simp, grind =]
theorem dlg_neg_pow_of_lt {k : ℕ} {h : ℤ} (hk : 3 ≤ k)
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1)
    {e : ℕ} (he : e < 2 ^ (k - 2)) :
    dlg h k (-(h ^ e)) = e := by
  have hh_odd : Odd (h ^ e) := Odd.pow (odd_of_isSemiPrimitiveRootMod_two_pow (by omega) hspr)
  rw [dlg_neg_of_odd hk hspr hne hh_odd, dlg_pow_of_lt hk hspr hne he]

/-- For `3 ≤ k`, `dlg h k 1 = 0`. -/
@[simp, grind =]
theorem dlg_one {k : ℕ} {h : ℤ} (hk : 3 ≤ k)
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1) :
    dlg h k 1 = 0 := by
  simpa using dlg_pow_of_lt hk hspr hne (Nat.two_pow_pos (k - 2))

/-- For `3 ≤ k`, `dlg h k (-1) = 0`. -/
@[simp, grind =]
theorem dlg_neg_one {k : ℕ} {h : ℤ} (hk : 3 ≤ k)
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1) :
    dlg h k (-1) = 0 := by
  simpa using dlg_neg_pow_of_lt hk hspr hne (Nat.two_pow_pos (k - 2))

/-- Vanishing criterion for `dlg h k A` on odd `A`: `dlg h k A = 0` holds iff `|A|_{2^k}` is `1`
or `2 ^ k - 1`. -/
theorem dlg_eq_zero_iff_of_odd {k : ℕ} {h A : ℤ} (hk : 3 ≤ k)
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1) (hA : Odd A) :
    dlg h k A = 0 ↔ modTwoPow k A = 1 ∨ modTwoPow k A = 2 ^ k - 1 := by
  rw [dlg_eq_iff_of_odd hk hspr hne hA]
  have h1 : modTwoPow k (1 : ℤ) = 1 := modTwoPow_one_of_one_le (by omega)
  have hm1 : modTwoPow k (-1 : ℤ) = 2 ^ k - 1 := by
    rw [modTwoPow_neg_of_odd (by omega) odd_one, h1]
  simp [Nat.two_pow_pos (k - 2), h1, hm1]

/-- **Bridge between `dlg` and `unitsTwoPowSemiPrimitiveEquiv`**: for `3 ≤ k` and odd `A`, the
second coordinate of `ZMod.unitsTwoPowSemiPrimitiveEquiv` on the unit of `A` in `(ZMod (2 ^ k))ˣ`
has canonical value `dlg h k A`. -/
theorem unitsTwoPowSemiPrimitiveEquiv_snd_eq_dlg {k : ℕ} {h A : ℤ} (hk : 3 ≤ k)
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1)
    (hcop : IsCoprime A ((2 ^ k : ℕ) : ℤ)) :
    ((unitsTwoPowSemiPrimitiveEquiv hk hspr.isSemiPrimitiveRoot_unit
        (IsSemiPrimitiveRootMod.unit_ne_neg_one hspr hne)
        (unitOfIsCoprime A hcop)).toAdd).2.val =
      dlg h k A := by
  have hA_odd : Odd A := by
    rw [← Int.not_even_iff_odd, even_iff_two_dvd]
    intro h2A
    have h2pow : (2 : ℤ) ∣ ((2 ^ k : ℕ) : ℤ) := by
      push_cast
      exact dvd_pow_self 2 (by omega)
    have hisu : IsUnit (2 : ℤ) := hcop.isUnit_of_dvd' h2A h2pow
    rcases Int.isUnit_eq_one_or hisu with h1 | hm1 <;> omega
  set ψ := unitsTwoPowSemiPrimitiveEquiv hk hspr.isSemiPrimitiveRoot_unit
    (IsSemiPrimitiveRootMod.unit_ne_neg_one hspr hne)
  set x := (ψ (unitOfIsCoprime A hcop)).toAdd
  have hu : unitOfIsCoprime A hcop = (-1) ^ x.1.val * hspr.unit ^ x.2.val := by
    simpa [ψ, x] using unitsTwoPowSemiPrimitiveEquiv_symm_apply hk
      hspr.isSemiPrimitiveRoot_unit (IsSemiPrimitiveRootMod.unit_ne_neg_one hspr hne) x
  have hmod : modTwoPow k A = modTwoPow k ((-1 : ℤ) ^ x.1.val * h ^ x.2.val) := by
    have hval := congrArg Units.val hu
    rw [coe_unitOfIsCoprime, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one, hspr.coe_unit] at hval
    rw [modTwoPow_eq_iff_zmod_eq]
    push_cast
    exact hval
  symm
  rw [dlg_eq_iff_of_odd hk hspr hne hA_odd]
  refine ⟨val_lt x.2, ?_⟩
  obtain hs0 | hs1 := (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) x.1
  · left; simpa [hs0] using hmod
  · right
    rw [hs1, val_one'' (by decide), pow_one, neg_one_mul] at hmod
    exact hmod

private lemma pow_two_pow_sub_two_eq_one {m : ℕ} (hm : 3 ≤ m) {h : ℤ}
    (hspr : IsSemiPrimitiveRootMod h (2 ^ m)) :
    (h : ZMod (2 ^ m)) ^ (2 ^ (m - 2)) = 1 := by
  have hu := hspr.isSemiPrimitiveRoot_unit.pow_totient_div_two
  have htot : (2 ^ m).totient / 2 = 2 ^ (m - 2) := by
    rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
    obtain ⟨e, rfl⟩ : ∃ e, m = e + 3 := ⟨m - 3, by omega⟩
    simp [pow_succ']
  rw [htot] at hu
  have hval := congrArg Units.val hu
  simpa [Units.val_pow_eq_pow_val, hspr.coe_unit] using hval

/-- Sharp reduction of `dlg h k x` to the odd part `u := x / 2 ^ padicValNat 2 x` for any
`0 < x < 2 ^ k` (`3 ≤ k`, `main.tex:97, 99, 140`): with `p := padicValNat 2 x`, the minimal
exponent `dlg h k x` equals `dlg h k u % 2 ^ (k - 2 - p)` (and in particular equals
`dlg h (k - p) u` whenever `p ≤ k - 3`, whereas `dlg h k x = dlg h k u` fails in general for
`p ≥ 1`). -/
theorem dlg_eq_dlg_div_two_pow_mod_of_pos_of_lt {k : ℕ} {h : ℤ} (hk : 3 ≤ k)
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1)
    {x : ℕ} (hx0 : 0 < x) (hx : x < 2 ^ k) :
    dlg h k x =
      dlg h k ((x / 2 ^ padicValNat 2 x : ℕ) : ℤ) % 2 ^ (k - 2 - padicValNat 2 x) := by
  set p := padicValNat 2 x
  set u := x / 2 ^ p
  obtain ⟨hp_lt, hu_odd, hx_eq, hex_uniq, hp_uniq⟩ :=
    exists_even_odd_isDlgTriple_of_pos_of_lt hk hspr hne hx0 hx
  obtain ⟨⟨s₀, e₀⟩, ⟨hs₀, he₀, hu_mod, -⟩, -⟩ := hex_uniq
  have hu_int_odd : Odd (u : ℤ) := (Int.odd_natCast u).mpr hu_odd
  have hu_mod' : modTwoPow k (u : ℤ) = modTwoPow k ((-1 : ℤ) ^ s₀ * h ^ e₀) := by
    have hu_mod_u : (u : ℕ) = modTwoPow k ((-1 : ℤ) ^ s₀ * h ^ e₀) := hu_mod
    rw [hu_mod_u, modTwoPow_self]
  have hdlg_u : dlg h k (u : ℤ) = e₀ := by
    rw [dlg_eq_iff_of_odd hk hspr hne hu_int_odd]
    refine ⟨he₀, ?_⟩
    rcases (by omega : s₀ = 0 ∨ s₀ = 1) with rfl | rfl
    · left; simpa using hu_mod'
    · right; simpa using hu_mod'
  rw [show ((x / 2 ^ padicValNat 2 x : ℕ) : ℤ) = (u : ℤ) from rfl, hdlg_u]
  have htriple_iff : ∀ s' e' : ℕ, s' < 2 → e' < 2 ^ (k - 2) →
      (IsDlgTriple h k x s' p e' ↔
        ((u : ℤ) : ZMod (2 ^ (k - p))) =
          (((-1 : ℤ) ^ s' * h ^ e' : ℤ) : ZMod (2 ^ (k - p)))) := by
    intro s' e' hs' he'
    have hp_lt_pow : p < 2 ^ k := lt_trans hp_lt Nat.lt_two_pow_self
    rw [isDlgTriple_def, modTwoPow_eq_iff_modEq, Int.modEq_iff_dvd]
    have hsplit : (2 ^ k : ℤ) = (2 : ℤ) ^ p * (2 : ℤ) ^ (k - p) := by
      rw [← pow_add, show p + (k - p) = k by omega]
    have hsub : (-1 : ℤ) ^ s' * (2 : ℤ) ^ p * h ^ e' - (x : ℤ) =
        (2 : ℤ) ^ p * ((-1 : ℤ) ^ s' * h ^ e' - (u : ℤ)) := by
      have hx_z : (x : ℤ) = (2 : ℤ) ^ p * (u : ℤ) := by exact_mod_cast hx_eq
      rw [hx_z]; ring
    rw [hsplit, hsub, Int.mul_dvd_mul_iff_left (pow_ne_zero p (by decide))]
    have hdvd_iff : (2 : ℤ) ^ (k - p) ∣ (-1 : ℤ) ^ s' * h ^ e' - (u : ℤ) ↔
        ((u : ℤ) : ZMod (2 ^ (k - p))) =
          (((-1 : ℤ) ^ s' * h ^ e' : ℤ) : ZMod (2 ^ (k - p))) := by
      rw [← Int.modEq_iff_dvd]
      have hcast := intCast_eq_intCast_iff (u : ℤ) ((-1 : ℤ) ^ s' * h ^ e') (2 ^ (k - p))
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcast.symm
    rw [hdvd_iff]
    exact ⟨fun ⟨_, _, _, h⟩ ↦ h, fun h ↦ ⟨hs', hp_lt_pow, he', h⟩⟩
  by_cases hkp : 3 ≤ k - p
  · set m := k - p
    have hm_sub : m - 2 = k - 2 - p := by omega
    rw [← hm_sub]
    obtain ⟨hspr', hne'⟩ := hspr.of_le hkp (Nat.sub_le k p) hne
    have he1_lt : dlg h m (u : ℤ) < 2 ^ (m - 2) := dlg_lt hkp hspr' hne' u
    have hle_k2 : 2 ^ (m - 2) ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hle_dlg : dlg h k (x : ℤ) ≤ dlg h m (u : ℤ) := by
      rcases modTwoPow_eq_pow_dlg_or_neg hkp hspr' hne' hu_int_odd with hp | hn
      · have hz := (modTwoPow_eq_iff_zmod_eq m u _).mp hp
        have ht := (htriple_iff 0 (dlg h m u) (by decide)
          (lt_of_lt_of_le he1_lt hle_k2)).mpr (by simpa using hz)
        exact dlg_le_of_isDlgTriple ht
      · have hz := (modTwoPow_eq_iff_zmod_eq m u _).mp hn
        have ht := (htriple_iff 1 (dlg h m u) (by decide)
          (lt_of_lt_of_le he1_lt hle_k2)).mpr (by simpa using hz)
        exact dlg_le_of_isDlgTriple ht
    have hx_eq_m : dlg h k (x : ℤ) = dlg h m (u : ℤ) := by
      obtain ⟨s', p', ht'⟩ := exists_isDlgTriple_dlg hk hspr hne x
      have hp'_eq : p' = p := hp_uniq s' p' (dlg h k x) ht'
      subst hp'_eq
      obtain ⟨hs', -, he', -⟩ := isDlgTriple_def.mp ht'
      have hz := (htriple_iff s' (dlg h k x) hs' he').mp ht'
      symm
      rw [dlg_eq_iff_of_odd hkp hspr' hne' hu_int_odd]
      refine ⟨lt_of_le_of_lt hle_dlg he1_lt, ?_⟩
      rw [modTwoPow_eq_iff_zmod_eq, modTwoPow_eq_iff_zmod_eq]
      rcases (by omega : s' = 0 ∨ s' = 1) with rfl | rfl
      · left; simpa using hz
      · right; simpa using hz
    rw [hx_eq_m, dlg_eq_iff_of_odd hkp hspr' hne' hu_int_odd]
    refine ⟨Nat.mod_lt _ (Nat.two_pow_pos (m - 2)), ?_⟩
    have hu_zmod_k :
        ((u : ℤ) : ZMod (2 ^ k)) = (((-1 : ℤ) ^ s₀ * h ^ e₀ : ℤ) : ZMod (2 ^ k)) :=
      (modTwoPow_eq_iff_zmod_eq k u _).mp hu_mod'
    have hu_zmod_m :
        ((u : ℤ) : ZMod (2 ^ m)) = (-1 : ZMod (2 ^ m)) ^ s₀ * (h : ZMod (2 ^ m)) ^ e₀ := by
      have hdvd_m : 2 ^ m ∣ 2 ^ k := Nat.pow_dvd_pow 2 (Nat.sub_le k p)
      have hc := congrArg (castHom hdvd_m (ZMod (2 ^ m))) hu_zmod_k
      simpa only [map_intCast, map_natCast, map_mul, map_pow, map_neg, map_one, Int.cast_natCast,
        Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using hc
    have hpow_m : (h : ZMod (2 ^ m)) ^ (2 ^ (m - 2)) = 1 :=
      pow_two_pow_sub_two_eq_one hkp hspr'
    have hpow_mod : (h : ZMod (2 ^ m)) ^ e₀ = (h : ZMod (2 ^ m)) ^ (e₀ % 2 ^ (m - 2)) :=
      pow_eq_pow_mod e₀ hpow_m
    rw [modTwoPow_eq_iff_zmod_eq, modTwoPow_eq_iff_zmod_eq]
    rcases (by omega : s₀ = 0 ∨ s₀ = 1) with rfl | rfl
    · left; push_cast at hu_zmod_m ⊢; rw [hu_zmod_m, hpow_mod]; simp
    · right; push_cast at hu_zmod_m ⊢; rw [hu_zmod_m, hpow_mod]; simp
  · have hsub0 : k - 2 - p = 0 := by omega
    rw [hsub0, pow_zero, Nat.mod_one]
    have hdvd4 : ((2 ^ (k - p) : ℕ) : ℤ) ∣ 4 :=
      Int.ofNat_dvd.mpr (by simpa using Nat.pow_dvd_pow 2 (by omega : k - p ≤ 2))
    have hu2 : u % 2 = 1 := Nat.odd_iff.mp hu_odd
    have hu4 : u % 4 = 1 ∨ u % 4 = 3 := by omega
    rcases hu4 with h1 | h3
    · have hdvd_u : ((2 ^ (k - p) : ℕ) : ℤ) ∣ (-1 : ℤ) ^ 0 * h ^ 0 - (u : ℤ) := by
        refine dvd_trans hdvd4 ⟨-((u : ℤ) / 4), ?_⟩
        rw [pow_zero, pow_zero, one_mul]; omega
      have hmod_u : (u : ℤ) ≡ (-1 : ℤ) ^ 0 * h ^ 0 [ZMOD ((2 ^ (k - p) : ℕ) : ℤ)] :=
        Int.modEq_iff_dvd.mpr hdvd_u
      have hz_u : ((u : ℤ) : ZMod (2 ^ (k - p))) =
          (((-1 : ℤ) ^ 0 * h ^ 0 : ℤ) : ZMod (2 ^ (k - p))) := by
        simpa using (intCast_eq_intCast_iff (u : ℤ) ((-1 : ℤ) ^ 0 * h ^ 0) (2 ^ (k - p))).mpr
          hmod_u
      have ht := (htriple_iff 0 0 (by decide) (Nat.two_pow_pos (k - 2))).mpr hz_u
      exact Nat.eq_zero_of_le_zero (dlg_le_of_isDlgTriple ht)
    · have hdvd_u : ((2 ^ (k - p) : ℕ) : ℤ) ∣ (-1 : ℤ) ^ 1 * h ^ 0 - (u : ℤ) := by
        refine dvd_trans hdvd4 ⟨-((u : ℤ) / 4 + 1), ?_⟩
        rw [pow_one, pow_zero, mul_one]; omega
      have hmod_u : (u : ℤ) ≡ (-1 : ℤ) ^ 1 * h ^ 0 [ZMOD ((2 ^ (k - p) : ℕ) : ℤ)] :=
        Int.modEq_iff_dvd.mpr hdvd_u
      have hz_u : ((u : ℤ) : ZMod (2 ^ (k - p))) =
          (((-1 : ℤ) ^ 1 * h ^ 0 : ℤ) : ZMod (2 ^ (k - p))) := by
        simpa using (intCast_eq_intCast_iff (u : ℤ) ((-1 : ℤ) ^ 1 * h ^ 0) (2 ^ (k - p))).mpr
          hmod_u
      have ht := (htriple_iff 1 0 (by decide) (Nat.two_pow_pos (k - 2))).mpr hz_u
      exact Nat.eq_zero_of_le_zero (dlg_le_of_isDlgTriple ht)

/-- Upper bound `dlg h k x ≤ dlg h k (x / 2 ^ padicValNat 2 x)` for `3 ≤ k` and `0 < x < 2 ^ k`.
-/
theorem dlg_le_dlg_div_two_pow_of_pos_of_lt {k : ℕ} {h : ℤ} (hk : 3 ≤ k)
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1)
    {x : ℕ} (hx0 : 0 < x) (hx : x < 2 ^ k) :
    dlg h k x ≤ dlg h k ((x / 2 ^ padicValNat 2 x : ℕ) : ℤ) := by
  rw [dlg_eq_dlg_div_two_pow_mod_of_pos_of_lt hk hspr hne hx0 hx]
  exact Nat.mod_le _ _

/-- Exact criterion for `dlg h k x = dlg h k (x / 2 ^ padicValNat 2 x)` (`3 ≤ k`, `0 < x < 2 ^ k`):
equality holds if and only if `dlg h k (x / 2 ^ padicValNat 2 x) < 2 ^ (k - 2 - padicValNat 2 x)`
(in particular for all odd `x`, where `padicValNat 2 x = 0`). -/
theorem dlg_eq_dlg_div_two_pow_iff_lt {k : ℕ} {h : ℤ} (hk : 3 ≤ k)
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1)
    {x : ℕ} (hx0 : 0 < x) (hx : x < 2 ^ k) :
    dlg h k x = dlg h k ((x / 2 ^ padicValNat 2 x : ℕ) : ℤ) ↔
      dlg h k ((x / 2 ^ padicValNat 2 x : ℕ) : ℤ) < 2 ^ (k - 2 - padicValNat 2 x) := by
  rw [dlg_eq_dlg_div_two_pow_mod_of_pos_of_lt hk hspr hne hx0 hx]
  have hpos : 0 < 2 ^ (k - 2 - padicValNat 2 x) := Nat.two_pow_pos _
  constructor
  · intro heq
    rw [← heq]
    exact Nat.mod_lt _ hpos
  · exact Nat.mod_eq_of_lt

/-- Counterexample showing non-uniqueness of the exponent `e` in `IsDlgTriple` for even inputs
(`main.tex:99, 140`): at `k = 4`, `h = 3`, `x = 14 = 2 ^ 1 · 7`, both `(1, 1, 0)` and `(1, 1, 2)`
satisfy `IsDlgTriple 3 4 14 s p e` (`-2 ≡ -18 ≡ 14 (mod 16)`). -/
theorem counterexample_isDlgTriple_nonunique_even :
    IsDlgTriple 3 4 14 1 1 0 ∧ IsDlgTriple 3 4 14 1 1 2 :=
  ⟨isDlgTriple_def.mpr ⟨by decide, by decide, by decide, by decide⟩,
   isDlgTriple_def.mpr ⟨by decide, by decide, by decide, by decide⟩⟩

/-- Counterexample showing that the minimal exponent `dlg h k x` does not in general coincide with
`dlg h k (x / 2 ^ padicValNat 2 x)` on even `0 < x < 2 ^ k` (`main.tex:97, 99, 140`): for
`k = 4`, `h = 3`, `x = 14`, `padicValNat 2 14 = 1`, `14 / 2 ^ 1 = 7`, `dlg 3 4 14 = 0`, whereas
`dlg 3 4 7 = 2`. -/
theorem counterexample_dlg_eq_dlg_div_two_pow :
    3 ≤ 4 ∧ IsSemiPrimitiveRootMod 3 (2 ^ 4) ∧ ((3 : ℤ) : ZMod (2 ^ 4)) ≠ -1 ∧
      0 < 14 ∧ 14 < 2 ^ 4 ∧ dlg 3 4 14 ≠ dlg 3 4 ((14 / 2 ^ padicValNat 2 14 : ℕ) : ℤ) := by
  have hspr : IsSemiPrimitiveRootMod 3 (2 ^ 4) := isSemiPrimitiveRootMod_three (by decide)
  have hne : ((3 : ℤ) : ZMod (2 ^ 4)) ≠ -1 := by decide
  obtain ⟨-, hu_odd, hx_eq, -, -⟩ :=
    exists_even_odd_isDlgTriple_of_pos_of_lt (by decide) hspr hne
      (x := 14) (by decide) (by decide)
  have h14 : ¬ Odd 14 := by decide
  have hp0 : padicValNat 2 14 ≠ 0 := fun h0 ↦ by
    have hu_odd' : Odd (14 / 2 ^ 0) := h0 ▸ hu_odd
    simp only [pow_zero, Nat.div_one] at hu_odd'
    exact h14 hu_odd'
  have hp2 : ¬ 2 ≤ padicValNat 2 14 := fun h2 ↦ by
    have hdvd : 4 ∣ 14 := dvd_trans (pow_dvd_pow 2 h2) ⟨_, hx_eq⟩
    exact absurd hdvd (by decide)
  have hp1 : padicValNat 2 14 = 1 := by omega
  have hdlg14 : dlg 3 4 14 = 0 :=
    Nat.eq_zero_of_le_zero (dlg_le_of_isDlgTriple counterexample_isDlgTriple_nonunique_even.1)
  have hdlg7 : dlg 3 4 7 = 2 :=
    (dlg_eq_iff_of_odd (by decide) hspr hne (by decide : Odd (7 : ℤ))).mpr
      ⟨by decide, Or.inr (by decide)⟩
  refine ⟨by decide, hspr, hne, by decide, by decide, ?_⟩
  rw [hp1, show (14 / 2 ^ 1 : ℕ) = 7 by decide, show ((7 : ℕ) : ℤ) = 7 from rfl, hdlg14, hdlg7]
  decide

/-! ### 2. Section 2 — Semi-Primitive Root Enumerations and Change-of-Base Formula -/

/-- Unit-group recall of Theorem 1 (Lee–Kwon–Shin, 2011, `main.tex:114-117`): if `(ZMod n)ˣ` is
isomorphic to `Multiplicative (ZMod 2 × ZMod (n.totient / 2))`, there exists a semi-primitive root
`h : (ZMod n)ˣ` with `-1 ∉ Subgroup.zpowers h` such that `(ZMod n)ˣ` equals the union of
`{h ^ i : i < n.totient / 2}` and `{-(h ^ i) : i < n.totient / 2}`. -/
theorem exists_isSemiPrimitiveRoot_of_mulEquiv {n : ℕ} [Fintype (ZMod n)ˣ]
    (hiso : Nonempty ((ZMod n)ˣ ≃* Multiplicative (ZMod 2 × ZMod (n.totient / 2)))) :
    ∃ h : (ZMod n)ˣ, IsSemiPrimitiveRoot h ∧ -1 ∉ Subgroup.zpowers h ∧
      (Finset.univ : Finset (ZMod n)ˣ) =
        (Finset.range (n.totient / 2)).image (fun i ↦ h ^ i) ∪
        (Finset.range (n.totient / 2)).image (fun i ↦ -(h ^ i)) :=
  PaperLib.ZMod.exists_isSemiPrimitiveRoot_of_mulEquiv hiso

/-- Direct-product isomorphism `(ZMod (2 ^ k))ˣ ≃* Multiplicative (ZMod 2 × ZMod (2 ^ (k - 2)))`
for all `3 ≤ k` (`main.tex:119`). -/
theorem exists_mulEquiv_units_two_pow {k : ℕ} (hk : 3 ≤ k) :
    Nonempty ((ZMod (2 ^ k))ˣ ≃* Multiplicative (ZMod 2 × ZMod (2 ^ (k - 2)))) :=
  ⟨unitsTwoPowSemiPrimitiveEquiv hk (isSemiPrimitiveRoot_unitFive hk)
    (unitFive_ne_neg_one hk)⟩

/-- Direct-product subgroup decomposition `(ZMod (2 ^ k))ˣ = ⟨h⟩ × ⟨-1⟩` (`IsComplement'`) for
`3 ≤ k` and any semi-primitive root `h : (ZMod (2 ^ k))ˣ` with `h ≠ -1` (`main.tex:119`). -/
theorem isComplement'_zpowers_neg_one_two_pow {k : ℕ} (hk : 3 ≤ k)
    {h : (ZMod (2 ^ k))ˣ} (hh : IsSemiPrimitiveRoot h) (hne : h ≠ -1) :
    (Subgroup.zpowers h).IsComplement' (Subgroup.zpowers (-1 : (ZMod (2 ^ k))ˣ)) :=
  hh.isComplement'_zpowers_neg_one ((hh.neg_one_notMem_zpowers_iff_ne_neg_one hk).mpr hne)

/-- Unconditional subgroup decomposition `(ZMod (2 ^ k))ˣ = ⟨h⟩ × ⟨-1⟩` (`IsComplement'`) for
`3 < k` and any semi-primitive root `h : (ZMod (2 ^ k))ˣ` (`main.tex:119`). -/
theorem isComplement'_zpowers_neg_one_two_pow_of_three_lt {k : ℕ} (hk : 3 < k)
    {h : (ZMod (2 ^ k))ˣ} (hh : IsSemiPrimitiveRoot h) :
    (Subgroup.zpowers h).IsComplement' (Subgroup.zpowers (-1 : (ZMod (2 ^ k))ˣ)) :=
  isComplement'_zpowers_neg_one_two_pow (by omega) hh (hh.ne_neg_one_of_three_lt hk)

/-- Residue-level Lee–Kwon–Shin representation: if `(ZMod n)ˣ` is isomorphic to
`Multiplicative (ZMod 2 × ZMod (n.totient / 2))`, there exists an integer `h : ℤ` and
`hspr : IsSemiPrimitiveRootMod h n` with `-1 ∉ Subgroup.zpowers hspr.unit` such that every unit
residue in `ZMod n` equals `(h : ZMod n) ^ i` or `-((h : ZMod n) ^ i)` for some
`i < n.totient / 2`. -/
theorem exists_isSemiPrimitiveRootMod_of_mulEquiv {n : ℕ}
    (hiso : Nonempty ((ZMod n)ˣ ≃* Multiplicative (ZMod 2 × ZMod (n.totient / 2)))) :
    ∃ h : ℤ, ∃ hspr : IsSemiPrimitiveRootMod h n, -1 ∉ Subgroup.zpowers hspr.unit ∧
      ∀ u : (ZMod n)ˣ, ∃ i < n.totient / 2,
        (u : ZMod n) = (h : ZMod n) ^ i ∨ (u : ZMod n) = -((h : ZMod n) ^ i) := by
  obtain ⟨u₀, hu₀, hneg⟩ := exists_isSemiPrimitiveRoot_and_notMem_zpowers_of_mulEquiv hiso
  have : NeZero n := ⟨hu₀.ne_zero⟩
  set h : ℤ := ((u₀ : ZMod n).val : ℤ)
  have hcoe : (u₀ : ZMod n) = (h : ZMod n) := by
    simp [h]
  have hspr : IsSemiPrimitiveRootMod h n :=
    (isSemiPrimitiveRootMod_iff_of_coe_eq hcoe).mpr hu₀
  have hunit_eq : hspr.unit = u₀ := Units.ext (hspr.coe_unit.trans hcoe.symm)
  refine ⟨h, hspr, hunit_eq ▸ hneg, fun u ↦ ?_⟩
  obtain ⟨i, hi, rfl | rfl⟩ := hu₀.exists_pow_eq_or_neg_eq hneg u
  · exact ⟨i, hi, Or.inl (by rw [Units.val_pow_eq_pow_val, hcoe])⟩
  · exact ⟨i, hi, Or.inr (by rw [Units.val_neg, Units.val_pow_eq_pow_val, hcoe])⟩

private lemma totient_two_pow_div_two_eq {k : ℕ} (hk : 3 ≤ k) :
    (2 ^ k).totient / 2 = 2 ^ (k - 2) := by
  rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
  obtain ⟨e, rfl⟩ : ∃ e, k = e + 3 := ⟨k - 3, by omega⟩
  simp [pow_succ']

/-- Unit-group signed power enumeration for `3 ≤ k`: for any semi-primitive root
`h : (ZMod (2 ^ k))ˣ` with `h ≠ -1`, `(ZMod (2 ^ k))ˣ` is the union of
`{h ^ i : i < 2 ^ (k - 2)}` and `{-(h ^ i) : i < 2 ^ (k - 2)}`. -/
theorem units_two_pow_eq_image_pm_pow {k : ℕ} (hk : 3 ≤ k) {h : (ZMod (2 ^ k))ˣ}
    (hh : IsSemiPrimitiveRoot h) (hne : h ≠ -1) :
    (Finset.univ : Finset (ZMod (2 ^ k))ˣ) =
      (Finset.range (2 ^ (k - 2))).image (fun i ↦ h ^ i) ∪
      (Finset.range (2 ^ (k - 2))).image (fun i ↦ -(h ^ i)) := by
  have hneg : -1 ∉ Subgroup.zpowers h :=
    (hh.neg_one_notMem_zpowers_iff_ne_neg_one hk).mpr hne
  simpa [totient_two_pow_div_two_eq hk] using hh.univ_eq_image_pm_pow hneg

/-- Odd-residue signed power enumeration for `3 ≤ k`: for any integer semi-primitive root `h`
modulo `2 ^ k` with `(h : ZMod (2 ^ k)) ≠ -1`, the odd integers in `{0, …, 2 ^ k - 1}` coincide
with `{|h^i|_{2^k}, |-h^i|_{2^k} : 0 ≤ i < 2 ^ (k - 2)}`. -/
theorem odd_residues_eq_image_pm_pow {k : ℕ} (hk : 3 ≤ k) {h : ℤ}
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1) :
    {r ∈ Finset.range (2 ^ k) | Odd r} =
      (Finset.range (2 ^ (k - 2))).image (fun i ↦ modTwoPow k (h ^ i)) ∪
      (Finset.range (2 ^ (k - 2))).image (fun i ↦ modTwoPow k (-(h ^ i))) := by
  have hh_odd : Odd h := odd_of_isSemiPrimitiveRootMod_two_pow (by omega) hspr
  ext r
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨hr_lt, hr_odd⟩
    have hr_int_odd : Odd (r : ℤ) := (Int.odd_natCast r).mpr hr_odd
    have hdlg_lt : dlg h k r < 2 ^ (k - 2) := dlg_lt hk hspr hne r
    have hr_mod : modTwoPow k r = r := modTwoPow_of_lt hr_lt
    rcases modTwoPow_eq_pow_dlg_or_neg hk hspr hne hr_int_odd with hpos | hneg
    · exact Or.inl ⟨dlg h k r, hdlg_lt, (hpos.symm.trans hr_mod)⟩
    · exact Or.inr ⟨dlg h k r, hdlg_lt, (hneg.symm.trans hr_mod)⟩
  · rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩)
    · exact ⟨modTwoPow_lt k (h ^ i), (odd_modTwoPow_iff (by omega) (h ^ i)).mpr (Odd.pow hh_odd)⟩
    · exact ⟨modTwoPow_lt k (-(h ^ i)),
        (odd_modTwoPow_iff (by omega) (-(h ^ i))).mpr (Odd.pow hh_odd).neg⟩

/-- Unconditional unit-group signed power enumeration when `3 < k`: for any semi-primitive root
`h : (ZMod (2 ^ k))ˣ`, `(ZMod (2 ^ k))ˣ` equals `{± h ^ i : i < 2 ^ (k - 2)}`. -/
theorem units_two_pow_eq_image_pm_pow_of_three_lt {k : ℕ} (hk : 3 < k) {h : (ZMod (2 ^ k))ˣ}
    (hh : IsSemiPrimitiveRoot h) :
    (Finset.univ : Finset (ZMod (2 ^ k))ˣ) =
      (Finset.range (2 ^ (k - 2))).image (fun i ↦ h ^ i) ∪
      (Finset.range (2 ^ (k - 2))).image (fun i ↦ -(h ^ i)) :=
  units_two_pow_eq_image_pm_pow (by omega) hh (hh.ne_neg_one_of_three_lt hk)

/-- Unconditional odd-residue signed power enumeration when `3 < k`: for any integer semi-primitive
root `h` modulo `2 ^ k`, the odd residues modulo `2 ^ k` equal `{|± h^i|_{2^k} : i < 2 ^ (k - 2)}`.
-/
theorem odd_residues_eq_image_pm_pow_of_three_lt {k : ℕ} (hk : 3 < k) {h : ℤ}
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) :
    {r ∈ Finset.range (2 ^ k) | Odd r} =
      (Finset.range (2 ^ (k - 2))).image (fun i ↦ modTwoPow k (h ^ i)) ∪
      (Finset.range (2 ^ (k - 2))).image (fun i ↦ modTwoPow k (-(h ^ i))) :=
  odd_residues_eq_image_pm_pow (by omega) hspr (intCast_ne_neg_one_of_three_lt hk hspr)

/-- Signed power enumeration of `(ZMod (2 ^ k))ˣ` in base `5` (`3 ≤ k`):
`(ZMod (2 ^ k))ˣ = {± 5 ^ i : 0 ≤ i < 2 ^ (k - 2)}`. -/
theorem units_two_pow_eq_image_pm_five_pow {k : ℕ} (hk : 3 ≤ k) :
    (Finset.univ : Finset (ZMod (2 ^ k))ˣ) =
      (Finset.range (2 ^ (k - 2))).image (fun i ↦ unitFive ^ i) ∪
      (Finset.range (2 ^ (k - 2))).image (fun i ↦ -(unitFive ^ i)) :=
  units_two_pow_eq_image_pm_pow hk (isSemiPrimitiveRoot_unitFive hk) (unitFive_ne_neg_one hk)

/-- Signed power enumeration of odd residues modulo `2 ^ k` in base `5` (`3 ≤ k`): every odd
residue in `{0, …, 2 ^ k - 1}` is `|± 5 ^ i|_{2^k}` for `0 ≤ i < 2 ^ (k - 2)`. -/
theorem odd_residues_eq_image_pm_five_pow {k : ℕ} (hk : 3 ≤ k) :
    {r ∈ Finset.range (2 ^ k) | Odd r} =
      (Finset.range (2 ^ (k - 2))).image (fun i ↦ modTwoPow k ((5 : ℤ) ^ i)) ∪
      (Finset.range (2 ^ (k - 2))).image (fun i ↦ modTwoPow k (-((5 : ℤ) ^ i))) := by
  have hne : ((5 : ℤ) : ZMod (2 ^ k)) ≠ -1 := fun h5 ↦
    unitFive_ne_neg_one hk (Units.ext (by simpa using h5))
  exact odd_residues_eq_image_pm_pow hk (isSemiPrimitiveRootMod_five hk) hne

/-- Signed power enumeration of `(ZMod (2 ^ k))ˣ` in base `3` (`3 ≤ k`):
`(ZMod (2 ^ k))ˣ = {± 3 ^ i : 0 ≤ i < 2 ^ (k - 2)}`. -/
theorem units_two_pow_eq_image_pm_three_pow {k : ℕ} (hk : 3 ≤ k) :
    (Finset.univ : Finset (ZMod (2 ^ k))ˣ) =
      (Finset.range (2 ^ (k - 2))).image (fun i ↦ unitThree ^ i) ∪
      (Finset.range (2 ^ (k - 2))).image (fun i ↦ -(unitThree ^ i)) :=
  units_two_pow_eq_image_pm_pow hk (isSemiPrimitiveRoot_unitThree hk) (unitThree_ne_neg_one hk)

/-- Signed power enumeration of odd residues modulo `2 ^ k` in base `3` (`3 ≤ k`): every odd
residue in `{0, …, 2 ^ k - 1}` is `|± 3 ^ i|_{2^k}` for `0 ≤ i < 2 ^ (k - 2)`. -/
theorem odd_residues_eq_image_pm_three_pow {k : ℕ} (hk : 3 ≤ k) :
    {r ∈ Finset.range (2 ^ k) | Odd r} =
      (Finset.range (2 ^ (k - 2))).image (fun i ↦ modTwoPow k ((3 : ℤ) ^ i)) ∪
      (Finset.range (2 ^ (k - 2))).image (fun i ↦ modTwoPow k (-((3 : ℤ) ^ i))) :=
  odd_residues_eq_image_pm_pow hk (isSemiPrimitiveRootMod_three hk)
    (fun h3 ↦ unitThree_ne_neg_one hk (Units.ext (by simpa using h3)))

private lemma three_intCast_ne_neg_one {k : ℕ} (hk : 3 ≤ k) :
    ((3 : ℤ) : ZMod (2 ^ k)) ≠ -1 := fun h3 ↦
  unitThree_ne_neg_one hk (Units.ext (by simpa using h3))

/-- Odd-power bases of `3` modulo `2 ^ k` (`3 ≤ k`): any integer `β` congruent modulo `2 ^ k` to
`± 3 ^ (2 * i + 1)` (`i : ℕ`) is a semi-primitive root modulo `2 ^ k` distinct from `-1` and
generates the full set of odd residues modulo `2 ^ k`. -/
theorem isSemiPrimitiveRootMod_of_pm_three_odd_pow {k i : ℕ} {β : ℤ} (hk : 3 ≤ k)
    (hβ : modTwoPow k β = modTwoPow k ((3 : ℤ) ^ (2 * i + 1)) ∨
          modTwoPow k β = modTwoPow k (-((3 : ℤ) ^ (2 * i + 1)))) :
    IsSemiPrimitiveRootMod β (2 ^ k) ∧ (β : ZMod (2 ^ k)) ≠ -1 ∧
      {r ∈ Finset.range (2 ^ k) | Odd r} =
        (Finset.range (2 ^ (k - 2))).image (fun j ↦ modTwoPow k (β ^ j)) ∪
        (Finset.range (2 ^ (k - 2))).image (fun j ↦ modTwoPow k (-(β ^ j))) := by
  have hβ_odd : Odd β := by
    have hk1 : 1 ≤ k := by omega
    rw [← odd_modTwoPow_iff hk1 β]
    rcases hβ with hpos | hneg
    · rw [hpos, odd_modTwoPow_iff hk1]; exact Odd.pow (by decide)
    · rw [hneg, odd_modTwoPow_iff hk1]; exact (Odd.pow (by decide)).neg
  have hcopβ : IsCoprime β ((2 ^ k : ℕ) : ℤ) := isCoprime_two_pow_of_odd_int k hβ_odd
  set uβ : (ZMod (2 ^ k))ˣ := unitOfIsCoprime β hcopβ
  have h3pow_one : (unitThree (n := k)) ^ (2 ^ (k - 2)) = 1 := by
    rw [← orderOf_unitThree hk, pow_orderOf_eq_one]
  set m := (2 * i + 1) % 2 ^ (k - 2)
  have hm_lt : m < 2 ^ (k - 2) := Nat.mod_lt _ (Nat.two_pow_pos (k - 2))
  have hm_odd : Odd m := by
    rw [Nat.odd_iff, Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))]; omega
  have huβ_eq : uβ = unitThree ^ m ∨ uβ = -(unitThree ^ m) := by
    have hpow_eq : (unitThree (n := k)) ^ (2 * i + 1) = (unitThree (n := k)) ^ m := by
      simpa [m] using (pow_eq_pow_mod (2 * i + 1) h3pow_one)
    rcases hβ with hpos | hneg
    · left; apply Units.ext
      have hz := (modTwoPow_eq_iff_zmod_eq k β ((3 : ℤ) ^ (2 * i + 1))).mp hpos
      have hpval := congrArg Units.val hpow_eq
      simp only [Units.val_pow_eq_pow_val, coe_unitThree] at hpval
      rw [coe_unitOfIsCoprime, hz]; simpa using hpval
    · right; apply Units.ext
      have hz := (modTwoPow_eq_iff_zmod_eq k β (-((3 : ℤ) ^ (2 * i + 1)))).mp hneg
      have hpval := congrArg Units.val hpow_eq
      simp only [Units.val_pow_eq_pow_val, coe_unitThree] at hpval
      rw [coe_unitOfIsCoprime, hz, Units.val_neg, Units.val_pow_eq_pow_val, coe_unitThree]
      simpa using congrArg Neg.neg hpval
  obtain ⟨hspr_u, hne_u⟩ :=
    (isSemiPrimitiveRoot_and_ne_neg_one_iff_exists_odd_pow_unitThree hk uβ).mpr
      ⟨m, hm_lt, hm_odd, huβ_eq⟩
  have hspr_β : IsSemiPrimitiveRootMod β (2 ^ k) :=
    (isSemiPrimitiveRootMod_iff_of_coe_eq (coe_unitOfIsCoprime β hcopβ)).mpr hspr_u
  have hne_β : (β : ZMod (2 ^ k)) ≠ -1 := fun hneg1 ↦
    hne_u (Units.ext (by rw [coe_unitOfIsCoprime, hneg1, Units.val_neg, Units.val_one]))
  exact ⟨hspr_β, hne_β, odd_residues_eq_image_pm_pow hk hspr_β hne_β⟩

/-- Full characterization of semi-primitive roots modulo `2 ^ k` distinct from `-1` (`3 ≤ k`,
`main.tex:130`): `IsSemiPrimitiveRootMod β (2 ^ k) ∧ (β : ZMod (2 ^ k)) ≠ -1` holds if and only
if `|β|_{2^k} = |± 3 ^ (2 * i + 1)|_{2^k}` for some `i < 2 ^ (k - 2)`. -/
theorem isSemiPrimitiveRootMod_iff_exists_pm_three_odd_pow {k : ℕ} (hk : 3 ≤ k) (β : ℤ) :
    IsSemiPrimitiveRootMod β (2 ^ k) ∧ (β : ZMod (2 ^ k)) ≠ -1 ↔
      ∃ i < 2 ^ (k - 2),
        modTwoPow k β = modTwoPow k ((3 : ℤ) ^ (2 * i + 1)) ∨
        modTwoPow k β = modTwoPow k (-((3 : ℤ) ^ (2 * i + 1))) := by
  constructor
  · rintro ⟨hspr, hne⟩
    have hunit : IsSemiPrimitiveRoot hspr.unit ∧ hspr.unit ≠ -1 :=
      ⟨hspr.isSemiPrimitiveRoot_unit, IsSemiPrimitiveRootMod.unit_ne_neg_one hspr hne⟩
    obtain ⟨j, hj_lt, hj_odd, hj_eq⟩ :=
      (isSemiPrimitiveRoot_and_ne_neg_one_iff_exists_odd_pow_unitThree hk hspr.unit).mp hunit
    obtain ⟨i, rfl⟩ := hj_odd
    refine ⟨i, by omega, ?_⟩
    rw [modTwoPow_eq_iff_zmod_eq, modTwoPow_eq_iff_zmod_eq]
    rcases hj_eq with hpos | hneg
    · left
      have hv := congrArg Units.val hpos
      rw [hspr.coe_unit, Units.val_pow_eq_pow_val, coe_unitThree] at hv
      push_cast
      exact hv
    · right
      have hv := congrArg Units.val hneg
      rw [hspr.coe_unit, Units.val_neg, Units.val_pow_eq_pow_val, coe_unitThree] at hv
      push_cast
      exact hv
  · rintro ⟨i, -, hβ⟩
    obtain ⟨hspr, hne, -⟩ := isSemiPrimitiveRootMod_of_pm_three_odd_pow hk hβ
    exact ⟨hspr, hne⟩

/-- For `3 ≤ k` and `β ≡ ± 3 ^ (2 * i + 1) (mod 2 ^ k)`, `(dlg 3 k β : ZMod (2 ^ (k - 2)))` equals
`2 * i + 1` and is a unit in `ZMod (2 ^ (k - 2))`. -/
theorem isUnit_dlg_three_of_pm_three_odd_pow {k i : ℕ} {β : ℤ} (hk : 3 ≤ k)
    (hβ : modTwoPow k β = modTwoPow k ((3 : ℤ) ^ (2 * i + 1)) ∨
          modTwoPow k β = modTwoPow k (-((3 : ℤ) ^ (2 * i + 1)))) :
    ((dlg 3 k β : ℕ) : ZMod (2 ^ (k - 2))) = ((2 * i + 1 : ℕ) : ZMod (2 ^ (k - 2))) ∧
      IsUnit ((dlg 3 k β : ℕ) : ZMod (2 ^ (k - 2))) := by
  set m := (2 * i + 1) % 2 ^ (k - 2)
  have hm_lt : m < 2 ^ (k - 2) := Nat.mod_lt _ (Nat.two_pow_pos (k - 2))
  have h3pow_mod : modTwoPow k ((3 : ℤ) ^ (2 * i + 1)) = modTwoPow k ((3 : ℤ) ^ m) := by
    have h3pow_one : (unitThree (n := k)) ^ (2 ^ (k - 2)) = 1 := by
      rw [← orderOf_unitThree hk, pow_orderOf_eq_one]
    have hp := congrArg Units.val (pow_eq_pow_mod (2 * i + 1) h3pow_one)
    simp only [Units.val_pow_eq_pow_val, coe_unitThree] at hp
    rw [modTwoPow_eq_iff_zmod_eq]; simpa [m] using hp
  have hdlg_m : dlg 3 k β = m := by
    rcases hβ with hpos | hneg
    · rw [dlg_congr (hpos.trans h3pow_mod)]
      exact dlg_pow_of_lt hk (isSemiPrimitiveRootMod_three hk) (three_intCast_ne_neg_one hk) hm_lt
    · have hneg_m : modTwoPow k (-((3 : ℤ) ^ (2 * i + 1))) = modTwoPow k (-((3 : ℤ) ^ m)) :=
        modTwoPow_neg_congr h3pow_mod
      rw [dlg_congr (hneg.trans hneg_m)]
      exact dlg_neg_pow_of_lt hk (isSemiPrimitiveRootMod_three hk)
        (three_intCast_ne_neg_one hk) hm_lt
  have hcast : ((dlg 3 k β : ℕ) : ZMod (2 ^ (k - 2))) = ((2 * i + 1 : ℕ) : ZMod (2 ^ (k - 2))) := by
    rw [hdlg_m]; exact natCast_mod (2 * i + 1) (2 ^ (k - 2))
  refine ⟨hcast, ?_⟩
  rw [hcast, isUnit_iff_coprime]
  exact ((Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm).pow_right (k - 2)

/-- Change-of-base formula modulo `2 ^ (k - 2)` from base `3` to an odd-power base `β` (`3 ≤ k`):
for any base `β` with `|β|_{2^k} = |± 3 ^ (2 * i + 1)|_{2^k}` and any odd integer `x`,
`dlg_{(β, k)}(x) ≡ dlg_{(3, k)}(x) · (dlg_{(3, k)}(β))⁻¹ (mod 2 ^ (k - 2))`. -/
theorem dlg_cast_eq_div_dlg_three {k i : ℕ} {β x : ℤ} (hk : 3 ≤ k)
    (hβ : modTwoPow k β = modTwoPow k ((3 : ℤ) ^ (2 * i + 1)) ∨
          modTwoPow k β = modTwoPow k (-((3 : ℤ) ^ (2 * i + 1))))
    (hx : Odd x) :
    ((dlg β k x : ℕ) : ZMod (2 ^ (k - 2))) =
      ((dlg 3 k x : ℕ) : ZMod (2 ^ (k - 2))) *
        (((dlg 3 k β : ℕ) : ZMod (2 ^ (k - 2)))⁻¹) := by
  obtain ⟨hspr_β, hne_β, -⟩ := isSemiPrimitiveRootMod_of_pm_three_odd_pow hk hβ
  obtain ⟨hcast_β, hisu_β⟩ := isUnit_dlg_three_of_pm_three_odd_pow hk hβ
  set eβ := dlg β k x
  set dβ := dlg 3 k β
  have hx_β := modTwoPow_eq_pow_dlg_or_neg hk hspr_β hne_β hx
  have hβ_3 := modTwoPow_eq_pow_dlg_or_neg hk (isSemiPrimitiveRootMod_three hk)
    (three_intCast_ne_neg_one hk) (odd_of_isSemiPrimitiveRootMod_two_pow (by omega) hspr_β)
  have h3pow_one : ((3 : ZMod (2 ^ k))) ^ (2 ^ (k - 2)) = 1 := by
    have h1 : (unitThree (n := k)) ^ (2 ^ (k - 2)) = 1 := by
      rw [← orderOf_unitThree hk, pow_orderOf_eq_one]
    simpa using congrArg Units.val h1
  set prod_mod := (dβ * eβ) % 2 ^ (k - 2)
  have hprod_lt : prod_mod < 2 ^ (k - 2) := Nat.mod_lt _ (Nat.two_pow_pos (k - 2))
  have h3_prod : ((3 : ZMod (2 ^ k))) ^ (dβ * eβ) = ((3 : ZMod (2 ^ k))) ^ prod_mod :=
    pow_eq_pow_mod (dβ * eβ) h3pow_one
  have hx_3pm : modTwoPow k x = modTwoPow k ((3 : ℤ) ^ prod_mod) ∨
      modTwoPow k x = modTwoPow k (-((3 : ℤ) ^ prod_mod)) := by
    have hβ_zmod : (β : ZMod (2 ^ k)) = (3 : ZMod (2 ^ k)) ^ dβ ∨
        (β : ZMod (2 ^ k)) = -((3 : ZMod (2 ^ k)) ^ dβ) := by
      rcases hβ_3 with hp | hn
      · left; simpa using (modTwoPow_eq_iff_zmod_eq k β ((3 : ℤ) ^ dβ)).mp hp
      · right; simpa using (modTwoPow_eq_iff_zmod_eq k β (-((3 : ℤ) ^ dβ))).mp hn
    have hβ_pow_pm : ((β : ZMod (2 ^ k))) ^ eβ = (3 : ZMod (2 ^ k)) ^ prod_mod ∨
        ((β : ZMod (2 ^ k))) ^ eβ = -((3 : ZMod (2 ^ k)) ^ prod_mod) := by
      rcases hβ_zmod with hp | hn
      · left; rw [hp, ← pow_mul, h3_prod]
      · rw [hn, neg_eq_neg_one_mul, mul_pow, ← pow_mul, h3_prod]
        rcases Nat.even_or_odd eβ with hev | hodd
        · left; rw [hev.neg_one_pow, one_mul]
        · right; rw [hodd.neg_one_pow, neg_one_mul]
    simp only [modTwoPow_eq_iff_zmod_eq] at hx_β ⊢
    push_cast at hx_β ⊢
    rcases hx_β with hxp | hxn <;> rcases hβ_pow_pm with hbp | hbn
    · left; rw [hxp, hbp]
    · right; rw [hxp, hbn]
    · right; rw [hxn, hbp]
    · left; rw [hxn, hbn, neg_neg]
  have hdlg_3x : dlg 3 k x = prod_mod :=
    (dlg_eq_iff_of_odd hk (isSemiPrimitiveRootMod_three hk)
      (three_intCast_ne_neg_one hk) hx).mpr ⟨hprod_lt, hx_3pm⟩
  have hmul_eq : ((dlg 3 k x : ℕ) : ZMod (2 ^ (k - 2))) =
      ((dβ : ℕ) : ZMod (2 ^ (k - 2))) * ((eβ : ℕ) : ZMod (2 ^ (k - 2))) := by
    rw [hdlg_3x, show prod_mod = (dβ * eβ) % 2 ^ (k - 2) from rfl, natCast_mod, Nat.cast_mul]
  rw [hmul_eq, mul_comm ((dβ : ℕ) : ZMod (2 ^ (k - 2))), mul_assoc,
    mul_inv_of_unit _ hisu_β, mul_one]

/-- Change-of-base formula modulo `2 ^ (k - 2)` on the odd part `u := x / 2 ^ padicValNat 2 x` for
any `0 < x < 2 ^ k` (`3 ≤ k`, `main.tex:99, 130, 140`): factoring out `2 ^ padicValNat 2 x`,
`dlg_{(β, k)}(u) ≡ dlg_{(3, k)}(u) · (dlg_{(3, k)}(β))⁻¹ (mod 2 ^ (k - 2))`. -/
theorem dlg_cast_div_two_pow_eq_div_dlg_three_of_pos_of_lt {k i : ℕ} {β : ℤ} {x : ℕ}
    (hk : 3 ≤ k)
    (hβ : modTwoPow k β = modTwoPow k ((3 : ℤ) ^ (2 * i + 1)) ∨
          modTwoPow k β = modTwoPow k (-((3 : ℤ) ^ (2 * i + 1))))
    (hx0 : 0 < x) (hx : x < 2 ^ k) :
    ((dlg β k ((x / 2 ^ padicValNat 2 x : ℕ) : ℤ) : ℕ) : ZMod (2 ^ (k - 2))) =
      ((dlg 3 k ((x / 2 ^ padicValNat 2 x : ℕ) : ℤ) : ℕ) : ZMod (2 ^ (k - 2))) *
        (((dlg 3 k β : ℕ) : ZMod (2 ^ (k - 2)))⁻¹) := by
  obtain ⟨-, hu_odd, -, -, -⟩ :=
    exists_even_odd_isDlgTriple_of_pos_of_lt hk (isSemiPrimitiveRootMod_three hk)
      (three_intCast_ne_neg_one hk) hx0 hx
  exact dlg_cast_eq_div_dlg_three hk hβ ((Int.odd_natCast _).mpr hu_odd)

/-- Sharp change-of-base formula for the minimal discrete logarithm `dlg _ k x` across all
`0 < x < 2 ^ k` (`3 ≤ k`): with `p := padicValNat 2 x`,
`dlg_{(β, k)}(x) ≡ dlg_{(3, k)}(x) · (dlg_{(3, k)}(β))⁻¹ (mod 2 ^ (k - 2 - p))`. -/
theorem dlg_cast_eq_div_dlg_three_mod_of_pos_of_lt {k i : ℕ} {β : ℤ} {x : ℕ}
    (hk : 3 ≤ k)
    (hβ : modTwoPow k β = modTwoPow k ((3 : ℤ) ^ (2 * i + 1)) ∨
          modTwoPow k β = modTwoPow k (-((3 : ℤ) ^ (2 * i + 1))))
    (hx0 : 0 < x) (hx : x < 2 ^ k) :
    ((dlg β k x : ℕ) : ZMod (2 ^ (k - 2 - padicValNat 2 x))) =
      ((dlg 3 k x : ℕ) : ZMod (2 ^ (k - 2 - padicValNat 2 x))) *
        (((dlg 3 k β : ℕ) : ZMod (2 ^ (k - 2 - padicValNat 2 x)))⁻¹) := by
  set p := padicValNat 2 x
  set u := x / 2 ^ p
  set m := k - 2 - p
  obtain ⟨hspr_β, hne_β, -⟩ := isSemiPrimitiveRootMod_of_pm_three_odd_pow hk hβ
  obtain ⟨-, hisu_β⟩ := isUnit_dlg_three_of_pm_three_odd_pow hk hβ
  have hdiv_u :
      ((dlg β k u : ℕ) : ZMod (2 ^ (k - 2))) =
        ((dlg 3 k u : ℕ) : ZMod (2 ^ (k - 2))) *
          (((dlg 3 k β : ℕ) : ZMod (2 ^ (k - 2)))⁻¹) :=
    dlg_cast_div_two_pow_eq_div_dlg_three_of_pos_of_lt hk hβ hx0 hx
  have hmul_u :
      ((dlg β k u : ℕ) : ZMod (2 ^ (k - 2))) * ((dlg 3 k β : ℕ) : ZMod (2 ^ (k - 2))) =
        ((dlg 3 k u : ℕ) : ZMod (2 ^ (k - 2))) := by
    rw [hdiv_u, mul_assoc, inv_mul_of_unit _ hisu_β, mul_one]
  have hdvd : 2 ^ m ∣ 2 ^ (k - 2) := Nat.pow_dvd_pow 2 (Nat.sub_le (k - 2) p)
  have hmul_m := congrArg (castHom hdvd (ZMod (2 ^ m))) hmul_u
  simp only [map_mul, map_natCast] at hmul_m
  have hdlg_β : ((dlg β k x : ℕ) : ZMod (2 ^ m)) = ((dlg β k u : ℕ) : ZMod (2 ^ m)) := by
    rw [dlg_eq_dlg_div_two_pow_mod_of_pos_of_lt hk hspr_β hne_β hx0 hx, natCast_mod]
  have hdlg_3 : ((dlg 3 k x : ℕ) : ZMod (2 ^ m)) = ((dlg 3 k u : ℕ) : ZMod (2 ^ m)) := by
    rw [dlg_eq_dlg_div_two_pow_mod_of_pos_of_lt hk (isSemiPrimitiveRootMod_three hk)
      (three_intCast_ne_neg_one hk) hx0 hx, natCast_mod]
  have hisu_m : IsUnit ((dlg 3 k β : ℕ) : ZMod (2 ^ m)) := by
    simpa [map_natCast] using hisu_β.map (castHom hdvd (ZMod (2 ^ m)))
  rw [hdlg_β, hdlg_3, ← hmul_m, mul_assoc, mul_inv_of_unit _ hisu_m, mul_one]

/-- Counterexample showing that the modulo-`2 ^ (k - 2)` change-of-base formula does not extend
unmodified from odd `x` to even `0 < x < 2 ^ k` under the minimal-exponent definition `dlg`: for
`k = 4`, `i = 1`, `β = 5 ≡ -3 ^ 3 (mod 16)`, `x = 10 = 2 ^ 1 · 5`, `dlg 5 4 10 = 1`,
`dlg 3 4 10 = 1`, and `dlg 3 4 5 = 3`, so `1 ≠ 1 · 3⁻¹ = 3 (mod 4)`. -/
theorem counterexample_dlg_cast_eq_div_dlg_three_even :
    3 ≤ 4 ∧
      (modTwoPow 4 5 = modTwoPow 4 ((3 : ℤ) ^ (2 * 1 + 1)) ∨
        modTwoPow 4 5 = modTwoPow 4 (-((3 : ℤ) ^ (2 * 1 + 1)))) ∧
      0 < 10 ∧ 10 < 2 ^ 4 ∧
      ((dlg 5 4 10 : ℕ) : ZMod (2 ^ (4 - 2))) ≠
        ((dlg 3 4 10 : ℕ) : ZMod (2 ^ (4 - 2))) *
          (((dlg 3 4 5 : ℕ) : ZMod (2 ^ (4 - 2)))⁻¹) := by
  have hβ : modTwoPow 4 5 = modTwoPow 4 ((3 : ℤ) ^ (2 * 1 + 1)) ∨
      modTwoPow 4 5 = modTwoPow 4 (-((3 : ℤ) ^ (2 * 1 + 1))) := Or.inr (by decide)
  obtain ⟨hspr5, hne5, -⟩ := isSemiPrimitiveRootMod_of_pm_three_odd_pow (by decide) hβ
  have hspr3 : IsSemiPrimitiveRootMod 3 (2 ^ 4) := isSemiPrimitiveRootMod_three (by decide)
  have hne3 : ((3 : ℤ) : ZMod (2 ^ 4)) ≠ -1 := by decide
  obtain ⟨-, hu_odd, hx_eq, -, -⟩ :=
    exists_even_odd_isDlgTriple_of_pos_of_lt (by decide) hspr3 hne3
      (x := 10) (by decide) (by decide)
  have h10 : ¬ Odd 10 := by decide
  have hp0 : padicValNat 2 10 ≠ 0 := fun h0 ↦ by
    have hu_odd' : Odd (10 / 2 ^ 0) := h0 ▸ hu_odd
    simp only [pow_zero, Nat.div_one] at hu_odd'
    exact h10 hu_odd'
  have hp2 : ¬ 2 ≤ padicValNat 2 10 := fun h2 ↦ by
    have hdvd : 4 ∣ 10 := dvd_trans (pow_dvd_pow 2 h2) ⟨_, hx_eq⟩
    exact absurd hdvd (by decide)
  have hp1 : padicValNat 2 10 = 1 := by omega
  have hdlg5_5 : dlg 5 4 5 = 1 := by
    simpa using dlg_pow_of_lt (k := 4) (h := 5) (by decide) hspr5 hne5 (e := 1) (by decide)
  have hdlg3_5 : dlg 3 4 5 = 3 :=
    (dlg_eq_iff_of_odd (by decide) hspr3 hne3 (by decide : Odd (5 : ℤ))).mpr
      ⟨by decide, Or.inr (by decide)⟩
  have hdlg5_10 : dlg 5 4 10 = 1 := by
    change dlg 5 4 ((10 : ℕ) : ℤ) = 1
    rw [dlg_eq_dlg_div_two_pow_mod_of_pos_of_lt (by decide) hspr5 hne5
      (x := 10) (by decide) (by decide), hp1, show 10 / 2 ^ 1 = 5 by decide]
    norm_num [hdlg5_5]
  have hdlg3_10 : dlg 3 4 10 = 1 := by
    change dlg 3 4 ((10 : ℕ) : ℤ) = 1
    rw [dlg_eq_dlg_div_two_pow_mod_of_pos_of_lt (by decide) hspr3 hne3
      (x := 10) (by decide) (by decide), hp1, show 10 / 2 ^ 1 = 5 by decide]
    norm_num [hdlg3_5]
  have hisu3 : IsUnit ((3 : ℕ) : ZMod (2 ^ (4 - 2))) := by
    have hisu := (isUnit_dlg_three_of_pm_three_odd_pow (by decide) hβ).2
    rwa [hdlg3_5] at hisu
  refine ⟨by decide, hβ, by decide, by decide, ?_⟩
  rw [hdlg5_10, hdlg3_10, hdlg3_5]
  intro heq
  have hmul := congrArg (· * ((3 : ℕ) : ZMod (2 ^ (4 - 2)))) heq
  rw [mul_assoc, inv_mul_of_unit _ hisu3, mul_one, ← Nat.cast_mul,
    natCast_eq_natCast_iff'] at hmul
  norm_num at hmul

end Papers.arxiv_2211_09163

end
