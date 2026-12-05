module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, "On a problem of Romanoff
   type", arXiv:2201.12783, https://arxiv.org/abs/2201.12783, DOI:
   https://doi.org/10.4064/aa220207-14-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2201_12783.QuadraticCongruence

/-!
# Complete-Residue and Short-Interval Square Congruence Bounds

Formalizes under standard Lean axioms the global $4\sqrt{m}$ complete-residue bound and the
$O(y^{2/3})$ short-interval bound for integer square congruences $z^2 \equiv a \pmod{m}$ from
Section 2 of Yuchen Ding, *On a problem of Romanoff type* (`arXiv:2201.12783v1`,
`main.tex`).

Combining the Chinese remainder factorization `sqModRootCount_eq_prod_primeFactors` with the
prime-power quadratic evaluation in `Papers.arxiv_2201_12783.QuadraticCongruence` yields
`sqModRootCount a m < 4 * Real.sqrt m` for every modulus $m \ge 1$ and integer $a$ (together with
`not_sqModRootCount_le_four_mul_sqrt_zero` showing why $m \ge 1$ is required), complete-block
interval bounds on $\{1, \dots, N\}$ and $\{0, \dots, N\}$, and the short-interval bound
`shortSqCongrCount y m a ≤ 4 * y ^ ((2 : ℝ) / 3)` for $2 \le y \le m$.

## Main declarations

- `sqModRootCount_lt_four_mul_sqrt`, `sqModRootCount_le_four_mul_sqrt`,
  `not_sqModRootCount_le_four_mul_sqrt_zero`: strict and non-strict $4\sqrt{m}$ bounds on
  `sqModRootCount a m` for $m \ge 1$, and $m = 0$ boundary witness.
- `card_Icc_sq_modEq_le`, `card_Iic_sq_modEq_le`: complete-block interval bounds for
  $z^2 \equiv a \pmod{m}$ on $\{1, \dots, N\}$ and $\{0, \dots, N\}$.
- `shortSqCongrCount`, `shortSqCongrCount_def`, `shortSqCongrCount_of_lt_one`,
  `shortSqCongrCount_eq_ncard`: solution count $N(y, m; a)$ for $1 \le z \le y$ and
  $z^2 \equiv a \pmod{m}$.
- `shortSqCongrCount_le_four_mul_rpow`, `exists_shortSqCongrCount_le`,
  `card_Iic_floor_sq_modEq_le_five_mul_rpow`: explicit $4 y^{2/3}$ and $5 y^{2/3}$ short-interval
  square congruence bounds for $2 \le y \le m$.

## Source correspondence

Supports `main.tex` (`arXiv:2201.12783v1`, Section 2):
- Proposition 2.1 (, lines 130–133, 164–170) and Section 3:
  `sqModRootCount_lt_four_mul_sqrt`, `sqModRootCount_le_four_mul_sqrt`,
  `not_sqModRootCount_le_four_mul_sqrt_zero`, `card_Icc_sq_modEq_le`, `card_Iic_sq_modEq_le`.
- Proposition 2.2 (, lines 173–189): `shortSqCongrCount`, `shortSqCongrCount_def`,
  `shortSqCongrCount_of_lt_one`, `shortSqCongrCount_eq_ncard`,
  `shortSqCongrCount_le_four_mul_rpow`, `exists_shortSqCongrCount_le`,
  `card_Iic_floor_sq_modEq_le_five_mul_rpow`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2201_12783

/-! ### Global `4 √m` bound and complete-block interval corollaries -/

private lemma sqModRootCount_prime_pow_sq_bounds {p : ℕ} (hp : p.Prime) (a : ℤ) (e : ℕ) :
    sqModRootCount a (p ^ e) ^ 2 < 4 * p ^ e ∧
      (5 ≤ p → sqModRootCount a (p ^ e) ^ 2 ≤ p ^ e) := by
  have hp1 : ¬ (p : ℤ) ∣ 1 := fun h ↦ hp.not_dvd_one (by exact_mod_cast h)
  rw [sqModRootCount_eq_quadModRootCount]
  set Δ := (0 : ℤ) ^ 2 - 4 * 1 * (-a)
  have hsmall (h_eq : quadModRootCount 1 0 (-a) (p ^ e) = p ^ (e / 2)) :
      quadModRootCount 1 0 (-a) (p ^ e) ^ 2 < 4 * p ^ e ∧
        (5 ≤ p → quadModRootCount 1 0 (-a) (p ^ e) ^ 2 ≤ p ^ e) := by
    rw [h_eq, ← pow_mul']
    have hle : p ^ (2 * (e / 2)) ≤ p ^ e := Nat.pow_le_pow_right hp.pos (by omega)
    have hpos : 0 < p ^ e := pow_pos hp.pos e
    exact ⟨by omega, fun _ ↦ hle⟩
  rcases eq_or_ne Δ 0 with hΔ0 | hΔ
  · exact hsmall (quadModRootCount_of_discr_eq_zero hp hp1 hΔ0)
  · have h := quadModRootCount_prime_pow_of_discr_ne_zero (e := e) hp hp1 hΔ
    dsimp only at h
    change quadModRootCount 1 0 (-a) (p ^ e) =
      if e ≤ 2 * quadDiscrLevel p Δ then p ^ (e / 2)
      else if TauCeti.kroneckerSym (Δ / (p : ℤ) ^ (2 * quadDiscrLevel p Δ)) p = 1 then
        2 * p ^ quadDiscrLevel p Δ
      else if TauCeti.kroneckerSym (Δ / (p : ℤ) ^ (2 * quadDiscrLevel p Δ)) p = -1 then 0
      else if e = 2 * quadDiscrLevel p Δ + 1 then p ^ quadDiscrLevel p Δ else 0 at h
    set ℓ := quadDiscrLevel p Δ
    by_cases he : e ≤ 2 * ℓ
    · exact hsmall (quadModRootCount_of_le_two_mul hp hp1 hΔ he)
    · have hle_two : quadModRootCount 1 0 (-a) (p ^ e) ≤ 2 * p ^ ℓ := by
        rw [h, ite_eq_right_iff.mpr fun hc ↦ absurd hc he]
        split_ifs <;> omega
      have hsq_le : quadModRootCount 1 0 (-a) (p ^ e) ^ 2 ≤ 4 * p ^ (2 * ℓ) :=
        (Nat.pow_le_pow_left hle_two 2).trans_eq (by rw [mul_pow, ← pow_mul']; ring)
      have hlt_pow : p ^ (2 * ℓ) < p ^ e := Nat.pow_lt_pow_right hp.one_lt (by omega)
      refine ⟨by omega, fun hp5 ↦ hsq_le.trans ?_⟩
      calc 4 * p ^ (2 * ℓ) ≤ p * p ^ (2 * ℓ) := Nat.mul_le_mul_right _ (by omega)
        _ = p ^ (2 * ℓ + 1) := (pow_succ' p (2 * ℓ)).symm
        _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos (by omega)

/-- For every positive integer `m` and integer `a`, the number of solutions in `ZMod m` to
`z ^ 2 = a` is strictly less than `4 * √m`. -/
theorem sqModRootCount_lt_four_mul_sqrt {m : ℕ} (hm : 1 ≤ m) (a : ℤ) :
    (sqModRootCount a m : ℝ) < 4 * Real.sqrt m := by
  set S : Finset ℕ := insert 2 (insert 3 m.primeFactors)
  have hsub : m.primeFactors ⊆ S :=
    (Finset.subset_insert 3 m.primeFactors).trans (Finset.subset_insert 2 _)
  have hcnt_prod : sqModRootCount a m = ∏ p ∈ S, sqModRootCount a (p ^ m.factorization p) := by
    rw [sqModRootCount_eq_prod_primeFactors hm a]
    refine Finset.prod_subset hsub fun p _ hp_not ↦ ?_
    have h0 : m.factorization p = 0 := by
      rwa [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp_not
    rw [h0, pow_zero, sqModRootCount_one]
  have hm_prod : m = ∏ p ∈ S, p ^ m.factorization p := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization (Nat.ne_of_gt hm)]
    refine Finset.prod_subset hsub fun p _ hp_not ↦ ?_
    have h0 : m.factorization p = 0 := by
      rwa [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp_not
    rw [h0, pow_zero]
  set T : Finset ℕ := (m.primeFactors.erase 3).erase 2
  have hS_eq : S = insert 2 (insert 3 T) := by
    ext p; simp only [S, T, Finset.mem_insert, Finset.mem_erase]; tauto
  have h2_not : 2 ∉ insert 3 T := by simp [T]
  have h3_not : 3 ∉ T := by simp [T]
  have h2_lt := (sqModRootCount_prime_pow_sq_bounds Nat.prime_two a (m.factorization 2)).1
  have h3_lt := (sqModRootCount_prime_pow_sq_bounds Nat.prime_three a (m.factorization 3)).1
  have hT_le : (∏ p ∈ T, sqModRootCount a (p ^ m.factorization p) ^ 2) ≤
      ∏ p ∈ T, p ^ m.factorization p := by
    refine Finset.prod_le_prod fun p hpT ↦ ?_
    have hp2 : p ≠ 2 := (Finset.mem_erase.mp hpT).1
    have hp3 : p ≠ 3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hpT).2).1
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp
      (Finset.mem_erase.mp hpT).2).2
    have hp5 : 5 ≤ p := by
      have := hpp.two_le
      by_contra hlt5
      exact (by decide : ¬ Nat.Prime 4) ((by omega : p = 4) ▸ hpp)
    exact (sqModRootCount_prime_pow_sq_bounds hpp a (m.factorization p)).2 hp5
  have hT_pos : 0 < ∏ p ∈ T, p ^ m.factorization p :=
    Finset.prod_pos fun p hpT ↦ pow_pos
      (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_erase.mp hpT).2).2).pos _
  have hnat : sqModRootCount a m ^ 2 < 16 * m := by
    conv_lhs => rw [hcnt_prod, ← Finset.prod_pow, hS_eq, Finset.prod_insert h2_not,
      Finset.prod_insert h3_not]
    conv_rhs => rw [hm_prod, hS_eq, Finset.prod_insert h2_not, Finset.prod_insert h3_not]
    have h23 : sqModRootCount a (2 ^ m.factorization 2) ^ 2 *
        sqModRootCount a (3 ^ m.factorization 3) ^ 2 <
        16 * (2 ^ m.factorization 2 * 3 ^ m.factorization 3) := by nlinarith
    calc sqModRootCount a (2 ^ m.factorization 2) ^ 2 *
          (sqModRootCount a (3 ^ m.factorization 3) ^ 2 *
            ∏ p ∈ T, sqModRootCount a (p ^ m.factorization p) ^ 2)
        = (sqModRootCount a (2 ^ m.factorization 2) ^ 2 *
            sqModRootCount a (3 ^ m.factorization 3) ^ 2) *
            ∏ p ∈ T, sqModRootCount a (p ^ m.factorization p) ^ 2 := by ring
      _ ≤ (sqModRootCount a (2 ^ m.factorization 2) ^ 2 *
            sqModRootCount a (3 ^ m.factorization 3) ^ 2) *
            ∏ p ∈ T, p ^ m.factorization p := Nat.mul_le_mul_left _ hT_le
      _ < 16 * (2 ^ m.factorization 2 * 3 ^ m.factorization 3) *
            ∏ p ∈ T, p ^ m.factorization p := Nat.mul_lt_mul_of_pos_right h23 hT_pos
      _ = 16 * (2 ^ m.factorization 2 *
            (3 ^ m.factorization 3 * ∏ p ∈ T, p ^ m.factorization p)) := by ring
  have hsq : ((sqModRootCount a m : ℝ)) ^ 2 < (4 * Real.sqrt m) ^ 2 := by
    calc ((sqModRootCount a m : ℝ)) ^ 2 = ((sqModRootCount a m ^ 2 : ℕ) : ℝ) := by push_cast; ring
      _ < ((16 * m : ℕ) : ℝ) := by exact_mod_cast hnat
      _ = (4 * Real.sqrt m) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]; push_cast; ring
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

/-- For every positive integer `m` and integer `a`, the number of solutions in `ZMod m` to
`z ^ 2 = a` is at most `4 * √m`. -/
theorem sqModRootCount_le_four_mul_sqrt {m : ℕ} (hm : 1 ≤ m) (a : ℤ) :
    (sqModRootCount a m : ℝ) ≤ 4 * Real.sqrt m :=
  (sqModRootCount_lt_four_mul_sqrt hm a).le

/-- Boundary witness justifying `1 ≤ m`: at `m = 0` and `a = 0`, `ZMod 0 = ℤ` has the unique
solution `z = 0` to `z ^ 2 = 0`, so `sqModRootCount 0 0 = 1` whereas `4 * √0 = 0`. -/
theorem not_sqModRootCount_le_four_mul_sqrt_zero :
    sqModRootCount 0 0 = 1 ∧ ¬ ((sqModRootCount 0 0 : ℝ) ≤ 4 * Real.sqrt (0 : ℕ)) := by
  have h1 : sqModRootCount 0 0 = 1 := by
    rw [sqModRootCount_def, Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun ⟨z, hz⟩ ⟨w, hw⟩ ↦ Subtype.ext ?_⟩, ⟨⟨0, by simp⟩⟩⟩
    exact (by simpa using hz : z = 0).trans (by simpa using hw : w = 0).symm
  exact ⟨h1, by rw [h1]; simp⟩

private lemma card_filter_sq_modEq_le_mul_sqModRootCount {m : ℕ} (hm : 1 ≤ m) (a : ℤ)
    (S : Finset ℕ) (B : ℕ) (hB : ∀ z ∈ S, z / m ≤ B) :
    (S.filter fun z : ℕ ↦ (z : ℤ) ^ 2 ≡ a [ZMOD m]).card ≤ (B + 1) * sqModRootCount a m := by
  have hm0 : NeZero m := ⟨Nat.ne_of_gt hm⟩
  rw [sqModRootCount_eq_card_filter, ← Finset.card_range (B + 1), ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun z : ℕ ↦ (z / m, (z : ZMod m))) ?_ ?_
  · intro z hz
    simp only [Finset.mem_coe, Finset.mem_filter] at hz
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio,
      Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Nat.lt_succ_of_le (hB z hz.1),
      by simpa using (ZMod.intCast_eq_intCast_iff ((z : ℤ) ^ 2) a m).mpr hz.2⟩
  · intro z₁ _ z₂ _ heq
    have hdiv : z₁ / m = z₂ / m := congrArg Prod.fst heq
    have hmod : z₁ % m = z₂ % m := by
      simpa [ZMod.val_natCast] using congrArg (fun p : ℕ × ZMod m ↦ p.2.val) heq
    rw [← Nat.div_add_mod z₁ m, ← Nat.div_add_mod z₂ m, hdiv, hmod]

/-- For `1 ≤ m`, the number of integers `z ∈ {1, ..., N}` satisfying `z ^ 2 ≡ a (mod m)` is at most
`(N / m + 1) * 4 * √m`. -/
theorem card_Icc_sq_modEq_le {m : ℕ} (hm : 1 ≤ m) (a : ℤ) (N : ℕ) :
    (((Finset.Icc 1 N).filter fun z : ℕ ↦ (z : ℤ) ^ 2 ≡ a [ZMOD m]).card : ℝ) ≤
      ((N / m + 1 : ℕ) : ℝ) * 4 * Real.sqrt m := by
  have hnat := card_filter_sq_modEq_le_mul_sqModRootCount hm a (Finset.Icc 1 N) (N / m)
    fun z hz ↦ Nat.div_le_div_right (Finset.mem_Icc.mp hz).2
  calc (((Finset.Icc 1 N).filter fun z : ℕ ↦ (z : ℤ) ^ 2 ≡ a [ZMOD m]).card : ℝ)
      ≤ ((N / m + 1 : ℕ) : ℝ) * (sqModRootCount a m : ℝ) := by exact_mod_cast hnat
    _ ≤ ((N / m + 1 : ℕ) : ℝ) * (4 * Real.sqrt m) :=
        mul_le_mul_of_nonneg_left (sqModRootCount_le_four_mul_sqrt hm a) (Nat.cast_nonneg _)
    _ = ((N / m + 1 : ℕ) : ℝ) * 4 * Real.sqrt m := by ring

/-- For `1 ≤ m`, the number of integers `z ∈ {0, ..., N}` satisfying `z ^ 2 ≡ a (mod m)` is at most
`((N + 1) / m + 1) * 4 * √m`. -/
theorem card_Iic_sq_modEq_le {m : ℕ} (hm : 1 ≤ m) (a : ℤ) (N : ℕ) :
    (((Finset.Iic N).filter fun z : ℕ ↦ (z : ℤ) ^ 2 ≡ a [ZMOD m]).card : ℝ) ≤
      (((N + 1) / m + 1 : ℕ) : ℝ) * 4 * Real.sqrt m := by
  have hnat := card_filter_sq_modEq_le_mul_sqModRootCount hm a (Finset.Iic N) ((N + 1) / m)
    fun z hz ↦ Nat.div_le_div_right ((Finset.mem_Iic.mp hz).trans (Nat.le_succ N))
  calc (((Finset.Iic N).filter fun z : ℕ ↦ (z : ℤ) ^ 2 ≡ a [ZMOD m]).card : ℝ)
      ≤ (((N + 1) / m + 1 : ℕ) : ℝ) * (sqModRootCount a m : ℝ) := by exact_mod_cast hnat
    _ ≤ (((N + 1) / m + 1 : ℕ) : ℝ) * (4 * Real.sqrt m) :=
        mul_le_mul_of_nonneg_left (sqModRootCount_le_four_mul_sqrt hm a) (Nat.cast_nonneg _)
    _ = (((N + 1) / m + 1 : ℕ) : ℝ) * 4 * Real.sqrt m := by ring

/-! ### Short-interval `O(y ^ (2 / 3))` bound for square congruences -/

/-- The number of positive integers `1 ≤ z ≤ y` satisfying `z ^ 2 ≡ a (mod m)`. -/
noncomputable def shortSqCongrCount (y : ℝ) (m a : ℤ) : ℕ :=
  ((Finset.Icc 1 ⌊y⌋₊).filter fun z : ℕ ↦ (z : ℤ) ^ 2 ≡ a [ZMOD m]).card

/-- Definitional unfolding of `shortSqCongrCount`. -/
theorem shortSqCongrCount_def (y : ℝ) (m a : ℤ) :
    shortSqCongrCount y m a =
      ((Finset.Icc 1 ⌊y⌋₊).filter fun z : ℕ ↦ (z : ℤ) ^ 2 ≡ a [ZMOD m]).card := by rfl

/-- When `y < 1`, there are no positive integers `1 ≤ z ≤ y`, so `shortSqCongrCount y m a = 0`. -/
@[simp, grind =]
theorem shortSqCongrCount_of_lt_one {y : ℝ} (hy : y < 1) (m a : ℤ) :
    shortSqCongrCount y m a = 0 := by
  rw [shortSqCongrCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro z hz
  have hlt : ⌊y⌋₊ < 1 := by
    rcases le_or_gt 0 y with hy0 | hy_neg
    · exact (Nat.floor_lt hy0).mpr (by exact_mod_cast hy)
    · simp [Nat.floor_of_nonpos hy_neg.le]
  have hz_mem := Finset.mem_Icc.mp hz
  omega

/-- `shortSqCongrCount y m a` agrees with the `Set.ncard` of integer solutions `z : ℤ` satisfying
`1 ≤ z ≤ y` and `z ^ 2 ≡ a (mod m)`. -/
theorem shortSqCongrCount_eq_ncard (y : ℝ) (m a : ℤ) :
    shortSqCongrCount y m a =
      {z : ℤ | 1 ≤ z ∧ (z : ℝ) ≤ y ∧ z ^ 2 ≡ a [ZMOD m]}.ncard := by
  set F := (Finset.Icc 1 ⌊y⌋₊).filter fun z : ℕ ↦ (z : ℤ) ^ 2 ≡ a [ZMOD m]
  have himg : (Nat.cast '' (F : Set ℕ) : Set ℤ) =
      {z : ℤ | 1 ≤ z ∧ (z : ℝ) ≤ y ∧ z ^ 2 ≡ a [ZMOD m]} := by
    ext z
    simp only [Set.mem_image, Finset.mem_coe, F, Finset.mem_filter, Finset.mem_Icc,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, ⟨⟨hn1, hn_le⟩, hmod⟩, rfl⟩
      have hy_nn : 0 ≤ y := by
        by_contra hy_neg
        have h0 := Nat.floor_of_nonpos (le_of_not_ge hy_neg)
        omega
      exact ⟨by exact_mod_cast hn1,
        by exact_mod_cast (Nat.cast_le.mpr hn_le).trans (Nat.floor_le hy_nn), hmod⟩
    · rintro ⟨hz1, hzy, hmod⟩
      have hz0 : 0 ≤ z := by omega
      have hznat : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz0
      have hzreal : (z.toNat : ℝ) = (z : ℝ) := by rw [← Int.cast_natCast, hznat]
      exact ⟨z.toNat, ⟨⟨by omega, Nat.le_floor (hzreal.trans_le hzy)⟩, hznat.symm ▸ hmod⟩, hznat⟩
  rw [← himg, Set.ncard_image_of_injective _ Nat.cast_injective, Set.ncard_coe_finset]; rfl

/-- For integers `m, a` and real `y` with `2 ≤ y ≤ m`, the number of solutions `1 ≤ z ≤ y` to
`z ^ 2 ≡ a (mod m)` is at most `4 * y ^ (2 / 3)`. -/
theorem shortSqCongrCount_le_four_mul_rpow {m a : ℤ} {y : ℝ} (hy : 2 ≤ y) (hym : y ≤ m) :
    (shortSqCongrCount y m a : ℝ) ≤ 4 * y ^ ((2 : ℝ) / 3) := by
  have hy0 : 0 < y := by linarith
  have hm_int : (2 : ℤ) ≤ m := by exact_mod_cast hy.trans hym
  set M : ℕ := m.toNat
  have hM_eq : (M : ℤ) = m := Int.toNat_of_nonneg (by omega)
  have hM_real : (M : ℝ) = (m : ℝ) := by exact_mod_cast hM_eq
  have hM1 : 1 ≤ M := by omega
  have hM0 : NeZero M := ⟨by omega⟩
  have hfloor_le_M : ⌊y⌋₊ ≤ M := Nat.floor_le_of_le (hM_real ▸ hym)
  have hfloor_real : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0.le
  set F := (Finset.Icc 1 ⌊y⌋₊).filter fun z : ℕ ↦ (z : ℤ) ^ 2 ≡ a [ZMOD m]
  rcases lt_or_ge (M : ℝ) (y ^ ((4 : ℝ) / 3)) with hM_lt | hM_ge
  · have hle_sq : F.card ≤ sqModRootCount a M := by
      rw [sqModRootCount_eq_card_filter]
      refine Finset.card_le_card_of_injOn (fun z : ℕ ↦ (z : ZMod M)) ?_ ?_
      · intro z hz
        simp only [F, Finset.mem_coe, Finset.mem_filter] at hz
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        have hmod : (z : ℤ) ^ 2 ≡ a [ZMOD M] := by rw [hM_eq]; exact hz.2
        have hcast := (ZMod.intCast_eq_intCast_iff ((z : ℤ) ^ 2) a M).mpr hmod
        push_cast at hcast
        exact hcast
      · intro z₁ hz₁ z₂ hz₂ heq
        simp only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hz₁ hz₂
        have hz₁M : z₁ ≤ M := hz₁.1.2.trans hfloor_le_M
        have hz₂M : z₂ ≤ M := hz₂.1.2.trans hfloor_le_M
        have hdvd : (M : ℤ) ∣ (z₁ : ℤ) - (z₂ : ℤ) :=
          (ZMod.intCast_eq_intCast_iff_dvd_sub (z₂ : ℤ) (z₁ : ℤ) M).mp (by simpa using heq.symm)
        have habs : ((z₁ : ℤ) - (z₂ : ℤ)).natAbs < M := by omega
        have := Int.eq_zero_of_abs_lt_dvd hdvd (by rw [Int.abs_eq_natAbs]; exact_mod_cast habs)
        omega
    have hsqrt_le : Real.sqrt (M : ℝ) ≤ y ^ ((2 : ℝ) / 3) :=
      (Real.sqrt_le_left (by positivity)).mpr (by
        have : (y ^ ((2 : ℝ) / 3)) ^ 2 = y ^ ((4 : ℝ) / 3) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; norm_num
        linarith)
    calc (shortSqCongrCount y m a : ℝ) ≤ (sqModRootCount a M : ℝ) := Nat.cast_le.mpr hle_sq
      _ ≤ 4 * Real.sqrt (M : ℝ) := sqModRootCount_le_four_mul_sqrt hM1 a
      _ ≤ 4 * y ^ ((2 : ℝ) / 3) := by linarith
  · have hle_div : F.card ≤ ⌊y⌋₊ ^ 2 / M + 1 := by
      rw [← Finset.card_range (⌊y⌋₊ ^ 2 / M + 1)]
      refine Finset.card_le_card_of_injOn (fun z : ℕ ↦ z ^ 2 / M) ?_ ?_
      · intro z hz
        simp only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hz
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.pow_le_pow_left hz.1.2 2))))
      · intro z₁ hz₁ z₂ hz₂ hdiv
        dsimp only at hdiv
        simp only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hz₁ hz₂
        have hmod : z₁ ^ 2 % M = z₂ ^ 2 % M :=
          Int.natCast_modEq_iff.mp (by simpa [hM_eq] using hz₁.2.trans hz₂.2.symm)
        have hsq_eq : z₁ ^ 2 = z₂ ^ 2 := by
          rw [← Nat.div_add_mod (z₁ ^ 2) M, ← Nat.div_add_mod (z₂ ^ 2) M, hdiv, hmod]
        nlinarith
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hquot_le : ((⌊y⌋₊ ^ 2 / M : ℕ) : ℝ) ≤ y ^ ((2 : ℝ) / 3) := by
      calc ((⌊y⌋₊ ^ 2 / M : ℕ) : ℝ) ≤ ((⌊y⌋₊ ^ 2 : ℕ) : ℝ) / (M : ℝ) := Nat.cast_div_le
        _ ≤ y ^ 2 / (M : ℝ) := div_le_div_of_nonneg_right
            (by exact_mod_cast pow_le_pow_left₀ (Nat.cast_nonneg _) hfloor_real 2) hM_pos.le
        _ ≤ y ^ ((2 : ℝ) / 3) := (div_le_iff₀ hM_pos).mpr (by
            calc y ^ 2 = y ^ ((2 : ℝ) / 3) * y ^ ((4 : ℝ) / 3) := by
                  rw [← Real.rpow_add hy0]; norm_num
              _ ≤ y ^ ((2 : ℝ) / 3) * (M : ℝ) :=
                  mul_le_mul_of_nonneg_left hM_ge (Real.rpow_nonneg hy0.le _))
    have hone_le : (1 : ℝ) ≤ y ^ ((2 : ℝ) / 3) := by
      simpa using Real.rpow_le_rpow zero_le_one (by linarith : (1 : ℝ) ≤ y) (by norm_num)
    calc (shortSqCongrCount y m a : ℝ) ≤ ((⌊y⌋₊ ^ 2 / M + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hle_div
      _ = ((⌊y⌋₊ ^ 2 / M : ℕ) : ℝ) + 1 := by push_cast; ring
      _ ≤ 4 * y ^ ((2 : ℝ) / 3) := by linarith

/-- Uniform existential constant form of the short-interval square congruence bound: there exists
`C > 0` such that `shortSqCongrCount y m a ≤ C * y ^ (2 / 3)` whenever `2 ≤ y ≤ m`. -/
theorem exists_shortSqCongrCount_le :
    ∃ C > 0, ∀ (m a : ℤ) (y : ℝ), 2 ≤ y → y ≤ m →
      (shortSqCongrCount y m a : ℝ) ≤ C * y ^ ((2 : ℝ) / 3) :=
  ⟨4, by norm_num, fun _ _ _ hy hym ↦ shortSqCongrCount_le_four_mul_rpow hy hym⟩

/-- Including `z = 0`, for `2 ≤ y ≤ m`, the number of nonnegative integers `0 ≤ z ≤ y` satisfying
`z ^ 2 ≡ a (mod m)` is at most `5 * y ^ (2 / 3)`. -/
theorem card_Iic_floor_sq_modEq_le_five_mul_rpow {m a : ℤ} {y : ℝ} (hy : 2 ≤ y) (hym : y ≤ m) :
    (((Finset.Iic ⌊y⌋₊).filter fun z : ℕ ↦ (z : ℤ) ^ 2 ≡ a [ZMOD m]).card : ℝ) ≤
      5 * y ^ ((2 : ℝ) / 3) := by
  have hsub : ((Finset.Iic ⌊y⌋₊).filter fun z : ℕ ↦ (z : ℤ) ^ 2 ≡ a [ZMOD m]) ⊆
      insert 0 ((Finset.Icc 1 ⌊y⌋₊).filter fun z : ℕ ↦ (z : ℤ) ^ 2 ≡ a [ZMOD m]) := fun z hz ↦ by
    simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc] at hz ⊢
    exact (eq_or_ne z 0).elim .inl fun hz0 ↦ .inr ⟨⟨Nat.pos_of_ne_zero hz0, hz.1⟩, hz.2⟩
  have hcard : ((Finset.Iic ⌊y⌋₊).filter fun z : ℕ ↦ (z : ℤ) ^ 2 ≡ a [ZMOD m]).card ≤
      shortSqCongrCount y m a + 1 :=
    (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hone_le : (1 : ℝ) ≤ y ^ ((2 : ℝ) / 3) := by
    simpa using Real.rpow_le_rpow zero_le_one (by linarith : (1 : ℝ) ≤ y) (by norm_num)
  have hbound := shortSqCongrCount_le_four_mul_rpow (a := a) hy hym
  calc (((Finset.Iic ⌊y⌋₊).filter fun z : ℕ ↦ (z : ℤ) ^ 2 ≡ a [ZMOD m]).card : ℝ)
      ≤ ((shortSqCongrCount y m a : ℝ)) + 1 := by exact_mod_cast hcard
    _ ≤ 5 * y ^ ((2 : ℝ) / 3) := by linarith

end Papers.arxiv_2201_12783
