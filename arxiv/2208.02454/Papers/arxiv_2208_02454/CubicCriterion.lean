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

public import Mathlib.RingTheory.QuadraticAlgebra
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Three.Primary
public import TauCeti.NumberTheory.NumberField.QuadraticAlgebra
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import TauCeti.NumberTheory.NumberField.Cyclotomic.Three.CubicReciprocity
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Norm

/-!
# Eisenstein Cyclotomic Structure and Gauss's Criterion for $p = x^2 + 27y^2$

Realizing $\mathbb{Q}(\sqrt{-3})$ on `QuadraticAlgebra ℚ (-3) 0` with primitive cube
root of unity $\omega = \frac{-1 + \sqrt{-3}}{2}$, this module proves under standard Lean axioms
that every prime of $\mathcal{O}_{\mathbb{Q}(\sqrt{-3})}$ not dividing $3$ has a unique primary
associate, and that for a rational prime $p \equiv 1 \pmod{3}$, $p = x^2 + 27y^2$ over
$\mathbb{Z}$ holds if and only if $2$ is a cubic residue modulo $p$, if and only if every primary
Eisenstein prime $\pi \mid p$ satisfies $2 \mid \pi - 1$.

## Main declarations

* `Papers.«arxiv-2208.02454».IsCubicResidueMod`: coprime cubic residues modulo `m`.
* `Papers.«arxiv-2208.02454».eisensteinOmegaField`, `Papers.«arxiv-2208.02454».eisensteinOmega`,
  `Papers.«arxiv-2208.02454».instIsCyclotomicExtensionThree`: primitive cube root of unity
  $\omega = \frac{-1 + \sqrt{-3}}{2}$ and scoped third-cyclotomic field structure on
  `QuadraticAlgebra ℚ (-3) 0`.
* `Papers.«arxiv-2208.02454».existsUnique_associated_isPrimaryEisenstein_of_not_dvd_three`: unique
  primary associate for Eisenstein primes not dividing `3`.
* `Papers.«arxiv-2208.02454».prime_eq_sq_add_twentySeven_mul_sq_tfae`: three-way equivalence for
  primes $p \equiv 1 \pmod{3}$ between $p = x^2 + 27y^2$, `IsCubicResidueMod 2 p`, and
  `2 ∣ π - 1` for primary Eisenstein primes `π ∣ p`.

## Source correspondence

* `main.tex` (`arXiv:2208.02454v1`), Section 4 opening (line 840) and line 862 (citing
  Ireland–Rosen Prop. 9.3.5): `Papers.«arxiv-2208.02454».eisensteinOmegaField`,
  `Papers.«arxiv-2208.02454».eisensteinOmega`,
  `Papers.«arxiv-2208.02454».instIsCyclotomicExtensionThree`, and
  `Papers.«arxiv-2208.02454».existsUnique_associated_isPrimaryEisenstein_of_not_dvd_three`.
* `main.tex` (`arXiv:2208.02454v1`), Theorem 4.2 (lines 864–875, citing Ireland–Rosen Prop.
  9.6.1–2): `Papers.«arxiv-2208.02454».IsCubicResidueMod`,
  `Papers.«arxiv-2208.02454».prime_eq_sq_add_twentySeven_mul_sq_tfae`,
  `Papers.«arxiv-2208.02454».exists_sq_add_twentySeven_mul_sq_iff_isCubicResidueMod_two`,
  `Papers.«arxiv-2208.02454».isCubicResidueMod_two_iff_primary_dvd_sub_one`, and
  `Papers.«arxiv-2208.02454».exists_sq_add_twentySeven_mul_sq_iff_primary_dvd_sub_one` (with
  concrete benchmarks at $p = 31$ and $p = 7$).
-/

public section

open scoped NumberField

/-! ### Part B: Cubic residues, Eisenstein primes, and Gauss's $p = x^2 + 27y^2$ criterion -/

namespace Papers.arxiv_2208_02454

open QuadraticAlgebra

/-- An integer `a` is a cubic residue modulo `m` if `a` is coprime to `m` and congruent modulo `m`
to an integer cube `x ^ 3`. -/
def IsCubicResidueMod (a : ℤ) (m : ℕ) : Prop :=
  IsCoprime a (m : ℤ) ∧ ∃ x : ℤ, x ^ 3 ≡ a [ZMOD m]

/-- Definitional unfolding of `IsCubicResidueMod`. -/
theorem isCubicResidueMod_def (a : ℤ) (m : ℕ) :
    IsCubicResidueMod a m = (IsCoprime a (m : ℤ) ∧ ∃ x : ℤ, x ^ 3 ≡ a [ZMOD m]) := by rfl

@[grind =]
theorem isCubicResidueMod_iff {a : ℤ} {m : ℕ} :
    IsCubicResidueMod a m ↔ IsCoprime a (m : ℤ) ∧ ∃ x : ℤ, x ^ 3 ≡ a [ZMOD m] := by rfl

/-- Characterization of `IsCubicResidueMod a m` inside `ZMod m`: `(a : ZMod m)` is a unit cube
in `ZMod m`. -/
theorem isCubicResidueMod_iff_zmod {a : ℤ} {m : ℕ} :
    IsCubicResidueMod a m ↔ IsUnit (a : ZMod m) ∧ ∃ x : ZMod m, x ^ 3 = (a : ZMod m) := by
  constructor
  · rintro ⟨hcop, x, hx⟩
    have hcm : IsCoprime (a : ZMod m) (m : ZMod m) := by
      simpa using hcop.map (Int.castRingHom (ZMod m))
    rw [CharP.cast_eq_zero (ZMod m) m] at hcm
    exact ⟨isCoprime_zero_right.mp hcm, (x : ZMod m),
      by exact_mod_cast (ZMod.intCast_eq_intCast_iff _ _ m).mpr hx⟩
  · rintro ⟨hu, x, hx⟩
    rcases eq_or_ne m 0 with rfl | hm
    · change IsUnit a at hu; change (x : ℤ) ^ 3 = a at hx
      exact ⟨isCoprime_zero_right.mpr hu, x, hx ▸ Int.ModEq.refl _⟩
    · have : NeZero m := ⟨hm⟩
      obtain ⟨u, hu'⟩ := hu
      have hmEq : (((u⁻¹ : (ZMod m)ˣ) : ZMod m).val : ℤ) * a ≡ 1 [ZMOD m] :=
        (ZMod.intCast_eq_intCast_iff _ _ m).mp (by simp [← hu'])
      obtain ⟨k, hk⟩ := hmEq.symm.dvd
      exact ⟨⟨(((u⁻¹ : (ZMod m)ˣ) : ZMod m).val : ℤ), -k, by linear_combination hk⟩,
        x.val, (ZMod.intCast_eq_intCast_iff _ _ m).mp (by simpa using hx)⟩

/-- Computable decidability of `IsCubicResidueMod a m` via finite search in `ZMod m` for
`m > 0` and unit inspection in `ℤ` at `m = 0`. -/
instance instDecidableIsCubicResidueMod (a : ℤ) (m : ℕ) : Decidable (IsCubicResidueMod a m) :=
  match m with
  | 0 => decidable_of_iff (a = 1 ∨ a = -1) <| by
      rw [isCubicResidueMod_iff, Nat.cast_zero, isCoprime_zero_right, Int.isUnit_iff]
      exact ⟨fun h ↦ ⟨h, h.elim (fun h1 ↦ ⟨1, by simp [h1, Int.ModEq]⟩)
        (fun h1 ↦ ⟨-1, by subst h1; decide⟩)⟩, And.left⟩
  | k + 1 => decidable_of_iff
      (IsUnit (a : ZMod (k + 1)) ∧ ∃ x : ZMod (k + 1), x ^ 3 = (a : ZMod (k + 1)))
      isCubicResidueMod_iff_zmod.symm

/-- For an odd prime `p`, `2` is a cubic residue modulo `p` if and only if `2` is a cube in
`ZMod p`. -/
@[simp]
theorem isCubicResidueMod_two_prime_iff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    IsCubicResidueMod 2 p ↔ ∃ x : ZMod p, x ^ 3 = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have h20 : (2 : ZMod p) ≠ 0 := fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)))
  simp [isCubicResidueMod_iff_zmod, isUnit_iff_ne_zero, h20]


section EisensteinModel

/-- `-(3 : ℤ)` is not a square in `ℤ`. -/
scoped instance instFactNotIsSquareNegThreeInt : Fact (¬ IsSquare (-(3 : ℤ))) :=
  ⟨not_isSquare_of_neg (by norm_num)⟩

/-- `(-3 : ℚ)` is not a square in `ℚ`, enabling automatic `Field` and `NumberField`
synthesis on `QuadraticAlgebra ℚ (-3) 0`. -/
scoped instance instFactNotIsSquareNegThreeRat : Fact (¬ IsSquare (-3 : ℚ)) :=
  ⟨not_isSquare_of_neg (by norm_num)⟩

private abbrev EisensteinField : Type := QuadraticAlgebra ℚ (-3) 0

/-- The primitive cube root of unity $\omega = \frac{-1 + \sqrt{-3}}{2}$ in
`QuadraticAlgebra ℚ (-3) 0`. -/
def eisensteinOmegaField : QuadraticAlgebra ℚ (-3) 0 := ⟨-1 / 2, 1 / 2⟩

/-- Definitional unfolding of `eisensteinOmegaField`. -/
theorem eisensteinOmegaField_def :
    eisensteinOmegaField = (⟨-1 / 2, 1 / 2⟩ : QuadraticAlgebra ℚ (-3) 0) := by rfl

@[simp, grind =]
theorem eisensteinOmegaField_re : eisensteinOmegaField.re = -1 / 2 := by rfl

@[simp, grind =]
theorem eisensteinOmegaField_im : eisensteinOmegaField.im = 1 / 2 := by rfl

/-- `eisensteinOmegaField` is a primitive cube root of unity in
`QuadraticAlgebra ℚ (-3) 0`. -/
theorem isPrimitiveRoot_eisensteinOmegaField : IsPrimitiveRoot eisensteinOmegaField 3 := by
  rw [IsPrimitiveRoot.iff_def]
  have hc : eisensteinOmegaField ^ 3 = 1 := by ext <;> norm_num [eisensteinOmegaField, pow_succ]
  refine ⟨hc, fun l hl ↦ ?_⟩
  have hr : eisensteinOmegaField ^ (l % 3) = 1 := by
    conv at hl => lhs; rw [(Nat.div_add_mod l 3).symm, pow_add, pow_mul, hc, one_pow, one_mul]
    exact hl
  have hlt : l % 3 < 3 := Nat.mod_lt l (by decide)
  rcases (by omega : l % 3 = 0 ∨ l % 3 = 1 ∨ l % 3 = 2) with h0 | h1 | h2
  · exact Nat.dvd_of_mod_eq_zero h0
  · rw [h1, pow_one] at hr; have := congrArg QuadraticAlgebra.im hr
    norm_num [eisensteinOmegaField] at this
  · rw [h2] at hr; have := congrArg QuadraticAlgebra.im hr
    norm_num [eisensteinOmegaField, sq] at this

/-- `QuadraticAlgebra ℚ (-3) 0` is a third cyclotomic extension of `ℚ`. -/
scoped instance instIsCyclotomicExtensionThree :
    IsCyclotomicExtension {3} ℚ (QuadraticAlgebra ℚ (-3) 0) := by
  rw [IsCyclotomicExtension.iff_adjoin_eq_top]
  refine ⟨fun n hn _ ↦ hn.symm ▸ ⟨eisensteinOmegaField, isPrimitiveRoot_eisensteinOmegaField⟩, ?_⟩
  rw [eq_top_iff, ← adjoin_omega_eq_top]
  refine Algebra.adjoin_le (Set.singleton_subset_iff.mpr ?_)
  have hmem : eisensteinOmegaField ∈
      Algebra.adjoin ℚ {b : EisensteinField | ∃ n ∈ ({3} : Set ℕ), n ≠ 0 ∧ b ^ n = 1} :=
    Algebra.subset_adjoin ⟨3, rfl, by decide, isPrimitiveRoot_eisensteinOmegaField.pow_eq_one⟩
  rw [show (ω : EisensteinField) = 2 * eisensteinOmegaField + 1 by
    ext <;> norm_num [eisensteinOmegaField]]
  exact Subalgebra.add_mem _
    (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ (2 : ℚ)) hmem) (Subalgebra.one_mem _)

/-- The integral primitive cube root of unity $\omega = \frac{-1 + \sqrt{-3}}{2}$ in
`𝓞 (QuadraticAlgebra ℚ (-3) 0)`. -/
noncomputable def eisensteinOmega : 𝓞 (QuadraticAlgebra ℚ (-3) 0) :=
  isPrimitiveRoot_eisensteinOmegaField.toInteger

/-- Definitional unfolding of `eisensteinOmega`. -/
theorem eisensteinOmega_def :
    eisensteinOmega = isPrimitiveRoot_eisensteinOmegaField.toInteger := by rfl

/-- Coercion of `eisensteinOmega` to the ambient quadratic field equals `eisensteinOmegaField`. -/
@[simp]
theorem coe_eisensteinOmega :
    (eisensteinOmega : QuadraticAlgebra ℚ (-3) 0) = eisensteinOmegaField := by
  rw [eisensteinOmega]; rfl

/-- `eisensteinOmega` is a primitive cube root of unity in the ring of Eisenstein integers. -/
theorem isPrimitiveRoot_eisensteinOmega : IsPrimitiveRoot eisensteinOmega 3 :=
  isPrimitiveRoot_eisensteinOmegaField.toInteger_isPrimitiveRoot

@[simp]
theorem eisensteinOmega_pow_three : eisensteinOmega ^ 3 = 1 :=
  isPrimitiveRoot_eisensteinOmegaField.toInteger_cube_eq_one

/-- Cyclotomic relation `1 + ω + ω ^ 2 = 0` in `𝓞 (QuadraticAlgebra ℚ (-3) 0)`. -/
theorem one_add_eisensteinOmega_add_sq : 1 + eisensteinOmega + eisensteinOmega ^ 2 = 0 := by
  have h := IsCyclotomicExtension.Rat.Three.eta_sq isPrimitiveRoot_eisensteinOmegaField
  rw [IsCyclotomicExtension.Rat.Three.coe_eta] at h
  change eisensteinOmega ^ 2 = -eisensteinOmega - 1 at h
  linear_combination h

/-- Every element of `𝓞 (QuadraticAlgebra ℚ (-3) 0)` has integral coordinates
`a + b * eisensteinOmega`. -/
theorem exists_intCast_add_intCast_mul_eisensteinOmega
    (z : 𝓞 (QuadraticAlgebra ℚ (-3) 0)) :
    ∃ a b : ℤ, (a : 𝓞 (QuadraticAlgebra ℚ (-3) 0)) + b * eisensteinOmega = z :=
  isPrimitiveRoot_eisensteinOmegaField.exists_intCast_add_intCast_mul_toInteger_eq (by decide) z

/-- Norm formula `N(a + b ω) = a ^ 2 - a b + b ^ 2` in the Eisenstein integers. -/
theorem norm_intCast_add_intCast_mul_eisensteinOmega (a b : ℤ) :
    Algebra.norm ℤ ((a : 𝓞 (QuadraticAlgebra ℚ (-3) 0)) + b * eisensteinOmega) =
      a ^ 2 - a * b + b ^ 2 :=
  isPrimitiveRoot_eisensteinOmegaField.norm_intCast_add_intCast_mul_toInteger_of_three a b

@[simp]
theorem intCast_dvd_intCast_add_intCast_mul_eisensteinOmega_iff {m a b : ℤ} :
    (m : 𝓞 (QuadraticAlgebra ℚ (-3) 0)) ∣ a + b * eisensteinOmega ↔ m ∣ a ∧ m ∣ b :=
  isPrimitiveRoot_eisensteinOmegaField.intCast_dvd_intCast_add_intCast_mul_toInteger_iff (by decide)

@[simp]
theorem isPrimaryEisenstein_add_mul_eisensteinOmega_iff {a b : ℤ} :
    TauCeti.IsPrimaryEisenstein
      ((a : 𝓞 (QuadraticAlgebra ℚ (-3) 0)) + b * eisensteinOmega) ↔
      a ≡ 2 [ZMOD 3] ∧ b ≡ 0 [ZMOD 3] :=
  isPrimitiveRoot_eisensteinOmegaField.isPrimaryEisenstein_add_mul_iff

/-- Every prime element of `𝓞 (QuadraticAlgebra ℚ (-3) 0)` not dividing `3` has a
unique primary associate. -/
theorem existsUnique_associated_isPrimaryEisenstein_of_not_dvd_three
    {π : 𝓞 (QuadraticAlgebra ℚ (-3) 0)} (hπ : Prime π)
    (h3 : ¬ π ∣ (3 : 𝓞 (QuadraticAlgebra ℚ (-3) 0))) :
    ∃! ρ : 𝓞 (QuadraticAlgebra ℚ (-3) 0),
      Associated π ρ ∧ TauCeti.IsPrimaryEisenstein ρ := by
  refine hπ.existsUnique_associated_isPrimaryEisenstein fun hN ↦ h3 ?_
  have hdvd := NumberField.RingOfIntegers.dvd_natAbs_norm π; rw [hN] at hdvd; simpa using hdvd

private lemma norm_nonneg_eisenstein (z : 𝓞 EisensteinField) : 0 ≤ Algebra.norm ℤ z := by
  obtain ⟨a, b, rfl⟩ := exists_intCast_add_intCast_mul_eisensteinOmega z
  rw [norm_intCast_add_intCast_mul_eisensteinOmega]; nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]

private lemma isUnit_iff_norm_eq_one_eisenstein (z : 𝓞 EisensteinField) :
    IsUnit z ↔ Algebra.norm ℤ z = 1 := by
  refine ⟨fun hu ↦ hu.unit.norm_eq_one_of_isCyclotomicExtension_three, fun h1 ↦ ?_⟩
  have hdvd := NumberField.RingOfIntegers.dvd_natAbs_norm z
  rw [h1] at hdvd; exact isUnit_of_dvd_one (by simpa using hdvd)

private lemma norm_gt_one_of_not_isUnit_eisenstein {z : 𝓞 EisensteinField}
    (hz0 : z ≠ 0) (hzu : ¬ IsUnit z) : 1 < Algebra.norm ℤ z := by
  have := norm_nonneg_eisenstein z
  have : Algebra.norm ℤ z ≠ 0 := Algebra.norm_ne_zero_iff.mpr hz0
  have := mt (isUnit_iff_norm_eq_one_eisenstein z).mpr hzu
  omega

private lemma prime_of_norm_prime_eisenstein {z : 𝓞 EisensteinField} {p : ℕ} (hp : p.Prime)
    (hN : Algebra.norm ℤ z = p) : Prime z := by
  have := IsCyclotomicExtension.Rat.three_pid EisensteinField
  rw [← irreducible_iff_prime]
  refine ⟨fun hu ↦ hp.ne_one ?_, fun u v huv ↦ ?_⟩
  · have := (isUnit_iff_norm_eq_one_eisenstein z).mp hu; omega
  · by_contra! h
    have hmul : (p : ℤ) = Algebra.norm ℤ u * Algebra.norm ℤ v := by rw [← hN, huv, map_mul]
    have hu1 : 1 < Algebra.norm ℤ u := norm_gt_one_of_not_isUnit_eisenstein
      (fun hu0 ↦ hp.ne_zero (by rw [hu0, zero_mul] at huv; rw [huv, Algebra.norm_zero] at hN
                                exact_mod_cast hN.symm)) h.1
    have hv1 : 1 < Algebra.norm ℤ v := norm_gt_one_of_not_isUnit_eisenstein
      (fun hv0 ↦ hp.ne_zero (by rw [hv0, mul_zero] at huv; rw [huv, Algebra.norm_zero] at hN
                                exact_mod_cast hN.symm)) h.2
    rcases (Nat.prime_iff_prime_int.mp hp).irreducible.isUnit_or_isUnit hmul with hu' | hv'
    · rcases Int.isUnit_iff.mp hu' with h1 | h1 <;> omega
    · rcases Int.isUnit_iff.mp hv' with h1 | h1 <;> omega

/-- The rational prime `2` remains prime in `𝓞 (QuadraticAlgebra ℚ (-3) 0)`. -/
theorem prime_two_ringOfIntegers_neg_three :
    Prime (2 : 𝓞 (QuadraticAlgebra ℚ (-3) 0)) := by
  have := IsCyclotomicExtension.Rat.three_pid EisensteinField
  rw [← irreducible_iff_prime]
  have hN2 : Algebra.norm ℤ (2 : 𝓞 EisensteinField) = 4 := by
    simpa using norm_intCast_add_intCast_mul_eisensteinOmega 2 0
  refine ⟨fun hu ↦ by have := (isUnit_iff_norm_eq_one_eisenstein _).mp hu; omega, fun u v huv ↦ ?_⟩
  by_contra! h
  have hmul : (4 : ℤ) = Algebra.norm ℤ u * Algebra.norm ℤ v := by rw [← hN2, huv, map_mul]
  have hu1 : 1 < Algebra.norm ℤ u := norm_gt_one_of_not_isUnit_eisenstein
    (fun hu0 ↦ by rw [hu0, zero_mul] at huv; norm_num at huv) h.1
  have hv1 : 1 < Algebra.norm ℤ v := norm_gt_one_of_not_isUnit_eisenstein
    (fun hv0 ↦ by rw [hv0, mul_zero] at huv; norm_num at huv) h.2
  obtain ⟨a, b, rfl⟩ := exists_intCast_add_intCast_mul_eisensteinOmega u
  have hu2 : a ^ 2 - a * b + b ^ 2 = 2 := by
    simpa only [norm_intCast_add_intCast_mul_eisensteinOmega] using (by nlinarith :
      Algebra.norm ℤ ((a : 𝓞 EisensteinField) + b * eisensteinOmega) = 2)
  have hb1 : -1 ≤ b := by nlinarith [sq_nonneg (2 * a - b)]
  have hb2 : b ≤ 1 := by nlinarith [sq_nonneg (2 * a - b)]
  have ha1 : -2 ≤ a := by nlinarith [sq_nonneg (a - 2 * b)]
  have ha2 : a ≤ 2 := by nlinarith [sq_nonneg (a - 2 * b)]
  interval_cases b <;> interval_cases a <;> omega

private lemma not_prime_natCast_of_mod_three_eq_one {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    ¬ Prime (p : 𝓞 EisensteinField) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units p]
  have hp7 : 7 ≤ p := by by_contra! hlt; interval_cases p <;> revert hp hp3 <;> decide
  let u : (ZMod p)ˣ := g ^ ((p - 1) / 3)
  have hu3 : (u : ZMod p) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val]
    have : u ^ 3 = 1 := by
      dsimp [u]
      rw [← pow_mul, Nat.div_mul_cancel (by omega : 3 ∣ p - 1), ← hord, pow_orderOf_eq_one]
    simp [this]
  have hu1 : (u : ZMod p) ≠ 1 := fun h1 ↦ by
    have hle := Nat.le_of_dvd (by omega) (hord ▸ orderOf_dvd_of_pow_eq_one (Units.ext h1))
    omega
  have hquad : (u : ZMod p) ^ 2 + (u : ZMod p) + 1 = 0 :=
    (mul_eq_zero.mp (by linear_combination hu3 :
      ((u : ZMod p) - 1) * ((u : ZMod p) ^ 2 + (u : ZMod p) + 1) = 0)).resolve_left
      (sub_ne_zero.mpr hu1)
  set c : ℤ := ((-u : ZMod p).val : ℤ)
  have hcp : (p : ℤ) ∣ c ^ 2 - c + 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast [c]; rw [ZMod.natCast_zmod_val]
    linear_combination hquad
  intro hprime
  have hdvd_O : (p : 𝓞 EisensteinField) ∣ ((c : 𝓞 EisensteinField) + eisensteinOmega) *
      (((c - 1 : ℤ) : 𝓞 EisensteinField) + (-1 : ℤ) * eisensteinOmega) := by
    rw [← (by push_cast; linear_combination one_add_eisensteinOmega_add_sq :
      ((c ^ 2 - c + 1 : ℤ) : 𝓞 EisensteinField) = ((c : 𝓞 EisensteinField) + eisensteinOmega) *
        (((c - 1 : ℤ) : 𝓞 EisensteinField) + (-1 : ℤ) * eisensteinOmega))]
    exact_mod_cast hcp
  rcases hprime.dvd_or_dvd hdvd_O with h1 | h2
  · rw [← Int.cast_natCast p, ← one_mul eisensteinOmega, ← Int.cast_one,
      intCast_dvd_intCast_add_intCast_mul_eisensteinOmega_iff] at h1
    have := Int.le_of_dvd zero_lt_one h1.2; omega
  · rw [← Int.cast_natCast p, intCast_dvd_intCast_add_intCast_mul_eisensteinOmega_iff,
      dvd_neg] at h2
    have := Int.le_of_dvd zero_lt_one h2.2; omega

private lemma norm_eq_of_prime_dvd_natCast {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1)
    {π : 𝓞 EisensteinField} (hπ : Prime π) (hdvd : π ∣ (p : 𝓞 EisensteinField)) :
    Algebra.norm ℤ π = p := by
  obtain ⟨β, hβ⟩ := hdvd
  have hNp : Algebra.norm ℤ (p : 𝓞 EisensteinField) = (p : ℤ) ^ 2 := by
    simpa using norm_intCast_add_intCast_mul_eisensteinOmega p 0
  have hmul : (p : ℤ) ^ 2 = Algebra.norm ℤ π * Algebra.norm ℤ β := by rw [← hNp, hβ, map_mul]
  have hβu : ¬ IsUnit β := fun hu ↦
    not_prime_natCast_of_mod_three_eq_one hp hp3 (Associated.prime ⟨hu.unit, hβ.symm⟩ hπ)
  have hπ1 : 1 < Algebra.norm ℤ π := norm_gt_one_of_not_isUnit_eisenstein hπ.ne_zero hπ.not_isUnit
  have hβ1 : 1 < Algebra.norm ℤ β := norm_gt_one_of_not_isUnit_eisenstein
    (fun h0 ↦ hp.ne_zero (Nat.cast_eq_zero.mp (by rwa [h0, mul_zero] at hβ))) hβu
  have hmul_nat : p ^ 2 = (Algebra.norm ℤ π).toNat * (Algebra.norm ℤ β).toNat := by
    have : ((p ^ 2 : ℕ) : ℤ) =
        ((Algebra.norm ℤ π).toNat : ℤ) * ((Algebra.norm ℤ β).toNat : ℤ) := by
      push_cast; rwa [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
    exact_mod_cast this
  obtain ⟨k, _, hpow⟩ := (Nat.dvd_prime_pow hp).mp ⟨_, hmul_nat⟩
  have hk_ne0 : k ≠ 0 := by rintro rfl; rw [pow_zero] at hpow; omega
  have hk_ne2 : k ≠ 2 := by
    rintro rfl; rw [hpow] at hmul_nat
    have : (Algebra.norm ℤ β).toNat = 1 := by nlinarith [pow_pos hp.pos 2]
    omega
  rw [show k = 1 by omega, pow_one] at hpow; omega

/-- Every prime `p ≡ 1 (mod 3)` admits a primary Eisenstein prime divisor of norm `p`. -/
theorem exists_primary_prime_dvd_of_mod_three_eq_one {p : ℕ} (hp : p.Prime)
    (hp3 : p % 3 = 1) :
    ∃ π : 𝓞 (QuadraticAlgebra ℚ (-3) 0),
      Prime π ∧ TauCeti.IsPrimaryEisenstein π ∧
        π ∣ (p : 𝓞 (QuadraticAlgebra ℚ (-3) 0)) ∧ Algebra.norm ℤ π = p := by
  have := IsCyclotomicExtension.Rat.three_pid EisensteinField
  have hp0 : (p : 𝓞 EisensteinField) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpu : ¬ IsUnit (p : 𝓞 EisensteinField) := by
    rw [isUnit_iff_norm_eq_one_eisenstein]
    have hNp : Algebra.norm ℤ (p : 𝓞 EisensteinField) = (p : ℤ) ^ 2 := by
      simpa using norm_intCast_add_intCast_mul_eisensteinOmega p 0
    rw [hNp]; have := hp.two_le; nlinarith
  obtain ⟨π₀, hπ₀_irr, hdvd₀⟩ := WfDvdMonoid.exists_irreducible_factor hpu hp0
  have hπ₀ : Prime π₀ := irreducible_iff_prime.mp hπ₀_irr
  have hN₀ : Algebra.norm ℤ π₀ = p := norm_eq_of_prime_dvd_natCast hp hp3 hπ₀ hdvd₀
  obtain ⟨π, ⟨hassoc, hprim⟩, -⟩ := hπ₀.existsUnique_associated_isPrimaryEisenstein (by omega)
  refine ⟨π, hassoc.prime hπ₀, hprim, hassoc.symm.dvd.trans hdvd₀, ?_⟩
  obtain ⟨u, rfl⟩ := hassoc
  rw [map_mul, u.norm_eq_one_of_isCyclotomicExtension_three, mul_one, hN₀]

private lemma isCubicResidueMod_two_iff_primary_dvd_sub_one_at {p : ℕ} (hp : p.Prime)
    (hp3 : p % 3 = 1) {π : 𝓞 EisensteinField} (hπ : Prime π)
    (hprim : TauCeti.IsPrimaryEisenstein π) (hdvd : π ∣ (p : 𝓞 EisensteinField)) :
    IsCubicResidueMod 2 p ↔ (2 : 𝓞 EisensteinField) ∣ π - 1 := by
  have hp2 : p ≠ 2 := by omega
  have hp7 : 7 ≤ p := by by_contra! hlt; interval_cases p <;> revert hp hp3 <;> decide
  have hNπ : Algebra.norm ℤ π = p := norm_eq_of_prime_dvd_natCast hp hp3 hπ hdvd
  let P : Ideal (𝓞 EisensteinField) := Ideal.span {π}
  let I₂ : Ideal (𝓞 EisensteinField) := Ideal.span {((2 : ℤ) : 𝓞 EisensteinField)}
  have hP_max : P.IsMaximal :=
    ((Ideal.span_singleton_prime hπ.ne_zero).mpr hπ).isMaximal (by simpa [P] using hπ.ne_zero)
  have h2_prime : Prime ((2 : ℤ) : 𝓞 EisensteinField) := by
    simpa using prime_two_ringOfIntegers_neg_three
  have hI₂_max : I₂.IsMaximal :=
    ((Ideal.span_singleton_prime h2_prime.ne_zero).mpr h2_prime).isMaximal (by simp)
  have hrec := hprim.cubic_reciprocity_intCast hπ (A := 2) (by decide)
  rw [Ideal.powerResidueSymbolIdeal_of_isMaximal P,
    Ideal.powerResidueSymbolIdeal_of_isMaximal I₂] at hrec
  have hN2 : Algebra.norm ℤ ((2 : ℤ) : 𝓞 EisensteinField) = 4 := by
    simpa using norm_intCast_add_intCast_mul_eisensteinOmega 2 0
  have hN_I₂ : Ideal.absNorm I₂ = 4 := by rw [Ideal.absNorm_span_singleton, hN2]; rfl
  have hcop_I₂ : (Ideal.absNorm I₂).Coprime 3 := by rw [hN_I₂]; decide
  have hrhs : Ideal.powerResidueSymbol I₂ 3 (Ideal.Quotient.mk I₂ π) = 1 ↔
      (2 : 𝓞 EisensteinField) ∣ π - 1 := by
    rw [Ideal.powerResidueSymbol_eq_iff hcop_I₂ (one_pow 3), hN_I₂]
    change Ideal.Quotient.mk I₂ 1 = Ideal.Quotient.mk I₂ π ^ ((4 - 1) / 3) ↔ _
    rw [show (4 - 1) / 3 = 1 by decide, pow_one, eq_comm, Ideal.Quotient.eq,
      Ideal.mem_span_singleton]; simp
  have hN_P : Ideal.absNorm P = p := by rw [Ideal.absNorm_span_singleton, hNπ, Int.natAbs_natCast]
  have hcop_P : (Ideal.absNorm P).Coprime 3 := by
    rw [hN_P, Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]; omega
  have : Fact p.Prime := ⟨hp⟩
  have hchar_P : CharP (𝓞 EisensteinField ⧸ P) p := ⟨fun n ↦ by
    rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton]
    refine ⟨fun hπn ↦ hp.dvd_of_dvd_pow (n := 2) ?_, fun ⟨k, hk⟩ ↦ ?_⟩
    · have hm := map_dvd (Algebra.norm ℤ) hπn
      have hn2 : Algebra.norm ℤ (n : 𝓞 EisensteinField) = (n : ℤ) ^ 2 := by
        simpa using norm_intCast_add_intCast_mul_eisensteinOmega n 0
      rw [hNπ, hn2] at hm; exact_mod_cast hm
    · rw [hk, Nat.cast_mul]; exact dvd_mul_of_dvd_left hdvd _⟩
  let φ : ZMod p →+* (𝓞 EisensteinField ⧸ P) := ZMod.castHom (dvd_refl p) (𝓞 EisensteinField ⧸ P)
  have hφ_inj : Function.Injective φ := φ.injective
  have hφ2 : Ideal.Quotient.mk P ((2 : ℤ) : 𝓞 EisensteinField) = φ 2 := by
    rw [map_intCast]; exact (map_ofNat φ 2).symm
  have h20_zmod : (2 : ZMod p) ≠ 0 := fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)))
  have hlhs_pow : Ideal.powerResidueSymbol P 3
      (Ideal.Quotient.mk P ((2 : ℤ) : 𝓞 EisensteinField)) = 1 ↔
      (2 : ZMod p) ^ ((p - 1) / 3) = 1 := by
    rw [Ideal.powerResidueSymbol_eq_iff hcop_P (one_pow 3), hN_P, hφ2,
      show Ideal.Quotient.mk P (1 : 𝓞 EisensteinField) = φ 1 by rw [map_one, map_one],
      ← map_pow, hφ_inj.eq_iff, eq_comm]
  have heuler : (2 : ZMod p) ^ ((p - 1) / 3) = 1 ↔ ∃ x : ZMod p, x ^ 3 = 2 := by
    refine ⟨fun hpow ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · let u₂ : (ZMod p)ˣ := Units.mk0 2 h20_zmod
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
      have hord : orderOf g = p - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units p]
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg u₂)
      set q : ℕ := (p - 1) / 3
      have hgk : g ^ (k * (q : ℤ)) = 1 := by
        rw [zpow_mul, hk, zpow_natCast]; ext; simpa [u₂, q] using hpow
      have hdvd_k : ((p - 1 : ℕ) : ℤ) ∣ k * (q : ℤ) :=
        hord ▸ orderOf_dvd_iff_zpow_eq_one.mpr hgk
      rw [show ((p - 1 : ℕ) : ℤ) = 3 * (q : ℤ) by omega] at hdvd_k
      obtain ⟨m, rfl⟩ : (3 : ℤ) ∣ k := (Int.mul_dvd_mul_iff_right (by omega)).mp hdvd_k
      refine ⟨((g ^ m : (ZMod p)ˣ) : ZMod p), ?_⟩
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm m, Nat.cast_ofNat, hk]
      rfl
    · have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx; exact h20_zmod hx.symm
      rw [← hx, ← pow_mul, Nat.mul_div_cancel' (by omega : 3 ∣ p - 1)]
      exact ZMod.pow_card_sub_one_eq_one hx0
  rw [isCubicResidueMod_two_prime_iff hp hp2, ← heuler, ← hlhs_pow, hrec, hrhs]

/-- For a prime `p ≡ 1 (mod 3)`, `2` is a cubic residue modulo `p` if and only if every primary
Eisenstein prime `π` dividing `p` satisfies `2 ∣ π - 1`. -/
theorem isCubicResidueMod_two_iff_primary_dvd_sub_one {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    IsCubicResidueMod 2 p ↔
      ∀ π : 𝓞 (QuadraticAlgebra ℚ (-3) 0),
        Prime π → TauCeti.IsPrimaryEisenstein π →
          π ∣ (p : 𝓞 (QuadraticAlgebra ℚ (-3) 0)) →
            (2 : 𝓞 (QuadraticAlgebra ℚ (-3) 0)) ∣ π - 1 := by
  refine ⟨fun h2 π hπ hprim hdvd ↦
    (isCubicResidueMod_two_iff_primary_dvd_sub_one_at hp hp3 hπ hprim hdvd).mp h2, fun hall ↦ ?_⟩
  obtain ⟨π, hπ, hprim, hdvd, -⟩ := exists_primary_prime_dvd_of_mod_three_eq_one hp hp3
  exact (isCubicResidueMod_two_iff_primary_dvd_sub_one_at hp hp3 hπ hprim hdvd).mpr
    (hall π hπ hprim hdvd)

private lemma eq_of_prime_isPrimaryEisenstein_dvd {π ρ : 𝓞 EisensteinField}
    (hπ : Prime π) (hπ_prim : TauCeti.IsPrimaryEisenstein π)
    (hρ : Prime ρ) (hρ_prim : TauCeti.IsPrimaryEisenstein ρ)
    (hN : Algebra.norm ℤ ρ ≠ 3) (hdvd : π ∣ ρ) : π = ρ := by
  obtain ⟨u, hu⟩ := hdvd
  have hu_unit : IsUnit u := (hρ.irreducible.isUnit_or_isUnit hu).resolve_left hπ.not_isUnit
  have hassoc : Associated ρ π := ⟨hu_unit.unit⁻¹, by
    calc ρ * ↑hu_unit.unit⁻¹ = (π * u) * ↑hu_unit.unit⁻¹ := by rw [← hu]
    _ = π * (↑hu_unit.unit * ↑hu_unit.unit⁻¹) := by rw [IsUnit.unit_spec, mul_assoc]
    _ = π := by simp⟩
  exact (hρ.existsUnique_associated_isPrimaryEisenstein hN).unique
    ⟨hassoc, hπ_prim⟩ ⟨Associated.refl ρ, hρ_prim⟩

private lemma two_dvd_intCast_add_intCast_mul_eisensteinOmega_iff {a b : ℤ} :
    (2 : 𝓞 EisensteinField) ∣ (a : 𝓞 EisensteinField) + b * eisensteinOmega ↔
      (2 : ℤ) ∣ a ∧ (2 : ℤ) ∣ b := by
  simpa using intCast_dvd_intCast_add_intCast_mul_eisensteinOmega_iff (m := 2) (a := a) (b := b)

/-- For a prime `p ≡ 1 (mod 3)`, `p = x ^ 2 + 27 * y ^ 2` is solvable in `ℤ` if and only if
every primary Eisenstein prime `π` dividing `p` satisfies `2 ∣ π - 1`. -/
theorem exists_sq_add_twentySeven_mul_sq_iff_primary_dvd_sub_one {p : ℕ} (hp : p.Prime)
    (hp3 : p % 3 = 1) :
    (∃ x y : ℤ, (p : ℤ) = x ^ 2 + 27 * y ^ 2) ↔
      ∀ π : 𝓞 (QuadraticAlgebra ℚ (-3) 0),
        Prime π → TauCeti.IsPrimaryEisenstein π →
          π ∣ (p : 𝓞 (QuadraticAlgebra ℚ (-3) 0)) →
            (2 : 𝓞 (QuadraticAlgebra ℚ (-3) 0)) ∣ π - 1 := by
  constructor
  · rintro ⟨x₀, y, hp_eq⟩ π hπ hprim hdvd
    have hp2 : p ≠ 2 := by omega
    have hx3_ne0 : x₀ % 3 ≠ 0 := fun hx0 ↦ by
      obtain ⟨k, rfl⟩ : (3 : ℤ) ∣ x₀ := Int.dvd_of_emod_eq_zero hx0
      have h9z : (9 : ℤ) ∣ p := ⟨k ^ 2 + 3 * y ^ 2, by linear_combination hp_eq⟩
      have h9 : 9 ∣ p := by exact_mod_cast h9z
      rcases (Nat.dvd_prime hp).mp (dvd_trans (by decide : 3 ∣ 9) h9) with h | h <;> omega
    obtain ⟨x, hx_sq, hx3⟩ : ∃ x : ℤ, x ^ 2 = x₀ ^ 2 ∧ x ≡ 2 [ZMOD 3] :=
      (by omega : x₀ % 3 = 1 ∨ x₀ % 3 = 2).elim
        (fun _ ↦ ⟨-x₀, by ring, by unfold Int.ModEq; omega⟩)
        (fun _ ↦ ⟨x₀, rfl, by unfold Int.ModEq; omega⟩)
    rw [← hx_sq] at hp_eq
    set a : ℤ := x + 3 * y
    set b : ℤ := 6 * y
    let π₁ : 𝓞 EisensteinField := (a : 𝓞 EisensteinField) + b * eisensteinOmega
    let π₂ : 𝓞 EisensteinField := ((a - b : ℤ) : 𝓞 EisensteinField) + (-b : ℤ) * eisensteinOmega
    have ha_odd : (2 : ℤ) ∣ a - 1 := by
      have : a % 2 = 1 := by
        by_contra h0
        obtain ⟨m, hm⟩ : (2 : ℤ) ∣ a := Int.dvd_of_emod_eq_zero (by omega)
        have hp_ez : (2 : ℤ) ∣ p := ⟨2 * m ^ 2 - 6 * m * y + 18 * y ^ 2, by
          rw [hp_eq, show x = 2 * m - 3 * y by omega]; ring⟩
        have hp_e : 2 ∣ p := by exact_mod_cast hp_ez
        exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hp_e).symm
      exact Int.dvd_of_emod_eq_zero (by omega)
    have hN₁ : Algebra.norm ℤ π₁ = p := by
      dsimp [π₁, a, b]; rw [norm_intCast_add_intCast_mul_eisensteinOmega, hp_eq]; ring
    have hN₂ : Algebra.norm ℤ π₂ = p := by
      dsimp [π₂]; rw [norm_intCast_add_intCast_mul_eisensteinOmega,
        show (a - b) ^ 2 - (a - b) * (-b) + (-b) ^ 2 = a ^ 2 - a * b + b ^ 2 by ring,
        ← norm_intCast_add_intCast_mul_eisensteinOmega, hN₁]
    have hπ₁_prim : TauCeti.IsPrimaryEisenstein π₁ :=
      isPrimaryEisenstein_add_mul_eisensteinOmega_iff.mpr
        ⟨by dsimp [a]; unfold Int.ModEq at hx3 ⊢; omega, by dsimp [b]; unfold Int.ModEq; omega⟩
    have hπ₂_prim : TauCeti.IsPrimaryEisenstein π₂ :=
      isPrimaryEisenstein_add_mul_eisensteinOmega_iff.mpr
        ⟨by dsimp [a, b]; unfold Int.ModEq at hx3 ⊢; omega, by dsimp [b]; unfold Int.ModEq; omega⟩
    have hprod : π₁ * π₂ = (p : 𝓞 EisensteinField) := by
      have hp_ab : ((p : ℤ) : 𝓞 EisensteinField) =
          ((a ^ 2 - a * b + b ^ 2 : ℤ) : 𝓞 EisensteinField) := by
        congr 1; dsimp [a, b]; linear_combination hp_eq
      rw [← Int.cast_natCast p, hp_ab]; dsimp [π₁, π₂]; push_cast
      linear_combination -(b : 𝓞 EisensteinField) ^ 2 * one_add_eisensteinOmega_add_sq
    rw [← hprod] at hdvd
    rcases hπ.dvd_or_dvd hdvd with h1 | h2
    · obtain rfl := eq_of_prime_isPrimaryEisenstein_dvd hπ hprim
        (prime_of_norm_prime_eisenstein hp hN₁) hπ₁_prim (by omega) h1
      rw [show π₁ - 1 = ((a - 1 : ℤ) : 𝓞 EisensteinField) + b * eisensteinOmega by
        dsimp [π₁]; push_cast; ring, two_dvd_intCast_add_intCast_mul_eisensteinOmega_iff]
      exact ⟨ha_odd, ⟨3 * y, by dsimp [b]; ring⟩⟩
    · obtain rfl := eq_of_prime_isPrimaryEisenstein_dvd hπ hprim
        (prime_of_norm_prime_eisenstein hp hN₂) hπ₂_prim (by omega) h2
      rw [show π₂ - 1 = ((a - b - 1 : ℤ) : 𝓞 EisensteinField) + (-b : ℤ) * eisensteinOmega by
        dsimp [π₂]; push_cast; ring, two_dvd_intCast_add_intCast_mul_eisensteinOmega_iff]
      obtain ⟨m, hm⟩ := ha_odd
      exact ⟨⟨m - 3 * y, by dsimp [b]; linarith⟩, ⟨-3 * y, by dsimp [b]; ring⟩⟩
  · intro hall
    obtain ⟨π, hπ, hprim, hdvd, hN⟩ := exists_primary_prime_dvd_of_mod_three_eq_one hp hp3
    have h2 := hall π hπ hprim hdvd
    obtain ⟨a, b, rfl⟩ := exists_intCast_add_intCast_mul_eisensteinOmega π
    rw [norm_intCast_add_intCast_mul_eisensteinOmega] at hN
    obtain ⟨_, hb3⟩ := isPrimaryEisenstein_add_mul_eisensteinOmega_iff.mp hprim
    rw [show ((a : 𝓞 EisensteinField) + b * eisensteinOmega) - 1 =
      ((a - 1 : ℤ) : 𝓞 EisensteinField) + b * eisensteinOmega by push_cast; ring,
      two_dvd_intCast_add_intCast_mul_eisensteinOmega_iff] at h2
    obtain ⟨y, rfl⟩ : (6 : ℤ) ∣ b := IsCoprime.mul_dvd (by decide : IsCoprime (2 : ℤ) 3) h2.2
      (Int.modEq_zero_iff_dvd.mp hb3)
    exact ⟨a - 3 * y, y, by linear_combination -hN⟩

/-- For a prime `p ≡ 1 (mod 3)`, `p = x ^ 2 + 27 * y ^ 2` is solvable in `ℤ` if and only if `2` is
a cubic residue modulo `p`. -/
theorem exists_sq_add_twentySeven_mul_sq_iff_isCubicResidueMod_two {p : ℕ} (hp : p.Prime)
    (hp3 : p % 3 = 1) : (∃ x y : ℤ, (p : ℤ) = x ^ 2 + 27 * y ^ 2) ↔ IsCubicResidueMod 2 p :=
  (exists_sq_add_twentySeven_mul_sq_iff_primary_dvd_sub_one hp hp3).trans
    (isCubicResidueMod_two_iff_primary_dvd_sub_one hp hp3).symm

/-- Gauss's cubic criterion for primes `p ≡ 1 (mod 3)`: the following are equivalent:
1. `p = x ^ 2 + 27 * y ^ 2` for some integers `x, y`;
2. `2` is a cubic residue modulo `p`;
3. every primary Eisenstein prime `π` dividing `p` satisfies `2 ∣ π - 1`. -/
theorem prime_eq_sq_add_twentySeven_mul_sq_tfae {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    [∃ x y : ℤ, (p : ℤ) = x ^ 2 + 27 * y ^ 2,
     IsCubicResidueMod 2 p,
     ∀ π : 𝓞 (QuadraticAlgebra ℚ (-3) 0),
       Prime π → TauCeti.IsPrimaryEisenstein π →
         π ∣ (p : 𝓞 (QuadraticAlgebra ℚ (-3) 0)) →
           (2 : 𝓞 (QuadraticAlgebra ℚ (-3) 0)) ∣ π - 1].TFAE := by
  tfae_have 1 ↔ 2 := exists_sq_add_twentySeven_mul_sq_iff_isCubicResidueMod_two hp hp3
  tfae_have 2 ↔ 3 := isCubicResidueMod_two_iff_primary_dvd_sub_one hp hp3
  tfae_finish

/-! ### Concrete benchmarks at $p = 31$ and $p = 7$ -/

private lemma four_pow_three_modEq_two_thirtyOne : (4 : ℤ) ^ 3 ≡ 2 [ZMOD 31] := by decide

/-- `2` is a cubic residue modulo `31`. -/
theorem isCubicResidueMod_two_thirtyOne : IsCubicResidueMod 2 31 :=
  ⟨by decide, 4, four_pow_three_modEq_two_thirtyOne⟩

/-- Every primary Eisenstein prime dividing `31` is congruent to `1` modulo `2`. -/
theorem primary_dvd_thirtyOne_dvd_sub_one
    {π : 𝓞 (QuadraticAlgebra ℚ (-3) 0)} (hπ : Prime π)
    (hprim : TauCeti.IsPrimaryEisenstein π)
    (hdvd : π ∣ (31 : 𝓞 (QuadraticAlgebra ℚ (-3) 0))) :
    (2 : 𝓞 (QuadraticAlgebra ℚ (-3) 0)) ∣ π - 1 :=
  (isCubicResidueMod_two_iff_primary_dvd_sub_one (by decide) (by decide)).mp
    isCubicResidueMod_two_thirtyOne π hπ hprim hdvd

/-- At `p = 7 ≡ 1 (mod 3)`, `2` is not a cubic residue modulo `7`. -/
theorem not_isCubicResidueMod_two_seven : ¬ IsCubicResidueMod 2 7 := by decide

/-- At `p = 7 ≡ 1 (mod 3)`, `7` is not of the form `x ^ 2 + 27 * y ^ 2` over `ℤ`. -/
theorem seven_ne_sq_add_twentySeven_mul_sq (x y : ℤ) : (7 : ℤ) ≠ x ^ 2 + 27 * y ^ 2 := fun h ↦
  not_isCubicResidueMod_two_seven
    ((exists_sq_add_twentySeven_mul_sq_iff_isCubicResidueMod_two (by decide) (by decide)).mp
      ⟨x, y, h⟩)

end EisensteinModel
end Papers.arxiv_2208_02454
