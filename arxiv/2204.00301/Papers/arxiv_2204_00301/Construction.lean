module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Euchner, Christian Senger, "PERIDOT
   Codes: Replacing Identifiers, Sequence Numbers and Nonces with Permutations",
   arXiv:2204.00301 (v1), https://arxiv.org/abs/2204.00301. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_00301.Basic
public import Mathlib.Data.Nat.Prime.Basic
import PaperLib.NumberTheory.Pseudoprime.Pocklington
import Mathlib.Tactic.NormNum.Prime

/-!
# PERIDOT Codes: Quasiperfect Arithmetic-Progression Construction

Formalization of Theorem 2 and its concrete parameter instantiations
from `arXiv:2204.00301v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2204_00301.quasiperfectIncrements`: the `p - 1` increments
  `{ 1 + i * l | 0 ≤ i < p, i ≠ (p - 1) / l }` in `ZMod (p * l)`.
- `Papers.arxiv_2204_00301.quasiperfectSet`: the set of arithmetic-progression permutations
  `{ arithPerm (p * l) Δ | Δ ∈ quasiperfectIncrements p l }`.
- `Papers.arxiv_2204_00301.coprime_one_add_mul_of_prime_dvd`: coprimality `Nat.Coprime (1 + i * l)
  (p * l)` for `Nat.Prime p`, `l ∣ p - 1`, `i < p`, and `i ≠ (p - 1) / l`.
- `Papers.arxiv_2204_00301.isProperSet_quasiperfectSet`,
  `Papers.arxiv_2204_00301.isQuasiperfect_quasiperfectSet`,
  `Papers.arxiv_2204_00301.isPerfect_quasiperfectSet_iff`: Theorem 2 establishing that
  `quasiperfectSet p l` is a quasiperfect `(p * l, l)`-proper set of cardinality `p - 1`, and is
  perfect if and only if `l = 1`.
- `Papers.arxiv_2204_00301.exampleKnown_unique_in_quasiperfect`: unique identification of
  increment `Δ_T = 31` from `(u, v) = (12, 43)` in `quasiperfectSet 11 10`.
- `Papers.arxiv_2204_00301.sigfox_construction_valid`: verification of the 38-bit Sigfox
  parameter choice `p = 5497554151`, `l = 50`.

## Source correspondence

- `arXiv:2204.00301v1`, Section III: Theorem 2.
- `arXiv:2204.00301v1`, Section IV: Example 4.
- `arXiv:2204.00301v1`, Section V: Sigfox parameter instantiation.
-/

public section

namespace Papers.arxiv_2204_00301

/-- The set of `p - 1` increments `{ 1 + i * l | 0 ≤ i < p, i ≠ (p - 1) / l }` in
`ZMod (p * l)` used in Theorem 2. -/
@[expose] def quasiperfectIncrements (p l : ℕ) : Finset (ZMod (p * l)) :=
  ((Finset.range p).erase ((p - 1) / l)).image (fun i ↦ ((1 + i * l : ℕ) : ZMod (p * l)))

theorem quasiperfectIncrements_def (p l : ℕ) :
    quasiperfectIncrements p l =
      ((Finset.range p).erase ((p - 1) / l)).image (fun i ↦ ((1 + i * l : ℕ) : ZMod (p * l))) :=
  rfl

@[simp]
theorem mem_quasiperfectIncrements {p l : ℕ} {Δ : ZMod (p * l)} :
    Δ ∈ quasiperfectIncrements p l ↔
      ∃ i < p, i ≠ (p - 1) / l ∧ ((1 + i * l : ℕ) : ZMod (p * l)) = Δ := by
  simp only [quasiperfectIncrements, Finset.mem_image, Finset.mem_erase, Finset.mem_range]
  exact ⟨fun ⟨i, ⟨hne, hi⟩, hΔ⟩ ↦ ⟨i, hi, hne, hΔ⟩, fun ⟨i, hi, hne, hΔ⟩ ↦ ⟨i, ⟨hne, hi⟩, hΔ⟩⟩

/-- The set of modular arithmetic-progression permutations
`{ arithPerm (p * l) (1 + i * l) | 0 ≤ i < p, i ≠ (p - 1) / l }` from Theorem 2. -/
@[expose] noncomputable def quasiperfectSet (p l : ℕ) : Finset (Equiv.Perm (ZMod (p * l))) :=
  @Finset.image _ _ (Classical.decEq _) (arithPerm (p * l)) (quasiperfectIncrements p l)

theorem quasiperfectSet_def (p l : ℕ) :
    quasiperfectSet p l =
      @Finset.image _ _ (Classical.decEq _) (arithPerm (p * l)) (quasiperfectIncrements p l) :=
  rfl

@[simp]
theorem mem_quasiperfectSet {p l : ℕ} {σ : Equiv.Perm (ZMod (p * l))} :
    σ ∈ quasiperfectSet p l ↔
      ∃ i < p, i ≠ (p - 1) / l ∧ arithPerm (p * l) ((1 + i * l : ℕ) : ZMod (p * l)) = σ := by
  classical
  simp only [quasiperfectSet, Finset.mem_image, mem_quasiperfectIncrements]
  exact ⟨fun ⟨Δ, ⟨i, hi, hne, hΔ⟩, hσ⟩ ↦ ⟨i, hi, hne, hΔ ▸ hσ⟩,
    fun ⟨i, hi, hne, hσ⟩ ↦ ⟨_, ⟨i, hi, hne, rfl⟩, hσ⟩⟩

private lemma one_le_of_dvd_prime_sub_one {p l : ℕ} (hp : Nat.Prime p) (hl : l ∣ p - 1) :
    1 ≤ l := by
  have hp2 : 2 ≤ p := hp.two_le
  exact Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hl; omega

private lemma le_sub_one_of_dvd_prime_sub_one {p l : ℕ} (hp : Nat.Prime p) (hl : l ∣ p - 1) :
    l ≤ p - 1 := by
  have hp2 : 2 ≤ p := hp.two_le
  exact Nat.le_of_dvd (by omega) hl

private lemma one_add_mul_lt_mul {p l i : ℕ} (hp : Nat.Prime p) (hl : l ∣ p - 1)
    (hi : i < p) (hne : i ≠ (p - 1) / l) :
    1 + i * l < p * l := by
  have hl1 : 1 ≤ l := one_le_of_dvd_prime_sub_one hp hl
  by_cases hl_eq : l = 1
  · rw [hl_eq, Nat.div_one] at hne
    rw [hl_eq]
    omega
  · have hl2 : 2 ≤ l := by omega
    have hmul : (i + 1) * l ≤ p * l := Nat.mul_le_mul_right l (by omega)
    have hadd : l + i * l = (i + 1) * l := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    omega

/-- Coprimality of the increments in the proof of Theorem 2: for `Nat.Prime p`,
`l ∣ p - 1`, `i < p`, and `i ≠ (p - 1) / l`, we have `Nat.Coprime (1 + i * l) (p * l)`. -/
theorem coprime_one_add_mul_of_prime_dvd {p l i : ℕ} (hp : Nat.Prime p) (hl : l ∣ p - 1)
    (hi : i < p) (hne : i ≠ (p - 1) / l) :
    Nat.Coprime (1 + i * l) (p * l) := by
  refine Nat.Coprime.mul_right ?_
    ((Nat.coprime_add_mul_right_left 1 l i).mpr (Nat.coprime_one_left l))
  refine (hp.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_).symm
  have hp2 : 2 ≤ p := hp.two_le
  have hl1 : 1 ≤ l := one_le_of_dvd_prime_sub_one hp hl
  have hll : l ≤ p - 1 := le_sub_one_of_dvd_prime_sub_one hp hl
  set k : ℕ := (p - 1) / l
  have hkl : k * l + 1 = p := by
    have h := Nat.div_mul_cancel hl
    change k * l = p - 1 at h
    omega
  have hk_lt : k < p := by
    have : k ≤ p - 1 := Nat.div_le_self (p - 1) l
    omega
  have hnot_dvd_l : ¬ p ∣ l := Nat.not_dvd_of_pos_of_lt hl1 (by omega)
  rcases le_total k i with hki | hik
  · have hsub : (1 + i * l) - p = (i - k) * l := by
      calc
        (1 + i * l) - p = (1 + i * l) - (k * l + 1) := by rw [hkl]
        _ = i * l - k * l := by omega
        _ = (i - k) * l := (Nat.sub_mul i k l).symm
    have hdvd_mul : p ∣ (i - k) * l := hsub ▸ Nat.dvd_sub hdvd (dvd_refl p)
    rcases hp.dvd_mul.mp hdvd_mul with hpik | hpl
    · have hik_lt : i - k < p := Nat.sub_lt_of_lt hi
      have hik0 : i - k = 0 := Nat.eq_zero_of_dvd_of_lt hpik hik_lt
      exact hne (by omega)
    · exact hnot_dvd_l hpl
  · have hsub : p - (1 + i * l) = (k - i) * l := by
      calc
        p - (1 + i * l) = (k * l + 1) - (1 + i * l) := by rw [hkl]
        _ = k * l - i * l := by omega
        _ = (k - i) * l := (Nat.sub_mul k i l).symm
    have hdvd_mul : p ∣ (k - i) * l := hsub ▸ Nat.dvd_sub (dvd_refl p) hdvd
    rcases hp.dvd_mul.mp hdvd_mul with hpki | hpl
    · have hki_lt : k - i < p := Nat.sub_lt_of_lt hk_lt
      have hki0 : k - i = 0 := Nat.eq_zero_of_dvd_of_lt hpki hki_lt
      exact hne (by omega)
    · exact hnot_dvd_l hpl

/-- Every permutation in `quasiperfectSet p l` is a single cycle with full orbit `ZMod (p * l)`. -/
theorem isCycleOn_mem_quasiperfectSet {p l : ℕ} (hp : Nat.Prime p) (hl : l ∣ p - 1)
    {σ : Equiv.Perm (ZMod (p * l))} (hσ : σ ∈ quasiperfectSet p l) :
    σ.IsCycleOn Set.univ := by
  obtain ⟨i, hi, hne, rfl⟩ := mem_quasiperfectSet.mp hσ
  have hp2 : 2 ≤ p := hp.two_le
  have hl1 : 1 ≤ l := one_le_of_dvd_prime_sub_one hp hl
  have hpos : 0 < p * l := Nat.mul_pos (by omega) hl1
  have : NeZero (p * l) := ⟨by omega⟩
  refine isCycleOn_arithPerm_of_coprime ?_
  rw [ZMod.val_natCast_of_lt (one_add_mul_lt_mul hp hl hi hne)]
  exact coprime_one_add_mul_of_prime_dvd hp hl hi hne

/-- Cardinality of `quasiperfectIncrements p l`: `|(quasiperfectIncrements p l)| = p - 1`. -/
theorem card_quasiperfectIncrements {p l : ℕ} (hp : Nat.Prime p) (hl : l ∣ p - 1) :
    (quasiperfectIncrements p l).card = p - 1 := by
  have hp2 : 2 ≤ p := hp.two_le
  have hl1 : 1 ≤ l := one_le_of_dvd_prime_sub_one hp hl
  have hdiv_lt : (p - 1) / l < p := by
    have : (p - 1) / l ≤ p - 1 := Nat.div_le_self (p - 1) l
    omega
  rw [quasiperfectIncrements, Finset.card_image_of_injOn,
    Finset.card_erase_of_mem (Finset.mem_range.mpr hdiv_lt), Finset.card_range]
  intro i₁ hi₁ i₂ hi₂ heq
  have hi₁' := Finset.mem_coe.mp hi₁
  have hi₂' := Finset.mem_coe.mp hi₂
  rw [Finset.mem_erase, Finset.mem_range] at hi₁' hi₂'
  have hval := congrArg ZMod.val heq
  dsimp only at hval
  rw [ZMod.val_natCast_of_lt (one_add_mul_lt_mul hp hl hi₁'.2 hi₁'.1),
    ZMod.val_natCast_of_lt (one_add_mul_lt_mul hp hl hi₂'.2 hi₂'.1)] at hval
  have hmul : i₁ * l = i₂ * l := by omega
  exact Nat.eq_of_mul_eq_mul_right hl1 hmul

/-- Cardinality of `quasiperfectSet p l`: `|quasiperfectSet p l| = p - 1` (Theorem 2). -/
theorem card_quasiperfectSet {p l : ℕ} (hp : Nat.Prime p) (hl : l ∣ p - 1) :
    (quasiperfectSet p l).card = p - 1 := by
  classical
  rw [quasiperfectSet, Finset.card_image_of_injective _ (arithPerm_injective (p * l)),
    card_quasiperfectIncrements hp hl]

private lemma eq_of_mod_eq_of_one_le_le {l β₁ β₂ : ℕ} (hβ₁1 : 1 ≤ β₁) (hβ₁l : β₁ ≤ l)
    (hβ₂1 : 1 ≤ β₂) (hβ₂l : β₂ ≤ l) (hmod : β₁ % l = β₂ % l) :
    β₁ = β₂ := by
  by_cases h1 : β₁ = l
  · rw [h1, Nat.mod_self] at hmod
    have hdvd : l ∣ β₂ := Nat.dvd_of_mod_eq_zero hmod.symm
    exact h1.trans (le_antisymm (Nat.le_of_dvd (by omega) hdvd) hβ₂l)
  · by_cases h2 : β₂ = l
    · rw [h2, Nat.mod_self] at hmod
      have hdvd : l ∣ β₁ := Nat.dvd_of_mod_eq_zero hmod
      exact (le_antisymm hβ₁l (Nat.le_of_dvd (by omega) hdvd)).trans h2.symm
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
      exact hmod

private lemma index_eq_of_pow_arithPerm_eq {p l i₁ i₂ β₁ β₂ : ℕ} (hp : Nat.Prime p)
    (hl : l ∣ p - 1) (hi₁ : i₁ < p) (hi₂ : i₂ < p)
    (hβ₁1 : 1 ≤ β₁) (hβ₁l : β₁ ≤ l) (hβ₂1 : 1 ≤ β₂) (hβ₂l : β₂ ≤ l)
    (u : ZMod (p * l))
    (heq : ((arithPerm (p * l) ((1 + i₁ * l : ℕ) : ZMod (p * l))) ^ β₁) u =
      ((arithPerm (p * l) ((1 + i₂ * l : ℕ) : ZMod (p * l))) ^ β₂) u) :
    i₁ = i₂ := by
  have hp2 : 2 ≤ p := hp.two_le
  have hl1 : 1 ≤ l := one_le_of_dvd_prime_sub_one hp hl
  have hll : l ≤ p - 1 := le_sub_one_of_dvd_prime_sub_one hp hl
  rw [arithPerm_pow_apply, arithPerm_pow_apply] at heq
  have hprod : ((β₁ * (1 + i₁ * l) : ℕ) : ZMod (p * l)) =
      ((β₂ * (1 + i₂ * l) : ℕ) : ZMod (p * l)) := by
    simpa [Nat.cast_mul, add_left_cancel_iff] using heq
  have hmod_pl : (β₁ * (1 + i₁ * l)) % (p * l) = (β₂ * (1 + i₂ * l)) % (p * l) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mp hprod
  have hmod_l : β₁ % l = β₂ % l := by
    have h1 := congrArg (· % l) hmod_pl
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_left l p), Nat.mod_mod_of_dvd _ (dvd_mul_left l p)] at h1
    have hm1 : (β₁ * (1 + i₁ * l)) % l = β₁ % l := by
      have hdecomp : β₁ * (1 + i₁ * l) = β₁ + (β₁ * i₁) * l := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
      rw [hdecomp, Nat.add_mul_mod_self_right]
    have hm2 : (β₂ * (1 + i₂ * l)) % l = β₂ % l := by
      have hdecomp : β₂ * (1 + i₂ * l) = β₂ + (β₂ * i₂) * l := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
      rw [hdecomp, Nat.add_mul_mod_self_right]
    rwa [hm1, hm2] at h1
  have hβ : β₁ = β₂ := eq_of_mod_eq_of_one_le_le hβ₁1 hβ₁l hβ₂1 hβ₂l hmod_l
  subst hβ
  have hnot_dvd_β : ¬ p ∣ β₁ := Nat.not_dvd_of_pos_of_lt hβ₁1 (by omega)
  rcases le_total i₂ i₁ with hi21 | hi12
  · have hsub_eq : β₁ * (1 + i₁ * l) - β₁ * (1 + i₂ * l) = (β₁ * (i₁ - i₂)) * l := by
      calc
        β₁ * (1 + i₁ * l) - β₁ * (1 + i₂ * l) = β₁ * ((1 + i₁ * l) - (1 + i₂ * l)) :=
          (Nat.mul_sub _ _ _).symm
        _ = β₁ * (i₁ * l - i₂ * l) := by congr 1; omega
        _ = β₁ * ((i₁ - i₂) * l) := by rw [Nat.sub_mul]
        _ = (β₁ * (i₁ - i₂)) * l := (Nat.mul_assoc _ _ _).symm
    have hle_step : 1 + i₂ * l ≤ 1 + i₁ * l :=
      Nat.add_le_add_left (Nat.mul_le_mul_right l hi21) 1
    have hdvd_pl : p * l ∣ (β₁ * (i₁ - i₂)) * l := by
      rw [← hsub_eq]
      exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left β₁ hle_step)).mp hmod_pl.symm
    have hdvd_p : p ∣ β₁ * (i₁ - i₂) := (Nat.mul_dvd_mul_iff_right hl1).mp hdvd_pl
    rcases hp.dvd_mul.mp hdvd_p with hpβ | hpdiff
    · exact absurd hpβ hnot_dvd_β
    · have hzero : i₁ - i₂ = 0 := Nat.eq_zero_of_dvd_of_lt hpdiff (Nat.sub_lt_of_lt hi₁)
      omega
  · have hsub_eq : β₁ * (1 + i₂ * l) - β₁ * (1 + i₁ * l) = (β₁ * (i₂ - i₁)) * l := by
      calc
        β₁ * (1 + i₂ * l) - β₁ * (1 + i₁ * l) = β₁ * ((1 + i₂ * l) - (1 + i₁ * l)) :=
          (Nat.mul_sub _ _ _).symm
        _ = β₁ * (i₂ * l - i₁ * l) := by congr 1; omega
        _ = β₁ * ((i₂ - i₁) * l) := by rw [Nat.sub_mul]
        _ = (β₁ * (i₂ - i₁)) * l := (Nat.mul_assoc _ _ _).symm
    have hle_step : 1 + i₁ * l ≤ 1 + i₂ * l :=
      Nat.add_le_add_left (Nat.mul_le_mul_right l hi12) 1
    have hdvd_pl : p * l ∣ (β₁ * (i₂ - i₁)) * l := by
      rw [← hsub_eq]
      exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left β₁ hle_step)).mp hmod_pl
    have hdvd_p : p ∣ β₁ * (i₂ - i₁) := (Nat.mul_dvd_mul_iff_right hl1).mp hdvd_pl
    rcases hp.dvd_mul.mp hdvd_p with hpβ | hpdiff
    · exact absurd hpβ hnot_dvd_β
    · have hzero : i₂ - i₁ = 0 := Nat.eq_zero_of_dvd_of_lt hpdiff (Nat.sub_lt_of_lt hi₂)
      omega

/-- Theorem 2, part (i): for prime `p` and `l ∣ p - 1`, `quasiperfectSet p l` is a
`(p * l, l)`-proper set. -/
theorem isProperSet_quasiperfectSet {p l : ℕ} (hp : Nat.Prime p) (hl : l ∣ p - 1) :
    IsProperSet (p * l) l (quasiperfectSet p l) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hl1 : 1 ≤ l := one_le_of_dvd_prime_sub_one hp hl
  rw [isProperSet_def]
  refine ⟨?_, fun σ hσ ↦ isCycleOn_mem_quasiperfectSet hp hl hσ, ?_⟩
  · calc
      l = 1 * l := (Nat.one_mul l).symm
      _ < 2 * l := Nat.mul_lt_mul_of_pos_right (by omega) hl1
      _ ≤ p * l := Nat.mul_le_mul_right l hp2
  · intro u v σ hσ π hπ ⟨β₁, hβ₁1, hβ₁l, hσv⟩ ⟨β₂, hβ₂1, hβ₂l, hπv⟩
    obtain ⟨i₁, hi₁, _, rfl⟩ := mem_quasiperfectSet.mp hσ
    obtain ⟨i₂, hi₂, _, rfl⟩ := mem_quasiperfectSet.mp hπ
    have hi_eq := index_eq_of_pow_arithPerm_eq hp hl hi₁ hi₂ hβ₁1 hβ₁l hβ₂1 hβ₂l u
      (hσv.trans hπv.symm)
    subst hi_eq
    rfl

/-- Theorem 2, part (ii): for prime `p` and `l ∣ p - 1`, `quasiperfectSet p l` is quasiperfect,
achieving the upper bound `⌊(p * l - 1) / l⌋ = p - 1`. -/
theorem isQuasiperfect_quasiperfectSet {p l : ℕ} (hp : Nat.Prime p) (hl : l ∣ p - 1) :
    IsQuasiperfect (p * l) l (quasiperfectSet p l) := by
  rw [isQuasiperfect_def]
  refine ⟨isProperSet_quasiperfectSet hp hl, ?_⟩
  rw [card_quasiperfectSet hp hl]
  have hp2 : 2 ≤ p := hp.two_le
  have hl1 : 1 ≤ l := one_le_of_dvd_prime_sub_one hp hl
  have hdecomp : p * l - 1 = (l - 1) + (p - 1) * l := by
    have hmul : (p - 1) * l + l = p * l := by
      calc
        (p - 1) * l + l = (p - 1 + 1) * l := by rw [Nat.add_mul, Nat.one_mul]
        _ = p * l := by rw [Nat.sub_add_cancel (by omega)]
    omega
  rw [hdecomp, Nat.add_mul_div_right _ _ hl1, Nat.div_eq_of_lt (by omega), Nat.zero_add]

/-- Characterization of perfection for `quasiperfectSet p l` (Section III):
for prime `p` and `l ∣ p - 1`, `quasiperfectSet p l` is perfect if and only if `l = 1`. -/
theorem isPerfect_quasiperfectSet_iff {p l : ℕ} (hp : Nat.Prime p) (hl : l ∣ p - 1) :
    IsPerfect (p * l) l (quasiperfectSet p l) ↔ l = 1 := by
  rw [isPerfect_def, and_iff_right (isQuasiperfect_quasiperfectSet hp hl)]
  have hp2 : 2 ≤ p := hp.two_le
  have hl1 : 1 ≤ l := one_le_of_dvd_prime_sub_one hp hl
  refine ⟨fun hdvd ↦ ?_, fun h1 ↦ by rw [h1]; exact one_dvd _⟩
  have hsub : p * l - (p * l - 1) = 1 := by
    have hpos : 1 ≤ p * l := Nat.mul_pos (by omega) hl1
    omega
  have hdvd1 : l ∣ 1 := hsub ▸ Nat.dvd_sub (dvd_mul_left l p) hdvd
  exact Nat.eq_one_of_dvd_one hdvd1

/-- Example 4 (Section IV): for `p = 11` and `l = 10`, `quasiperfectSet 11 10` is a quasiperfect
`(110, 10)`-proper set (and not perfect), contains `arithPerm (11 * 10) 31`, maps `12` to `43` in
`β = 1` step, and uniquely identifies `arithPerm (11 * 10) 31` among all permutations in
`quasiperfectSet 11 10`. -/
theorem exampleKnown_unique_in_quasiperfect :
    IsQuasiperfect (11 * 10) 10 (quasiperfectSet 11 10) ∧
      ¬ IsPerfect (11 * 10) 10 (quasiperfectSet 11 10) ∧
      arithPerm (11 * 10) 31 ∈ quasiperfectSet 11 10 ∧
      ((arithPerm (11 * 10) 31) ^ 1) 12 = 43 ∧
      ∀ σ ∈ quasiperfectSet 11 10,
        (∃ β, 1 ≤ β ∧ β ≤ 10 ∧ (σ ^ β) 12 = 43) → σ = arithPerm (11 * 10) 31 := by
  have hp : Nat.Prime 11 := by norm_num
  have hl : 10 ∣ 11 - 1 := by norm_num
  have hqp : IsQuasiperfect (11 * 10) 10 (quasiperfectSet 11 10) :=
    isQuasiperfect_quasiperfectSet hp hl
  have hmem : arithPerm (11 * 10) 31 ∈ quasiperfectSet 11 10 :=
    mem_quasiperfectSet.mpr ⟨3, by norm_num, by norm_num, rfl⟩
  have hstep : ((arithPerm (11 * 10) 31) ^ 1) 12 = 43 := by decide
  refine ⟨hqp, ?_, hmem, hstep, ?_⟩
  · rw [isPerfect_quasiperfectSet_iff hp hl]
    norm_num
  · intro σ hσ hreach
    have hprop := (isQuasiperfect_def _ _ _).mp hqp
    exact ((isProperSet_def _ _ _).mp hprop.1).2.2 12 43 σ hσ (arithPerm (11 * 10) 31) hmem
      hreach ⟨1, by norm_num, by norm_num, hstep⟩

private lemma prime_sigfox : Nat.Prime 5497554151 := by
  refine Nat.prime_of_checkPocklingtonSingleBase (F := 5497554150) (a := 3)
    (primes := [2, 3, 5, 11, 1110617]) ?_ (by decide)
  intro q hq hdvd
  have hfac : (5497554150 : ℕ) = 2 * (3 * (3 * (5 * (5 * (11 * 1110617))))) := by norm_num
  rw [hfac] at hdvd
  rcases hq.dvd_mul.mp hdvd with h2 | hdvd
  · simp [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2]
  · rcases hq.dvd_mul.mp hdvd with h3 | hdvd
    · simp [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3]
    · rcases hq.dvd_mul.mp hdvd with h3 | hdvd
      · simp [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3]
      · rcases hq.dvd_mul.mp hdvd with h5 | hdvd
        · simp [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h5]
        · rcases hq.dvd_mul.mp hdvd with h5 | hdvd
          · simp [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h5]
          · rcases hq.dvd_mul.mp hdvd with h11 | hbig
            · simp [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h11]
            · simp [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hbig]

/-- Section V (Sigfox parameter instantiation): for a 38-bit code number and `l = 50`,
`p = 5497554151` is prime with `50 ∣ p - 1` and `p * 50 ≤ 2 ^ 38`, yielding a quasiperfect
(non-perfect) `(p * 50, 50)`-proper set of cardinality `5497554150`. -/
theorem sigfox_construction_valid :
    Nat.Prime 5497554151 ∧
      50 ∣ 5497554151 - 1 ∧
      5497554151 * 50 ≤ 2 ^ 38 ∧
      IsQuasiperfect (5497554151 * 50) 50 (quasiperfectSet 5497554151 50) ∧
      (quasiperfectSet 5497554151 50).card = 5497554150 ∧
      ¬ IsPerfect (5497554151 * 50) 50 (quasiperfectSet 5497554151 50) := by
  have hp : Nat.Prime 5497554151 := prime_sigfox
  have hl : 50 ∣ 5497554151 - 1 := by norm_num
  refine ⟨hp, hl, by norm_num, isQuasiperfect_quasiperfectSet hp hl, ?_, ?_⟩
  · rw [card_quasiperfectSet hp hl]
  · rw [isPerfect_quasiperfectSet_iff hp hl]
    norm_num

end Papers.arxiv_2204_00301
