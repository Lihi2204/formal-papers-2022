module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jan Buzek, Junaid Hasan, Jason Liu, Michael Naehrig, and Anthony Vigil, "Finding twin smooth
integers by solving Pell equations", arXiv:2211.04315 (v1), https://arxiv.org/abs/2211.04315.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumberTheory.SmoothNumbers.Basic
public import PaperLib.NumberTheory.SmoothNumbers.Pell
public import Mathlib.NumberTheory.Pell

/-!
# Twin Smooth Integers and the Pell Bijection

This module formalizes the foundational definitions and correspondence between twin `B`-smooth
integers and Pell equations `x^2 - 2 * Δ * y^2 = 1` from Sections 1 and 3 of Buzek, Hasan, Liu,
Naehrig, and Vigil, *Finding twin smooth integers by solving Pell equations* (`arXiv:2211.04315v1`).

## Main declarations

* `Papers.arxiv_2211_04315.IsSmoothNat`, `Papers.arxiv_2211_04315.IsSmoothInt`,
  `Papers.arxiv_2211_04315.IsTwinSmooth`, `Papers.arxiv_2211_04315.IsTwinSmoothInt`:
  `B`-smoothness and twin `B`-smoothness predicates on `ℕ` and `ℤ`.
* `Papers.arxiv_2211_04315.bitLength`, `Papers.arxiv_2211_04315.bitLength_eq_iff`: binary
  bitlength `⌊log₂ m⌋ + 1` and its exact power-of-two interval characterization.
* `Papers.arxiv_2211_04315.conreyHolmstromMcLaughlin_identity` and
  `Papers.arxiv_2211_04315.isTwinSmooth_of_rat_mul_eq`: Conrey--Holmstrom--McLaughlin rational
  identity producing a new twin `B`-smooth pair `(μ, μ + 1)` with `μ ≤ M^2`.
* `Papers.arxiv_2211_04315.isTwinSmooth_pow_two_mul_sub_one_iff` and
  `Papers.arxiv_2211_04315.isTwinSmooth_sq_sub_one_iff`: polynomial sieve characterizations for
  `(x^(2k) - 1, x^(2k))` and `(x^2 - 1, x^2)`.
* `Papers.arxiv_2211_04315.odd_x_and_even_y_of_twin_pell`,
  `Papers.arxiv_2211_04315.squarefree_two_mul_iff`, `Papers.arxiv_2211_04315.pell_two_mul_iff`,
  `Papers.arxiv_2211_04315.pell_two_mul_iff_even`: solution parity and even-`Δ` reduction.
* `Papers.arxiv_2211_04315.smoothPosSet`, `Papers.arxiv_2211_04315.pellDeltaFinset`,
  `Papers.arxiv_2211_04315.card_pellDeltaFinset`,
  `Papers.arxiv_2211_04315.pellTwinTripleSet`, `Papers.arxiv_2211_04315.twinSmoothSet`, and
  `Papers.arxiv_2211_04315.twinPellEquiv`: sets `Q, Q', P, T` and explicit bijection `P ≃ T`.

## Source correspondence

* Section `\label{sec:intro}`:
  * Definition 1 (lines 69–71): `IsSmoothNat`, `IsSmoothInt`, `IsTwinSmooth`, `IsTwinSmoothInt`.
  * Bitlength (line 82): `bitLength`, `bitLength_eq_iff`.
  * Conrey--Holmstrom--McLaughlin identity (line 93): `conreyHolmstromMcLaughlin_identity`,
    `isTwinSmooth_of_rat_mul_eq`.
  * Section `\label{sec:Poly-sieve}` (lines 102–104): `isTwinSmooth_pow_two_mul_sub_one_iff`,
    `isTwinSmooth_pow_two_mul_sub_one`, `isTwinSmooth_sq_sub_one_iff`, `isTwinSmooth_sq_sub_one`.
* Section `\label{sec:twins}`:
  * Remark `\label{rem:xoddyeven}` (lines 272–276): `odd_x_and_even_y_of_twin_pell`,
    `squarefree_two_mul_iff`, `pell_two_mul_iff`, `pell_two_mul_iff_even`.
  * Sets `Q, Q', P, T` and Lemma `\label{lem:twin_pell_corr}` (lines 278–302): `smoothPosSet`,
    `pellDeltaFinset`, `card_pellDeltaFinset`, `pellTwinTripleSet`, `twinSmoothSet`,
    `twinPellEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_04315

/-! ### Smooth and Twin Smooth Integers -/

section SmoothDefinitions

/-- A natural number `m` is `B`-*smooth* (`IsSmoothNat B m`) if `0 < m` and every prime divisor
of `m` is at most `B`, i.e. `m ∈ Nat.smoothNumbers (B + 1)`. -/
def IsSmoothNat (B m : ℕ) : Prop :=
  m ∈ Nat.smoothNumbers (B + 1)

/-- Definitional unfolding of `IsSmoothNat`. -/
theorem isSmoothNat_def (B m : ℕ) : IsSmoothNat B m = (m ∈ Nat.smoothNumbers (B + 1)) := by rfl

/-- Membership characterization of `IsSmoothNat` in terms of `Nat.smoothNumbers`. -/
theorem isSmoothNat_iff_mem_smoothNumbers {B m : ℕ} :
    IsSmoothNat B m ↔ m ∈ Nat.smoothNumbers (B + 1) := Iff.rfl

/-- Prime-divisor characterization of `IsSmoothNat`: `m` is `B`-smooth if and only if `0 < m`
and every prime `p ∣ m` satisfies `p ≤ B`. -/
@[simp, grind =]
theorem isSmoothNat_iff_pos_and_prime_le {B m : ℕ} :
    IsSmoothNat B m ↔ 0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ≤ B :=
  Nat.mem_smoothNumbers_succ_iff

/-- Every `B`-smooth natural number is strictly positive. -/
theorem isSmoothNat_pos {B m : ℕ} (hm : IsSmoothNat B m) : 0 < m :=
  Nat.pos_of_mem_smoothNumbers hm

/-- `1` is `B`-smooth for every `B : ℕ`. -/
theorem isSmoothNat_one (B : ℕ) : IsSmoothNat B 1 :=
  Nat.mem_smoothNumbers_succ_iff.mpr ⟨one_pos, fun _ hp h1 ↦ absurd (Nat.dvd_one.mp h1) hp.ne_one⟩

/-- Every positive integer `m ≤ B` is `B`-smooth. -/
theorem isSmoothNat_of_le {B m : ℕ} (hm0 : 0 < m) (hmB : m ≤ B) : IsSmoothNat B m :=
  Nat.mem_smoothNumbers_succ_of_le hm0 hmB

/-- Any divisor of a `B`-smooth natural number is `B`-smooth. -/
theorem IsSmoothNat.of_dvd {B m d : ℕ} (hm : IsSmoothNat B m) (hdm : d ∣ m) : IsSmoothNat B d :=
  Nat.mem_smoothNumbers_of_dvd hm hdm

/-- The product of two `B`-smooth natural numbers is `B`-smooth. -/
theorem IsSmoothNat.mul {B m n : ℕ} (hm : IsSmoothNat B m) (hn : IsSmoothNat B n) :
    IsSmoothNat B (m * n) :=
  Nat.mul_mem_smoothNumbers hm hn

/-- Any natural-number power of a `B`-smooth natural number is `B`-smooth. -/
theorem IsSmoothNat.pow {B m : ℕ} (hm : IsSmoothNat B m) (k : ℕ) : IsSmoothNat B (m ^ k) := by
  induction k with
  | zero => simpa using isSmoothNat_one B
  | succ k ih => simpa [pow_succ] using ih.mul hm

/-- For `1 ≤ k`, `m ^ k` is `B`-smooth if and only if `m` is `B`-smooth. -/
theorem isSmoothNat_pow_iff {B m k : ℕ} (hk : 1 ≤ k) :
    IsSmoothNat B (m ^ k) ↔ IsSmoothNat B m :=
  ⟨fun h ↦ h.of_dvd (dvd_pow_self m (by omega)), fun h ↦ h.pow k⟩

/-- Monotonicity of `IsSmoothNat` in the smoothness bound `B`. -/
theorem IsSmoothNat.mono {B₁ B₂ m : ℕ} (hB : B₁ ≤ B₂) (hm : IsSmoothNat B₁ m) :
    IsSmoothNat B₂ m :=
  Nat.smoothNumbers_mono (Nat.add_le_add_right hB 1) hm

/-- Greatest-prime-factor characterization of `IsSmoothNat` for `1 ≤ B`. -/
theorem isSmoothNat_iff_maxPrimeFac_le {B m : ℕ} (hB : 1 ≤ B) :
    IsSmoothNat B m ↔ 0 < m ∧ m.maxPrimeFac ≤ B := by
  rw [isSmoothNat_iff_mem_smoothNumbers, Nat.mem_smoothNumbers_succ_iff_maxPrimeFac_le hB]
  exact and_congr_left fun _ ↦ Nat.pos_iff_ne_zero.symm

/-- An integer `m : ℤ` is `B`-*smooth* (`IsSmoothInt B m`) if no prime factor of `m` exceeds `B`,
equivalently `IsSmoothNat B m.natAbs` (`0` is excluded automatically since every prime divides
`0`). -/
def IsSmoothInt (B : ℕ) (m : ℤ) : Prop := IsSmoothNat B m.natAbs

/-- Definitional unfolding of `IsSmoothInt`. -/
theorem isSmoothInt_def (B : ℕ) (m : ℤ) :
    IsSmoothInt B m = IsSmoothNat B m.natAbs := by rfl

/-- Equivalence characterization of `IsSmoothInt` via `m.natAbs`. -/
@[simp, grind =]
theorem isSmoothInt_iff {B : ℕ} {m : ℤ} :
    IsSmoothInt B m ↔ IsSmoothNat B m.natAbs := Iff.rfl

/-- Every `B`-smooth integer is nonzero. -/
theorem IsSmoothInt.ne_zero {B : ℕ} {m : ℤ} (hm : IsSmoothInt B m) : m ≠ 0 :=
  Int.natAbs_pos.mp (isSmoothNat_pos hm)

/-- Exact prime-divisor characterization of `IsSmoothInt` over `ℤ`: `m` is `B`-smooth if and only
if no prime factor `p` of `m` exceeds `B`. -/
theorem isSmoothInt_iff_forall_prime_le {B : ℕ} {m : ℤ} :
    IsSmoothInt B m ↔ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ m → p ≤ B := by
  rw [isSmoothInt_iff, isSmoothNat_iff_pos_and_prime_le]
  constructor
  · rintro ⟨_, hle⟩ p hp hpm
    exact hle p hp (Int.natCast_dvd.mp hpm)
  · intro hle
    have hm0 : m ≠ 0 := by
      rintro rfl
      obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (B + 1)
      have hp_le : p ≤ B := hle p hp (dvd_zero (p : ℤ))
      omega
    exact ⟨Int.natAbs_pos.mpr hm0, fun p hp hpm ↦ hle p hp (Int.natCast_dvd.mpr hpm)⟩

/-- Bridge between `IsSmoothInt` on a coerced natural number `(m : ℤ)` and `IsSmoothNat`. -/
theorem isSmoothInt_natCast_iff {B m : ℕ} :
    IsSmoothInt B (m : ℤ) ↔ IsSmoothNat B m := by
  rw [isSmoothInt_iff, Int.natAbs_natCast]

/-- A natural number `m` gives a *twin `B`-smooth pair* `(m, m + 1)` (`IsTwinSmooth B m`) if
`m * (m + 1)` is `B`-smooth. -/
def IsTwinSmooth (B m : ℕ) : Prop := IsSmoothNat B (m * (m + 1))

/-- Definitional unfolding of `IsTwinSmooth`. -/
theorem isTwinSmooth_def (B m : ℕ) : IsTwinSmooth B m = IsSmoothNat B (m * (m + 1)) := by rfl

/-- Equivalence characterization of `IsTwinSmooth`: `(m, m + 1)` is twin `B`-smooth if and only
if both `m` and `m + 1` are `B`-smooth. -/
@[simp, grind =]
theorem isTwinSmooth_iff_and {B m : ℕ} :
    IsTwinSmooth B m ↔ IsSmoothNat B m ∧ IsSmoothNat B (m + 1) :=
  ⟨fun h ↦ ⟨h.of_dvd (dvd_mul_right m (m + 1)), h.of_dvd (dvd_mul_left (m + 1) m)⟩,
    fun ⟨hm, hm1⟩ ↦ hm.mul hm1⟩

/-- If `IsTwinSmooth B m`, then `0 < m`. -/
theorem IsTwinSmooth.pos {B m : ℕ} (hm : IsTwinSmooth B m) : 0 < m :=
  isSmoothNat_pos (isTwinSmooth_iff_and.mp hm).1

/-- Any divisor of `m * (m + 1)` when `IsTwinSmooth B m` is `B`-smooth. -/
theorem IsTwinSmooth.of_dvd {B m d : ℕ} (hm : IsTwinSmooth B m) (hd : d ∣ m * (m + 1)) :
    IsSmoothNat B d :=
  IsSmoothNat.of_dvd hm hd

/-- Monotonicity of `IsTwinSmooth` in the smoothness bound `B`. -/
theorem IsTwinSmooth.mono {B₁ B₂ m : ℕ} (hB : B₁ ≤ B₂) (hm : IsTwinSmooth B₁ m) :
    IsTwinSmooth B₂ m :=
  IsSmoothNat.mono hB hm

/-- An integer `m : ℤ` gives a *twin `B`-smooth pair* `(m, m + 1)` (`IsTwinSmoothInt B m`) if
`m * (m + 1)` is `B`-smooth. -/
def IsTwinSmoothInt (B : ℕ) (m : ℤ) : Prop := IsSmoothInt B (m * (m + 1))

/-- Definitional unfolding of `IsTwinSmoothInt`. -/
theorem isTwinSmoothInt_def (B : ℕ) (m : ℤ) :
    IsTwinSmoothInt B m = IsSmoothInt B (m * (m + 1)) := by rfl

/-- Componentwise characterization of `IsTwinSmoothInt B m` in terms of `IsSmoothInt`. -/
@[simp, grind =]
theorem isTwinSmoothInt_iff_and {B : ℕ} {m : ℤ} :
    IsTwinSmoothInt B m ↔ IsSmoothInt B m ∧ IsSmoothInt B (m + 1) := by
  rw [isTwinSmoothInt_def, isSmoothInt_iff, isSmoothInt_iff, isSmoothInt_iff, Int.natAbs_mul]
  exact ⟨fun h ↦ ⟨h.of_dvd (dvd_mul_right _ _), h.of_dvd (dvd_mul_left _ _)⟩,
    fun ⟨hm, hm1⟩ ↦ hm.mul hm1⟩

/-- Bridge between `IsTwinSmoothInt` on a coerced natural number `(m : ℤ)` and `IsTwinSmooth`. -/
theorem isTwinSmoothInt_natCast_iff {B m : ℕ} :
    IsTwinSmoothInt B (m : ℤ) ↔ IsTwinSmooth B m := by
  rw [isTwinSmoothInt_iff_and, isTwinSmooth_iff_and, isSmoothInt_natCast_iff,
    show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; rfl, isSmoothInt_natCast_iff]

/-- For positive `m : ℤ`, `IsTwinSmoothInt B m` holds if and only if `IsTwinSmooth B m.natAbs`. -/
theorem isTwinSmoothInt_of_pos_iff {B : ℕ} {m : ℤ} (hm : 0 < m) :
    IsTwinSmoothInt B m ↔ IsTwinSmooth B m.natAbs := by
  have hm_eq : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm.le
  rw [← isTwinSmoothInt_natCast_iff, hm_eq]

/-- Reflection symmetry `m ↦ -m - 1` of `IsTwinSmoothInt`. -/
theorem isTwinSmoothInt_neg_sub_one_iff {B : ℕ} {m : ℤ} :
    IsTwinSmoothInt B (-m - 1) ↔ IsTwinSmoothInt B m := by
  rw [isTwinSmoothInt_def, isTwinSmoothInt_def, isSmoothInt_iff, isSmoothInt_iff]
  have hprod : (-m - 1) * (-m - 1 + 1) = m * (m + 1) := by ring
  rw [hprod]

/-- Every integer `m : ℤ` satisfying `IsTwinSmoothInt B m` satisfies either `1 ≤ m` or
`m ≤ -2` (`0` and `-1` are never twin `B`-smooth). -/
theorem IsTwinSmoothInt.one_le_or_le_neg_two {B : ℕ} {m : ℤ} (hm : IsTwinSmoothInt B m) :
    1 ≤ m ∨ m ≤ -2 := by
  rcases isTwinSmoothInt_iff_and.mp hm with ⟨hm0, hm1⟩
  have hne0 : m ≠ 0 := hm0.ne_zero
  have hne1 : m + 1 ≠ 0 := hm1.ne_zero
  omega

end SmoothDefinitions

/-! ### Bitlength, Conrey–Holmstrom–McLaughlin Identity, and Polynomial Sieve -/

section BitlengthCHMAndSieve

/-- The binary bitlength `⌊log₂ m⌋ + 1` of a natural number `m`. -/
def bitLength (m : ℕ) : ℕ := Nat.log 2 m + 1

/-- Definitional unfolding of `bitLength`. -/
theorem bitLength_def (m : ℕ) : bitLength m = Nat.log 2 m + 1 := by rfl

/-- Boundary value `bitLength 0 = 1`. -/
@[simp]
theorem bitLength_zero : bitLength 0 = 1 := by rfl

/-- Boundary value `bitLength 1 = 1`. -/
@[simp]
theorem bitLength_one : bitLength 1 = 1 := by simp [bitLength_def]

/-- For every `m : ℕ`, `bitLength m` is strictly positive. -/
theorem bitLength_pos (m : ℕ) : 0 < bitLength m := Nat.succ_pos _

/-- Exact power-of-two interval characterization of `bitLength`: for `0 < m`, `bitLength m = b`
if and only if `2 ^ (b - 1) ≤ m < 2 ^ b`. -/
theorem bitLength_eq_iff {m b : ℕ} (hm : 0 < m) :
    bitLength m = b ↔ 2 ^ (b - 1) ≤ m ∧ m < 2 ^ b := by
  rw [bitLength_def]
  constructor
  · rintro rfl
    simp only [Nat.add_sub_cancel]
    exact ⟨Nat.pow_log_le_self 2 hm.ne', Nat.lt_pow_succ_log_self (by decide) m⟩
  · rintro ⟨hlo, hhi⟩
    have hb : 1 ≤ b := by
      by_contra! hb0
      have hb_eq : b = 0 := by omega
      subst hb_eq
      simp at hhi
      omega
    have hle : b - 1 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by decide) hlo
    have hlt : Nat.log 2 m < b := Nat.log_lt_of_lt_pow hm.ne' hhi
    omega

/-- Conrey--Holmstrom--McLaughlin rational identity: if `(m, m + 1)` and `(M, M + 1)` are twin
`B`-smooth pairs with `m < M` and `(M - m) ∣ m * (M + 1)`, then `μ = m * (M + 1) / (M - m)`
gives a twin `B`-smooth pair `(μ, μ + 1)` satisfying
`μ / (μ + 1) = (m / (m + 1)) * ((M + 1) / M)` and `μ ≤ M^2`. -/
theorem conreyHolmstromMcLaughlin_identity {B m M : ℕ}
    (hm : IsTwinSmooth B m) (hM : IsTwinSmooth B M) (hmM : m < M)
    (hdvd : (M - m) ∣ m * (M + 1)) :
    let μ := m * (M + 1) / (M - m)
    IsTwinSmooth B μ ∧
      (μ : ℚ) / ((μ : ℚ) + 1) = (m : ℚ) / ((m : ℚ) + 1) * (((M : ℚ) + 1) / (M : ℚ)) ∧
      μ ≤ M ^ 2 := by
  intro μ
  rcases isTwinSmooth_iff_and.mp hm with ⟨hm_sm, hm1_sm⟩
  rcases isTwinSmooth_iff_and.mp hM with ⟨hM_sm, hM1_sm⟩
  have hM_pos : 0 < M := isSmoothNat_pos hM_sm
  have hmul_eq : (M - m) * μ = m * (M + 1) := Nat.mul_div_cancel' hdvd
  have hμ_dvd : μ ∣ m * (M + 1) := ⟨M - m, by rw [← hmul_eq, mul_comm]⟩
  have hμ1_eq : (M - m) * (μ + 1) = (m + 1) * M := by
    have hsub_z : ((M - m : ℕ) : ℤ) = (M : ℤ) - (m : ℤ) := Int.ofNat_sub hmM.le
    have hmul_z : ((M : ℤ) - (m : ℤ)) * (μ : ℤ) = (m : ℤ) * ((M : ℤ) + 1) := by
      rw [← hsub_z]
      exact_mod_cast hmul_eq
    zify
    rw [hsub_z]
    linear_combination hmul_z
  have hμ1_dvd : (μ + 1) ∣ (m + 1) * M := ⟨M - m, by rw [← hμ1_eq, mul_comm]⟩
  have hμ_twin : IsTwinSmooth B μ :=
    isTwinSmooth_iff_and.mpr
      ⟨(hm_sm.mul hM1_sm).of_dvd hμ_dvd, (hm1_sm.mul hM_sm).of_dvd hμ1_dvd⟩
  have hrat :
      (μ : ℚ) / ((μ : ℚ) + 1) = (m : ℚ) / ((m : ℚ) + 1) * (((M : ℚ) + 1) / (M : ℚ)) := by
    have hsub_q : ((M - m : ℕ) : ℚ) = (M : ℚ) - (m : ℚ) := Nat.cast_sub hmM.le
    have hdiff_q : (M : ℚ) - (m : ℚ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmM.ne')
    have hμ_q : (μ : ℚ) = (m : ℚ) * ((M : ℚ) + 1) / ((M : ℚ) - (m : ℚ)) := by
      have h1 : ((M : ℚ) - (m : ℚ)) * (μ : ℚ) = (m : ℚ) * ((M : ℚ) + 1) := by
        rw [← hsub_q]
        exact_mod_cast hmul_eq
      exact (eq_div_iff hdiff_q).mpr (by rw [mul_comm]; exact h1)
    have hM_q : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
    have hm1_q : (m : ℚ) + 1 ≠ 0 := by positivity
    have hμ1_q : (μ : ℚ) + 1 ≠ 0 := by positivity
    have hden : (m : ℚ) * (M : ℚ) + (M : ℚ) ≠ 0 := by positivity
    rw [hμ_q]
    field_simp
    have hden_eq : (m : ℚ) * ((M : ℚ) + 1) + ((M : ℚ) - (m : ℚ)) =
        (m : ℚ) * (M : ℚ) + (M : ℚ) := by ring
    rw [hden_eq,
      show (m : ℚ) * (M : ℚ) * ((m : ℚ) + 1) = (m : ℚ) * ((m : ℚ) * (M : ℚ) + (M : ℚ)) by ring,
      mul_div_cancel_right₀ _ hden]
  have hle_sq : μ ≤ M ^ 2 := by
    have h1 : μ ≤ m * (M + 1) := Nat.div_le_self (m * (M + 1)) (M - m)
    have h2 : m * (M + 1) ≤ (M - 1) * (M + 1) := Nat.mul_le_mul_right (M + 1) (by omega)
    have h3 : (M - 1) * (M + 1) ≤ M ^ 2 := by zify [hM_pos]; nlinarith
    exact h1.trans (h2.trans h3)
  exact ⟨hμ_twin, hrat, hle_sq⟩

/-- Rational-equation form of the Conrey--Holmstrom--McLaughlin identity: if `(m, m + 1)` and
`(M, M + 1)` are twin `B`-smooth pairs with `m < M` and `μ : ℕ` satisfies
`μ / (μ + 1) = (m / (m + 1)) * ((M + 1) / M)`, then `(μ, μ + 1)` is twin `B`-smooth and
`μ ≤ M ^ 2`. -/
theorem isTwinSmooth_of_rat_mul_eq {B m M μ : ℕ}
    (hm : IsTwinSmooth B m) (hM : IsTwinSmooth B M) (hmM : m < M)
    (hμ : (μ : ℚ) / ((μ : ℚ) + 1) =
      (m : ℚ) / ((m : ℚ) + 1) * (((M : ℚ) + 1) / (M : ℚ))) :
    IsTwinSmooth B μ ∧ μ ≤ M ^ 2 := by
  have hM_pos : 0 < M := hM.pos
  have hM_q : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  have hm1_q : (m : ℚ) + 1 ≠ 0 := by positivity
  have hμ1_q : (μ : ℚ) + 1 ≠ 0 := by positivity
  have hcross_q : (μ : ℚ) * (((m : ℚ) + 1) * (M : ℚ)) =
      ((μ : ℚ) + 1) * ((m : ℚ) * ((M : ℚ) + 1)) := by
    rw [div_mul_div_comm, div_eq_div_iff hμ1_q (mul_ne_zero hm1_q hM_q)] at hμ
    linarith [hμ]
  have hcross_z : (μ : ℤ) * (((m : ℤ) + 1) * (M : ℤ)) =
      ((μ : ℤ) + 1) * ((m : ℤ) * ((M : ℤ) + 1)) := by
    exact_mod_cast hcross_q
  have hmul_z : ((M : ℤ) - (m : ℤ)) * (μ : ℤ) = (m : ℤ) * ((M : ℤ) + 1) := by
    linear_combination hcross_z
  have hmul : (M - m) * μ = m * (M + 1) := by
    have hsub_z : ((M - m : ℕ) : ℤ) = (M : ℤ) - (m : ℤ) := Int.ofNat_sub hmM.le
    rw [← hsub_z] at hmul_z
    exact Int.ofNat.inj hmul_z
  have hdvd : (M - m) ∣ m * (M + 1) := ⟨μ, hmul.symm⟩
  have hμ_eq : μ = m * (M + 1) / (M - m) := by
    have hpos : 0 < M - m := Nat.sub_pos_of_lt hmM
    exact (Nat.div_eq_of_eq_mul_right hpos hmul.symm).symm
  obtain ⟨htw, _, hle⟩ := conreyHolmstromMcLaughlin_identity hm hM hmM hdvd
  exact ⟨hμ_eq ▸ htw, hμ_eq ▸ hle⟩

/-- Polynomial sieve characterization for even powers `x ^ (2 * k) - 1` (`k ≥ 1`): the pair
`(x ^ (2 * k) - 1, x ^ (2 * k))` is twin `B`-smooth if and only if `x ^ k - 1`, `x`, and
`x ^ k + 1` are all `B`-smooth. -/
theorem isTwinSmooth_pow_two_mul_sub_one_iff {B x k : ℕ} (hk : 1 ≤ k) :
    IsTwinSmooth B (x ^ (2 * k) - 1) ↔
      IsSmoothNat B (x ^ k - 1) ∧ IsSmoothNat B x ∧ IsSmoothNat B (x ^ k + 1) := by
  have hfac : x ^ (2 * k) - 1 = (x ^ k - 1) * (x ^ k + 1) := by
    rw [mul_comm, pow_mul]
    simpa [one_pow, mul_comm] using Nat.sq_sub_sq (x ^ k) 1
  constructor
  · intro h
    rcases isTwinSmooth_iff_and.mp h with ⟨hsub2, hpow2⟩
    have hpos2 : 0 < x ^ (2 * k) - 1 := isSmoothNat_pos hsub2
    have hsucc : x ^ (2 * k) - 1 + 1 = x ^ (2 * k) := Nat.sub_add_cancel (by omega)
    rw [hsucc] at hpow2
    refine ⟨hsub2.of_dvd ⟨x ^ k + 1, hfac⟩, (isSmoothNat_pow_iff (by omega : 1 ≤ 2 * k)).mp hpow2,
      hsub2.of_dvd ⟨x ^ k - 1, by rw [hfac, mul_comm]⟩⟩
  · rintro ⟨hsub, hx, hadd⟩
    have hsub_pos : 0 < x ^ k - 1 := isSmoothNat_pos hsub
    have hxk_gt1 : 1 < x ^ k := by omega
    have hgt1 : 1 < x ^ (2 * k) := by rw [mul_comm, pow_mul]; exact one_lt_pow₀ hxk_gt1 (by decide)
    have hsucc : x ^ (2 * k) - 1 + 1 = x ^ (2 * k) := Nat.sub_add_cancel (by omega)
    rw [isTwinSmooth_iff_and, hsucc, hfac]
    exact ⟨hsub.mul hadd, hx.pow (2 * k)⟩

/-- Polynomial sieve implication for `x ^ (2 * k) - 1` (`k ≥ 1`): if `x ^ k - 1`, `x`, and
`x ^ k + 1` are `B`-smooth, then `(x ^ (2 * k) - 1, x ^ (2 * k))` is twin `B`-smooth. -/
theorem isTwinSmooth_pow_two_mul_sub_one {B x k : ℕ} (hk : 1 ≤ k)
    (hsub : IsSmoothNat B (x ^ k - 1)) (hx : IsSmoothNat B x) (hadd : IsSmoothNat B (x ^ k + 1)) :
    IsTwinSmooth B (x ^ (2 * k) - 1) :=
  (isTwinSmooth_pow_two_mul_sub_one_iff hk).mpr ⟨hsub, hx, hadd⟩

/-- Quadratic polynomial sieve characterization (`k = 1`): `(x ^ 2 - 1, x ^ 2)` is twin
`B`-smooth if and only if `x - 1`, `x`, and `x + 1` are all `B`-smooth. -/
theorem isTwinSmooth_sq_sub_one_iff {B x : ℕ} :
    IsTwinSmooth B (x ^ 2 - 1) ↔
      IsSmoothNat B (x - 1) ∧ IsSmoothNat B x ∧ IsSmoothNat B (x + 1) := by
  simpa using isTwinSmooth_pow_two_mul_sub_one_iff (B := B) (x := x) (k := 1) le_rfl

/-- Quadratic polynomial sieve implication (`k = 1`): if `x - 1`, `x`, and `x + 1` are
`B`-smooth, then `(x ^ 2 - 1, x ^ 2)` is twin `B`-smooth. -/
theorem isTwinSmooth_sq_sub_one {B x : ℕ}
    (hsub : IsSmoothNat B (x - 1)) (hx : IsSmoothNat B x) (hadd : IsSmoothNat B (x + 1)) :
    IsTwinSmooth B (x ^ 2 - 1) :=
  isTwinSmooth_sq_sub_one_iff.mpr ⟨hsub, hx, hadd⟩

end BitlengthCHMAndSieve

/-! ### Solution Parity and Even-Discriminant Reduction -/

section ParityAndEvenDelta

/-- Every integer solution `(x, y)` to `x ^ 2 - 2 * Δ * y ^ 2 = 1` with `Squarefree Δ` has
`Odd x` and `Even y`. -/
theorem odd_x_and_even_y_of_twin_pell {Δ x y : ℕ} (hΔ : Squarefree Δ)
    (heq : (x : ℤ) ^ 2 - 2 * (Δ : ℤ) * (y : ℤ) ^ 2 = 1) :
    Odd x ∧ Even y := by
  have hx_odd : Odd x := by
    rcases Nat.even_or_odd x with ⟨k, rfl⟩ | hx
    · exfalso
      push_cast at heq
      have h2 : (2 : ℤ) ∣ 1 := ⟨2 * (k : ℤ) ^ 2 - (Δ : ℤ) * (y : ℤ) ^ 2, by linear_combination -heq⟩
      omega
    · exact hx
  refine ⟨hx_odd, ?_⟩
  obtain ⟨m, rfl⟩ := hx_odd
  push_cast at heq
  have hmul : Δ * y ^ 2 = 2 * (m * (m + 1)) := by
    have h2 : 2 * ((Δ : ℤ) * (y : ℤ) ^ 2) = 2 * (2 * ((m : ℤ) * ((m : ℤ) + 1))) := by
      linear_combination -heq
    exact Int.ofNat.inj (mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h2)
  have h4_dvd : 2 ^ 2 ∣ Δ * y ^ 2 := by
    obtain ⟨k, hk⟩ := Nat.even_mul_succ_self m
    exact ⟨k, by rw [hmul, hk]; ring⟩
  by_contra hy_not_even
  have hcop : Nat.Coprime (2 ^ 2) (y ^ 2) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (mt even_iff_two_dvd.mpr hy_not_even)).pow 2 2
  have h4_dvd_Δ : 2 * 2 ∣ Δ := by simpa [sq] using hcop.dvd_of_dvd_mul_right h4_dvd
  exact Nat.prime_two.ne_one (Nat.isUnit_iff.mp (hΔ 2 h4_dvd_Δ))

/-- An integer `2 * D'` is squarefree if and only if `D'` is squarefree and odd. -/
theorem squarefree_two_mul_iff {D' : ℕ} :
    Squarefree (2 * D') ↔ Squarefree D' ∧ Odd D' := by
  by_cases hodd : Odd D'
  · have hnot : ¬ 2 ∣ D' := mt even_iff_two_dvd.mpr (Nat.not_even_iff_odd.mpr hodd)
    have hcop : Nat.Coprime 2 D' := Nat.prime_two.coprime_iff_not_dvd.mpr hnot
    rw [Nat.squarefree_mul hcop]
    simp [Nat.prime_two.squarefree, hodd]
  · obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp hodd
    have hnot : ¬ Squarefree (2 * (k + k)) := fun h ↦
      Nat.prime_two.ne_one (Nat.isUnit_iff.mp (h 2 ⟨k, by ring⟩))
    simp [hnot, hodd]

/-- When `Δ = 2 * D'`, `(x, y)` solves `x ^ 2 - 2 * Δ * y ^ 2 = 1` if and only if `(x, 2 * y)`
solves `x ^ 2 - D' * Y ^ 2 = 1`. -/
theorem pell_two_mul_iff {Δ D' x y : ℤ} (hΔ : Δ = 2 * D') :
    x ^ 2 - 2 * Δ * y ^ 2 = 1 ↔ x ^ 2 - D' * (2 * y) ^ 2 = 1 := by
  subst hΔ
  ring_nf

/-- When `Δ = 2 * D'`, `(x, Y)` comes from a solution `(x, y)` of `x ^ 2 - 2 * Δ * y ^ 2 = 1`
via `Y = 2 * y` if and only if `(x, Y)` solves `x ^ 2 - D' * Y ^ 2 = 1` with `Even Y`. -/
theorem pell_two_mul_iff_even {Δ D' : ℕ} (hΔ : Δ = 2 * D') (x Y : ℕ) :
    (∃ y : ℕ, Y = 2 * y ∧ (x : ℤ) ^ 2 - 2 * (Δ : ℤ) * (y : ℤ) ^ 2 = 1) ↔
      (x : ℤ) ^ 2 - (D' : ℤ) * (Y : ℤ) ^ 2 = 1 ∧ Even Y := by
  have hΔz : (Δ : ℤ) = 2 * (D' : ℤ) := by exact_mod_cast hΔ
  constructor
  · rintro ⟨y, rfl, hpell⟩
    refine ⟨?_, ⟨y, by omega⟩⟩
    push_cast
    exact (pell_two_mul_iff hΔz).mp hpell
  · rintro ⟨hpell, ⟨y, rfl⟩⟩
    refine ⟨y, by omega, ?_⟩
    rw [pell_two_mul_iff hΔz]
    push_cast [show y + y = 2 * y by omega] at hpell ⊢
    exact hpell

end ParityAndEvenDelta

/-! ### Explicit Bijection Between Twin `B`-Smooth Pairs and Pell Triples -/

section TwinPellCorrespondence

/-- The set `Q` of positive `B`-smooth integers. -/
def smoothPosSet (B : ℕ) : Set ℕ :=
  {m | IsSmoothNat B m}

/-- Definitional unfolding of `smoothPosSet`. -/
theorem smoothPosSet_def (B : ℕ) : smoothPosSet B = {m | IsSmoothNat B m} := by
  rfl

/-- Membership characterization of `smoothPosSet`. -/
@[simp, grind =]
theorem mem_smoothPosSet {B m : ℕ} : m ∈ smoothPosSet B ↔ IsSmoothNat B m :=
  Iff.rfl

/-- The finite set `Q'` of squarefree `B`-smooth positive integers other than `2`. -/
def pellDeltaFinset (B : ℕ) : Finset ℕ :=
  (Nat.squarefreeSmoothFinset B).erase 2

/-- Definitional unfolding of `pellDeltaFinset`. -/
theorem pellDeltaFinset_def (B : ℕ) :
    pellDeltaFinset B = (Nat.squarefreeSmoothFinset B).erase 2 := by
  rfl

/-- Membership characterization of `pellDeltaFinset`. -/
@[simp, grind =]
theorem mem_pellDeltaFinset {B Δ : ℕ} :
    Δ ∈ pellDeltaFinset B ↔ Squarefree Δ ∧ IsSmoothNat B Δ ∧ Δ ≠ 2 := by
  rw [pellDeltaFinset_def, Finset.mem_erase, Nat.mem_squarefreeSmoothFinset_iff,
    isSmoothNat_iff_mem_smoothNumbers]
  tauto

/-- For every `Δ ∈ pellDeltaFinset B`, the integer `2 * (Δ : ℤ)` is not a square. -/
theorem not_isSquare_two_mul_of_mem_pellDeltaFinset {B Δ : ℕ} (hΔ : Δ ∈ pellDeltaFinset B) :
    ¬ IsSquare (2 * (Δ : ℤ)) := by
  rcases mem_pellDeltaFinset.mp hΔ with ⟨hsq, _, hne2⟩
  rintro ⟨k, hk⟩
  set n : ℕ := k.natAbs
  have h2Δ : 2 * Δ = n ^ 2 := by
    zify
    have hkn : (k : ℤ) * (k : ℤ) = (n : ℤ) ^ 2 := by
      rw [sq, ← Int.natAbs_mul_self]
      rfl
    linarith
  obtain ⟨m, hm⟩ := Nat.prime_two.dvd_of_dvd_pow ⟨Δ, h2Δ.symm⟩
  have hΔ_eq : Δ = 2 * m ^ 2 := by
    rw [hm] at h2Δ
    nlinarith
  obtain rfl : m = 1 := Nat.isUnit_iff.mp (hsq m ⟨2, by rw [hΔ_eq]; ring⟩)
  omega

/-- Cardinality of `pellDeltaFinset B` for `2 ≤ B`: `2 ^ Nat.primeCounting B - 1`. -/
theorem card_pellDeltaFinset {B : ℕ} (hB : 2 ≤ B) :
    (pellDeltaFinset B).card = 2 ^ Nat.primeCounting B - 1 := by
  have h2_mem : 2 ∈ Nat.squarefreeSmoothFinset B :=
    Nat.mem_squarefreeSmoothFinset_iff.mpr
      ⟨Nat.prime_two.squarefree, isSmoothNat_of_le (by decide) hB⟩
  rw [pellDeltaFinset_def, Finset.card_erase_of_mem h2_mem, Nat.card_squarefreeSmoothFinset]

/-- The set `P` of triples `(Δ, x, y)` with `Δ ∈ pellDeltaFinset B`, `0 < x`, `IsSmoothNat B y`,
and `x ^ 2 - 2 * Δ * y ^ 2 = 1`. -/
def pellTwinTripleSet (B : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {t | t.1 ∈ pellDeltaFinset B ∧ 0 < t.2.1 ∧ IsSmoothNat B t.2.2 ∧
    (t.2.1 : ℤ) ^ 2 - 2 * (t.1 : ℤ) * (t.2.2 : ℤ) ^ 2 = 1}

/-- Definitional unfolding of `pellTwinTripleSet`. -/
theorem pellTwinTripleSet_def (B : ℕ) :
    pellTwinTripleSet B =
      {t | t.1 ∈ pellDeltaFinset B ∧ 0 < t.2.1 ∧ IsSmoothNat B t.2.2 ∧
        (t.2.1 : ℤ) ^ 2 - 2 * (t.1 : ℤ) * (t.2.2 : ℤ) ^ 2 = 1} := by
  rfl

/-- Membership characterization of `pellTwinTripleSet`. -/
@[simp, grind =]
theorem mem_pellTwinTripleSet {B : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ pellTwinTripleSet B ↔
      t.1 ∈ pellDeltaFinset B ∧ 0 < t.2.1 ∧ IsSmoothNat B t.2.2 ∧
        (t.2.1 : ℤ) ^ 2 - 2 * (t.1 : ℤ) * (t.2.2 : ℤ) ^ 2 = 1 :=
  Iff.rfl

/-- The set `T` of natural numbers `m` giving twin `B`-smooth pairs `(m, m + 1)`. -/
def twinSmoothSet (B : ℕ) : Set ℕ :=
  {m | IsTwinSmooth B m}

/-- Definitional unfolding of `twinSmoothSet`. -/
theorem twinSmoothSet_def (B : ℕ) : twinSmoothSet B = {m | IsTwinSmooth B m} := by
  rfl

/-- Membership characterization of `twinSmoothSet`. -/
@[simp, grind =]
theorem mem_twinSmoothSet {B m : ℕ} : m ∈ twinSmoothSet B ↔ IsTwinSmooth B m :=
  Iff.rfl

/-- Any twin `B`-smooth integer `m` forces `2 ≤ B`. -/
theorem two_le_of_isTwinSmooth {B m : ℕ} (hm : IsTwinSmooth B m) : 2 ≤ B := by
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self m
  exact (isSmoothNat_iff_pos_and_prime_le.mp hm).2 2 Nat.prime_two ⟨k, by omega⟩

private lemma two_le_of_mem_pellTwinTripleSet {B : ℕ} {t : ℕ × ℕ × ℕ}
    (ht : t ∈ pellTwinTripleSet B) : 2 ≤ B := by
  rcases mem_pellTwinTripleSet.mp ht with ⟨hΔ, _, hy, hpell⟩
  rcases mem_pellDeltaFinset.mp hΔ with ⟨_, hΔ_sm, _⟩
  by_contra! hB
  have eq_one_of_le : ∀ {z : ℕ}, IsSmoothNat B z → z = 1 := by
    intro z hz
    rcases isSmoothNat_iff_pos_and_prime_le.mp hz with ⟨_, hz_p⟩
    by_contra hne
    obtain ⟨p, hp, hpz⟩ := Nat.exists_prime_and_dvd hne
    have := hp.two_le
    have := hz_p p hp hpz
    omega
  rw [eq_one_of_le hΔ_sm, eq_one_of_le hy] at hpell
  have hx2 : t.2.1 ^ 2 = 3 := by zify; linear_combination hpell
  have hx_le2 : t.2.1 ≤ 2 := by nlinarith
  interval_cases t.2.1 <;> simp at hx2

private lemma squarefreeCore_two_mul_consec_ne_two {m : ℕ} (hm : 0 < m) :
    Nat.squarefreeCore (2 * m * (m + 1)) ≠ 2 := by
  intro h2
  set y := Nat.squareRootPart (2 * m * (m + 1))
  have hmul := Nat.squarefreeCore_mul_sq_squareRootPart (2 * m * (m + 1))
  rw [h2] at hmul
  have hy_sq : y ^ 2 = m * (m + 1) := mul_left_cancel₀ two_ne_zero (by rw [hmul]; ring)
  rcases le_or_gt y m with hym | hmy
  · have h1 : y ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hym 2
    nlinarith
  · have h1 : (m + 1) ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left hmy 2
    nlinarith

/-- Explicit equivalence between `pellTwinTripleSet B` and `twinSmoothSet B`, mapping
`(Δ, x, y)` to `(x - 1) / 2` and `m` to
`(Nat.squarefreeCore (2 * m * (m + 1)), 2 * m + 1, Nat.squareRootPart (2 * m * (m + 1)))`. -/
def twinPellEquiv (B : ℕ) : pellTwinTripleSet B ≃ twinSmoothSet B where
  toFun t := ⟨(t.1.2.1 - 1) / 2, by
    have hB : 2 ≤ B := two_le_of_mem_pellTwinTripleSet t.2
    rcases mem_pellTwinTripleSet.mp t.2 with ⟨hΔ, hx, hy, hpell⟩
    rcases mem_pellDeltaFinset.mp hΔ with ⟨hsq, hΔ_sm, _⟩
    obtain ⟨hx_odd, hy_even⟩ := odd_x_and_even_y_of_twin_pell hsq hpell
    set m := (t.1.2.1 - 1) / 2
    have hx_eq : t.1.2.1 = 2 * m + 1 := by obtain ⟨k, hk⟩ := hx_odd; omega
    obtain ⟨y', hy'⟩ := hy_even
    have hy'_sm : IsSmoothNat B y' := hy.of_dvd ⟨2, by omega⟩
    have h2_sm : IsSmoothNat B 2 := isSmoothNat_of_le (by decide) hB
    have hmm1 : m * (m + 1) = 2 * t.1.1 * y' ^ 2 := by
      have h1 : (t.1.2.1 : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hx_eq
      have h2 : (t.1.2.2 : ℤ) = 2 * (y' : ℤ) := by exact_mod_cast (by omega : t.1.2.2 = 2 * y')
      rw [h1, h2] at hpell
      have h4 : 4 * ((m : ℤ) * ((m : ℤ) + 1)) = 4 * (2 * (t.1.1 : ℤ) * (y' : ℤ) ^ 2) := by
        linear_combination hpell
      exact Int.ofNat.inj (mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0) h4)
    rw [mem_twinSmoothSet, isTwinSmooth_def, hmm1]
    exact (h2_sm.mul hΔ_sm).mul (hy'_sm.pow 2)⟩
  invFun m :=
    ⟨(Nat.squarefreeCore (2 * (m : ℕ) * ((m : ℕ) + 1)), 2 * (m : ℕ) + 1,
        Nat.squareRootPart (2 * (m : ℕ) * ((m : ℕ) + 1))), by
      have hm_twin : IsTwinSmooth B (m : ℕ) := m.2
      have hm_pos : 0 < (m : ℕ) := hm_twin.pos
      have hB : 2 ≤ B := two_le_of_isTwinSmooth hm_twin
      have h2_sm : IsSmoothNat B 2 := isSmoothNat_of_le (by decide) hB
      have hprod_sm : IsSmoothNat B (2 * (m : ℕ) * ((m : ℕ) + 1)) := by
        rw [mul_assoc]
        exact h2_sm.mul hm_twin
      have hprod_ne : 2 * (m : ℕ) * ((m : ℕ) + 1) ≠ 0 :=
        Nat.mul_ne_zero (Nat.mul_ne_zero two_ne_zero hm_pos.ne') (Nat.succ_ne_zero _)
      refine mem_pellTwinTripleSet.mpr ⟨mem_pellDeltaFinset.mpr ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · exact Nat.squarefree_squarefreeCore hprod_ne
      · exact Nat.squarefreeCore_mem_smoothNumbers hprod_sm
      · exact squarefreeCore_two_mul_consec_ne_two hm_pos
      · exact Nat.succ_pos _
      · exact Nat.squareRootPart_mem_smoothNumbers hprod_sm
      · dsimp only
        have hmul :
            (Nat.squarefreeCore (2 * (m : ℕ) * ((m : ℕ) + 1)) : ℤ) *
              (Nat.squareRootPart (2 * (m : ℕ) * ((m : ℕ) + 1)) : ℤ) ^ 2 =
              2 * ((m : ℕ) : ℤ) * (((m : ℕ) : ℤ) + 1) := by
          exact_mod_cast Nat.squarefreeCore_mul_sq_squareRootPart (2 * (m : ℕ) * ((m : ℕ) + 1))
        push_cast
        rw [mul_assoc (2 : ℤ), hmul]
        ring⟩
  left_inv t := by
    rcases t with ⟨⟨Δ, x, y⟩, ht⟩
    rcases mem_pellTwinTripleSet.mp ht with ⟨hΔ, hx, hy, hpell⟩
    rcases mem_pellDeltaFinset.mp hΔ with ⟨hsq, _, _⟩
    obtain ⟨hx_odd, _⟩ := odd_x_and_even_y_of_twin_pell hsq hpell
    rcases hx_odd with ⟨k, rfl⟩
    set m := (2 * k + 1 - 1) / 2
    have hx_eq : 2 * k + 1 = 2 * m + 1 := by omega
    have hy_pos : 0 < y := isSmoothNat_pos hy
    have hm_pos : 0 < m := by
      by_contra! hm0
      have hk0 : k = 0 := by omega
      subst hk0
      have hpell' : Δ = 0 ∨ y = 0 := by simpa using hpell
      have hΔ_pos : 0 < Δ := isSmoothNat_pos (mem_pellDeltaFinset.mp hΔ).2.1
      rcases hpell' with rfl | rfl <;> omega
    have hmul : Δ * y ^ 2 = 2 * m * (m + 1) := by
      have h1 : ((2 * k + 1 : ℕ) : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hx_eq
      rw [h1] at hpell
      have h2 : 2 * ((Δ : ℤ) * (y : ℤ) ^ 2) = 2 * (2 * (m : ℤ) * ((m : ℤ) + 1)) := by
        linear_combination -hpell
      exact Int.ofNat.inj (mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h2)
    have hprod_ne : 2 * m * (m + 1) ≠ 0 :=
      Nat.mul_ne_zero (Nat.mul_ne_zero two_ne_zero hm_pos.ne') (Nat.succ_ne_zero _)
    obtain ⟨hΔ_eq, hy_eq⟩ :=
      Nat.eq_squarefreeCore_and_squareRootPart_of_mul_sq_eq hprod_ne hsq hy_pos hmul
    ext <;> dsimp
    · exact hΔ_eq.symm
    · exact hx_eq.symm
    · exact hy_eq.symm
  right_inv m := by ext; dsimp; omega

/-- Forward evaluation of `twinPellEquiv`. -/
@[simp]
theorem twinPellEquiv_apply (B : ℕ) (t : pellTwinTripleSet B) :
    (twinPellEquiv B t : ℕ) = (t.1.2.1 - 1) / 2 := by
  rfl

/-- Inverse evaluation of `twinPellEquiv`. -/
@[simp]
theorem twinPellEquiv_symm_apply (B : ℕ) (m : twinSmoothSet B) :
    ((twinPellEquiv B).symm m : ℕ × ℕ × ℕ) =
      (Nat.squarefreeCore (2 * (m : ℕ) * ((m : ℕ) + 1)), 2 * (m : ℕ) + 1,
        Nat.squareRootPart (2 * (m : ℕ) * ((m : ℕ) + 1))) := by
  rfl

end TwinPellCorrespondence

end Papers.arxiv_2211_04315
