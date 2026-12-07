module

public import Papers.arxiv_2206_13995.Table1Row5Cayley
public import Papers.arxiv_2206_13995.ConstacyclicBCH
public import Papers.arxiv_2206_13995.BallVilarCodes

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Table 1 Row 5 MDS EAQEC Codes: Odd Dimension (`n = (q ^ 2 + 1) / 5`)

This module formalizes Row 5 of Table 1 in Hao Chen, *"New MDS Entanglement-Assisted Quantum
Codes from MDS Hermitian Self-Orthogonal Codes"* (`arXiv:2206.13995v5`, `main.tex:253`) for all
odd `k` with `7 ≤ q`, `q % 20 = 3 ∨ q % 20 = 7`, `1 ≤ k ≤ (q + 3) / 2`, and `0 ≤ h ≤ k`, under
standard Lean axioms:

* For `(q, k) ≠ (7, 5)` (`table1_row5_constacyclic`): `(q + 1)`-constacyclic BCH codes of length
  `n = (q ^ 2 + 1) / 5` over `𝔽_{q^2}` (Kai–Zhu–Li 2014, Theorem 3.2), proved MDS via the
  constacyclic BCH bound in `ConstacyclicBCH.lean` and Hermitian self-orthogonal via an explicit
  cyclotomic-exponent divisibility obstruction.
* For `(q, k) = (7, 5)` (`table1_row5_q7` from `Table1Row5Cayley`): Cayley unitary `[10, 5, 6]_{49}`
  construction.

## Source correspondence

* `main.tex`:
  * Section 3, Table 1, Row 5 (line 253, odd `k` at `q ≥ 7`) -> `table1_row5_odd`.
-/

namespace Papers.arxiv_2206_13995

public section

noncomputable section

open Polynomial

/-! ### 1. Finite-field, EAQECC, and Row 5 arithmetic helpers -/

section Helpers

private lemma sq_sub_one_eq {q : ℕ} (hq : 1 ≤ q) : q ^ 2 - 1 = (q + 1) * (q - 1) := by
  zify [hq, show 1 ≤ q ^ 2 by nlinarith]; ring

/-- Construct an entanglement-assisted quantum MDS `[[n, n - k - h, k + 1, k - h]]_q` code over
`fixedSubfield q hq` from any `[n, k, n - k + 1]_{q^2}` Hermitian self-orthogonal MDS code. -/
lemma eaqecc_of_hermitianSO_mds {F : Type*} [Field F] [Finite F] [DecidableEq F]
    {q n k h : ℕ} (hq : Nat.card F = q ^ 2) (hq3 : 3 ≤ q) {code : TauCeti.LinearCode F (Fin n)}
    (hso : code.IsHermitianSelfOrthogonal q hq) (hmds : TauCeti.IsMDS code)
    (hfin : Module.finrank F code = k) (hk_lt : k < n) (hh : h ≤ k) :
    ∃ S : Submodule (fixedSubfield q hq)
        ((Fin n → fixedSubfield q hq) × (Fin n → fixedSubfield q hq)),
      TauCeti.IsEAQECCMDS S ∧ TauCeti.eaqeccLogicalDim S = n - k - h ∧
        TauCeti.eaqeccMinDist S = k + 1 ∧ TauCeti.eaqeccEbits S = k - h := by
  have hbot : code ≠ ⊥ := ((TauCeti.isMDS_def code).mp hmds).1
  have htop : code ≠ ⊤ := fun h1 ↦ by
    have := hfin; rw [h1, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
    omega
  have hdual_dist : ((code.hermitianDual q hq : Set (Fin n → F))).hammingMinDist = k + 1 := by
    rw [hammingMinDist_hermitianDual,
      ((TauCeti.isMDS_iff_isMDS_euclideanDual hbot htop).mp hmds).hammingMinDist_eq,
      Fintype.card_fin]
    have := Submodule.finrank_add_finrank_euclideanDual code; rw [hfin, Fintype.card_fin] at this
    omega
  obtain ⟨S, hS1, hS2, hS3, hS4⟩ :=
    corollary_3_1_mds hq hq3 hso hmds htop (h := h) (by rw [hfin]; exact hh)
  refine ⟨S, hS1, ?_, ?_, ?_⟩ <;> [rwa [Fintype.card_fin, hfin] at hS2;
    rwa [hdual_dist] at hS3; rwa [hfin] at hS4]

private lemma exists_unit_orderOf_eq {F : Type*} [Field F] [Finite F] {d : ℕ}
    (hd : d ∣ Nat.card Fˣ) : ∃ β : Fˣ, orderOf β = d := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ); obtain ⟨k, hk⟩ := hd
  have hcard_pos : 0 < Nat.card Fˣ := Nat.card_pos
  have hk0 : k ≠ 0 := fun h ↦ by simp [h] at hk; omega
  exact ⟨g ^ k, by rw [orderOf_pow' g hk0, hg, hk, Nat.gcd_eq_right (dvd_mul_left k d),
    Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hk0)]⟩

private lemma sum_fin_pow_eq_zero {F : Type*} [Field F] {γ : F} {n : ℕ}
    (hγn : γ ^ n = 1) (hγ1 : γ ≠ 1) : ∑ i : Fin n, γ ^ i.1 = 0 := by
  rw [Fin.sum_univ_eq_sum_range]
  have h := geom_sum_mul γ n; rw [hγn, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hγ1)

private lemma exists_prime_pow_of_natCard_eq_sq {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) :
    ∃ p e : ℕ, Nat.Prime p ∧ 0 < e ∧ q = p ^ e ∧ CharP F p := by
  let := Fintype.ofFinite F; obtain ⟨k, hp, hcard⟩ := FiniteField.card F (ringChar F)
  obtain ⟨e, _, hqe⟩ := (Nat.dvd_prime_pow hp).mp
    ⟨q, by rw [← Nat.card_eq_fintype_card.trans hcard, hq, sq]⟩
  exact ⟨ringChar F, e, hp, Nat.pos_of_ne_zero fun h0 ↦ by
    have h1 := FiniteField.one_lt_of_natCard_eq_sq hq; simp [hqe, h0] at h1,
    hqe, ringChar.charP F⟩

private lemma exists_map_eq_of_pow_sq_coeff {F K : Type*} [Field F] [Finite F] [Field K]
    [Algebra F K] {q : ℕ} (hq : Nat.card F = q ^ 2) (P : K[X])
    (hP : ∀ d : ℕ, (P.coeff d) ^ (q ^ 2) = P.coeff d) :
    ∃ p : F[X], p.map (algebraMap F K) = P := by
  let := Fintype.ofFinite F
  choose c hc using fun d ↦
    (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap (K := F) (P.coeff d)).mp
      (hq ▸ hP d)
  refine ⟨∑ d ∈ Finset.range (P.natDegree + 1), C (c d) * X ^ d, ?_⟩
  rw [Polynomial.map_sum]
  calc ∑ d ∈ Finset.range (P.natDegree + 1), (C (c d) * X ^ d).map (algebraMap F K)
      = ∑ d ∈ Finset.range (P.natDegree + 1), monomial d (P.coeff d) :=
        Finset.sum_congr rfl fun d _ ↦ by simp [hc, C_mul_X_pow_eq_monomial]
    _ = P := (Polynomial.as_sum_range' P (P.natDegree + 1) (Nat.lt_succ_self _)).symm

private lemma sum_pow_prime_pow {R ι : Type*} [CommSemiring R] (s : Finset ι) (p e : ℕ)
    [Fact (Nat.Prime p)] [CharP R p] (f : ι → R) :
    (∑ i ∈ s, f i) ^ (p ^ e) = ∑ i ∈ s, f i ^ (p ^ e) := by
  have : ExpChar R p := expChar_prime R p
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, pow_mul, ih, ← frobenius_def, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [frobenius_def, ← pow_mul]

private lemma fin_eq_of_int_dvd {n : ℕ} (i j : Fin n)
    (hdvd : (n : ℤ) ∣ (i.1 : ℤ) - j.1) : i = j := by
  obtain ⟨t, ht⟩ := hdvd
  have hi : (0 : ℤ) ≤ i.1 ∧ (i.1 : ℤ) < n := ⟨Nat.cast_nonneg _, Int.ofNat_lt.mpr i.2⟩
  have hj : (0 : ℤ) ≤ j.1 ∧ (j.1 : ℤ) < n := ⟨Nat.cast_nonneg _, Int.ofNat_lt.mpr j.2⟩
  have ht0 : t = 0 := by rcases show t ≤ -1 ∨ t = 0 ∨ 1 ≤ t by omega with h | rfl | h <;> nlinarith
  exact Fin.ext (by exact_mod_cast show (i.1 : ℤ) = j.1 by rw [ht0] at ht; linarith)

/-- Divisibility and size properties of the Table 1 Row 5 block length `n = (q ^ 2 + 1) / 5`
when `7 ≤ q` and `q % 20 = 3 ∨ q % 20 = 7`. -/
lemma row5_n_props {q : ℕ} (hq7 : 7 ≤ q) (hqmod : q % 20 = 3 ∨ q % 20 = 7) :
    5 ∣ q ^ 2 + 1 ∧ 2 ∣ (q ^ 2 + 1) / 5 ∧ q - 1 < (q ^ 2 + 1) / 5 ∧
      4 ∣ q + 1 ∧ 2 ∣ q - 1 := by
  rcases hqmod with h3 | h7
  · obtain ⟨m, hm⟩ : ∃ m, q = 20 * m + 3 := ⟨q / 20, by omega⟩
    have h5 : q ^ 2 + 1 = 5 * (2 * (40 * m ^ 2 + 12 * m + 1)) := by rw [hm]; ring
    have hdiv5 : (q ^ 2 + 1) / 5 = 2 * (40 * m ^ 2 + 12 * m + 1) := by rw [h5]; omega
    have hq1 : q - 1 = 20 * m + 2 := by omega
    have hm1 : 1 ≤ m := by omega
    refine ⟨⟨_, h5⟩, ⟨_, hdiv5⟩, by rw [hdiv5, hq1]; nlinarith, ⟨5 * m + 1, by omega⟩,
      ⟨10 * m + 1, by omega⟩⟩
  · obtain ⟨m, hm⟩ : ∃ m, q = 20 * m + 7 := ⟨q / 20, by omega⟩
    have h5 : q ^ 2 + 1 = 5 * (2 * (40 * m ^ 2 + 28 * m + 5)) := by rw [hm]; ring
    have hdiv5 : (q ^ 2 + 1) / 5 = 2 * (40 * m ^ 2 + 28 * m + 5) := by rw [h5]; omega
    have hq1 : q - 1 = 20 * m + 6 := by omega
    refine ⟨⟨_, h5⟩, ⟨_, hdiv5⟩, by rw [hdiv5, hq1]; nlinarith, ⟨5 * m + 2, by omega⟩,
      ⟨10 * m + 3, by omega⟩⟩

/-- Over a field `F` of cardinality `q ^ 2` (`7 ≤ q`, `q % 20 = 3 ∨ q % 20 = 7`), the Row 5
block length `(q ^ 2 + 1) / 5` is nonzero in `F`. -/
lemma row5_n_cast_ne_zero {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) (hq7 : 7 ≤ q) (hqmod : q % 20 = 3 ∨ q % 20 = 7) :
    (((q ^ 2 + 1) / 5 : ℕ) : F) ≠ 0 := by
  obtain ⟨h5, _⟩ := row5_n_props hq7 hqmod
  obtain ⟨p, e, hp, he0, hqp, _⟩ := exists_prime_pow_of_natCard_eq_sq hq
  rw [Ne, CharP.cast_eq_zero_iff F p ((q ^ 2 + 1) / 5)]
  intro hdiv
  have hpn5 : p ∣ 5 * ((q ^ 2 + 1) / 5) := dvd_mul_of_dvd_right hdiv 5
  rw [Nat.mul_div_cancel' h5] at hpn5
  have hpq : p ∣ q ^ 2 := by rw [hqp, ← pow_mul]; exact dvd_pow_self p (by omega)
  exact hp.not_dvd_one ((Nat.dvd_add_right hpq).mp hpn5)

end Helpers

/-! ### 2. Table 1, Row 5 (odd `k`, `q ≥ 7`) -/

section Table1Row5Odd

private lemma not_dvd_row5_exp {q k l n m : ℕ} (hq7 : 7 ≤ q) (hqmod : q % 20 = 3 ∨ q % 20 = 7)
    (hn : n = (q ^ 2 + 1) / 5) (hm : n = 2 * m) (hk_eq : k = 2 * l + 1) (hk_ub : k ≤ (q + 3) / 2)
    (hne : ¬ (q = 7 ∧ k = 5)) (j₁ j₂ : ℤ) (hj₁ : -(l : ℤ) ≤ j₁ ∧ j₁ ≤ l)
    (hj₂ : -(l : ℤ) ≤ j₂ ∧ j₂ ≤ l) :
    ¬ ((n : ℤ) ∣ (m : ℤ) + (q : ℤ) * j₁ + j₂) := by
  rintro ⟨c, hc⟩
  obtain ⟨h5, _⟩ := row5_n_props hq7 hqmod
  have h5n : q ^ 2 + 1 = 10 * m := by
    have := Nat.mul_div_cancel' h5; rw [← hn, hm] at this; linarith
  have hn2 : (n : ℤ) = 2 * (m : ℤ) := by exact_mod_cast hm
  let u : ℤ := 2 * c - 1
  have hu_eq : (q : ℤ) * j₁ + j₂ = u * (m : ℤ) := by
    rw [hn2] at hc; dsimp [u]; linear_combination hc
  have hwlog : ∀ (j₁' j₂' : ℤ), -(l : ℤ) ≤ j₂' → j₂' ≤ l →
      (q : ℤ) * j₁' + j₂' = (m : ℤ) → False := fun j₁' j₂' hj₂a hj₂b heq ↦ by
    have hq2 : (q : ℤ) ^ 2 + 1 = 10 * (m : ℤ) := by exact_mod_cast h5n
    have hmul : (q : ℤ) * (q - 10 * j₁') = 10 * j₂' - 1 := by linear_combination hq2 - 10 * heq
    have hbd : -(3 * (q : ℤ)) < 10 * j₂' - 1 ∧ 10 * j₂' - 1 < 3 * q := by
      rcases eq_or_ne q 7 with rfl | hq_ne7
      · have : (l : ℤ) ≤ 1 := by exact_mod_cast (by omega : l ≤ 1)
        constructor <;> omega
      · have hq11 : 11 ≤ q := by rcases hqmod with h3 | h7 <;> omega
        have hl4 : 4 * l ≤ q + 1 := by omega
        have : 2 * (10 * (l : ℤ) + 1) < 2 * (3 * q) := by zify at hl4 hq11; linarith
        constructor <;> linarith
    have hq_pos : (0 : ℤ) < q := by exact_mod_cast (by omega : 0 < q)
    let d : ℤ := q - 10 * j₁'
    have hd_bd : -2 ≤ d ∧ d ≤ 2 := by
      rcases show d ≤ -3 ∨ -2 ≤ d ∧ d ≤ 2 ∨ 3 ≤ d by omega with h | h | h
      · have := Int.mul_le_mul_of_nonneg_left h hq_pos.le; change (q : ℤ) * d ≤ _ at this; linarith
      · exact h
      · have := Int.mul_le_mul_of_nonneg_left h hq_pos.le; change _ ≤ (q : ℤ) * d at this; linarith
    have hq_mod10 : (q : ℤ) % 10 = 3 ∨ (q : ℤ) % 10 = 7 := by
      rcases hqmod with h3 | h7 <;> [left; right] <;> omega
    omega
  have hlt3 : ((q : ℤ) + 1) * l < 3 * (m : ℤ) := by
    have hl4 : 4 * l ≤ q + 1 := by omega
    rcases show 11 ≤ q ∨ (q = 7 ∧ l ≤ 1) by rcases hqmod with h3 | h7 <;> omega with
      hq11 | ⟨rfl, hl1⟩
    · have hmul_z : 4 * ((q : ℤ) + 1) * l ≤ ((q : ℤ) + 1) ^ 2 := by
        exact_mod_cast (by nlinarith : 4 * (q + 1) * l ≤ (q + 1) ^ 2)
      have h6_z : 5 * ((q : ℤ) + 1) ^ 2 < 6 * ((q : ℤ) ^ 2 + 1) := by
        exact_mod_cast (by nlinarith : 5 * (q + 1) ^ 2 < 6 * (q ^ 2 + 1))
      have h5n_z : (q : ℤ) ^ 2 + 1 = 10 * (m : ℤ) := by exact_mod_cast h5n
      linarith
    · have hm5 : m = 5 := by omega
      rw [hm5]; have : (l : ℤ) ≤ 1 := by exact_mod_cast hl1
      push_cast; linarith
  have habs : -(((q : ℤ) + 1) * l) ≤ (q : ℤ) * j₁ + j₂ ∧
      (q : ℤ) * j₁ + j₂ ≤ ((q : ℤ) + 1) * l := by constructor <;> nlinarith
  have hm_pos : (0 : ℤ) < m := by
    have : 50 ≤ q ^ 2 + 1 := by nlinarith
    have : 10 ≤ n := by rw [hn]; omega
    exact_mod_cast (by omega : 0 < m)
  rcases show u ≤ -3 ∨ u = -1 ∨ u = 1 ∨ 3 ≤ u by omega with h | hu | hu | h
  · have := Int.mul_le_mul_of_nonneg_right h hm_pos.le; linarith
  · exact hwlog (-j₁) (-j₂) (by omega) (by omega) (by rw [hu] at hu_eq; linear_combination -hu_eq)
  · exact hwlog j₁ j₂ hj₂.1 hj₂.2 (by rw [hu] at hu_eq; linear_combination hu_eq)
  · have := Int.mul_le_mul_of_nonneg_right h hm_pos.le; linarith

/-- Involution `i ↦ (2 * i₀ - i) mod n` representing the `q ^ 2`-Frobenius permutation on
cyclotomic-coset indices. -/
private def row5Tau (n i₀ : ℕ) (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(2 * i₀ + n - i.1) % n, Nat.mod_lt _ hn⟩

private lemma row5Tau_mod (n i₀ : ℕ) (hn : 0 < n) (i : Fin n) :
    (n : ℤ) ∣ ((row5Tau n i₀ hn i).1 : ℤ) - (2 * (i₀ : ℤ) - i.1) := by
  have h1 : (row5Tau n i₀ hn i).1 + n * ((2 * i₀ + n - i.1) / n) = 2 * i₀ + n - i.1 :=
    Nat.mod_add_div _ _
  have h2 : i.1 ≤ 2 * i₀ + n := by have := i.2; omega
  refine ⟨1 - ((2 * i₀ + n - i.1) / n : ℤ), ?_⟩
  zify [h2] at h1; linarith

private lemma row5Tau_inv (n i₀ : ℕ) (hn : 0 < n) (i : Fin n) :
    row5Tau n i₀ hn (row5Tau n i₀ hn i) = i :=
  fin_eq_of_int_dvd _ i <| by
    have h1 := dvd_sub (row5Tau_mod n i₀ hn (row5Tau n i₀ hn i)) (row5Tau_mod n i₀ hn i)
    rwa [show ((row5Tau n i₀ hn (row5Tau n i₀ hn i)).1 : ℤ) -
        (2 * i₀ - (row5Tau n i₀ hn i).1) -
        ((row5Tau n i₀ hn i).1 - (2 * i₀ - i.1)) =
      (row5Tau n i₀ hn (row5Tau n i₀ hn i)).1 - i.1 by ring] at h1

/-- Generator polynomial construction for the Table 1 Row 5 `(q + 1)`-constacyclic BCH code of
length `n = (q ^ 2 + 1) / 5` and odd dimension `1 ≤ k ≤ (q + 3) / 2` (`(q, k) ≠ (7, 5)`),
proving its dimension `k`, Hermitian self-orthogonality, and MDS property. -/
theorem row5_constacyclic_genPoly
    {F K : Type*} [Field F] [Finite F] [DecidableEq F] [Field K] [Algebra F K]
    {q k : ℕ} (hq : Nat.card F = q ^ 2) (hq7 : 7 ≤ q) (hqmod : q % 20 = 3 ∨ q % 20 = 7)
    (hk_odd : Odd k) (hk1 : 1 ≤ k) (hk_ub : k ≤ (q + 3) / 2) (hne : ¬ (q = 7 ∧ k = 5))
    {ζ : K} (hζ : IsPrimitiveRoot ζ ((q + 1) * ((q ^ 2 + 1) / 5))) :
    let n : ℕ := (q ^ 2 + 1) / 5
    let l : ℕ := (k - 1) / 2
    let i₀ : ℕ := (q - 1) / 2
    let α : Fin n → K := fun i ↦ ζ ^ (1 + (q + 1) * i.1)
    let Nfin : Finset (Fin n) := Finset.univ.filter fun i ↦ i₀ - l ≤ i.1 ∧ i.1 ≤ i₀ + l
    let Rfin : Finset (Fin n) := Finset.univ \ Nfin
    ∃ gF : F[X], gF.map (algebraMap F K) = ∏ i ∈ Rfin, (X - C (α i)) ∧
      Module.finrank F (TauCeti.cyclicCodeOfGenPoly n gF) = k ∧
      (TauCeti.cyclicCodeOfGenPoly n gF).IsHermitianSelfOrthogonal q hq ∧
      TauCeti.IsMDS (TauCeti.cyclicCodeOfGenPoly n gF) := by
  classical
  let : Fintype F := Fintype.ofFinite F
  obtain ⟨h5, h2n, hq1_lt_n, h4q1, _⟩ := row5_n_props hq7 hqmod
  let n : ℕ := (q ^ 2 + 1) / 5
  have hn_pos : 0 < n := by
    have h50 : 50 ≤ q ^ 2 + 1 := by nlinarith
    dsimp [n]; omega
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hk_lt_n : k < n := by dsimp [n]; omega
  let r : ℕ := q + 1
  have hr_pos : 0 < r := Nat.succ_pos q
  have : NeZero r := ⟨hr_pos.ne'⟩
  let M : ℕ := r * n
  have hM_pos : 0 < M := mul_pos hr_pos hn_pos
  obtain ⟨p, e, hp, he0, hqp, hchar⟩ := exists_prime_pow_of_natCard_eq_sq hq
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hn_F : (n : F) ≠ 0 := row5_n_cast_ne_zero hq hq7 hqmod
  have hcharK : CharP K p := charP_of_injective_algebraMap (RingHom.injective (algebraMap F K)) p
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hM_pos.ne'
  have hζM : ζ ^ M = 1 := hζ.pow_eq_one
  have hζ_r : IsPrimitiveRoot (ζ ^ n) r := by
    have h1 := hζ.pow_div_gcd n (by rw [Nat.gcd_eq_right (dvd_mul_left n r)]; exact hn_pos.ne')
    rwa [Nat.gcd_eq_right (dvd_mul_left n r), Nat.mul_div_cancel _ hn_pos] at h1
  have hζ_n : IsPrimitiveRoot (ζ ^ r) n := by
    have h1 := hζ.pow_div_gcd r (by rw [Nat.gcd_eq_right (dvd_mul_right r n)]; exact hr_pos.ne')
    rwa [Nat.gcd_eq_right (dvd_mul_right r n), Nat.mul_div_cancel_left _ hr_pos] at h1
  have hr_dvd_F : r ∣ Nat.card Fˣ := by
    rw [Nat.card_units, hq, sq_sub_one_eq (by omega)]; exact dvd_mul_right r (q - 1)
  obtain ⟨lam₀, hlam₀⟩ := exists_unit_orderOf_eq (F := F) hr_dvd_F
  have hlam₀_prim : IsPrimitiveRoot (algebraMap F K (lam₀ : F)) r :=
    (IsPrimitiveRoot.iff_def (algebraMap F K (lam₀ : F)) r).mpr ⟨by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, ← hlam₀, pow_orderOf_eq_one, Units.val_one,
        map_one], fun l hl ↦ hlam₀ ▸ orderOf_dvd_of_pow_eq_one (Units.ext
        ((RingHom.injective (algebraMap F K)) (by simpa [map_pow, map_one] using hl)))⟩
  obtain ⟨idx, _, hidx⟩ := hlam₀_prim.eq_pow_of_pow_eq_one hζ_r.pow_eq_one
  let lam : Fˣ := lam₀ ^ idx
  have hlam_alg : algebraMap F K (lam : F) = ζ ^ n := by
    simpa [lam, Units.val_pow_eq_pow_val, map_pow] using hidx
  have hζ_zpow_mod : ∀ a b : ℤ, (M : ℤ) ∣ a - b → ζ ^ a = ζ ^ b := fun a b ⟨c, hc⟩ ↦ by
    rw [show a = b + (M : ℤ) * c by linarith, zpow_add₀ hζ0, zpow_mul, zpow_natCast, hζM,
      one_zpow, mul_one]
  let l : ℕ := (k - 1) / 2
  have hk_eq : k = 2 * l + 1 := by obtain ⟨m, hm⟩ := hk_odd; omega
  let i₀ : ℕ := (q - 1) / 2
  have hi₀_2 : 2 * i₀ = q - 1 := by obtain ⟨m, hm⟩ := h4q1; omega
  have hl_lt_i₀ : l < i₀ := by omega
  have hi₀l_lt_n : i₀ + l < n := by dsimp [n]; omega
  let α : Fin n → K := fun i ↦ ζ ^ (1 + r * i.1)
  have hα_inj : Function.Injective α := fun i j hij ↦ Fin.ext (by
    have hlt : ∀ t : Fin n, 1 + r * t.1 < M := fun t ↦ by
      have ht := t.2; have hr8 : 8 ≤ r := by dsimp [r]; omega
      dsimp [M]; nlinarith
    have := hζ.pow_inj (hlt i) (hlt j) hij; dsimp [r] at this; nlinarith)
  have hα_root : ∀ i : Fin n, (α i) ^ n = algebraMap F K (lam : F) := fun i ↦ by
    dsimp only [α]
    rw [← pow_mul, show (1 + r * i.1) * n = n + M * i.1 by dsimp [M]; ring, pow_add,
      pow_mul ζ M i.1, hζM, one_pow, mul_one, hlam_alg]
  let Nfin : Finset (Fin n) := Finset.univ.filter fun i ↦ i₀ - l ≤ i.1 ∧ i.1 ≤ i₀ + l
  have hN_card : Nfin.card = k := by
    have emb_inj : Function.Injective (fun j : Fin k ↦ (⟨i₀ - l + j.1, by omega⟩ : Fin n)) :=
      fun a b hab ↦ Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)
    let emb : Fin k ↪ Fin n := ⟨_, emb_inj⟩
    have hN_eq : Nfin = Finset.univ.map emb := by
      ext i; simp only [Nfin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨hlo, hhi⟩ ↦ ⟨⟨i.1 - (i₀ - l), by omega⟩, Fin.ext (by dsimp; omega)⟩,
        fun ⟨j, hj⟩ ↦ by rw [← hj]; dsimp; omega⟩
    rw [hN_eq, Finset.card_map, Finset.card_fin]
  let Rfin : Finset (Fin n) := Finset.univ \ Nfin
  let gK : K[X] := ∏ i ∈ Rfin, (X - C (α i)); let hK : K[X] := ∏ i ∈ Nfin, (X - C (α i))
  have hghK : gK * hK = (X ^ n - C (lam : F)).map (algebraMap F K) := by
    rw [show gK * hK = ∏ i : Fin n, (X - C (α i)) from Finset.prod_sdiff (Finset.subset_univ Nfin)]
    let RHS : K[X] := (X ^ n - C (lam : F)).map (algebraMap F K)
    have hRHS_mon : RHS.Monic := (monic_X_pow_sub_C _ hn_pos.ne').map (algebraMap F K)
    have hLHS_mon : (∏ i : Fin n, (X - C (α i))).Monic :=
      monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (α i)
    have hdvd_all : (∏ i : Fin n, (X - C (α i))) ∣ RHS := Finset.prod_dvd_of_coprime
      (fun i _ j _ hij ↦ isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
        (sub_ne_zero.mpr fun heq ↦ hij (hα_inj heq))))
      fun i _ ↦ dvd_iff_isRoot.mpr (by
        rw [IsRoot.def, Polynomial.eval_map, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, hα_root i,
          sub_self])
    exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hLHS_mon hRHS_mon hdvd_all (by
      rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap F K)),
        natDegree_X_pow_sub_C, natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (α i)]
      simp)).symm
  let τ : Fin n → Fin n := row5Tau n i₀ hn_pos
  have hi₀2_lt : 2 * i₀ < n := by dsimp [n]; omega
  have hτ_inv : ∀ i : Fin n, τ (τ i) = i := row5Tau_inv n i₀ hn_pos
  have hα_σ : ∀ i : Fin n, (α i) ^ (q ^ 2) = α (τ i) := fun i ↦ by
    dsimp only [α]; rw [← pow_mul, ← zpow_natCast, ← zpow_natCast]
    refine hζ_zpow_mod _ _ ?_
    have hq2_eq : q ^ 2 + 1 = 5 * n := (Nat.mul_div_cancel' h5).symm
    have hs0_eq : 1 + r * (2 * i₀) = q ^ 2 := by
      have : r * (2 * i₀) = (q + 1) * (q - 1) := by dsimp [r]; rw [hi₀_2]
      rw [this, ← sq_sub_one_eq (by omega)]; omega
    obtain ⟨d, hd⟩ := row5Tau_mod n i₀ hn_pos i
    refine ⟨5 * (i.1 : ℤ) - d, ?_⟩
    have hq2_z : (q : ℤ) ^ 2 = 5 * (n : ℤ) - 1 := by zify at hq2_eq; linarith
    have hs0_z : 1 + (r : ℤ) * (2 * (i₀ : ℤ)) = (q : ℤ) ^ 2 := by exact_mod_cast hs0_eq
    dsimp only [τ, M]; push_cast
    linear_combination -hs0_z + (r * i.1 : ℤ) * hq2_z - (r : ℤ) * hd
  have hτ_N : ∀ i : Fin n, i ∈ Nfin ↔ τ i ∈ Nfin := fun i ↦ by
    have hmem : ∀ x : Fin n, x ∈ Nfin → τ x ∈ Nfin := fun x hx ↦ by
      rw [Finset.mem_filter] at hx ⊢
      have hτx : (τ x).1 = 2 * i₀ - x.1 := by
        dsimp [τ, row5Tau]
        rw [show 2 * i₀ + n - x.1 = n + (2 * i₀ - x.1) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)]
      exact ⟨Finset.mem_univ _, by omega⟩
    exact ⟨hmem i, fun h ↦ hτ_inv i ▸ hmem (τ i) h⟩
  have hτ_R : ∀ i : Fin n, i ∈ Rfin ↔ τ i ∈ Rfin := fun i ↦ by
    simp only [Rfin, Finset.mem_sdiff, Finset.mem_univ, true_and, hτ_N i]
  let σK : K →ₐ[F] K := FiniteField.frobeniusAlgHom F K
  have hσK_pow : ∀ x : K, σK x = x ^ (q ^ 2) := fun x ↦ by
    rw [FiniteField.coe_frobeniusAlgHom, ← Nat.card_eq_fintype_card, hq]
  have hmap_prod : ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ τ i ∈ S) →
      (∏ i ∈ S, (X - C (α i))).map (σK : K →+* K) = ∏ i ∈ S, (X - C (α i)) := fun S hS ↦ by
    rw [Polynomial.map_prod]
    refine Finset.prod_bij (fun i _ ↦ τ i) (fun i hi ↦ (hS i).mp hi)
      (fun a _ b _ hab ↦ by simpa [hτ_inv] using congrArg τ hab)
      (fun b hb ↦ ⟨τ b, (hS _).mpr (by simpa [hτ_inv] using hb), hτ_inv b⟩) fun i _ ↦ by
        simp [Polynomial.map_sub, hσK_pow, hα_σ i]
  obtain ⟨gF, hgF⟩ := exists_map_eq_of_pow_sq_coeff hq gK fun d ↦ by
    have hcoeff := congrArg (fun P : K[X] ↦ P.coeff d) (hmap_prod Rfin hτ_R)
    rw [Polynomial.coeff_map] at hcoeff; exact (hσK_pow _).symm.trans hcoeff
  obtain ⟨hF, hhF⟩ := exists_map_eq_of_pow_sq_coeff hq hK fun d ↦ by
    have hcoeff := congrArg (fun P : K[X] ↦ P.coeff d) (hmap_prod Nfin hτ_N)
    rw [Polynomial.coeff_map] at hcoeff; exact (hσK_pow _).symm.trans hcoeff
  have hghF : gF * hF = X ^ n - C (lam : F) := Polynomial.map_injective (algebraMap F K)
    (RingHom.injective _) (by rw [Polynomial.map_mul, hgF, hhF, hghK])
  have hg_dvd : gF ∣ X ^ n - C (lam : F) := ⟨hF, hghF.symm⟩
  let code : TauCeti.LinearCode F (Fin n) := TauCeti.cyclicCodeOfGenPoly n gF
  have hg_deg : gF.natDegree = n - k := by
    rw [← Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap F K)), hgF,
      natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (α i)]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Nfin), Finset.card_univ, Fintype.card_fin,
      hN_card]
  have hfin : Module.finrank F code = k := by
    rw [TauCeti.finrank_cyclicCodeOfGenPoly_of_dvd_X_pow_sub_C hg_dvd, hg_deg]; omega
  have hbot : code ≠ ⊥ := fun h0 ↦ by have := hfin; rw [h0, finrank_bot] at this; omega
  have hg_root : ∀ i ∈ Rfin, aeval (α i) gF = 0 := fun i hi ↦ by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hgF, Polynomial.eval_prod]
    exact Finset.prod_eq_zero hi (by simp)
  have hmds : TauCeti.IsMDS code := by
    have hle := TauCeti.finrank_add_hammingMinDist_le_card_add_one hbot
    rw [hfin, Fintype.card_fin] at hle
    have hge : n - k + 1 ≤ (code : Set (Fin n → F)).hammingMinDist := by
      refine le_hammingMinDist_constacyclicCodeOfGenPoly_of_aeval_pow_eq_zero hr_pos.ne' hζ
        (j₀ := 1) (d₀ := i₀ + l + 1) (by omega) hbot fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      let t : Fin n := ⟨(i₀ + l + 1 + j) % n, Nat.mod_lt _ hn_pos⟩
      have hpow : ζ ^ (1 + (i₀ + l + 1 + j) * r) = α t := by
        dsimp only [α]; rw [← zpow_natCast, ← zpow_natCast]; refine hζ_zpow_mod _ _ ?_
        let qj : ℕ := (i₀ + l + 1 + j) / n
        have h1_z : (t.1 : ℤ) + (n : ℤ) * (qj : ℤ) = i₀ + l + 1 + j := by
          exact_mod_cast Nat.mod_add_div (i₀ + l + 1 + j) n
        refine ⟨(qj : ℤ), ?_⟩
        dsimp only [M]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
        linear_combination -(r : ℤ) * h1_z
      rw [hpow]
      refine hg_root t (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦ ?_⟩)
      rw [Finset.mem_filter] at hmem
      have hlt2n : i₀ + l + 1 + j < 2 * n := by omega
      by_cases hlt : i₀ + l + 1 + j < n
      · have : t.1 = i₀ + l + 1 + j := Nat.mod_eq_of_lt hlt; omega
      · have : t.1 = i₀ + l + 1 + j - n := by
          dsimp [t]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    rw [TauCeti.isMDS_iff_of_ne_bot hbot, hfin, Fintype.card_fin]; omega
  have hso : code.IsHermitianSelfOrthogonal q hq := by
    rw [Submodule.isHermitianSelfOrthogonal_iff]
    intro u hu v hv
    have hu' := TauCeti.mem_cyclicCodeOfGenPoly.mp hu
    have hv' := TauCeti.mem_cyclicCodeOfGenPoly.mp hv
    let U : Fin n → K := fun t ↦ aeval (α t) (TauCeti.codewordToPoly u)
    let V : Fin n → K := fun t ↦ aeval (((α t) ^ q)⁻¹) (TauCeti.codewordToPoly v)
    have hUV0 : ∀ t : Fin n, U t ^ q * V t = 0 := fun t ↦ by
      by_cases ht : t ∈ Rfin
      · obtain ⟨qu, hqu⟩ := hu'
        have hU0 : U t = 0 := by dsimp [U]; rw [hqu, map_mul, hg_root t ht, zero_mul]
        rw [hU0, zero_pow (by omega), zero_mul]
      · have htN : t ∈ Nfin := by
          by_contra hnot; exact ht (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
        let t' : Fin n := ⟨n - 1 - (q * t.1) % n, by omega⟩
        have hpow : ((α t) ^ q)⁻¹ = α t' := by
          dsimp only [α, t']; rw [← pow_mul, ← zpow_natCast, ← zpow_neg, ← zpow_natCast]
          refine hζ_zpow_mod _ _ ?_
          have hle : (q * t.1) % n ≤ n - 1 := Nat.le_pred_of_lt (Nat.mod_lt _ hn_pos)
          have h1 : ((n - 1 - (q * t.1) % n : ℕ) : ℤ) = (n : ℤ) - 1 - ((q * t.1 % n : ℕ) : ℤ) := by
            zify [hle, hn_pos]
          let qt : ℕ := (q * t.1) / n
          have h2 : ((q * t.1 % n : ℕ) : ℤ) + (n : ℤ) * (qt : ℤ) = (q : ℤ) * t.1 := by
            exact_mod_cast Nat.mod_add_div (q * t.1) n
          refine ⟨-((qt : ℤ) + 1), ?_⟩
          dsimp only [M, r]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
          rw [h1]; linear_combination ((q : ℤ) + 1) * h2
        have ht'R : t' ∈ Rfin := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun ht'N ↦ by
          rw [Finset.mem_filter] at htN ht'N
          have hj1 : -(l : ℤ) ≤ (t.1 : ℤ) - i₀ ∧ (t.1 : ℤ) - i₀ ≤ l := by constructor <;> omega
          have hj2 : -(l : ℤ) ≤ (t'.1 : ℤ) - i₀ ∧ (t'.1 : ℤ) - i₀ ≤ l := by constructor <;> omega
          have hle : (q * t.1) % n ≤ n - 1 := Nat.le_pred_of_lt (Nat.mod_lt _ hn_pos)
          obtain ⟨m, hm⟩ := h2n
          have hn_2m : n = 2 * m := hm
          have hdvd_n : (n : ℤ) ∣ (m : ℤ) + (q : ℤ) * ((t.1 : ℤ) - i₀) + ((t'.1 : ℤ) - i₀) := by
            refine ⟨((q * t.1 / n : ℕ) : ℤ) - 1, ?_⟩
            have hn2 : (n : ℤ) = 2 * (m : ℤ) := by exact_mod_cast hn_2m
            have hq2_eq : (q : ℤ) ^ 2 + 1 = 5 * n := by exact_mod_cast (Nat.mul_div_cancel' h5).symm
            have hi0_z : 2 * (i₀ : ℤ) = q - 1 := by zify [show 1 ≤ q by omega] at hi₀_2; exact hi₀_2
            have hi0_id : (1 + (q : ℤ)) * i₀ + 1 = 2 * (n : ℤ) + m := by
              have h10 : 2 * ((1 + (q : ℤ)) * i₀ + 1) = 2 * (2 * (n : ℤ) + m) := by
                linear_combination (1 + (q : ℤ)) * hi0_z + hq2_eq + hn2
              linarith
            have h1 : (t'.1 : ℤ) = (n : ℤ) - 1 - ((q * t.1 % n : ℕ) : ℤ) := by
              dsimp [t']; zify [hle, hn_pos]
            have h2 : ((q * t.1 % n : ℕ) : ℤ) + (n : ℤ) * ((q * t.1 / n : ℕ) : ℤ) =
                (q : ℤ) * t.1 := by exact_mod_cast Nat.mod_add_div (q * t.1) n
            rw [h1]; linear_combination -h2 - hi0_id
          exact not_dvd_row5_exp hq7 hqmod rfl hn_2m hk_eq hk_ub hne _ _ hj1 hj2 hdvd_n⟩
        obtain ⟨qv, hqv⟩ := hv'
        have hV0 : V t = 0 := by dsimp [V]; rw [hpow, hqv, map_mul, hg_root t' ht'R, zero_mul]
        rw [hV0, mul_zero]
    have hsum0 : ∑ t : Fin n, U t ^ q * V t = 0 := Finset.sum_eq_zero fun t _ ↦ hUV0 t
    have hU_exp : ∀ t : Fin n, U t ^ q =
        ∑ i : Fin n, algebraMap F K (u i ^ q) * ((α t) ^ q) ^ i.1 := fun t ↦ by
      dsimp only [U]; rw [TauCeti.aeval_codewordToPoly, hqp, sum_pow_prime_pow]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [mul_pow, ← map_pow, ← pow_mul (α t) i.1 (p ^ e), mul_comm i.1 (p ^ e),
          pow_mul (α t) (p ^ e) i.1]
    have hV_exp : ∀ t : Fin n, V t =
        ∑ j : Fin n, algebraMap F K (v j) * (((α t) ^ q)⁻¹) ^ j.1 := fun t ↦ by
      dsimp only [V]; rw [TauCeti.aeval_codewordToPoly]
    have hdouble : ∑ t : Fin n, U t ^ q * V t =
        ∑ i : Fin n, ∑ j : Fin n, algebraMap F K (u i ^ q * v j) *
          ∑ t : Fin n, ((α t) ^ q) ^ i.1 * (((α t) ^ q)⁻¹) ^ j.1 := by
      calc ∑ t : Fin n, U t ^ q * V t
          = ∑ t : Fin n, ∑ i : Fin n, ∑ j : Fin n,
              algebraMap F K (u i ^ q * v j) * (((α t) ^ q) ^ i.1 * (((α t) ^ q)⁻¹) ^ j.1) := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [hU_exp, hV_exp, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_mul]; ring
        _ = _ := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
    have hinner_t : ∀ i j : Fin n,
        ∑ t : Fin n, ((α t) ^ q) ^ i.1 * (((α t) ^ q)⁻¹) ^ j.1 =
          if i = j then (n : K) else 0 := fun i j ↦ by
      have hα0 : ∀ t : Fin n, (α t) ^ q ≠ 0 := fun t ↦ pow_ne_zero _ (pow_ne_zero _ hζ0)
      have hterm : ∀ t : Fin n, ((α t) ^ q) ^ i.1 * (((α t) ^ q)⁻¹) ^ j.1 =
          ζ ^ ((q : ℤ) * ((i.1 : ℤ) - j.1)) *
            (((ζ ^ r) ^ ((q : ℤ) * ((i.1 : ℤ) - j.1)))) ^ t.1 := fun t ↦ by
        have h1 : (α t ^ q) ^ i.1 * (α t ^ q)⁻¹ ^ j.1 =
            (ζ ^ (1 + r * t.1)) ^ ((q : ℤ) * ((i.1 : ℤ) - j.1)) := by
          rw [← zpow_natCast (α t ^ q) i.1, inv_pow, ← zpow_natCast (α t ^ q) j.1, ← zpow_neg,
            ← zpow_add₀ (hα0 t), ← zpow_natCast (α t) q, ← zpow_mul]; rfl
        rw [h1, ← zpow_natCast ζ (1 + r * t.1), ← zpow_mul, ← zpow_natCast ζ r,
          ← zpow_mul ζ (r : ℤ) _, ← zpow_natCast (_ ^ _) t.1, ← zpow_mul, ← zpow_add₀ hζ0]
        congr 1; push_cast; ring
      simp_rw [hterm, ← Finset.mul_sum]
      let γ : K := (ζ ^ r) ^ ((q : ℤ) * ((i.1 : ℤ) - j.1))
      by_cases hij : i = j
      · subst hij; simp
      · simp only [hij, ↓reduceIte]
        have hγn : γ ^ n = 1 := by
          dsimp [γ]; rw [← zpow_natCast, ← zpow_mul, mul_comm _ (n : ℤ), zpow_mul, zpow_natCast,
            hζ_n.pow_eq_one, one_zpow]
        have hγ1 : γ ≠ 1 := fun h1 ↦ by
          dsimp [γ] at h1
          have hdvd : (n : ℤ) ∣ (q : ℤ) * ((i.1 : ℤ) - j.1) := (hζ_n.zpow_eq_one_iff_dvd _).mp h1
          have hcop : IsCoprime (n : ℤ) (q : ℤ) := ⟨5, -q, by
            have h5n : 5 * n = q ^ 2 + 1 := Nat.mul_div_cancel' h5; zify at h5n; linarith⟩
          exact hij (fin_eq_of_int_dvd i j (hcop.dvd_of_dvd_mul_left hdvd))
        rw [sum_fin_pow_eq_zero hγn hγ1, mul_zero]
    rw [hsum0] at hdouble
    simp only [hinner_t, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      ← Finset.sum_mul, ← map_sum] at hdouble
    have hn_K : (n : K) ≠ 0 := fun h0 ↦
      hn_F ((RingHom.injective (algebraMap F K)) (by simpa using h0))
    have hmap0 : algebraMap F K (CodingTheory.hermitianInner q u v) = 0 := by
      rw [CodingTheory.hermitianInner_def]
      exact (mul_eq_zero.mp hdouble.symm).resolve_right hn_K
    exact (RingHom.injective (algebraMap F K)) (by simpa using hmap0)
  exact ⟨gF, hgF, hfin, hso, hmds⟩

private lemma table1_row5_constacyclic {F : Type*} [Field F] [Finite F] [DecidableEq F]
    {q k h : ℕ} (hq : Nat.card F = q ^ 2) (hq7 : 7 ≤ q) (hqmod : q % 20 = 3 ∨ q % 20 = 7)
    (hk_odd : Odd k) (hk1 : 1 ≤ k) (hk_ub : k ≤ (q + 3) / 2) (hh : h ≤ k)
    (hne : ¬ (q = 7 ∧ k = 5)) :
    ∃ S : Submodule (fixedSubfield q hq)
        ((Fin ((q ^ 2 + 1) / 5) → fixedSubfield q hq) ×
          (Fin ((q ^ 2 + 1) / 5) → fixedSubfield q hq)),
      TauCeti.IsEAQECCMDS S ∧ TauCeti.eaqeccLogicalDim S = (q ^ 2 + 1) / 5 - k - h ∧
        TauCeti.eaqeccMinDist S = k + 1 ∧ TauCeti.eaqeccEbits S = k - h := by
  classical
  let : Fintype F := Fintype.ofFinite F
  obtain ⟨h5, _, hq1_lt_n, _, _⟩ := row5_n_props hq7 hqmod
  let n : ℕ := (q ^ 2 + 1) / 5
  have hn_pos : 0 < n := by
    have h50 : 50 ≤ q ^ 2 + 1 := by nlinarith
    dsimp [n]; omega
  have hr_pos : 0 < q + 1 := Nat.succ_pos q
  let M : ℕ := (q + 1) * n
  have hM_pos : 0 < M := mul_pos hr_pos hn_pos
  obtain ⟨p, e, hp, he0, hqp, _⟩ := exists_prime_pow_of_natCard_eq_sq hq
  have hn_F : (n : F) ≠ 0 := row5_n_cast_ne_zero hq hq7 hqmod
  have hp_ndvd_q1 : ¬ p ∣ q + 1 := fun hdiv ↦
    hp.not_dvd_one ((Nat.dvd_add_right (hqp ▸ dvd_pow_self p he0.ne')).mp hdiv)
  have hp_ndvd_n : ¬ p ∣ n := by rwa [← CharP.cast_eq_zero_iff F p n]
  have hM_ne : (M : F) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff F p M]
    exact mt hp.dvd_mul.mp (not_or.mpr ⟨hp_ndvd_q1, hp_ndvd_n⟩)
  let K := Polynomial.SplittingField (X ^ M - 1 : F[X])
  have : FiniteDimensional F K := Polynomial.IsSplittingField.finiteDimensional K (X ^ M - 1 : F[X])
  have : Finite K := Finite.of_equiv _ (Module.finBasis F K).equivFun.toEquiv.symm
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot_splittingField (F := F) hM_pos hM_ne
  obtain ⟨gF, _, hfin, hso, hmds⟩ :=
    row5_constacyclic_genPoly hq hq7 hqmod hk_odd hk1 hk_ub hne hζ
  exact eaqecc_of_hermitianSO_mds hq (by omega) hso hmds hfin (by omega) hh

/-- **Table 1, Row 5 (odd `k`, `q ≥ 7`)** (`main.tex:253`): for a finite field `F` of cardinality
`q ^ 2` with `7 ≤ q`, `q % 20 = 3 ∨ q % 20 = 7`, odd `k` with `1 ≤ k ≤ (q + 3) / 2`, and `h ≤ k`,
there exists an MDS EAQEC `[[(q ^ 2 + 1) / 5, (q ^ 2 + 1) / 5 - k - h, k + 1, k - h]]_q` code
over `fixedSubfield q hq`. -/
theorem table1_row5_odd {F : Type*} [Field F] [Finite F] [DecidableEq F] {q k h : ℕ}
    (hq : Nat.card F = q ^ 2) (hq7 : 7 ≤ q) (hqmod : q % 20 = 3 ∨ q % 20 = 7)
    (hk_odd : Odd k) (hk1 : 1 ≤ k) (hk_ub : k ≤ (q + 3) / 2) (hh : h ≤ k) :
    ∃ S : Submodule (fixedSubfield q hq)
        ((Fin ((q ^ 2 + 1) / 5) → fixedSubfield q hq) ×
          (Fin ((q ^ 2 + 1) / 5) → fixedSubfield q hq)),
      TauCeti.IsEAQECCMDS S ∧ TauCeti.eaqeccLogicalDim S = (q ^ 2 + 1) / 5 - k - h ∧
        TauCeti.eaqeccMinDist S = k + 1 ∧ TauCeti.eaqeccEbits S = k - h := by
  by_cases h75 : q = 7 ∧ k = 5
  · obtain ⟨rfl, rfl⟩ := h75
    have h10 : (7 ^ 2 + 1) / 5 = 10 := by norm_num
    rw [h10]
    exact table1_row5_q7 hq (by omega) le_rfl hh
  · exact table1_row5_constacyclic hq hq7 hqmod hk_odd hk1 hk_ub hh h75

end Table1Row5Odd

end
end
end Papers.arxiv_2206_13995
