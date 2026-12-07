module

public import Papers.arxiv_2206_13995.EAQECC
public import PaperLib.InformationTheory.Coding.ReedSolomon

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Cyclotomic and Subgroup MDS EAQEC Codes (Corollaries 3.4–3.6)

This module formalizes the cyclotomic subgroup and coset constructions of entanglement-assisted
quantum MDS (EAQEC MDS) codes in Section 3 and Table 1 of Hao Chen, "New MDS
Entanglement-Assisted Quantum Codes from MDS Hermitian Self-Orthogonal Codes"
(`arXiv:2206.13995v5`), under standard Lean axioms:

1. **Subgroup power-sum vanishing** (`sum_subgroup_pow_eq_zero_of_not_dvd`): over a finite field
   `F`, any subgroup `H : Subgroup Fˣ` and exponent `m : ℕ` with `¬ Fintype.card H ∣ m` satisfies
   `∑ x : H, ((x : Fˣ) : F) ^ m = 0`.
2. **Corollary 3.4** (`corollary_3_4`, `corollary_3_4_lambda`): multiplicative subgroup GRS codes of
   length `(q ^ 2 - 1) / m` for an odd divisor `m = 2 * k + 1 ∣ q + 1`, yielding MDS EAQEC
   `[[(q ^ 2 - 1) / m, (q ^ 2 - 1) / m - w - h, w + 1, w - h]]_q` codes whenever
   `m * w < (k + 1) * (q - 1)` (in particular whenever `2 * w ≤ q - 1`).
3. **Corollary 3.5** (`corollary_3_5`): union of two coprime-index subgroups of `Fˣ` for odd
   coprime divisors `m₁, m₂ ∣ q + 1` (valid for all prime powers `q ≥ 3`, odd or even), yielding
   MDS EAQEC codes of length `(q ^ 2 - 1) / m₁ + (q ^ 2 - 1) / m₂ - (q ^ 2 - 1) / (m₁ * m₂)` for
   `1 ≤ k` and `2 * k ≤ q - 1`.
4. **Corollary 3.6 and Table 1 Row 8** (`corollary_3_6_of_even_dvd`, `table1_row8_even_dvd_iff`,
   `table1_row8`, `corollary_3_6`): cyclotomic coset GRS codes of length `(q ^ 2 - 1) / m` for an
   even divisor `m ∣ q - 1` (`q` odd), yielding MDS EAQEC
   `[[(q ^ 2 - 1) / m, (q ^ 2 - 1) / m - k - h, k + 1, k - h]]_q` codes up to
   `k ≤ (q + 1) / 2 + (q - 1) / m - 1`.

## Source correspondence

* `main.tex`:
  * Section 3, Corollary 3.4 (lines 216, 218) -> `corollary_3_4`, `corollary_3_4_lambda`.
  * Section 3, Corollary 3.5 (line 222) -> `corollary_3_5`.
  * Section 3, Corollary 3.6 (line 227) and Table 1, Row 8 (line 257) ->
    `corollary_3_6_of_even_dvd`, `table1_row8_even_dvd_iff`, `table1_row8`, `corollary_3_6`.
-/

namespace Papers.arxiv_2206_13995

public section

noncomputable section

open scoped Matrix

/-! ### 1. Cyclic subgroups of `Fˣ` and power-sum vanishing -/

section SubgroupSums

private lemma sq_sub_one_eq {q : ℕ} (hq : 1 ≤ q) : q ^ 2 - 1 = (q + 1) * (q - 1) := by
  zify [hq, show 1 ≤ q ^ 2 by nlinarith]
  ring

/-- Over a finite field `F`, the `m`-th power sum over a subgroup `H ≤ Fˣ` vanishes whenever
`Fintype.card H` does not divide `m`. -/
theorem sum_subgroup_pow_eq_zero_of_not_dvd {F : Type*} [Field F] [Finite F]
    (H : Subgroup Fˣ) [Fintype H] {m : ℕ} (hm : ¬ Fintype.card H ∣ m) :
    ∑ x : H, ((x : Fˣ) : F) ^ m = 0 := by
  have : IsCyclic H := Subgroup.isCyclic H
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := H)
  have hord : orderOf g = Fintype.card H := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card]
  have hgm_ne : g ^ m ≠ 1 := fun h1 ↦ hm (hord ▸ orderOf_dvd_of_pow_eq_one h1)
  have hgm_F : ((g : Fˣ) : F) ^ m ≠ 1 := fun h1 ↦
    hgm_ne (Subtype.ext (Units.ext (by simpa [Units.val_pow_eq_pow_val] using h1)))
  have hshift :
      ((g : Fˣ) : F) ^ m * ∑ x : H, ((x : Fˣ) : F) ^ m =
        ∑ x : H, ((x : Fˣ) : F) ^ m := by
    rw [Finset.mul_sum]
    calc
      ∑ x : H, ((g : Fˣ) : F) ^ m * ((x : Fˣ) : F) ^ m
          = ∑ x : H, (((g * x : H) : Fˣ) : F) ^ m :=
            Finset.sum_congr rfl fun x _ ↦ by rw [← mul_pow]; rfl
      _ = ∑ x : H, ((x : Fˣ) : F) ^ m :=
            Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ ↦ rfl
  have hmul0 : (((g : Fˣ) : F) ^ m - 1) * ∑ x : H, ((x : Fˣ) : F) ^ m = 0 := by
    linear_combination hshift
  exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hgm_F)

/-- Kernel of `x ↦ x ^ d` on `Fˣ`. -/
private def powKerSubgroup (F : Type*) [Field F] (d : ℕ) : Subgroup Fˣ :=
  (powMonoidHom d : Fˣ →* Fˣ).ker

private lemma natCard_powKerSubgroup {F : Type*} [Field F] [Finite F] {d : ℕ}
    (hd : d ∣ Nat.card Fˣ) :
    Nat.card (powKerSubgroup F d) = d := by
  rw [powKerSubgroup, IsCyclic.card_powMonoidHom_ker, Nat.gcd_eq_right hd]

private lemma powKerSubgroup_inf {F : Type*} [Field F] (d₁ d₂ : ℕ) :
    powKerSubgroup F d₁ ⊓ powKerSubgroup F d₂ = powKerSubgroup F (Nat.gcd d₁ d₂) := by
  ext x
  change x ^ d₁ = 1 ∧ x ^ d₂ = 1 ↔ x ^ Nat.gcd d₁ d₂ = 1
  simp only [← orderOf_dvd_iff_pow_eq_one, Nat.dvd_gcd_iff]

private lemma sum_filter_subgroup_pow_eq_zero {F : Type*} [Field F] [Finite F] [Fintype Fˣ]
    (H : Subgroup Fˣ) [DecidablePred (· ∈ H)] {M : ℕ} (hM : ¬ Nat.card H ∣ M) :
    ∑ x ∈ Finset.univ.filter (· ∈ H), (x : F) ^ M = 0 := by
  let : Fintype H := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card] at hM
  rw [← Finset.sum_coe_sort]
  exact (Fintype.sum_equiv
    (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
    (fun x ↦ ((x.1 : Fˣ) : F) ^ M) (fun x : H ↦ ((x : Fˣ) : F) ^ M)
    fun _ ↦ rfl).trans (sum_subgroup_pow_eq_zero_of_not_dvd H hM)

private lemma sum_union_eq_zero_of_sums_eq_zero {α R : Type*} [DecidableEq α] [AddCommGroup R]
    (s₁ s₂ : Finset α) (f : α → R)
    (h₁ : ∑ x ∈ s₁, f x = 0) (h₂ : ∑ x ∈ s₂, f x = 0) (h₁₂ : ∑ x ∈ s₁ ∩ s₂, f x = 0) :
    ∑ x ∈ s₁ ∪ s₂, f x = 0 := by
  have h1 : (s₁ ∪ s₂) \ s₁ = s₂ \ s₁ := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
  have h2 : s₂ \ (s₁ ∩ s₂) = s₂ \ s₁ := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  have ha := Finset.sum_sdiff (Finset.subset_union_left (s₁ := s₁) (s₂ := s₂)) (f := f)
  have hb := Finset.sum_sdiff (Finset.inter_subset_right (s₁ := s₁) (s₂ := s₂)) (f := f)
  rw [h1, h₁, add_zero] at ha
  rw [h2, h₁₂, add_zero] at hb
  rw [← ha, hb, h₂]

private lemma exists_unit_orderOf_eq {F : Type*} [Field F] [Finite F] {d : ℕ}
    (hd : d ∣ Nat.card Fˣ) :
    ∃ β : Fˣ, orderOf β = d := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  obtain ⟨k, hk⟩ := hd
  have hcard_pos : 0 < Nat.card Fˣ := Nat.card_pos
  have hk0 : k ≠ 0 := fun h ↦ by simp [h] at hk; omega
  refine ⟨g ^ k, ?_⟩
  rw [orderOf_pow' g hk0, hg, hk, Nat.gcd_eq_right (dvd_mul_left k d),
    Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hk0)]

private lemma sum_fin_pow_eq_zero {F : Type*} [Field F] {γ : F} {n : ℕ}
    (hγn : γ ^ n = 1) (hγ1 : γ ≠ 1) :
    ∑ i : Fin n, γ ^ i.1 = 0 := by
  rw [Fin.sum_univ_eq_sum_range]
  have h := geom_sum_mul γ n
  rw [hγn, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hγ1)

end SubgroupSums

/-! ### 2. Hermitian self-orthogonality and EAQEC wrapper for GRS codes -/

section GRSWrapper

variable {F : Type*} [Field F] [Finite F]

/-- A GRS code `TauCeti.grsCode α v w` is Hermitian self-orthogonal if every pair of rows of its
weighted Vandermonde generator matrix has zero Hermitian inner product. -/
private lemma isHermitianSelfOrthogonal_grsCode_of_row_inner {q n w : ℕ}
    (hq : Nat.card F = q ^ 2) {α : Fin n → F} {v : Fin n → Fˣ}
    (hinner : ∀ r s : Fin w,
      ∑ i : Fin n, ((v i : F) * α i ^ r.1) ^ q * ((v i : F) * α i ^ s.1) = 0) :
    (TauCeti.grsCode α v w).IsHermitianSelfOrthogonal q hq := by
  rw [Submodule.isHermitianSelfOrthogonal_iff hq]
  intro x hx y hy
  rw [← TauCeti.generatedBy_grsVandermonde, Matrix.mem_generatedBy_iff] at hx hy
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  rw [CodingTheory.hermitianInner_def]
  let σ := FiniteField.qFrobeniusEquiv F q hq
  have hrow : ∀ (c : Fin w → F) (i : Fin n),
      (c ᵥ* TauCeti.grsVandermonde α v w) i =
        ∑ r : Fin w, c r * ((v i : F) * α i ^ r.1) := fun c i ↦ by
    simp [Matrix.vecMul_apply, dotProduct, TauCeti.grsVandermonde_apply]
  simp_rw [hrow]
  have hfrob : ∀ i : Fin n,
      (∑ r : Fin w, a r * ((v i : F) * α i ^ r.1)) ^ q =
        ∑ r : Fin w, (a r) ^ q * ((v i : F) * α i ^ r.1) ^ q := by
    intro i
    rw [← FiniteField.qFrobeniusEquiv_apply hq]
    change σ (∑ r : Fin w, a r * ((v i : F) * α i ^ r.1)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_mul, FiniteField.qFrobeniusEquiv_apply, FiniteField.qFrobeniusEquiv_apply]
  simp_rw [hfrob, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  have hfac :
      ∑ i : Fin n,
          (a r) ^ q * ((v i : F) * α i ^ r.1) ^ q * (b s * ((v i : F) * α i ^ s.1)) =
        (a r) ^ q * b s *
          ∑ i : Fin n, ((v i : F) * α i ^ r.1) ^ q * ((v i : F) * α i ^ s.1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hfac, hinner r s, mul_zero]

/-- Constructing an MDS EAQEC `[[n, n - w - h, w + 1, w - h]]_q` code from a Hermitian
self-orthogonal GRS code `TauCeti.grsCode α v w` (`1 ≤ w < n`, `h ≤ w`). -/
private lemma grsCode_hermitianEAQECC [DecidableEq F] {q n w h : ℕ}
    (hq : Nat.card F = q ^ 2) (hq3 : 3 ≤ q)
    {α : Fin n → F} (hα : Function.Injective α) (v : Fin n → Fˣ)
    (hw1 : 1 ≤ w) (hw_lt : w < n) (hh : h ≤ w)
    (hso : (TauCeti.grsCode α v w).IsHermitianSelfOrthogonal q hq) :
    ∃ S : Submodule (fixedSubfield q hq)
        ((Fin n → fixedSubfield q hq) × (Fin n → fixedSubfield q hq)),
      TauCeti.IsEAQECCMDS S ∧
        TauCeti.eaqeccLogicalDim S = n - w - h ∧
        TauCeti.eaqeccMinDist S = w + 1 ∧
        TauCeti.eaqeccEbits S = w - h := by
  let C := TauCeti.grsCode α v w
  have hw_le : w ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have hfin : Module.finrank F C = w := TauCeti.finrank_grsCode hα v hw_le
  have hmds : TauCeti.IsMDS C := TauCeti.isMDS_grsCode hα v hw1 hw_le
  have htop : C ≠ ⊤ := by
    intro hCtop
    have hf := congrArg (fun M : Submodule F (Fin n → F) ↦ Module.finrank F M) hCtop
    rw [hfin, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hf
    omega
  have hdual_dist : ((C.hermitianDual q hq : Set (Fin n → F))).hammingMinDist = w + 1 := by
    rw [hammingMinDist_hermitianDual, TauCeti.euclideanDual_grsCode hα v hw_le,
      TauCeti.hammingMinDist_grsCode hα _ (by rw [Fintype.card_fin]; omega)
        (by rw [Fintype.card_fin]; omega), Fintype.card_fin]
    omega
  obtain ⟨S, hS_mds, hS_dim, hS_dist, hS_ebits⟩ :=
    corollary_3_1_mds hq hq3 hso hmds htop (h := h) (by rw [hfin]; exact hh)
  refine ⟨S, hS_mds, ?_, ?_, ?_⟩
  · rwa [Fintype.card_fin, hfin] at hS_dim
  · rwa [hdual_dist] at hS_dist
  · rwa [hfin] at hS_ebits

end GRSWrapper

/-! ### 3. Corollary 3.4 -/

section Corollary34

variable {F : Type*} [Field F] [Finite F] [DecidableEq F]

private lemma sub_one_le_div_of_dvd_add_one {q m : ℕ} (hq : 3 ≤ q) (hm_pos : 0 < m)
    (hm_dvd : m ∣ q + 1) :
    q - 1 ≤ (q ^ 2 - 1) / m := by
  obtain ⟨lam, hlam⟩ := hm_dvd
  have hlam_pos : 0 < lam := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hlam
  have hn_eq : (q ^ 2 - 1) / m = lam * (q - 1) := by
    rw [sq_sub_one_eq (by omega), hlam, mul_assoc, Nat.mul_div_cancel_left _ hm_pos]
  rw [hn_eq]; nlinarith

/-- Arithmetic core for Corollaries 3.4 and 3.5: for `3 ≤ q`, odd divisor `m = 2 * k + 1 ∣ q + 1`,
and `m * w < (k + 1) * (q - 1)`, `(q ^ 2 - 1) / m` never divides `u * q + t` for `1 ≤ u, t ≤ w`.
-/
private lemma not_dvd_of_odd_dvd_add_one {q m k w u t : ℕ} (hq3 : 3 ≤ q)
    (hm : m = 2 * k + 1) (hm_dvd : m ∣ q + 1) (hw : m * w < (k + 1) * (q - 1))
    (hu1 : 1 ≤ u) (huw : u ≤ w) (ht1 : 1 ≤ t) (htw : t ≤ w) :
    ¬ ((q ^ 2 - 1) / m ∣ u * q + t) := by
  intro hdvd
  obtain ⟨lam, hlam⟩ := hm_dvd
  have hm_pos : 0 < m := by omega
  have hlam_pos : 0 < lam := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hlam
  have hn_eq : (q ^ 2 - 1) / m = lam * (q - 1) := by
    rw [sq_sub_one_eq (by omega), hlam, mul_assoc, Nat.mul_div_cancel_left _ hm_pos]
  rw [hn_eq] at hdvd
  have hq1_dvd : q - 1 ∣ u * q + t := dvd_trans (dvd_mul_left (q - 1) lam) hdvd
  have huqt_eq : u * q + t = u * (q - 1) + (u + t) := by zify [show 1 ≤ q by omega]; ring
  have hsum_dvd : q - 1 ∣ u + t :=
    (Nat.dvd_add_right (dvd_mul_left (q - 1) u)).mp (huqt_eq ▸ hq1_dvd)
  have hw_lt_q1 : w < q - 1 := Nat.lt_of_mul_lt_mul_left
    (lt_of_lt_of_le hw (Nat.mul_le_mul_right (q - 1) (by omega : k + 1 ≤ m)))
  obtain ⟨d, hd⟩ := hsum_dvd
  have hd_eq : d = 1 := by
    rcases Nat.lt_trichotomy d 1 with hd0 | rfl | hd2
    · have : d = 0 := by omega
      subst this; simp at hd; omega
    · rfl
    · have : 2 * (q - 1) ≤ (q - 1) * d := by nlinarith
      omega
  have hut_eq : u + t = q - 1 := by rw [hd_eq, mul_one] at hd; exact hd
  have hprod_eq : u * q + t = (u + 1) * (q - 1) := by
    zify [show 1 ≤ q by omega] at hut_eq ⊢; linear_combination hut_eq
  rw [hprod_eq] at hdvd
  obtain ⟨c, hc⟩ := (mul_dvd_mul_iff_right (show q - 1 ≠ 0 by omega)).mp hdvd
  have hc_pos : 1 ≤ c := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hc
  have hm_z : (m : ℤ) = 2 * k + 1 := by exact_mod_cast hm
  by_cases hck : c ≤ k
  · have hpos : 1 ≤ (m - c) * lam := Nat.mul_pos (by omega) hlam_pos
    have ht_val : t = (m - c) * lam - 1 := by
      zify [show c ≤ m by omega, hpos]; zify [show 1 ≤ q by omega] at hut_eq
      have hz2 : (u : ℤ) + 1 = lam * c := by exact_mod_cast hc
      have hz3 : (q : ℤ) + 1 = m * lam := by exact_mod_cast hlam
      linear_combination hut_eq - hz2 + hz3
    have hmul : (k + 1) * (q + 1) ≤ (m - c) * lam * m := by
      have h1 : (k + 1) * lam ≤ (m - c) * lam := Nat.mul_le_mul_right lam (by omega)
      calc (k + 1) * (q + 1) = ((k + 1) * lam) * m := by rw [hlam]; ring
        _ ≤ ((m - c) * lam) * m := Nat.mul_le_mul_right m h1
    have hmt_lb : (k + 1) * (q - 1) + 1 ≤ m * t := by
      zify [hpos, show 1 ≤ q by omega] at ht_val hmul ⊢; nlinarith
    have hmt_ub : m * t ≤ m * w := Nat.mul_le_mul_left m htw
    omega
  · have hmul : (k + 1) * (q + 1) ≤ lam * c * m := by
      have h1 : (k + 1) * lam ≤ c * lam := Nat.mul_le_mul_right lam (by omega)
      calc (k + 1) * (q + 1) = ((k + 1) * lam) * m := by rw [hlam]; ring
        _ ≤ (c * lam) * m := Nat.mul_le_mul_right m h1
        _ = lam * c * m := by ring
    have hmu_lb : (k + 1) * (q - 1) + 1 ≤ m * u := by
      zify [show 1 ≤ q by omega] at hc hmul ⊢; nlinarith
    have hmu_ub : m * u ≤ m * w := Nat.mul_le_mul_left m huw
    omega

/-- **Corollary 3.4**: let `q ≥ 3` be a prime power (`Nat.card F = q ^ 2`), `m = 2 * k + 1` be an
odd divisor of `q + 1`, `1 ≤ w` satisfy `m * w < (k + 1) * (q - 1)`, and `0 ≤ h ≤ w`. Then there
exists an entanglement-assisted quantum MDS code over `fixedSubfield q hq` with parameters
`[[(q ^ 2 - 1) / m, (q ^ 2 - 1) / m - w - h, w + 1, w - h]]_q`. -/
theorem corollary_3_4 {q m k w h : ℕ} (hq : Nat.card F = q ^ 2) (hq3 : 3 ≤ q)
    (hm : m = 2 * k + 1) (hm_dvd : m ∣ q + 1)
    (hw1 : 1 ≤ w) (hw : m * w < (k + 1) * (q - 1)) (hh : h ≤ w) :
    ∃ S : Submodule (fixedSubfield q hq)
        ((Fin ((q ^ 2 - 1) / m) → fixedSubfield q hq) ×
          (Fin ((q ^ 2 - 1) / m) → fixedSubfield q hq)),
      TauCeti.IsEAQECCMDS S ∧
        TauCeti.eaqeccLogicalDim S = (q ^ 2 - 1) / m - w - h ∧
        TauCeti.eaqeccMinDist S = w + 1 ∧
        TauCeti.eaqeccEbits S = w - h := by
  classical
  let n := (q ^ 2 - 1) / m
  have hm_pos : 0 < m := by omega
  have hn_dvd_units : n ∣ Nat.card Fˣ := by
    rw [Nat.card_units, hq]
    exact Nat.div_dvd_of_dvd (by rw [sq_sub_one_eq (by omega)]; exact dvd_mul_of_dvd_left hm_dvd _)
  let H : Subgroup Fˣ := powKerSubgroup F n
  let : Fintype H := Fintype.ofFinite H
  have hH_card : Fintype.card H = n := by
    rw [← Nat.card_eq_fintype_card]; exact natCard_powKerSubgroup hn_dvd_units
  let e : Fin n ≃ H := ((Fintype.equivFin H).trans (finCongr hH_card)).symm
  let v : Fin n → Fˣ := fun i ↦ (e i : Fˣ)
  let α : Fin n → F := fun i ↦ (v i : F)
  have hα : Function.Injective α :=
    Units.val_injective.comp (Subtype.val_injective.comp e.injective)
  have hso : (TauCeti.grsCode α v w).IsHermitianSelfOrthogonal q hq := by
    refine isHermitianSelfOrthogonal_grsCode_of_row_inner hq fun r s ↦ ?_
    have hnot : ¬ Fintype.card H ∣ (r.1 + 1) * q + (s.1 + 1) := by
      rw [hH_card]
      exact not_dvd_of_odd_dvd_add_one hq3 hm hm_dvd hw
        (Nat.succ_pos r.1) (by omega) (Nat.succ_pos s.1) (by omega)
    have hsum := sum_subgroup_pow_eq_zero_of_not_dvd H hnot
    rw [← Fintype.sum_equiv e (fun i ↦ ((v i : F) * α i ^ r.1) ^ q * ((v i : F) * α i ^ s.1))
      (fun x ↦ ((x : Fˣ) : F) ^ ((r.1 + 1) * q + (s.1 + 1))) fun i ↦ ?_] at hsum
    · exact hsum
    · dsimp only [α, v]
      rw [← pow_succ' ((e i : Fˣ) : F) r.1, ← pow_succ' ((e i : Fˣ) : F) s.1,
        ← pow_mul, ← pow_add]
  have hw_lt_n : w < n := by
    have hq1_le_n : q - 1 ≤ n := sub_one_le_div_of_dvd_add_one hq3 hm_pos hm_dvd
    have hw_lt_q1 : w < q - 1 := Nat.lt_of_mul_lt_mul_left
      (lt_of_lt_of_le hw (Nat.mul_le_mul_right (q - 1) (by omega : k + 1 ≤ m)))
    omega
  exact grsCode_hermitianEAQECC hq hq3 hα v hw1 hw_lt_n hh hso

/-- **Corollary 3.4 (`λ`-form)**: when `q + 1 = lam * (2 * k + 1)` (`q ≥ 3`), every `1 ≤ w` with
`2 * w ≤ q - 1` and `0 ≤ h ≤ w` yields an MDS EAQEC
`[[lam * (q - 1), lam * (q - 1) - w - h, w + 1, w - h]]_q` code. -/
theorem corollary_3_4_lambda {q lam k w h : ℕ} (hq : Nat.card F = q ^ 2) (hq3 : 3 ≤ q)
    (hlam : q + 1 = lam * (2 * k + 1))
    (hw1 : 1 ≤ w) (hw : 2 * w ≤ q - 1) (hh : h ≤ w) :
    ∃ S : Submodule (fixedSubfield q hq)
        ((Fin (lam * (q - 1)) → fixedSubfield q hq) ×
          (Fin (lam * (q - 1)) → fixedSubfield q hq)),
      TauCeti.IsEAQECCMDS S ∧
        TauCeti.eaqeccLogicalDim S = lam * (q - 1) - w - h ∧
        TauCeti.eaqeccMinDist S = w + 1 ∧
        TauCeti.eaqeccEbits S = w - h := by
  have hm_dvd : 2 * k + 1 ∣ q + 1 := ⟨lam, by rw [hlam, mul_comm]⟩
  have hmw : (2 * k + 1) * w < (k + 1) * (q - 1) := by
    have h2 : 2 * ((2 * k + 1) * w) < 2 * ((k + 1) * (q - 1)) := by
      calc 2 * ((2 * k + 1) * w) = (2 * k + 1) * (2 * w) := by ring
        _ ≤ (2 * k + 1) * (q - 1) := Nat.mul_le_mul_left (2 * k + 1) hw
        _ < (2 * k + 2) * (q - 1) := by nlinarith
        _ = 2 * ((k + 1) * (q - 1)) := by ring
    exact Nat.lt_of_mul_lt_mul_left h2
  have hn_eq : (q ^ 2 - 1) / (2 * k + 1) = lam * (q - 1) := by
    rw [sq_sub_one_eq (by omega), hlam, mul_right_comm]
    exact Nat.mul_div_cancel _ (by omega)
  suffices hres : ∀ n, n = (q ^ 2 - 1) / (2 * k + 1) →
      ∃ S : Submodule (fixedSubfield q hq)
          ((Fin n → fixedSubfield q hq) × (Fin n → fixedSubfield q hq)),
        TauCeti.IsEAQECCMDS S ∧ TauCeti.eaqeccLogicalDim S = n - w - h ∧
          TauCeti.eaqeccMinDist S = w + 1 ∧ TauCeti.eaqeccEbits S = w - h from
    hres _ hn_eq.symm
  rintro n rfl
  exact corollary_3_4 hq hq3 rfl hm_dvd hw1 hmw hh

end Corollary34

/-! ### 4. Corollary 3.5 -/

section Corollary35

variable {F : Type*} [Field F] [Finite F] [DecidableEq F]

/-- **Corollary 3.5**: for ANY prime power `q ≥ 3` (odd or even), coprime odd divisors
`m₁, m₂ ∣ q + 1`, `1 ≤ k` with `2 * k ≤ q - 1`, and `0 ≤ h ≤ k`, there exists an MDS EAQEC
`[[n, n - k - h, k + 1, k - h]]_q` code of length
`n = (q ^ 2 - 1) / m₁ + (q ^ 2 - 1) / m₂ - (q ^ 2 - 1) / (m₁ * m₂)`. -/
theorem corollary_3_5 {q m₁ m₂ k h : ℕ} (hq : Nat.card F = q ^ 2) (hq3 : 3 ≤ q)
    (hm₁_odd : Odd m₁) (hm₂_odd : Odd m₂)
    (hm₁_dvd : m₁ ∣ q + 1) (hm₂_dvd : m₂ ∣ q + 1)
    (hcop : Nat.Coprime m₁ m₂)
    (hk1 : 1 ≤ k) (hk : 2 * k ≤ q - 1) (hh : h ≤ k) :
    ∃ S : Submodule (fixedSubfield q hq)
        ((Fin ((q ^ 2 - 1) / m₁ + (q ^ 2 - 1) / m₂ - (q ^ 2 - 1) / (m₁ * m₂)) →
            fixedSubfield q hq) ×
          (Fin ((q ^ 2 - 1) / m₁ + (q ^ 2 - 1) / m₂ - (q ^ 2 - 1) / (m₁ * m₂)) →
            fixedSubfield q hq)),
      TauCeti.IsEAQECCMDS S ∧
        TauCeti.eaqeccLogicalDim S =
          ((q ^ 2 - 1) / m₁ + (q ^ 2 - 1) / m₂ - (q ^ 2 - 1) / (m₁ * m₂)) - k - h ∧
        TauCeti.eaqeccMinDist S = k + 1 ∧
        TauCeti.eaqeccEbits S = k - h := by
  classical
  let : Fintype Fˣ := Fintype.ofFinite Fˣ
  have hm₁_pos : 0 < m₁ := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hm₁_odd
  have hm₂_pos : 0 < m₂ := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hm₂_odd
  have hm₁₂_odd : Odd (m₁ * m₂) := hm₁_odd.mul hm₂_odd
  have hm₁₂_dvd : m₁ * m₂ ∣ q + 1 := hcop.mul_dvd_of_dvd_of_dvd hm₁_dvd hm₂_dvd
  have hcardF_units : Nat.card Fˣ = q ^ 2 - 1 := by rw [Nat.card_units, hq]
  have hdvd_units : ∀ {m : ℕ}, m ∣ q + 1 → (q ^ 2 - 1) / m ∣ Nat.card Fˣ := fun hm ↦ by
    rw [hcardF_units]
    exact Nat.div_dvd_of_dvd (by rw [sq_sub_one_eq (by omega)]; exact dvd_mul_of_dvd_left hm _)
  let n₁ := (q ^ 2 - 1) / m₁
  let n₂ := (q ^ 2 - 1) / m₂
  let n₁₂ := (q ^ 2 - 1) / (m₁ * m₂)
  let n := n₁ + n₂ - n₁₂
  have hgcd_n : Nat.gcd n₁ n₂ = n₁₂ := by
    obtain ⟨t, ht⟩ : m₁ * m₂ ∣ q ^ 2 - 1 :=
      (sq_sub_one_eq (q := q) (by omega)).symm ▸ dvd_mul_of_dvd_left hm₁₂_dvd (q - 1)
    have h1 : n₁ = m₂ * t := by dsimp [n₁]; rw [ht, mul_assoc, Nat.mul_div_cancel_left _ hm₁_pos]
    have h2 : n₂ = m₁ * t := by
      dsimp [n₂]; rw [ht, mul_comm m₁ m₂, mul_assoc, Nat.mul_div_cancel_left _ hm₂_pos]
    have h3 : n₁₂ = t := by
      dsimp [n₁₂]; rw [ht, Nat.mul_div_cancel_left _ (Nat.mul_pos hm₁_pos hm₂_pos)]
    rw [h1, h2, h3, Nat.gcd_mul_right, hcop.symm.gcd_eq_one, one_mul]
  let H₁ : Subgroup Fˣ := powKerSubgroup F n₁
  let H₂ : Subgroup Fˣ := powKerSubgroup F n₂
  have hH₁₂_eq : H₁ ⊓ H₂ = powKerSubgroup F n₁₂ := by
    dsimp only [H₁, H₂]; rw [powKerSubgroup_inf, hgcd_n]
  have hH₁_card : Nat.card H₁ = n₁ := natCard_powKerSubgroup (hdvd_units hm₁_dvd)
  have hH₂_card : Nat.card H₂ = n₂ := natCard_powKerSubgroup (hdvd_units hm₂_dvd)
  have hH₁₂_card : Nat.card ↥(H₁ ⊓ H₂) = n₁₂ :=
    hH₁₂_eq ▸ natCard_powKerSubgroup (hdvd_units hm₁₂_dvd)
  let s₁ : Finset Fˣ := Finset.univ.filter (· ∈ H₁)
  let s₂ : Finset Fˣ := Finset.univ.filter (· ∈ H₂)
  have hs₁₂_eq : s₁ ∩ s₂ = Finset.univ.filter (· ∈ H₁ ⊓ H₂) := by
    ext x; simp [s₁, s₂, Subgroup.mem_inf]
  have hcard_filt : ∀ (K : Subgroup Fˣ), (Finset.univ.filter (· ∈ K)).card = Nat.card K :=
    fun K ↦ by
      let : Fintype K := Fintype.ofFinite K; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hs₁_card : s₁.card = n₁ := (hcard_filt H₁).trans hH₁_card
  have hs₂_card : s₂.card = n₂ := (hcard_filt H₂).trans hH₂_card
  have hs₁₂_card : (s₁ ∩ s₂).card = n₁₂ := hs₁₂_eq ▸ (hcard_filt (H₁ ⊓ H₂)).trans hH₁₂_card
  have hs_union_card : (s₁ ∪ s₂).card = n := by
    have h := Finset.card_union_add_card_inter s₁ s₂
    rw [hs₁_card, hs₂_card, hs₁₂_card] at h; omega
  let e : Fin n ≃ ↥(s₁ ∪ s₂) :=
    ((Fintype.equivFin ↥(s₁ ∪ s₂)).trans
      (finCongr (by rw [Fintype.card_coe]; exact hs_union_card))).symm
  let v : Fin n → Fˣ := fun i ↦ (e i : Fˣ)
  let α : Fin n → F := fun i ↦ (v i : F)
  have hα : Function.Injective α :=
    Units.val_injective.comp (Subtype.val_injective.comp e.injective)
  have hnot_dvd_odd : ∀ {m : ℕ}, Odd m → m ∣ q + 1 → ∀ r s : Fin k,
      ¬ ((q ^ 2 - 1) / m ∣ (r.1 + 1) * q + (s.1 + 1)) := by
    intro m hm_odd hm_dvd r s
    obtain ⟨j, hj⟩ := hm_odd
    have hmk : m * k < (j + 1) * (q - 1) := by
      have h2 : 2 * (m * k) < 2 * ((j + 1) * (q - 1)) := by
        calc 2 * (m * k) = m * (2 * k) := by ring
          _ ≤ m * (q - 1) := Nat.mul_le_mul_left m hk
          _ < (m + 1) * (q - 1) := by nlinarith
          _ = 2 * ((j + 1) * (q - 1)) := by rw [hj]; ring
      exact Nat.lt_of_mul_lt_mul_left h2
    exact not_dvd_of_odd_dvd_add_one hq3 hj hm_dvd hmk
      (Nat.succ_pos r.1) (by omega) (Nat.succ_pos s.1) (by omega)
  have hso : (TauCeti.grsCode α v k).IsHermitianSelfOrthogonal q hq := by
    refine isHermitianSelfOrthogonal_grsCode_of_row_inner hq fun r s ↦ ?_
    let M := (r.1 + 1) * q + (s.1 + 1)
    have hsum₁ : ∑ x ∈ s₁, (x : F) ^ M = 0 :=
      sum_filter_subgroup_pow_eq_zero H₁ (hH₁_card ▸ hnot_dvd_odd hm₁_odd hm₁_dvd r s)
    have hsum₂ : ∑ x ∈ s₂, (x : F) ^ M = 0 :=
      sum_filter_subgroup_pow_eq_zero H₂ (hH₂_card ▸ hnot_dvd_odd hm₂_odd hm₂_dvd r s)
    have hsum₁₂ : ∑ x ∈ s₁ ∩ s₂, (x : F) ^ M = 0 := by
      rw [hs₁₂_eq]
      exact sum_filter_subgroup_pow_eq_zero (H₁ ⊓ H₂)
        (hH₁₂_card ▸ hnot_dvd_odd hm₁₂_odd hm₁₂_dvd r s)
    have hsum_union := sum_union_eq_zero_of_sums_eq_zero s₁ s₂ (fun x : Fˣ ↦ (x : F) ^ M)
      hsum₁ hsum₂ hsum₁₂
    have he_eq : ∑ i : Fin n, ((v i : F) * α i ^ r.1) ^ q * ((v i : F) * α i ^ s.1) =
        ∑ x ∈ s₁ ∪ s₂, (x : F) ^ M := by
      have hrew : ∑ i : Fin n, ((v i : F) * α i ^ r.1) ^ q * ((v i : F) * α i ^ s.1) =
          ∑ i : Fin n, ((e i : Fˣ) : F) ^ M := Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [α, v, M]
        rw [← pow_succ' ((e i : Fˣ) : F) r.1, ← pow_succ' ((e i : Fˣ) : F) s.1,
          ← pow_mul, ← pow_add]
      rw [hrew, Fintype.sum_equiv e _ (fun x : ↥(s₁ ∪ s₂) ↦ ((x : Fˣ) : F) ^ M) fun _ ↦ rfl]
      exact Finset.sum_coe_sort (s₁ ∪ s₂) fun x ↦ (x : F) ^ M
    rw [he_eq, hsum_union]
  have hk_lt_n : k < n := by
    have hn₁₂_le : n₁₂ ≤ n₂ :=
      hs₂_card ▸ hs₁₂_card ▸ Finset.card_le_card Finset.inter_subset_right
    have hq1_le_n₁ : q - 1 ≤ n₁ := sub_one_le_div_of_dvd_add_one hq3 hm₁_pos hm₁_dvd
    omega
  exact grsCode_hermitianEAQECC hq hq3 hα v hk1 hk_lt_n hh hso

end Corollary35

/-! ### 5. Corollary 3.6 and Table 1 Row 8 -/

section Corollary36

variable {F : Type*} [Field F] [Finite F] [DecidableEq F]

/-- Arithmetic core for Corollary 3.6: when `q ≥ 3` is odd, `m` is an even positive divisor of
`q - 1`, `s = (q - 1) / m`, and `n = (q + 1) * s`, `2 * n` never divides `x * q + y` for odd
`x, y` in `1 ≤ x, y ≤ q + 2 * s - 2`. -/
private lemma not_two_mul_dvd_odd_pair {q m s n x y : ℕ} (hq3 : 3 ≤ q)
    (hm_even : Even m) (hm_pos : 0 < m) (hm_dvd : m ∣ q - 1)
    (hs : s = (q - 1) / m) (hn : n = (q + 1) * s)
    (hx_odd : Odd x) (hx1 : 1 ≤ x) (hx_ub : x ≤ q + 2 * s - 2)
    (hy1 : 1 ≤ y) (hy_ub : y ≤ q + 2 * s - 2) :
    ¬ (2 * n ∣ x * q + y) := by
  intro ⟨c, hc⟩
  obtain ⟨r, hr⟩ := hm_even
  have hm_eq : m = 2 * r := by omega
  have hr_pos : 1 ≤ r := by omega
  have hs_pos : 1 ≤ s := by rw [hs]; exact Nat.div_pos (Nat.le_of_dvd (by omega) hm_dvd) hm_pos
  have hq_sub : q - 1 = 2 * r * s := by
    have hmul := Nat.mul_div_cancel' hm_dvd
    rw [← hs, hm_eq] at hmul; omega
  have h2s_le : 2 * s ≤ q - 1 := by
    calc 2 * s = 2 * 1 * s := by ring
      _ ≤ 2 * r * s := Nat.mul_le_mul_right s (Nat.mul_le_mul_left 2 hr_pos)
      _ = q - 1 := hq_sub.symm
  have hc_z : (x : ℤ) * q + y = c * (2 * (q + 1) * s) := by
    have : x * q + y = c * (2 * (q + 1) * s) := by rw [hn] at hc; linarith
    exact_mod_cast this
  let d : ℤ := 2 * (c : ℤ) * s - x
  have hd_eq : (y : ℤ) - x = d * (q + 1) := by
    have h2cs : 2 * (c : ℤ) * s = x + d := by dsimp [d]; ring
    linear_combination hc_z - (q + 1) * h2cs
  have hxu : (x : ℤ) ≤ q + 2 * s - 2 := by
    zify [show 2 ≤ q + 2 * s by omega] at hx_ub; exact hx_ub
  have hyu : (y : ℤ) ≤ q + 2 * s - 2 := by
    zify [show 2 ≤ q + 2 * s by omega] at hy_ub; exact hy_ub
  have h2s_z : 2 * (s : ℤ) ≤ q - 1 := by
    zify [show 1 ≤ q by omega] at h2s_le; exact h2s_le
  have hsz : (1 : ℤ) ≤ s := by exact_mod_cast hs_pos
  have hqz : (3 : ℤ) ≤ q := by exact_mod_cast hq3
  rcases lt_trichotomy d 0 with hd_neg | hd0 | hd_pos
  · by_cases hd1 : d = -1
    · have hxy : (x : ℤ) = y + (q + 1) := by rw [hd1] at hd_eq; omega
      have hq_z : (q : ℤ) = 2 * r * s + 1 := by exact_mod_cast (by omega : q = 2 * r * s + 1)
      have hy_div : (y : ℤ) + 1 = 2 * ((c : ℤ) - r) * s := by
        have h2cs : 2 * (c : ℤ) * s = x - 1 := by dsimp [d] at hd1; omega
        linear_combination -hxy - hq_z - h2cs
      have hcr : 1 ≤ (c : ℤ) - r := by
        by_contra hle
        have := Int.mul_nonpos_of_nonpos_of_nonneg (by omega : 2 * ((c : ℤ) - r) ≤ 0)
          (by omega : (0 : ℤ) ≤ s)
        omega
      have hy_big : 2 * (s : ℤ) ≤ y + 1 := by
        rw [hy_div]; exact Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    · have hprod : 2 * ((q : ℤ) + 1) ≤ (-d) * (q + 1) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      have hneg : (-d) * ((q : ℤ) + 1) = x - y := by rw [neg_mul, ← hd_eq, neg_sub]
      omega
  · have hx_even : (x : ℤ) = 2 * ((c : ℤ) * s) := by linear_combination -hd0
    obtain ⟨u, hu⟩ := hx_odd
    have : (x : ℤ) = 2 * u + 1 := by exact_mod_cast hu
    omega
  · by_cases hd1 : d = 1
    · have hyx : (y : ℤ) = x + (q + 1) := by rw [hd1] at hd_eq; omega
      have hx_div : (x : ℤ) + 1 = 2 * (c : ℤ) * s := by dsimp [d] at hd1; omega
      have hc1 : 1 ≤ (c : ℤ) := by
        by_contra hle
        have := Int.mul_nonpos_of_nonpos_of_nonneg (by omega : 2 * (c : ℤ) ≤ 0)
          (by omega : (0 : ℤ) ≤ s)
        omega
      have hx_big : 2 * (s : ℤ) ≤ x + 1 := by
        rw [hx_div]; exact Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    · have hprod : 2 * ((q : ℤ) + 1) ≤ d * (q + 1) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega

/-- General even-divisor form of **Corollary 3.6**: for any odd prime power `q ≥ 3`
(`Nat.card F = q ^ 2`) and any even positive divisor `m ∣ q - 1`, every `1 ≤ k ≤ (q + 1) / 2 +
(q - 1) / m - 1` and `0 ≤ h ≤ k` yields an MDS EAQEC
`[[(q ^ 2 - 1) / m, (q ^ 2 - 1) / m - k - h, k + 1, k - h]]_q` code. -/
theorem corollary_3_6_of_even_dvd {q m k h : ℕ} (hq : Nat.card F = q ^ 2) (hq3 : 3 ≤ q)
    (hq_odd : Odd q) (hm_even : Even m) (hm_pos : 0 < m) (hm_dvd : m ∣ q - 1)
    (hk1 : 1 ≤ k) (hk : k ≤ (q + 1) / 2 + (q - 1) / m - 1) (hh : h ≤ k) :
    ∃ S : Submodule (fixedSubfield q hq)
        ((Fin ((q ^ 2 - 1) / m) → fixedSubfield q hq) ×
          (Fin ((q ^ 2 - 1) / m) → fixedSubfield q hq)),
      TauCeti.IsEAQECCMDS S ∧
        TauCeti.eaqeccLogicalDim S = (q ^ 2 - 1) / m - k - h ∧
        TauCeti.eaqeccMinDist S = k + 1 ∧
        TauCeti.eaqeccEbits S = k - h := by
  let s := (q - 1) / m
  let n := (q ^ 2 - 1) / m
  have hs_pos : 1 ≤ s := Nat.div_pos (Nat.le_of_dvd (by omega) hm_dvd) hm_pos
  have hn_eq : n = (q + 1) * s := by
    obtain ⟨t, ht⟩ := hm_dvd
    have hs_eq : s = t := by dsimp only [s]; rw [ht, Nat.mul_div_cancel_left _ hm_pos]
    dsimp only [n]
    rw [sq_sub_one_eq (by omega), ht, mul_left_comm, Nat.mul_div_cancel_left _ hm_pos, hs_eq]
  have h2n_dvd : 2 * n ∣ Nat.card Fˣ := by
    obtain ⟨r, hr⟩ := hm_even
    have hm_eq : m = 2 * r := by omega
    have hq_sub : q - 1 = 2 * r * s := by
      have hmul := Nat.mul_div_cancel' hm_dvd
      rw [← show s = (q - 1) / m from rfl, hm_eq] at hmul; omega
    rw [Nat.card_units, hq, sq_sub_one_eq (by omega), hq_sub, hn_eq]
    exact ⟨r, by ring⟩
  obtain ⟨β, hβ⟩ := exists_unit_orderOf_eq (F := F) h2n_dvd
  let α : Fin n → F := fun i ↦ ((β ^ (2 * i.1) : Fˣ) : F)
  let v : Fin n → Fˣ := fun i ↦ β ^ i.1
  have hα : Function.Injective α := by
    intro i j hij
    wlog hij_le : i.1 ≤ j.1 generalizing i j
    · exact (this hij.symm (le_of_not_ge hij_le)).symm
    have hpow : β ^ (2 * i.1) = β ^ (2 * j.1) := Units.ext (by simpa [α] using hij)
    have h1 : β ^ (2 * (j.1 - i.1)) = 1 := by
      rw [← mul_left_inj (β ^ (2 * i.1)), one_mul, ← pow_add,
        show 2 * (j.1 - i.1) + 2 * i.1 = 2 * j.1 by omega, hpow]
    have hdvd := orderOf_dvd_of_pow_eq_one h1
    rw [hβ] at hdvd
    have hdvd' : n ∣ j.1 - i.1 := (mul_dvd_mul_iff_left (by omega : 2 ≠ 0)).mp hdvd
    have hzero : j.1 - i.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' (by omega)
    exact Fin.ext (by omega)
  have h2q1 : 2 * ((q + 1) / 2) = q + 1 := by obtain ⟨t, ht⟩ := hq_odd; omega
  have hk_2_le : 2 * k ≤ q + 2 * s - 1 := by omega
  have hso : (TauCeti.grsCode α v k).IsHermitianSelfOrthogonal q hq := by
    refine isHermitianSelfOrthogonal_grsCode_of_row_inner hq fun a b ↦ ?_
    let x := 2 * a.1 + 1
    let y := 2 * b.1 + 1
    let M := x * q + y
    have hx_odd : Odd x := ⟨a.1, rfl⟩
    have hy_odd : Odd y := ⟨b.1, rfl⟩
    have hnot_dvd : ¬ (2 * n ∣ M) :=
      not_two_mul_dvd_odd_pair hq3 hm_even hm_pos hm_dvd rfl hn_eq
        hx_odd (by omega) (by omega) (by omega) (by omega)
    have hM_even : Even M := by
      obtain ⟨p₁, hp₁⟩ := hx_odd.mul hq_odd
      obtain ⟨p₂, hp₂⟩ := hy_odd
      exact ⟨p₁ + p₂ + 1, by dsimp [M]; omega⟩
    let γ : Fˣ := β ^ M
    have hγn : (γ : F) ^ n = 1 := by
      obtain ⟨t, ht⟩ := hM_even
      have hM_eq : M = 2 * t := by omega
      have h1 : γ ^ n = (β ^ (2 * n)) ^ t := by
        dsimp only [γ]; rw [hM_eq, ← pow_mul, ← pow_mul]; congr 1; ring
      rw [← hβ, pow_orderOf_eq_one, one_pow] at h1
      simpa using congrArg Units.val h1
    have hγ1 : (γ : F) ≠ 1 := fun h1 ↦
      hnot_dvd (hβ ▸ orderOf_dvd_of_pow_eq_one (Units.ext (by simpa [γ] using h1)))
    have hsum0 : ∑ i : Fin n, (γ : F) ^ i.1 = 0 := sum_fin_pow_eq_zero hγn hγ1
    rw [← hsum0]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [α, v, γ, M, x, y]
    push_cast
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_mul, ← pow_add, ← pow_mul]
    ring
  have hk_lt_n : k < n := by
    let u := (q + 1) / 2
    have hu_ge : 2 ≤ u := by omega
    have hprod : 2 * (u + s - 1) ≤ (2 * u) * s := by
      zify [show 1 ≤ u + s by omega]
      nlinarith
    have h2k_le : 2 * k ≤ n := by
      rw [hn_eq, ← h2q1]
      exact (Nat.mul_le_mul_left 2 hk).trans hprod
    omega
  exact grsCode_hermitianEAQECC hq hq3 hα v hk1 hk_lt_n hh hso

/-- Equivalence characterizing even divisors `m = 2 ^ h₁ * a₁` of `q - 1` when `q = 2 ^ h₀ * a + 1`
(`a, a₁` odd). -/
theorem table1_row8_even_dvd_iff {q h₀ a m h₁ a₁ : ℕ}
    (hq : q = 2 ^ h₀ * a + 1) (ha : Odd a) (hm : m = 2 ^ h₁ * a₁) (ha₁ : Odd a₁) :
    (Even m ∧ m ∣ q - 1) ↔ (1 ≤ h₁ ∧ h₁ ≤ h₀ ∧ a₁ ∣ a) := by
  constructor
  · rintro ⟨hm_even, hm_dvd⟩
    have hq1 : q - 1 = 2 ^ h₀ * a := by omega
    rw [hm, hq1] at hm_dvd
    have h2h₁ : 2 ∣ 2 ^ h₁ := by
      obtain ⟨r, hr⟩ := hm_even
      exact (Nat.Coprime.dvd_of_dvd_mul_right (by simpa using ha₁.coprime_two_right)
        ⟨r, by omega⟩)
    have hh₁ : 1 ≤ h₁ := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at h2h₁
    have ha₁_dvd : a₁ ∣ a :=
      (ha₁.coprime_two_right.pow_right h₀).dvd_of_dvd_mul_left
        (dvd_trans (dvd_mul_left a₁ (2 ^ h₁)) hm_dvd)
    have h2_dvd : 2 ^ h₁ ∣ 2 ^ h₀ :=
      (ha.coprime_two_right.symm.pow_left h₁).dvd_of_dvd_mul_right
        (dvd_trans (dvd_mul_right (2 ^ h₁) a₁) hm_dvd)
    exact ⟨hh₁, (Nat.pow_dvd_pow_iff_le_right (by omega : 1 < 2)).mp h2_dvd, ha₁_dvd⟩
  · rintro ⟨hh₁, hh₀, ha₁_dvd⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨r, hr⟩ : 2 ∣ m := hm ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) a₁
      exact ⟨r, by omega⟩
    · have hq1 : q - 1 = 2 ^ h₀ * a := by omega
      rw [hm, hq1]
      exact mul_dvd_mul (Nat.pow_dvd_pow 2 hh₀) ha₁_dvd

/-- Quotient identity `(q - 1) / m = 2 ^ (h₀ - h₁) * (a / a₁)` for Table 1 Row 8 / Corollary 3.6.
-/
private lemma table1_row8_div_eq {q h₀ a m h₁ a₁ : ℕ}
    (hq : q = 2 ^ h₀ * a + 1) (ha : Odd a) (hm : m = 2 ^ h₁ * a₁)
    (hh₀ : h₁ ≤ h₀) (ha₁ : a₁ ∣ a) :
    (q - 1) / m = 2 ^ (h₀ - h₁) * (a / a₁) := by
  have ha₁_pos : 0 < a₁ := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at ha₁; simp [ha₁] at ha
  have hm_pos : 0 < m := by rw [hm]; positivity
  have hq1 : q - 1 = m * (2 ^ (h₀ - h₁) * (a / a₁)) := by
    calc q - 1 = 2 ^ (h₁ + (h₀ - h₁)) * (a₁ * (a / a₁)) := by
          rw [Nat.add_sub_cancel' hh₀, Nat.mul_div_cancel' ha₁, hq]; omega
      _ = m * (2 ^ (h₀ - h₁) * (a / a₁)) := by rw [pow_add, hm]; ring
  rw [hq1, Nat.mul_div_cancel_left _ hm_pos]

/-- **Table 1, Row 8**: for an odd prime power `q = 2 ^ h₀ * a + 1 ≥ 3` (`Odd a`) and an even
divisor `m = 2 ^ h₁ * a₁` of `q - 1` with `Odd a₁` and `a₁ ∣ a`, every `1 ≤ k ≤ (q + 1) / 2 +
2 ^ (h₀ - h₁) * (a / a₁) - 1` and `0 ≤ h ≤ k` yields an MDS EAQEC
`[[(q ^ 2 - 1) / m, (q ^ 2 - 1) / m - k - h, k + 1, k - h]]_q` code. -/
theorem table1_row8 {q h₀ a m h₁ a₁ k h : ℕ} (hq : Nat.card F = q ^ 2) (hq3 : 3 ≤ q)
    (hq_eq : q = 2 ^ h₀ * a + 1) (ha_odd : Odd a)
    (hm_eq : m = 2 ^ h₁ * a₁) (hm_even : Even m) (hm_dvd : m ∣ q - 1)
    (ha₁_odd : Odd a₁) (ha₁_dvd : a₁ ∣ a)
    (hk1 : 1 ≤ k) (hk : k ≤ (q + 1) / 2 + 2 ^ (h₀ - h₁) * (a / a₁) - 1) (hh : h ≤ k) :
    ∃ S : Submodule (fixedSubfield q hq)
        ((Fin ((q ^ 2 - 1) / m) → fixedSubfield q hq) ×
          (Fin ((q ^ 2 - 1) / m) → fixedSubfield q hq)),
      TauCeti.IsEAQECCMDS S ∧
        TauCeti.eaqeccLogicalDim S = (q ^ 2 - 1) / m - k - h ∧
        TauCeti.eaqeccMinDist S = k + 1 ∧
        TauCeti.eaqeccEbits S = k - h := by
  obtain ⟨hh₁, hh₀, _⟩ :=
    (table1_row8_even_dvd_iff hq_eq ha_odd hm_eq ha₁_odd).mp ⟨hm_even, hm_dvd⟩
  have h2 : 2 ^ h₀ = 2 * 2 ^ (h₀ - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ h₀)]
  have hq_odd : Odd q := ⟨2 ^ (h₀ - 1) * a, by rw [hq_eq, h2, mul_assoc]⟩
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hm_dvd; omega
  rw [← table1_row8_div_eq hq_eq ha_odd hm_eq hh₀ ha₁_dvd] at hk
  exact corollary_3_6_of_even_dvd hq hq3 hq_odd hm_even hm_pos hm_dvd hk1 hk hh

/-- **Corollary 3.6** (generalized by dropping the redundant lower bound `6 ≤ m`, matching Table 1
Row 8): let `q = 2 ^ h₀ * a + 1 ≥ 3` be an odd prime power (`Nat.card F = q ^ 2`) with `Odd a`,
let `m = 2 ^ h₁ * a₁` be an even divisor of `q - 1` (`1 ≤ h₁ ≤ h₀`, `a₁ ∣ a`), and let
`1 ≤ k ≤ (q + 1) / 2 + 2 ^ (h₀ - h₁) * (a / a₁) - 1` and `0 ≤ h ≤ k`. Then there exists an MDS
EAQEC `[[(q ^ 2 - 1) / m, (q ^ 2 - 1) / m - k - h, k + 1, k - h]]_q` code over
`fixedSubfield q hq`. -/
theorem corollary_3_6 {q h₀ a m h₁ a₁ k h : ℕ} (hq : Nat.card F = q ^ 2) (hq3 : 3 ≤ q)
    (hq_eq : q = 2 ^ h₀ * a + 1) (ha_odd : Odd a)
    (hm_eq : m = 2 ^ h₁ * a₁) (hh₁ : 1 ≤ h₁) (hh₀ : h₁ ≤ h₀)
    (ha₁_dvd : a₁ ∣ a)
    (hk1 : 1 ≤ k) (hk : k ≤ (q + 1) / 2 + 2 ^ (h₀ - h₁) * (a / a₁) - 1) (hh : h ≤ k) :
    ∃ S : Submodule (fixedSubfield q hq)
        ((Fin ((q ^ 2 - 1) / m) → fixedSubfield q hq) ×
          (Fin ((q ^ 2 - 1) / m) → fixedSubfield q hq)),
      TauCeti.IsEAQECCMDS S ∧
        TauCeti.eaqeccLogicalDim S = (q ^ 2 - 1) / m - k - h ∧
        TauCeti.eaqeccMinDist S = k + 1 ∧
        TauCeti.eaqeccEbits S = k - h := by
  have ha₁_odd : Odd a₁ := ha_odd.of_dvd_nat ha₁_dvd
  obtain ⟨hm_even, hm_dvd⟩ :=
    (table1_row8_even_dvd_iff hq_eq ha_odd hm_eq ha₁_odd).mpr ⟨hh₁, hh₀, ha₁_dvd⟩
  exact table1_row8 hq hq3 hq_eq ha_odd hm_eq hm_even hm_dvd ha₁_odd ha₁_dvd hk1 hk hh

end Corollary36

end

end

end Papers.arxiv_2206_13995
