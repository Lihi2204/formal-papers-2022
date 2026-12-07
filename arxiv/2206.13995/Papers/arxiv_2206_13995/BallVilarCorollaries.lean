module

public import Papers.arxiv_2206_13995.EAQECC
public import Papers.arxiv_2206_13995.BallVilarCodes

import TauCeti.FieldTheory.Finite.EulerCriterion
import TauCeti.GroupTheory.SpecificGroups.Cyclic.PowMonoidHom
import TauCeti.InformationTheory.Coding.Reindex
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Lagrange

/-!
# Corollaries and Example 3.5 from Ball–Vilar MDS Hermitian Self-Orthogonal Codes

This module formalizes the remaining Ball–Vilar-based corollaries and examples of Hao Chen,
"New MDS Entanglement-Assisted Quantum Codes from MDS Hermitian Self-Orthogonal Codes"
(`arXiv:2206.13995v5`), under standard Lean axioms:

1. **Ball–Vilar Example 3.5 (repaired)** (`ballVilar_example_3_5_of_poly`, `ballVilar_example_3_5`):
   explicit MDS Hermitian self-orthogonal GRS codes of length
   `q ^ 2 - (1 + t * (q - 1) + M)` and `q ^ 2 - 1 - t * (q - 1) - u * (q + 1)` over `𝔽_{q^2}`,
   proved unconditionally for all `u` satisfying the degree and positive-length bounds.
2. **Corollary 2.3** (`corollary_2_3_part1`, `corollary_2_3_part2`, `corollary_2_3_part2_mds`):
   `h`-dimension Hermitian hull `[q ^ 2 + 1, k, q ^ 2 + 2 - k]_{q^2}` MDS codes (`1 ≤ k ≤ q`,
   `k ≠ q - 1`, `0 ≤ h ≤ k`), `[q ^ 2 + 1, q - 1, q ^ 2 - q + 2]_{q^2}` codes for `q ≥ 3`
   (`0 ≤ h ≤ q - 1`), and the MDS refinement `[q ^ 2 + 1, q - 1, q ^ 2 - q + 3]_{q^2}` for
   `q = 2 ^ r` (`3 ≤ r` odd).
3. **Corollary 3.2 and Table 1, Rows 1–2** (`corollary_3_2_part1`, `corollary_3_2_part2`):
   MDS EAQEC `[[q ^ 2 + 1, q ^ 2 + 1 - k - h, k + 1, k - h]]_q` and
   `[[q ^ 2 + 1, q ^ 2 + 2 - q - h, q, q - 1 - h]]_q` codes on canonical `TauCeti.*` EAQECC
   predicates.
4. **Corollary 3.3 and Table 1, Row 3 (repaired)** (`corollary_3_3_part1`, `corollary_3_3_part2`):
   MDS EAQEC `[[n, n - k - h, k + 1, k - h]]_q` codes from Ball–Vilar Theorem 3.4 and
   Example 3.5.

## Source correspondence

* `main.tex`:
  * Section 2, Example 3.5 (line 171, repaired) -> `ballVilar_example_3_5_of_poly`,
    `ballVilar_example_3_5`.
  * Section 2, Corollary 2.3 (lines 177, 179) -> `corollary_2_3_part1`, `corollary_2_3_part2`,
    `corollary_2_3_part2_mds`.
  * Section 3, Corollary 3.2 (lines 203, 205) and Table 1, Rows 1–2 (lines 249–250) ->
    `corollary_3_2_part1`, `corollary_3_2_part2`.
  * Section 3, Corollary 3.3 (lines 209, 211, repaired) and Table 1, Row 3 (line 251, repaired) ->
    `corollary_3_3_part1`, `corollary_3_3_part2`.
-/

namespace Papers.arxiv_2206_13995

public section

noncomputable section

open Polynomial

/-! ### 1. Reindexing, subcode, and Hermitian dual distance helpers -/

section Helpers

private lemma two_ne_zero_of_natCard_odd {K : Type*} [Field K] {q : ℕ}
    (hq : Nat.card K = q) (hq_odd : Odd q) : (2 : K) ≠ 0 := fun h2 ↦ by
  have h11 : (2 : ℕ) • (1 : K) = 0 := by simpa [nsmul_eq_mul] using h2
  have hdvd : 2 ∣ Nat.card K := addOrderOf_eq_prime h11 one_ne_zero ▸ addOrderOf_dvd_natCard (1 : K)
  rw [hq] at hdvd
  exact Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hdvd) hq_odd

private lemma reindex_hermitianDual {F ι κ : Type*} [Field F] [Finite F]
    [Fintype ι] [Fintype κ] {q : ℕ} (hq : Nat.card F = q ^ 2)
    (C : TauCeti.LinearCode F ι) (e : κ ≃ ι) :
    (TauCeti.reindex C e).hermitianDual q hq = TauCeti.reindex (C.hermitianDual q hq) e := by
  ext y
  rw [Submodule.mem_hermitianDual, TauCeti.mem_reindex]
  constructor
  · intro hy
    refine ⟨fun i ↦ y (e.symm i), ?_, fun j ↦ by simp⟩
    rw [Submodule.mem_hermitianDual]
    intro x hx
    have hinner := hy (fun j ↦ x (e j)) (TauCeti.mem_reindex.mpr ⟨x, hx, fun _ ↦ rfl⟩)
    rw [CodingTheory.hermitianInner_def] at hinner ⊢
    refine Eq.trans ?_ hinner
    refine (Fintype.sum_equiv e (fun j ↦ (y (e.symm (e j))) ^ q * x (e j))
      (fun i ↦ (y (e.symm i)) ^ q * x i) fun _ ↦ rfl).symm.trans ?_
    exact Finset.sum_congr rfl fun j _ ↦ by rw [e.symm_apply_apply]
  · rintro ⟨z, hz, hzy⟩ x hx
    obtain ⟨u, hu, hux⟩ := TauCeti.mem_reindex.mp hx
    have hz_u := (Submodule.mem_hermitianDual hq).mp hz u hu
    rw [CodingTheory.hermitianInner_def] at hz_u ⊢
    refine Eq.trans ?_ hz_u
    exact (Finset.sum_congr rfl fun j _ ↦ by rw [hzy j, hux j]).trans
      (Fintype.sum_equiv e (fun j ↦ (z (e j)) ^ q * u (e j))
        (fun i ↦ (z i) ^ q * u i) fun _ ↦ rfl)

private lemma isHermitianSelfOrthogonal_reindex {F ι κ : Type*} [Field F] [Finite F]
    [Fintype ι] [Fintype κ] {q : ℕ} (hq : Nat.card F = q ^ 2)
    (C : TauCeti.LinearCode F ι) (e : κ ≃ ι) :
    (TauCeti.reindex C e).IsHermitianSelfOrthogonal q hq ↔
      C.IsHermitianSelfOrthogonal q hq := by
  rw [Submodule.isHermitianSelfOrthogonal_def, Submodule.isHermitianSelfOrthogonal_def,
    reindex_hermitianDual]
  refine ⟨fun h x hx ↦ ?_, fun h ↦ TauCeti.reindex_mono h e⟩
  obtain ⟨z, hz, hzx⟩ :=
    TauCeti.mem_reindex.mp (h (TauCeti.mem_reindex.mpr ⟨x, hx, fun _ ↦ rfl⟩))
  have heq : z = x := funext fun i ↦ by simpa using hzx (e.symm i)
  rwa [← heq]

private lemma reindex_option_to_fin {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {q k : ℕ} (hq : Nat.card F = q ^ 2) (C₀ : TauCeti.LinearCode F (Option F))
    (hso₀ : C₀.IsHermitianSelfOrthogonal q hq) (hmds₀ : TauCeti.IsMDS C₀)
    (hfin₀ : Module.finrank F C₀ = k) :
    ∃ C₁ : TauCeti.LinearCode F (Fin (q ^ 2 + 1)),
      C₁.IsHermitianSelfOrthogonal q hq ∧ TauCeti.IsMDS C₁ ∧ Module.finrank F C₁ = k := by
  have hcard : Fintype.card (Option F) = q ^ 2 + 1 := by
    rw [Fintype.card_option, ← Nat.card_eq_fintype_card, hq]
  let e : Fin (q ^ 2 + 1) ≃ Option F := (Fintype.equivFinOfCardEq hcard).symm
  exact ⟨TauCeti.reindex C₀ e, (isHermitianSelfOrthogonal_reindex hq C₀ e).mpr hso₀,
    (TauCeti.isMDS_reindex_iff C₀ e).mpr hmds₀, (TauCeti.finrank_reindex C₀ e).trans hfin₀⟩

private lemma hermitianDual_hammingMinDist_of_isMDS {F ι : Type*} [Field F] [Finite F]
    [Fintype ι] [DecidableEq F] {q : ℕ} (hq : Nat.card F = q ^ 2)
    {C : TauCeti.LinearCode F ι} (hmds : TauCeti.IsMDS C) (htop : C ≠ ⊤) :
    ((C.hermitianDual q hq : Set (ι → F))).hammingMinDist = Module.finrank F C + 1 := by
  have hdist := ((isMDS_hermitianDual_iff hq hmds.ne_bot htop).mpr hmds).hammingMinDist_eq
  have hfin := Submodule.finrank_add_finrank_hermitianDual hq C
  have hle : Module.finrank F C ≤ Fintype.card ι := by
    simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  omega

private lemma mds_hermitianSO_to_eaqecc {F : Type*} [Field F] [Finite F] [DecidableEq F]
    {q n k h : ℕ} (hq : Nat.card F = q ^ 2) (hq3 : 3 ≤ q)
    {C : TauCeti.LinearCode F (Fin n)} (hso : C.IsHermitianSelfOrthogonal q hq)
    (hmds : TauCeti.IsMDS C) (hfin : Module.finrank F C = k) (hk1 : 1 ≤ k) (hh : h ≤ k) :
    ∃ S : Submodule (fixedSubfield q hq)
        ((Fin n → fixedSubfield q hq) × (Fin n → fixedSubfield q hq)),
      TauCeti.IsEAQECCMDS S ∧ TauCeti.eaqeccLogicalDim S = n - k - h ∧
        TauCeti.eaqeccMinDist S = k + 1 ∧ TauCeti.eaqeccEbits S = k - h := by
  have h2k : 2 * k ≤ n := by
    simpa only [hfin, Fintype.card_fin] using hso.two_mul_finrank_le_card
  have htop : C ≠ ⊤ := fun hCtop ↦ by
    have hf := congrArg (fun M : Submodule F (Fin n → F) ↦ Module.finrank F M) hCtop
    rw [hfin, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hf
    omega
  have hdual_dist : ((C.hermitianDual q hq : Set (Fin n → F))).hammingMinDist = k + 1 := by
    rw [hermitianDual_hammingMinDist_of_isMDS hq hmds htop, hfin]
  obtain ⟨S, hS_mds, hS_dim, hS_dist, hS_ebits⟩ :=
    corollary_3_1_mds hq hq3 hso hmds htop (h := h) (by rw [hfin]; exact hh)
  refine ⟨S, hS_mds, ?_, ?_, ?_⟩
  · rwa [Fintype.card_fin, hfin] at hS_dim
  · rwa [hdual_dist] at hS_dist
  · rwa [hfin] at hS_ebits

private lemma exists_subcode_finrank_eq_sub_one_hammingMinDist_eq {F ι : Type*} [Field F]
    [Fintype ι] [DecidableEq F] {C : TauCeti.LinearCode F ι} (hbot : C ≠ ⊥)
    (hdim : 2 ≤ Module.finrank F C) :
    ∃ C' : TauCeti.LinearCode F ι, C' ≤ C ∧ C' ≠ ⊥ ∧
      Module.finrank F C' = Module.finrank F C - 1 ∧
      (C' : Set (ι → F)).hammingMinDist = (C : Set (ι → F)).hammingMinDist := by
  have hC_add : C.toAddSubgroup ≠ ⊥ := fun h ↦ hbot (Submodule.toAddSubgroup_injective h)
  obtain ⟨w, hwC, hw0, hwnorm⟩ := Set.exists_hammingNorm_eq_hammingMinDist hC_add
  let L' : Submodule F C := Submodule.span F {⟨w, hwC⟩}
  have hfinL' : Module.finrank F L' = 1 :=
    finrank_span_singleton fun h ↦ hw0 (congrArg Subtype.val h)
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl L'
  have hfinK : Module.finrank F K = Module.finrank F C - 1 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq L' K
    rw [hK.codisjoint.eq_top, hK.disjoint.eq_bot, finrank_top, finrank_bot, add_zero,
      hfinL'] at hsum
    omega
  obtain ⟨v, hvK, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun h ↦ by rw [h, finrank_bot] at hfinK; omega : K ≠ ⊥)
  let V : Submodule F K := Submodule.span F {⟨v, hvK⟩}
  have hfinV : Module.finrank F V = 1 :=
    finrank_span_singleton fun h ↦ hv0 (congrArg Subtype.val h)
  obtain ⟨K', hK'⟩ := Submodule.exists_isCompl V
  have hfinK' : Module.finrank F K' = Module.finrank F C - 2 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq V K'
    rw [hK'.codisjoint.eq_top, hK'.disjoint.eq_bot, finrank_top, finrank_bot, add_zero,
      hfinV, hfinK] at hsum
    omega
  let K'' : Submodule F C := K'.map K.subtype
  have hfinK'' : Module.finrank F K'' = Module.finrank F C - 2 := by
    rw [← hfinK']
    exact (Submodule.equivMapOfInjective K.subtype
      (Submodule.injective_subtype K) K').finrank_eq.symm
  let C₂' : Submodule F C := L' ⊔ K''
  have hdisj : L' ⊓ K'' = ⊥ := (hK.disjoint.mono_right (Submodule.map_subtype_le K K')).eq_bot
  have hfinC₂' : Module.finrank F C₂' = Module.finrank F C - 1 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq L' K''
    rw [hdisj, finrank_bot, add_zero, hfinL', hfinK''] at hsum
    dsimp only [C₂']; omega
  let C' : TauCeti.LinearCode F ι := C₂'.map C.subtype
  have hC'_le : C' ≤ C := Submodule.map_subtype_le C C₂'
  have hwC' : w ∈ C' := ⟨⟨w, hwC⟩, Submodule.mem_sup_left (Submodule.subset_span rfl), rfl⟩
  have hC'_ne : C' ≠ ⊥ := fun h ↦ hw0 (by rw [h, Submodule.mem_bot] at hwC'; exact hwC')
  have hfinC' : Module.finrank F C' = Module.finrank F C - 1 := by
    rw [← hfinC₂']
    exact (Submodule.equivMapOfInjective C.subtype
      (Submodule.injective_subtype C) C₂').finrank_eq.symm
  refine ⟨C', hC'_le, hC'_ne, hfinC', le_antisymm ?_ ?_⟩
  · exact (Set.hammingMinDist_le_hammingNorm C'.zero_mem hwC' hw0).trans_eq hwnorm
  · exact Set.hammingMinDist_le_of_subcode hC'_ne hC'_le

end Helpers

/-! ### 2. Ball–Vilar Example 3.5 (`main.tex:171`, repaired) -/

section BallVilarExample35

private lemma pow_q_sq_eq_self {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) (x : F) : x ^ (q ^ 2) = x := by
  let := Fintype.ofFinite F
  rw [← (Nat.card_eq_fintype_card (α := F)).symm.trans hq, FiniteField.pow_card]

private lemma pow_q_succ_fixed {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) (u : F) : (u ^ (q + 1)) ^ q = u ^ (q + 1) := by
  rw [← pow_mul, show (q + 1) * q = q ^ 2 + q by ring, pow_add, pow_q_sq_eq_self hq, ← pow_succ']

private lemma card_filter_add_qFrobenius_mul_pow_eq_zero {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {q t : ℕ} (hq : Nat.card F = q ^ 2) (ht_dvd : t ∣ q + 1) (ht1 : 1 ≤ t)
    (ω : Fˣ) (hω : (ω : F) ^ ((q ^ 2 - 1) / t) = (-1 : F) ^ ((q + 1) / t)) :
    (Finset.univ.filter fun x : F ↦ (ω : F) * x ^ t + (ω : F) ^ q * x ^ (q * t) = 0).card =
      1 + t * (q - 1) := by
  classical
  have hq1 : 1 < q := FiniteField.one_lt_of_natCard_eq_sq hq
  let A : Finset F := Finset.univ.filter fun x : F ↦
    (ω : F) * x ^ t + (ω : F) ^ q * x ^ (q * t) = 0
  have h0A : (0 : F) ∈ A := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [zero_pow (by omega : t ≠ 0), zero_pow (by positivity : q * t ≠ 0), mul_zero, mul_zero,
      add_zero]
  have hA_split : A.card = 1 + (A.erase 0).card := by
    conv_lhs => rw [← Finset.insert_erase h0A]
    rw [Finset.card_insert_of_notMem (Finset.notMem_erase _ _), add_comm]
  rw [hA_split]
  congr 1
  let m := t * (q - 1)
  have hm_pos : 0 < m := Nat.mul_pos ht1 (by omega)
  have hq_sq : q ^ 2 - 1 = (q + 1) * (q - 1) := by
    zify [hq1.le, show 1 ≤ q ^ 2 by nlinarith]; ring
  have hm_dvd : m ∣ q ^ 2 - 1 := by rw [hq_sq]; exact mul_dvd_mul_right ht_dvd (q - 1)
  have hm_dvd_units : m ∣ Nat.card Fˣ := by rwa [Nat.card_units, hq]
  let s := (q + 1) / t
  have hqs : q + 1 = t * s := (Nat.mul_div_cancel' ht_dvd).symm
  have hdiv_m : (q ^ 2 - 1) / m = s := by
    rw [hq_sq, hqs, show t * s * (q - 1) = m * s by dsimp [m]; ring,
      Nat.mul_div_cancel_left _ hm_pos]
  have hdiv_t : (q ^ 2 - 1) / t = (q - 1) * s := by
    rw [hq_sq, hqs, mul_assoc, Nat.mul_div_cancel_left _ ht1, mul_comm]
  let negOne : Fˣ := Units.mk0 (-1 : F) (neg_ne_zero.mpr one_ne_zero)
  let c : Fˣ := negOne * (ω ^ (q - 1))⁻¹
  have hc_pow : (c : F) ^ ((Nat.card F - 1) / m) = 1 := by
    rw [hq, hdiv_m]
    have hval : (c : F) = (-1 : F) * ((ω : F) ^ (q - 1))⁻¹ := by
      simp [c, negOne]
    rw [hval, mul_pow, inv_pow, ← pow_mul, ← hdiv_t, hω,
      mul_inv_cancel₀ (pow_ne_zero s (neg_ne_zero.mpr one_ne_zero))]
  obtain ⟨x₀, hx₀⟩ :=
    (TauCeti.FiniteField.exists_pow_eq_iff_pow_card_sub_one_div_eq_one
      (hq ▸ hm_dvd) c.ne_zero).mpr hc_pow
  let x₀u : Fˣ := Units.mk0 x₀ fun h ↦ c.ne_zero (by rw [← hx₀, h, zero_pow hm_pos.ne'])
  have hx₀u : x₀u ^ m = c := Units.ext hx₀
  let φ : Fˣ →* Fˣ := powMonoidHom m
  have hiff : ∀ x : Fˣ, (ω : F) * (x : F) ^ t + (ω : F) ^ q * (x : F) ^ (q * t) = 0 ↔
      x₀u⁻¹ * x ∈ φ.ker := by
    intro x
    have hexp : t + m = q * t := by dsimp [m]; zify [hq1.le]; ring
    have hfac : (ω : F) * (x : F) ^ t + (ω : F) ^ q * (x : F) ^ (q * t) =
        (ω : F) * (x : F) ^ t * (1 + (ω : F) ^ (q - 1) * (x : F) ^ m) := by
      calc (ω : F) * (x : F) ^ t + (ω : F) ^ q * (x : F) ^ (q * t)
          = (ω : F) * (x : F) ^ t +
              ((ω : F) * (ω : F) ^ (q - 1)) * ((x : F) ^ t * (x : F) ^ m) := by
            rw [← pow_succ', Nat.sub_add_cancel hq1.le, ← pow_add, hexp]
        _ = (ω : F) * (x : F) ^ t * (1 + (ω : F) ^ (q - 1) * (x : F) ^ m) := by ring
    have hne : (ω : F) * (x : F) ^ t ≠ 0 := mul_ne_zero ω.ne_zero (pow_ne_zero t x.ne_zero)
    rw [hfac, mul_eq_zero, or_iff_right hne, add_comm, add_eq_zero_iff_eq_neg]
    have h2 : (ω : F) ^ (q - 1) * (x : F) ^ m = -1 ↔ x ^ m = c := by
      have hcval : (c : F) = -((ω : F) ^ (q - 1))⁻¹ := by simp [c, negOne]
      have hωq : (ω : F) ^ (q - 1) ≠ 0 := pow_ne_zero _ ω.ne_zero
      rw [← Units.val_inj, Units.val_pow_eq_pow_val, hcval]
      constructor
      · intro h
        rw [← inv_mul_cancel_left₀ hωq ((x : F) ^ m), h, mul_neg, mul_one]
      · intro h
        rw [h, mul_neg, mul_inv_cancel₀ hωq]
    rw [h2, ← hx₀u]
    change x ^ m = x₀u ^ m ↔ (x₀u⁻¹ * x) ^ m = 1
    rw [mul_pow, inv_pow, inv_mul_eq_one, eq_comm]
  have hker_card : (Finset.univ : Finset φ.ker).card = t * (q - 1) := by
    change (Finset.univ : Finset φ.ker).card = m
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, IsCyclic.card_powMonoidHom_ker,
      Nat.gcd_eq_right hm_dvd_units]
  rw [← hker_card]
  refine Finset.card_bij (fun x hx ↦ ⟨x₀u⁻¹ * Units.mk0 x (Finset.mem_erase.mp hx).1,
    (hiff _).mp (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2⟩) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro x₁ hx₁ x₂ hx₂ heq
    have hmul := congrArg (fun u : φ.ker ↦ (x₀u * u.1 : Fˣ)) heq
    simpa only [mul_inv_cancel_left, Units.val_mk0] using congrArg Units.val hmul
  · intro u _
    let x : Fˣ := x₀u * u.1
    have hx_mem : (x : F) ∈ A.erase 0 := by
      rw [Finset.mem_erase, Finset.mem_filter]
      refine ⟨x.ne_zero, Finset.mem_univ _, (hiff x).mpr ?_⟩
      simp [x]
    refine ⟨(x : F), hx_mem, Subtype.ext (by simp [x])⟩

/-- **Example 3.5 (polynomial form, Ball–Vilar 2022)** (`main.tex`, line 171, repaired):
let `F` be a finite field of cardinality `q ^ 2`, `1 ≤ k ≤ q - 1`, `1 ≤ t`, `t ∣ q + 1`,
`f ∈ K[X]` over `K = fixedSubfield q hq` with `t + (q + 1) * f.natDegree ≤ (q - k) * q - 1`.
Suppose there exists `ω : Fˣ` satisfying `(ω : F) ^ ((q ^ 2 - 1) / t) = (-1 : F) ^ ((q + 1) / t)`
such that no root `x : F` of `ω * x ^ t + ω ^ q * x ^ (q * t) = 0` annihilates `f(x ^ (q + 1))`,
and `1 + t * (q - 1) + M < q ^ 2` where `M` is the number of roots of `f(x ^ (q + 1))` in `F`.
Then there exists a Hermitian self-orthogonal `[q ^ 2 - (1 + t * (q - 1) + M), k]_{q^2}` MDS
GRS code over `F`. -/
theorem ballVilar_example_3_5_of_poly {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {q k t : ℕ} (hq : Nat.card F = q ^ 2) (hk1 : 1 ≤ k) (hkq : k ≤ q - 1)
    (ht_dvd : t ∣ q + 1) (ht1 : 1 ≤ t)
    (f : (fixedSubfield q hq)[X])
    (hdeg : t + (q + 1) * f.natDegree ≤ (q - k) * q - 1)
    (hω : ∃ ω : Fˣ,
      (ω : F) ^ ((q ^ 2 - 1) / t) = (-1 : F) ^ ((q + 1) / t) ∧
      ∀ x : F, (ω : F) * x ^ t + (ω : F) ^ q * x ^ (q * t) = 0 →
        (f.map (algebraMap (fixedSubfield q hq) F)).eval (x ^ (q + 1)) ≠ 0)
    (hlen : 1 + t * (q - 1) +
      (Finset.univ.filter fun x : F ↦
        (f.map (algebraMap (fixedSubfield q hq) F)).eval (x ^ (q + 1)) = 0).card < q ^ 2) :
    ∃ C : TauCeti.LinearCode F (Fin (q ^ 2 - (1 + t * (q - 1) +
        (Finset.univ.filter fun x : F ↦
          (f.map (algebraMap (fixedSubfield q hq) F)).eval (x ^ (q + 1)) = 0).card))),
      C.IsHermitianSelfOrthogonal q hq ∧ TauCeti.IsMDS C ∧ Module.finrank F C = k := by
  classical
  obtain ⟨ω, hω, hdisj⟩ := hω
  let K := fixedSubfield q hq
  let fF : F[X] := f.map (algebraMap K F)
  let M := (Finset.univ.filter fun x : F ↦ fF.eval (x ^ (q + 1)) = 0).card
  let n := q ^ 2 - (1 + t * (q - 1) + M)
  have hn1 : 1 ≤ n := by dsimp [n, M, fF, K]; omega
  have hnq : n ≤ q ^ 2 := Nat.sub_le _ _
  let g : F[X] := C (ω : F) * X ^ t * fF.comp (X ^ (q + 1))
  have h1 : (C (ω : F) * X ^ t).natDegree ≤ t :=
    (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have h2 : (fF.comp (X ^ (q + 1))).natDegree ≤ (q + 1) * f.natDegree := by
    refine (Polynomial.natDegree_comp_le).trans ?_
    rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap K F)),
      Polynomial.natDegree_X_pow, mul_comm]
  have hg_deg : g.natDegree ≤ (q - k) * q - 1 :=
    (Polynomial.natDegree_mul_le).trans ((add_le_add h1 h2).trans hdeg)
  have hfF_fixed : ∀ x : F, (fF.eval (x ^ (q + 1))) ^ q = fF.eval (x ^ (q + 1)) := by
    intro x
    let y : K := ⟨x ^ (q + 1), (mem_fixedSubfield hq).mpr (pow_q_succ_fixed hq x)⟩
    have hev : fF.eval (x ^ (q + 1)) = K.subtype (f.eval y) :=
      Polynomial.eval_map_apply (algebraMap K F) y
    rw [hev]
    exact (mem_fixedSubfield hq).mp (f.eval y).2
  have hg_eval : ∀ x : F, g.eval x + (g.eval x) ^ q =
      ((ω : F) * x ^ t + (ω : F) ^ q * x ^ (q * t)) * fF.eval (x ^ (q + 1)) := by
    intro x
    have hgx : g.eval x = (ω : F) * x ^ t * fF.eval (x ^ (q + 1)) := by
      simp [g, Polynomial.eval_comp]
    rw [hgx, mul_pow, mul_pow, ← pow_mul, mul_comm t q, hfF_fixed x]
    ring
  let A : Finset F := Finset.univ.filter fun x : F ↦
    (ω : F) * x ^ t + (ω : F) ^ q * x ^ (q * t) = 0
  let B : Finset F := Finset.univ.filter fun x : F ↦ fF.eval (x ^ (q + 1)) = 0
  have hZ_eq : (Finset.univ.filter fun x : F ↦ g.eval x + (g.eval x) ^ q = 0) = A ∪ B := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, A, B,
      hg_eval x, mul_eq_zero]
  have hdisjAB : Disjoint A B := Finset.disjoint_filter.mpr fun x _ hxA hxB ↦
    hdisj x hxA hxB
  have hA_card : A.card = 1 + t * (q - 1) :=
    card_filter_add_qFrobenius_mul_pow_eq_zero hq ht_dvd ht1 ω hω
  have hZ_card : (Finset.univ.filter fun x : F ↦ g.eval x + (g.eval x) ^ q = 0).card =
      q ^ 2 - n := by
    rw [hZ_eq, Finset.card_union_of_disjoint hdisjAB, hA_card]
    dsimp [n, M, B, fF, K]
    omega
  obtain ⟨α, v, _, hso, hmds, hfin⟩ :=
    theorem_2_4_of_poly hq hn1 hnq hk1 hkq ⟨g, hg_deg, hZ_card⟩
  exact ⟨TauCeti.grsCode α v k, hso, hmds, hfin⟩

private lemma card_filter_units_pow_sub_one_div_two {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] {q : ℕ} (hq : Nat.card K = q) (hq_odd : Odd q)
    {c : K} (hc : c = 1 ∨ c = -1) :
    (Finset.univ.filter fun a : Kˣ ↦ (a : K) ^ ((q - 1) / 2) = c).card = (q - 1) / 2 := by
  have htwo : (2 : K) ≠ 0 := two_ne_zero_of_natCard_odd hq hq_odd
  have h1_ne : (1 : K) ≠ -1 := fun h ↦ htwo (by
    calc (2 : K) = 1 + 1 := one_add_one_eq_two.symm
      _ = 1 + (-1) := congrArg (1 + ·) h
      _ = 0 := add_neg_cancel 1)
  let φ : Kˣ →* Kˣ := powMonoidHom ((q - 1) / 2)
  have h2div : 2 * ((q - 1) / 2) = q - 1 := by obtain ⟨m, rfl⟩ := hq_odd; omega
  have hdvd_u : (q - 1) / 2 ∣ Nat.card Kˣ := by
    conv_rhs => rw [Nat.card_units, hq, ← h2div]
    exact dvd_mul_left _ 2
  let S₁ : Finset Kˣ := Finset.univ.filter fun a : Kˣ ↦ (a : K) ^ ((q - 1) / 2) = 1
  have hS₁_card : S₁.card = (q - 1) / 2 := by
    have hbij : S₁.card = (Finset.univ : Finset φ.ker).card :=
      Finset.card_bij (fun a ha ↦ ⟨a, Units.ext (Finset.mem_filter.mp ha).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        fun u _ ↦ ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Units.val u.2⟩, rfl⟩
    rw [hbij, Finset.card_univ, ← Nat.card_eq_fintype_card, IsCyclic.card_powMonoidHom_ker,
      Nat.gcd_eq_right hdvd_u]
  rcases hc with rfl | rfl
  · exact hS₁_card
  · let S₂ : Finset Kˣ := Finset.univ.filter fun a : Kˣ ↦ (a : K) ^ ((q - 1) / 2) = -1
    have hS₂_eq : S₂ = Finset.univ \ S₁ := by
      ext a
      simp only [S₂, S₁, Finset.mem_filter, Finset.mem_univ, Finset.mem_sdiff, true_and]
      have hsq : ((a : K) ^ ((q - 1) / 2)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, h2div, ← hq, Nat.card_eq_fintype_card]
        exact FiniteField.pow_card_sub_one_eq_one (a : K) a.ne_zero
      rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h, h1_ne, h1_ne.symm]
    change S₂.card = (q - 1) / 2
    rw [hS₂_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      ← Nat.card_eq_fintype_card, Nat.card_units, hq, hS₁_card]
    omega

private lemma example_3_5_deg_le {q k t u : ℕ} (hq3 : 3 ≤ q) (hq_odd : Odd q)
    (hkq : k ≤ q - 1) (ht_dvd : t ∣ (q + 1) / 2) (hu : u ≤ (q - 1) / 2)
    (hdeg : 1 + (q + 1) * u ≤ (q - k) * q - 1)
    (hlen : 1 + t * (q - 1) + u * (q + 1) < q ^ 2) :
    t + (q + 1) * u ≤ (q - k) * q - 1 := by
  have ht_le : t ≤ (q + 1) / 2 := Nat.le_of_dvd (by omega) ht_dvd
  have h2q1 : 2 * ((q + 1) / 2) = q + 1 := by obtain ⟨r, rfl⟩ := hq_odd; omega
  have h2q_sub : 2 * ((q - 1) / 2) = q - 1 := by obtain ⟨r, rfl⟩ := hq_odd; omega
  have hm_ge : 1 ≤ q - k := by omega
  have hmq_ge : q ≤ (q - k) * q := by simpa using Nat.mul_le_mul_right q hm_ge
  have hum : u ≤ q - k - 1 := by
    by_contra h
    have hmu : q - k ≤ u := by omega
    have h1 : (q - k) * (q + 1) ≤ (q + 1) * u := by
      rw [mul_comm (q + 1) u]; exact Nat.mul_le_mul_right (q + 1) hmu
    have h2 : (q - k) * (q + 1) = (q - k) * q + (q - k) := Nat.mul_succ (q - k) q
    omega
  rcases eq_or_lt_of_le hum with hu_eq | hu_lt
  · have htm_lt : t + (q - k) ≤ q := by
      by_contra h
      have hge : q + 1 ≤ t + (q - k) := by omega
      have ht_eq : t = (q + 1) / 2 := by omega
      have hm_eq : q - k = (q + 1) / 2 := by omega
      have hu_eq' : u = (q - 1) / 2 := by omega
      have h2t : 2 * t = q + 1 := by omega
      have h2u : 2 * u = q - 1 := by omega
      have h2len : 2 * (1 + t * (q - 1) + u * (q + 1)) < 2 * q ^ 2 := by omega
      have hsq : (q + 1) * (q - 1) = q ^ 2 - 1 := by
        zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
      have hsum_eq : 2 * (1 + t * (q - 1) + u * (q + 1)) = 2 * q ^ 2 := by
        have hq1 : 1 ≤ q ^ 2 := by nlinarith
        calc 2 * (1 + t * (q - 1) + u * (q + 1))
            = 2 + (2 * t) * (q - 1) + (2 * u) * (q + 1) := by ring
          _ = 2 + (q + 1) * (q - 1) + (q - 1) * (q + 1) := by rw [h2t, h2u]
          _ = 2 + 2 * ((q + 1) * (q - 1)) := by ring
          _ = 2 + 2 * (q ^ 2 - 1) := by rw [hsq]
          _ = 2 * q ^ 2 := by omega
      omega
    have h1 : (q + 1) * u + (q + 1) = (q - k) * (q + 1) := by
      rw [← Nat.mul_add_one (q + 1) u, show u + 1 = q - k by omega, mul_comm]
    have h2 : (q - k) * (q + 1) = (q - k) * q + (q - k) := Nat.mul_succ (q - k) q
    omega
  · have hu_le : u + 2 ≤ q - k := by omega
    have h1 : 2 * ((q + 1) * u) + 4 * (q + 1) ≤ 2 * ((q - k) * (q + 1)) := by
      calc 2 * ((q + 1) * u) + 4 * (q + 1) = 2 * (u + 2) * (q + 1) := by ring
        _ ≤ 2 * (q - k) * (q + 1) := Nat.mul_le_mul_right (q + 1) (by omega)
        _ = 2 * ((q - k) * (q + 1)) := by ring
    have h2 : (q - k) * (q + 1) = (q - k) * q + (q - k) := Nat.mul_succ (q - k) q
    have h2t : 2 * t ≤ q + 1 := by omega
    omega

private lemma exists_hermitianSO_grs_of_odd_block_bound {F : Type*} [Field F] [Finite F]
    [DecidableEq F] {q n k r : ℕ} (hq : Nat.card F = q ^ 2) (hq_odd : Odd q)
    (hk1 : 1 ≤ k) (hr1 : 1 ≤ r) (hrq : r ≤ q) (h2kr : 2 * k * r ≤ n) (hnqr : n ≤ q * r) :
    ∃ C : TauCeti.LinearCode F (Fin n),
      C.IsHermitianSelfOrthogonal q hq ∧ TauCeti.IsMDS C ∧ Module.finrank F C = k := by
  classical
  let := Fintype.ofFinite F
  let K := fixedSubfield q hq
  let : Fintype K := Fintype.ofFinite K
  have hKcard : Nat.card K = q := natCard_fixedSubfield q hq
  have hKcard' : Fintype.card K = q := (Nat.card_eq_fintype_card (α := K)).symm.trans hKcard
  have hq1 : 1 < q := FiniteField.one_lt_of_natCard_eq_sq hq
  have htwoK : (2 : K) ≠ 0 := two_ne_zero_of_natCard_odd hKcard hq_odd
  have htwoF : (2 : F) ≠ 0 := fun h2 ↦ htwoK (K.subtype_injective (by simpa [map_ofNat] using h2))
  obtain ⟨α₀, hα₀⟩ : ∃ α₀ : F, α₀ ∉ K := by
    by_contra h
    push Not at h
    have hle : Fintype.card F ≤ Fintype.card K :=
      Fintype.card_le_of_injective (fun x : F ↦ (⟨x, h x⟩ : K)) fun a b hab ↦
        congrArg Subtype.val hab
    rw [← Nat.card_eq_fintype_card, hq, hKcard'] at hle
    nlinarith
  let δ : F := α₀ - α₀ ^ q
  have hδ0 : δ ≠ 0 := sub_ne_zero.mpr fun h ↦ hα₀ ((mem_fixedSubfield hq).mpr h.symm)
  let σ := FiniteField.qFrobeniusEquiv F q hq
  have hδq : δ ^ q = -δ := by
    have h1 : σ δ = α₀ ^ q - α₀ := by
      calc σ (α₀ - α₀ ^ q) = σ α₀ - σ (σ α₀) := by
            rw [map_sub, FiniteField.qFrobeniusEquiv_apply]
        _ = α₀ ^ q - α₀ := by
            rw [FiniteField.qFrobeniusEquiv_involutive hq α₀, FiniteField.qFrobeniusEquiv_apply]
    have h2 : σ δ = δ ^ q := FiniteField.qFrobeniusEquiv_apply hq δ
    rw [← h2, h1, neg_sub]
  let m : Fin r → ℕ := fun j ↦ n / r + if j.1 < n % r then 1 else 0
  have hm_sum : ∑ j : Fin r, m j = n := by
    simp only [m, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    have hrem : (∑ j : Fin r, if j.1 < n % r then 1 else 0) = n % r := by
      rw [← Finset.card_filter]
      let f : Fin (n % r) ↪ Fin r :=
        ⟨fun t ↦ ⟨t.1, lt_trans t.2 (Nat.mod_lt n hr1)⟩,
         fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hfilt : (Finset.univ.filter fun j : Fin r ↦ j.1 < n % r) = Finset.univ.map f := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f]
        exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, Fin.ext rfl⟩, fun ⟨t, ht⟩ ↦ ht ▸ t.2⟩
      rw [hfilt, Finset.card_map, Finset.card_fin]
    rw [hrem]
    exact Nat.div_add_mod n r
  have hm_bounds : ∀ j : Fin r, 2 * k ≤ m j ∧ m j ≤ q := by
    intro j
    have h2k_div : 2 * k ≤ n / r := (Nat.le_div_iff_mul_le hr1).mpr h2kr
    have hdiv_le : n / r ≤ q := Nat.div_le_of_le_mul (by rwa [mul_comm])
    refine ⟨by dsimp [m]; omega, ?_⟩
    by_cases hmod0 : n % r = 0
    · dsimp [m]; split_ifs <;> omega
    · have hn_eq : (n / r) * r + n % r = n := Nat.div_add_mod' n r
      have hm1 : 1 ≤ n % r := Nat.pos_of_ne_zero hmod0
      have hlt : n / r < q := by
        by_contra hqle
        push Not at hqle
        have hqr : q * r ≤ (n / r) * r := Nat.mul_le_mul_right r hqle
        omega
      dsimp [m]; split_ifs <;> omega
  let eK : Fin q ≃ K := (Fintype.equivFinOfCardEq hKcard').symm
  let c : Fin r → K := fun j ↦ eK ⟨j.1, lt_of_lt_of_le j.2 hrq⟩
  have hc_inj : Function.Injective c := fun j₁ j₂ hj ↦ by
    have := eK.injective hj
    exact Fin.ext (by simpa using congrArg Fin.val this)
  let β : (j : Fin r) → Fin (m j) → K :=
    fun j i ↦ eK ⟨i.1, lt_of_lt_of_le i.2 (hm_bounds j).2⟩
  have hβ_inj : ∀ j : Fin r, Function.Injective (β j) := fun j i₁ i₂ hi ↦ by
    have := eK.injective hi
    exact Fin.ext (by simpa using congrArg Fin.val this)
  let pt0 : (Σ j : Fin r, Fin (m j)) → F := fun p ↦ (c p.1 : F) * δ + (β p.1 p.2 : F)
  have hσ_K : ∀ x : K, σ (x : F) = (x : F) := fun x ↦ by
    rw [FiniteField.qFrobeniusEquiv_apply, (mem_fixedSubfield hq).mp x.2]
  have hpt0_q : ∀ p : (Σ j : Fin r, Fin (m j)),
      pt0 p ^ q = (β p.1 p.2 : F) - (c p.1 : F) * δ := fun p ↦ by
    dsimp only [pt0]
    rw [← FiniteField.qFrobeniusEquiv_apply hq]
    change σ ((c p.1 : F) * δ + (β p.1 p.2 : F)) = _
    rw [map_add, map_mul, hσ_K, hσ_K, FiniteField.qFrobeniusEquiv_apply hq δ, hδq]
    ring
  have hpt0_inj : Function.Injective pt0 := by
    rintro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ heq
    have heq_q := congrArg (· ^ q) heq
    rw [hpt0_q ⟨j₁, i₁⟩, hpt0_q ⟨j₂, i₂⟩] at heq_q
    have hdiff : 2 * ((c j₁ : F) - (c j₂ : F)) * δ = 0 := by
      dsimp only [pt0] at heq
      linear_combination heq - heq_q
    have hc_eq : (c j₁ : F) = (c j₂ : F) := sub_eq_zero.mp <|
      ((mul_eq_zero.mp hdiff).resolve_right hδ0 |> mul_eq_zero.mp).resolve_left htwoF
    obtain rfl : j₁ = j₂ := hc_inj (K.subtype_injective hc_eq)
    have hβ_eq : (β j₁ i₁ : F) = (β j₁ i₂ : F) := by
      dsimp only [pt0] at heq
      exact add_left_cancel heq
    exact congrArg (Sigma.mk j₁) (hβ_inj j₁ (K.subtype_injective hβ_eq))
  let d : (j : Fin r) → Fin (m j) → K :=
    fun j i ↦ ∏ i' ∈ Finset.univ.erase i, (β j i - β j i')
  have hd_ne : ∀ j i, d j i ≠ 0 := fun j i ↦
    Finset.prod_ne_zero_iff.mpr fun i' hi' h0 ↦
      (Finset.mem_erase.mp hi').1 (hβ_inj j (sub_eq_zero.mp h0)).symm
  choose v_raw hv_ne hv_pow using fun p : (Σ j : Fin r, Fin (m j)) ↦
    FiniteField.exists_pow_succ_eq_of_pow_eq_ne_zero hq
      ((mem_fixedSubfield hq).mp ((d p.1 p.2)⁻¹).2)
      (fun h0 ↦ inv_ne_zero (hd_ne p.1 p.2) (K.subtype_injective (by simpa using h0)))
  let v0 : (Σ j : Fin r, Fin (m j)) → Fˣ := fun p ↦ Units.mk0 (v_raw p) (hv_ne p)
  have hv0_pow : ∀ p, (v0 p : F) ^ (q + 1) = ((d p.1 p.2 : F))⁻¹ := fun p ↦ by
    simpa [v0, Units.val_mk0] using hv_pow p
  have hsum0 : ∀ a b : ℕ, a < k → b < k →
      ∑ p : (Σ j : Fin r, Fin (m j)), (v0 p : F) ^ (q + 1) * pt0 p ^ (b * q + a) = 0 := by
    intro a b ha hb
    rw [Fintype.sum_sigma]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    let P : F[X] := (X - C ((c j : F) * δ)) ^ b * (X + C ((c j : F) * δ)) ^ a
    have hP_nat : P.natDegree ≤ b + a :=
      (Polynomial.natDegree_mul_le).trans (add_le_add
        ((Polynomial.natDegree_pow_le).trans (by rw [Polynomial.natDegree_X_sub_C, mul_one]))
        ((Polynomial.natDegree_pow_le).trans (by rw [Polynomial.natDegree_X_add_C, mul_one])))
    have hmj2 : 2 * k ≤ m j := (hm_bounds j).1
    have hP_lt : P.natDegree < m j := lt_of_le_of_lt hP_nat (by omega)
    have hP_lt_pred : P.natDegree < m j - 1 := lt_of_le_of_lt hP_nat (by omega)
    have hP_deg : P.degree < (Finset.univ : Finset (Fin (m j))).card :=
      lt_of_le_of_lt Polynomial.degree_le_natDegree (by rw [Finset.card_fin]; exact_mod_cast hP_lt)
    have hP_coeff : P.coeff ((Finset.univ : Finset (Fin (m j))).card - 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Finset.card_fin]; exact hP_lt_pred)
    have hLag := Lagrange.coeff_eq_sum (s := Finset.univ)
      (v := fun i : Fin (m j) ↦ (β j i : F))
      (fun i₁ _ i₂ _ hi ↦ hβ_inj j (K.subtype_injective hi)) hP_deg
    rw [hP_coeff] at hLag
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hLag.symm
    have hpow_eval : pt0 ⟨j, i⟩ ^ (b * q + a) = P.eval (β j i : F) := by
      rw [pow_add, mul_comm b q, pow_mul, hpt0_q ⟨j, i⟩]
      dsimp only [P, pt0]
      simp [add_comm ((c j : F) * δ) (β j i : F)]
    have hd_coe : (d j i : F) =
        ∏ i' ∈ Finset.univ.erase i, ((β j i : F) - (β j i' : F)) := by
      dsimp only [d]
      simp [K.coe_sub]
    rw [hv0_pow ⟨j, i⟩, hpow_eval, hd_coe, inv_mul_eq_div]
  have hcard_sigma : Fintype.card (Σ j : Fin r, Fin (m j)) = n := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact hm_sum
  let eσ : Fin n ≃ (Σ j : Fin r, Fin (m j)) := (Fintype.equivFinOfCardEq hcard_sigma).symm
  let α : Fin n → F := pt0 ∘ eσ
  let v : Fin n → Fˣ := v0 ∘ eσ
  have hα : Function.Injective α := hpt0_inj.comp eσ.injective
  have hk_le : k ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    have h1 : 2 * k ≤ 2 * k * r := Nat.le_mul_of_pos_right _ hr1
    omega
  have hso : (TauCeti.grsCode α v k).IsHermitianSelfOrthogonal q hq := by
    rw [grsCode_isHermitianSelfOrthogonal_iff]
    intro a b ha hb
    rw [Fintype.sum_equiv eσ (fun i ↦ (v i : F) ^ (q + 1) * α i ^ (b * q + a))
      (fun p ↦ (v0 p : F) ^ (q + 1) * pt0 p ^ (b * q + a)) fun _ ↦ rfl]
    exact hsum0 a b ha hb
  exact ⟨TauCeti.grsCode α v k, hso, TauCeti.isMDS_grsCode hα v hk1 hk_le,
    TauCeti.finrank_grsCode hα v hk_le⟩

private lemma example_3_5_gt_block_params {q k t u : ℕ} (hq3 : 3 ≤ q) (hq_odd : Odd q)
    (hk1 : 1 ≤ k) (hkq : k ≤ q - 1) (ht_dvd : t ∣ (q + 1) / 2) (ht1 : 1 ≤ t)
    (hu_gt : (q - 1) / 2 < u) (hdeg : 1 + (q + 1) * u ≤ (q - k) * q - 1)
    (hlen : 1 + t * (q - 1) + u * (q + 1) < q ^ 2) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ q ∧
      2 * k * r ≤ q ^ 2 - 1 - t * (q - 1) - u * (q + 1) ∧
      q ^ 2 - 1 - t * (q - 1) - u * (q + 1) ≤ q * r := by
  have h2q1 : 2 * ((q + 1) / 2) = q + 1 := by obtain ⟨r, rfl⟩ := hq_odd; omega
  have h2q_sub : 2 * ((q - 1) / 2) = q - 1 := by obtain ⟨r, rfl⟩ := hq_odd; omega
  have h2u_ge : q + 1 ≤ 2 * u := by omega
  have h2k_le : 2 * k ≤ q - 3 := by
    have h1qk : 1 ≤ (q - k) * q :=
      Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
    have hmul : (q + 1) * (q + 1) + 4 ≤ 2 * (q - k) * q := by
      calc (q + 1) * (q + 1) + 4 = 2 + (q + 1) * (q + 1) + 2 := by ring
        _ ≤ 2 + (q + 1) * (2 * u) + 2 := by gcongr
        _ = 2 * (1 + (q + 1) * u) + 2 := by ring
        _ ≤ 2 * ((q - k) * q - 1) + 2 := by omega
        _ = (2 * ((q - k) * q) - 2) + 2 := by rw [Nat.mul_sub, mul_one]
        _ = 2 * ((q - k) * q) := Nat.sub_add_cancel (by omega)
        _ = 2 * (q - k) * q := by rw [mul_assoc]
    have hsum_qk : 2 * (q - k) * q + 2 * k * q = 2 * q * q := by
      calc 2 * (q - k) * q + 2 * k * q = 2 * ((q - k) + k) * q := by ring
        _ = 2 * q * q := by rw [Nat.sub_add_cancel (by omega : k ≤ q)]
    have hsub2 : (q - 2) * q + 2 * q = q * q := by
      calc (q - 2) * q + 2 * q = (q - 2 + 2) * q := by ring
        _ = q * q := by rw [Nat.sub_add_cancel (by omega : 2 ≤ q)]
    have hsq_p : (q + 1) * (q + 1) + 4 = q * q + 2 * q + 5 := by ring
    have h2kq_le : 2 * k * q + (q * q + 2 * q + 5) ≤ 2 * q * q := by linarith
    have hq2k_lt : 2 * k * q < (q - 2) * q := by linarith
    have h2k_lt : 2 * k < q - 2 := by
      by_contra hge
      have hmul' : (q - 2) * q ≤ 2 * k * q := Nat.mul_le_mul_right q (by omega)
      omega
    obtain ⟨w, hw⟩ := hq_odd
    omega
  have h4t_le : 4 * t ≤ q + 1 := by
    obtain ⟨d, hd⟩ := ht_dvd
    have hd_ne : d ≠ 0 := fun h0 ↦ by simp [h0] at hd; omega
    have hd_ne1 : d ≠ 1 := by
      intro hd1
      rw [hd1, mul_one] at hd
      have h2t : 2 * t = q + 1 := by omega
      have hsq : (q + 1) * (q - 1) = q ^ 2 - 1 := by
        zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
      have hq1 : 1 ≤ q ^ 2 := by nlinarith
      have hq_lt : q ^ 2 + 1 ≤ (q + 1) * (q + 1) := by nlinarith
      have hle_u : (q + 1) * (q + 1) ≤ (2 * u) * (q + 1) :=
        Nat.mul_le_mul_right (q + 1) h2u_ge
      have h2len : 2 * (1 + t * (q - 1) + u * (q + 1)) < 2 * q ^ 2 := by omega
      have h2ge : 2 * q ^ 2 < 2 * (1 + t * (q - 1) + u * (q + 1)) := by
        calc 2 * q ^ 2 < 2 + (q ^ 2 - 1) + (q + 1) * (q + 1) := by omega
          _ = 2 + (2 * t) * (q - 1) + (q + 1) * (q + 1) := by rw [← hsq, h2t]
          _ ≤ 2 + (2 * t) * (q - 1) + (2 * u) * (q + 1) := by gcongr
          _ = 2 * (1 + t * (q - 1) + u * (q + 1)) := by ring
      omega
    have hd2 : 2 ≤ d := by omega
    have h2t_le : 2 * t ≤ (q + 1) / 2 := by
      calc 2 * t = t * 2 := by ring
        _ ≤ t * d := Nat.mul_le_mul_left t hd2
        _ = (q + 1) / 2 := hd.symm
    omega
  have hu_le : u ≤ q - k - 1 := by
    have h1qk : 1 ≤ (q - k) * q :=
      Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
    have h1 : (q - k) * q - 1 = (q - k - 1) * (q + 1) + k := by
      zify [show k ≤ q by omega, show 1 ≤ q - k by omega, h1qk]; ring
    by_contra hlt
    have hge : q - k ≤ u := by omega
    have hm1 : (q - k) * (q + 1) ≤ (q + 1) * u := by
      rw [mul_comm (q + 1) u]; exact Nat.mul_le_mul_right (q + 1) hge
    have hm2 : (q - k) * (q + 1) = (q - k - 1) * (q + 1) + (q + 1) := by
      calc (q - k) * (q + 1) = (q - k - 1 + 1) * (q + 1) := by
            rw [Nat.sub_add_cancel (by omega : 1 ≤ q - k)]
        _ = (q - k - 1) * (q + 1) + (q + 1) := by ring
    omega
  let m : ℕ := q - 1 - u
  have hkm : k ≤ m := by dsimp [m]; omega
  have h2m_le : 2 * m ≤ q - 3 := by dsimp [m]; omega
  let n : ℕ := q ^ 2 - 1 - t * (q - 1) - u * (q + 1)
  have hn_pos : 1 ≤ n := by dsimp [n]; omega
  have hn_eq : (n : ℤ) = (m : ℤ) * (q + 1) - t * (q - 1) := by
    have hu_q1 : u ≤ q - 1 := by omega
    have hq2_1 : 1 ≤ q ^ 2 := by nlinarith
    have hsub_le : 1 + t * (q - 1) + u * (q + 1) ≤ q ^ 2 := hlen.le
    dsimp [n, m]
    zify [hq2_1, show 1 ≤ q by omega, hu_q1,
      show t * (q - 1) ≤ q ^ 2 - 1 by omega,
      show u * (q + 1) ≤ q ^ 2 - 1 - t * (q - 1) by omega]
    ring
  have htm : t ≤ m := by
    by_contra hlt
    have hmt : (m : ℤ) ≤ t - 1 := by omega
    have h1 : (m : ℤ) * (q + 1) ≤ (t - 1) * (q + 1) :=
      Int.mul_le_mul_of_nonneg_right hmt (by omega)
    have h2 : (n : ℤ) ≤ 2 * (t : ℤ) - q - 1 := by linarith
    have h4tz : 4 * (t : ℤ) ≤ q + 1 := by exact_mod_cast h4t_le
    have hn1z : (1 : ℤ) ≤ n := by exact_mod_cast hn_pos
    linarith
  rcases eq_or_lt_of_le htm with hmt_eq | hmt_lt
  · refine ⟨1, le_rfl, by omega, ?_, ?_⟩
    · have hn_2t : n = 2 * t := by
        zify; rw [hn_eq, hmt_eq]; ring
      change 2 * k * 1 ≤ n
      rw [hn_2t]; omega
    · have hn_2t : n = 2 * t := by
        zify; rw [hn_eq, hmt_eq]; ring
      change n ≤ q * 1
      rw [hn_2t]; omega
  · refine ⟨m - t + 1, by omega, by omega, ?_, ?_⟩
    · have hm_t0 : (0 : ℤ) ≤ (m : ℤ) - t := by omega
      have hq2k_z : 2 * (k : ℤ) ≤ q - 3 := by exact_mod_cast h2k_le
      have hkm_z : (k : ℤ) ≤ m := by exact_mod_cast hkm
      have h2km : 2 * (k : ℤ) - m - t ≤ (m : ℤ) - t := by omega
      have hprod : ((m : ℤ) - t) * (q - 2 * k) + (m + t - 2 * k) ≥
          ((m : ℤ) - t) * (q - 2 * k) - ((m : ℤ) - t) := by linarith
      have hpos : (0 : ℤ) ≤ ((m : ℤ) - t) * (q - 2 * k - 1) :=
        Int.mul_nonneg hm_t0 (by linarith)
      change 2 * k * (m - t + 1) ≤ n
      zify [htm]
      rw [hn_eq]
      have hsub : ((m : ℤ) * (q + 1) - t * (q - 1)) - 2 * k * ((m : ℤ) - t + 1) =
          ((m : ℤ) - t) * (q - 2 * k) + (m + t - 2 * k) := by ring
      linarith
    · have hmt4 : (m : ℤ) + t < q := by
        have : 2 * (m : ℤ) ≤ q - 3 := by exact_mod_cast h2m_le
        have : 4 * (t : ℤ) ≤ q + 1 := by exact_mod_cast h4t_le
        linarith
      change n ≤ q * (m - t + 1)
      zify [htm]
      rw [hn_eq]
      have hdiff : (q : ℤ) * ((m : ℤ) - t + 1) - ((m : ℤ) * (q + 1) - t * (q - 1)) =
          (q : ℤ) - (m + t) := by ring
      linarith

/-- **Example 3.5 (odd-`q` parity family, Ball–Vilar 2022)** (`main.tex`, line 171, repaired):
for an odd prime power `q ≥ 3` (`Nat.card F = q ^ 2`), `1 ≤ k ≤ q - 1`, `1 ≤ t` with
`t ∣ (q + 1) / 2`, `1 + (q + 1) * u ≤ (q - k) * q - 1`, and
`1 + t * (q - 1) + u * (q + 1) < q ^ 2`, there exists a Hermitian self-orthogonal
`[q ^ 2 - 1 - t * (q - 1) - u * (q + 1), k]_{q^2}` MDS GRS code over `F`. -/
theorem ballVilar_example_3_5 {F : Type*} [Field F] [Finite F] [DecidableEq F]
    {q k t u : ℕ} (hq : Nat.card F = q ^ 2) (hq3 : 3 ≤ q) (hq_odd : Odd q)
    (hk1 : 1 ≤ k) (hkq : k ≤ q - 1)
    (ht_dvd : t ∣ (q + 1) / 2) (ht1 : 1 ≤ t)
    (hdeg : 1 + (q + 1) * u ≤ (q - k) * q - 1)
    (hlen : 1 + t * (q - 1) + u * (q + 1) < q ^ 2) :
    ∃ C : TauCeti.LinearCode F (Fin (q ^ 2 - 1 - t * (q - 1) - u * (q + 1))),
      C.IsHermitianSelfOrthogonal q hq ∧ TauCeti.IsMDS C ∧ Module.finrank F C = k := by
  classical
  by_cases hu : u ≤ (q - 1) / 2
  · let := Fintype.ofFinite F
    let K := fixedSubfield q hq
    let : Fintype K := Fintype.ofFinite K
    have hKcard : Nat.card K = q := natCard_fixedSubfield q hq
    have htwoK : (2 : K) ≠ 0 := two_ne_zero_of_natCard_odd hKcard hq_odd
    have htwoF : (2 : F) ≠ 0 := fun h2 ↦ htwoK (K.subtype_injective (by simpa [map_ofNat] using h2))
    let s := (q + 1) / (2 * t)
    have h2q1 : 2 * ((q + 1) / 2) = q + 1 := by obtain ⟨m, rfl⟩ := hq_odd; omega
    have h2t_dvd : 2 * t ∣ q + 1 := by
      obtain ⟨m, hm⟩ := ht_dvd
      exact ⟨m, by rw [← h2q1, hm]; ring⟩
    have hqt_even : (q + 1) / t = 2 * s := by
      obtain ⟨m, hm⟩ := h2t_dvd
      have hs_eq : s = m := by dsimp [s]; rw [hm, Nat.mul_div_cancel_left _ (by omega)]
      rw [hs_eq, show q + 1 = t * (2 * m) by rw [hm]; ring, Nat.mul_div_cancel_left _ ht1]
    have ht_dvd' : t ∣ q + 1 := dvd_trans (dvd_mul_left t 2) h2t_dvd
    let target : K := -((-1 : K) ^ s)
    have htarget_pm : target = 1 ∨ target = -1 := by
      rcases neg_one_pow_eq_or K s with h | h <;> [right; left] <;> simp [target, h]
    let P : Finset Kˣ := Finset.univ.filter fun a : Kˣ ↦ (a : K) ^ ((q - 1) / 2) = target
    have hP_card : P.card = (q - 1) / 2 :=
      card_filter_units_pow_sub_one_div_two hKcard hq_odd htarget_pm
    obtain ⟨S, hSP, hScard⟩ := Finset.exists_subset_card_eq (hu.trans_eq hP_card.symm)
    let f : K[X] := ∏ b ∈ S, (X - C (b : K))
    have hf_deg : f.natDegree = u := by
      have hcard_deg : ∀ T : Finset Kˣ,
          (∏ b ∈ T, (X - C (b : K))).Monic ∧ (∏ b ∈ T, (X - C (b : K))).natDegree = T.card := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | @insert a T ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
          refine ⟨(Polynomial.monic_X_sub_C (a : K)).mul ih.1, ?_⟩
          rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C (a : K)).ne_zero ih.1.ne_zero,
            Polynomial.natDegree_X_sub_C, ih.2]
          omega
      exact (hcard_deg S).2.trans hScard
    have hf0 : f.eval 0 ≠ 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_ne_zero_iff.mpr fun b _ ↦ by simp
    let fF : F[X] := f.map (algebraMap K F)
    have hfF_eq : fF = ∏ b ∈ S, (X - C ((b : K) : F)) := by
      dsimp [fF, f]
      rw [Polynomial.map_prod]
      refine Finset.prod_congr rfl fun b _ ↦ ?_
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      rfl
    have hω : ((1 : Fˣ) : F) ^ ((q ^ 2 - 1) / t) = (-1 : F) ^ ((q + 1) / t) := by
      rw [Units.val_one, one_pow, hqt_even, pow_mul, neg_one_sq, one_pow]
    have hdisj : ∀ x : F, ((1 : Fˣ) : F) * x ^ t + ((1 : Fˣ) : F) ^ q * x ^ (q * t) = 0 →
        fF.eval (x ^ (q + 1)) ≠ 0 := by
      intro x hx hx0
      by_cases hx_zero : x = 0
      · subst hx_zero
        rw [zero_pow (by omega : q + 1 ≠ 0)] at hx0
        have hev : fF.eval 0 = K.subtype (f.eval 0) :=
          Polynomial.eval_map_apply (algebraMap K F) (0 : K)
        rw [hev] at hx0
        exact hf0 (K.subtype_injective (by simpa using hx0))
      · have hxq : (x ^ t) ^ (q - 1) = -1 := by
          rw [Units.val_one, one_pow, one_mul, one_mul] at hx
          have hmul : x ^ t * (1 + (x ^ t) ^ (q - 1)) = 0 := by
            rw [mul_add, mul_one, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ q),
              ← pow_mul, mul_comm t q, hx]
          exact eq_neg_of_add_eq_zero_right
            ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero t hx_zero))
        have hxp : (x ^ (q + 1)) ^ ((q - 1) / 2) = (-1 : F) ^ s := by
          have hexp : (q + 1) * ((q - 1) / 2) = t * (q - 1) * s := by
            have h2qsub : 2 * ((q - 1) / 2) = q - 1 := by obtain ⟨m, rfl⟩ := hq_odd; omega
            have hq1s : q + 1 = t * (2 * s) := by
              obtain ⟨m, hm⟩ := h2t_dvd
              have hs_eq : s = m := by dsimp [s]; rw [hm, Nat.mul_div_cancel_left _ (by omega)]
              rw [hs_eq, hm]; ring
            calc (q + 1) * ((q - 1) / 2) = t * s * (2 * ((q - 1) / 2)) := by rw [hq1s]; ring
              _ = t * (q - 1) * s := by rw [h2qsub]; ring
          rw [← pow_mul, hexp, pow_mul, pow_mul, hxq]
        rw [hfF_eq, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hx0
        obtain ⟨b, hbS, hb⟩ := hx0
        have hbx : x ^ (q + 1) = ((b : K) : F) := sub_eq_zero.mp (by simpa using hb)
        have hbP : (b : K) ^ ((q - 1) / 2) = target := (Finset.mem_filter.mp (hSP hbS)).2
        have hcontra : (-1 : F) ^ s = -((-1 : F) ^ s) := by
          calc (-1 : F) ^ s = (x ^ (q + 1)) ^ ((q - 1) / 2) := hxp.symm
            _ = (((b : K) : F)) ^ ((q - 1) / 2) := by rw [hbx]
            _ = K.subtype ((b : K) ^ ((q - 1) / 2)) := by simp
            _ = K.subtype target := by rw [hbP]
            _ = -((-1 : F) ^ s) := by simp [target]
        have h2zero : (2 : F) * (-1 : F) ^ s = 0 := by linear_combination hcontra
        exact (mul_eq_zero.mp h2zero).elim htwoF (pow_ne_zero s (neg_ne_zero.mpr one_ne_zero))
    have hM : (Finset.univ.filter fun x : F ↦ fF.eval (x ^ (q + 1)) = 0).card = u * (q + 1) := by
      have hfilt : (Finset.univ.filter fun x : F ↦ fF.eval (x ^ (q + 1)) = 0) =
          S.biUnion fun b : Kˣ ↦ Finset.univ.filter fun x : F ↦ x ^ (q + 1) = ((b : K) : F) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, hfF_eq,
          Polynomial.eval_prod, Finset.prod_eq_zero_iff, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, sub_eq_zero]
      rw [hfilt, Finset.card_biUnion]
      · have hfib : ∀ b ∈ S,
            (Finset.univ.filter fun x : F ↦ x ^ (q + 1) = ((b : K) : F)).card = q + 1 := by
          intro b _
          have hcard_b := FiniteField.natCard_pow_succ_eq_of_ne_zero hq
            (show ((b : K) : F) ≠ 0 from fun h ↦ by simp at h)
            ((mem_fixedSubfield hq).mp (b : K).2)
          simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using hcard_b
        rw [Finset.sum_congr rfl hfib, Finset.sum_const, hScard, smul_eq_mul]
      · intro b₁ _ b₂ _ hne
        exact Finset.disjoint_filter.mpr fun x _ hx₁ hx₂ ↦
          hne (Units.ext (K.subtype_injective (hx₁.symm.trans hx₂)))
    have hdeg' : t + (q + 1) * f.natDegree ≤ (q - k) * q - 1 := by
      rw [hf_deg]
      exact example_3_5_deg_le hq3 hq_odd hkq ht_dvd hu hdeg hlen
    have hlen' : 1 + t * (q - 1) +
        (Finset.univ.filter fun x : F ↦ fF.eval (x ^ (q + 1)) = 0).card < q ^ 2 := by
      rwa [hM]
    have hn_eq : q ^ 2 - (1 + t * (q - 1) +
        (Finset.univ.filter fun x : F ↦ fF.eval (x ^ (q + 1)) = 0).card) =
        q ^ 2 - 1 - t * (q - 1) - u * (q + 1) := by
      rw [hM]; omega
    suffices hres : ∀ n, n = q ^ 2 - (1 + t * (q - 1) +
        (Finset.univ.filter fun x : F ↦ fF.eval (x ^ (q + 1)) = 0).card) →
        ∃ C : TauCeti.LinearCode F (Fin n),
          C.IsHermitianSelfOrthogonal q hq ∧ TauCeti.IsMDS C ∧ Module.finrank F C = k from
      hres _ hn_eq.symm
    rintro n rfl
    exact ballVilar_example_3_5_of_poly hq hk1 hkq ht_dvd' ht1 f hdeg' ⟨1, hω, hdisj⟩ hlen'
  · obtain ⟨r, hr1, hrq, h2kr, hnqr⟩ :=
      example_3_5_gt_block_params hq3 hq_odd hk1 hkq ht_dvd ht1 (by omega) hdeg hlen
    exact exists_hermitianSO_grs_of_odd_block_bound hq hq_odd hk1 hr1 hrq h2kr hnqr

end BallVilarExample35

/-! ### 3. Corollary 2.3 (`main.tex:177–179`) -/

section Corollary23

/-- **Corollary 2.3(1)** (`main.tex`, line 177): for any prime power `q ≥ 3` (`Nat.card F = q ^ 2`),
`1 ≤ k ≤ q` with `k ≠ q - 1`, and `0 ≤ h ≤ k`, there exists a `[q ^ 2 + 1, k, q ^ 2 + 2 - k]_{q^2}`
MDS linear code of length `q ^ 2 + 1` over `F` with `h`-dimensional Hermitian hull. -/
theorem corollary_2_3_part1 {F : Type*} [Field F] [Finite F] [DecidableEq F] {q k h : ℕ}
    (hq : Nat.card F = q ^ 2) (hq3 : 3 ≤ q) (hk1 : 1 ≤ k) (hkq : k ≤ q) (hkne : k ≠ q - 1)
    (hh : h ≤ k) :
    ∃ C : TauCeti.LinearCode F (Fin (q ^ 2 + 1)),
      TauCeti.IsMDS C ∧ Module.finrank F C = k ∧ hermitianHullDim q hq C = h := by
  let := Fintype.ofFinite F
  obtain ⟨C₀, hso₀, hmds₀, hfin₀⟩ := theorem_2_2 hq hk1 hkq hkne
  obtain ⟨C₁, hso₁, hmds₁, hfin₁⟩ := reindex_option_to_fin hq C₀ hso₀ hmds₀ hfin₀
  obtain ⟨u, hequiv, hhull⟩ := theorem_2_1 hq hq3 hso₁ (h := h) (by omega)
  exact ⟨C₁.unitDiagScale u, hequiv.isMDS_iff.mp hmds₁,
    hequiv.finrank_eq.symm.trans hfin₁, hhull⟩

/-- **Corollary 2.3(2)** (`main.tex`, line 179, generalized to all prime powers `q ≥ 3`):
for any prime power `q ≥ 3` (`Nat.card F = q ^ 2`) and `0 ≤ h ≤ q - 1`, there exists a
`[q ^ 2 + 1, q - 1, q ^ 2 - q + 2]_{q^2}` linear code of length `q ^ 2 + 1` over `F` with
`h`-dimensional Hermitian hull. -/
theorem corollary_2_3_part2 {F : Type*} [Field F] [Finite F] [DecidableEq F] {q h : ℕ}
    (hq : Nat.card F = q ^ 2) (hq3 : 3 ≤ q) (hh : h ≤ q - 1) :
    ∃ C : TauCeti.LinearCode F (Fin (q ^ 2 + 1)),
      Module.finrank F C = q - 1 ∧
      (C : Set (Fin (q ^ 2 + 1) → F)).hammingMinDist = q ^ 2 - q + 2 ∧
      hermitianHullDim q hq C = h := by
  let := Fintype.ofFinite F
  obtain ⟨C₀, hso₀, hmds₀, hfin₀⟩ := theorem_2_2 hq (by omega : 1 ≤ q) le_rfl (by omega : q ≠ q - 1)
  obtain ⟨C₁, hso₁, hmds₁, hfin₁⟩ := reindex_option_to_fin hq C₀ hso₀ hmds₀ hfin₀
  have hq_sq : q ≤ q ^ 2 := Nat.le_self_pow (by decide) q
  have hdist₁ : (C₁ : Set (Fin (q ^ 2 + 1) → F)).hammingMinDist = q ^ 2 - q + 2 := by
    have hd := hmds₁.hammingMinDist_eq
    rw [Fintype.card_fin, hfin₁] at hd
    omega
  obtain ⟨C₂, hC₂_le, _, hfin₂, hdist₂⟩ :=
    exists_subcode_finrank_eq_sub_one_hammingMinDist_eq hmds₁.ne_bot (by rw [hfin₁]; omega)
  rw [hfin₁] at hfin₂
  rw [hdist₁] at hdist₂
  obtain ⟨u, hequiv, hhull⟩ := theorem_2_1 hq hq3 (hso₁.mono hC₂_le) (h := h) (by omega)
  refine ⟨C₂.unitDiagScale u, hequiv.finrank_eq.symm.trans hfin₂, ?_, hhull⟩
  rw [Submodule.hammingMinDist_unitDiagScale, hdist₂]

/-- **Corollary 2.3(2) (MDS refinement)**: when `q = 2 ^ r` with `3 ≤ r` odd (`Nat.card F = q ^ 2`)
and `0 ≤ h ≤ q - 1`, Ball–Vilar's `theorem_2_3` yields a `[q ^ 2 + 1, q - 1, q ^ 2 - q + 3]_{q^2}`
MDS linear code of length `q ^ 2 + 1` over `F` with `h`-dimensional Hermitian hull. -/
theorem corollary_2_3_part2_mds {F : Type*} [Field F] [Finite F] [DecidableEq F] {q r h : ℕ}
    (hq2 : q = 2 ^ r) (hr3 : 3 ≤ r) (hrodd : Odd r) (hq : Nat.card F = q ^ 2)
    (hh : h ≤ q - 1) :
    ∃ C : TauCeti.LinearCode F (Fin (q ^ 2 + 1)),
      TauCeti.IsMDS C ∧ Module.finrank F C = q - 1 ∧
      (C : Set (Fin (q ^ 2 + 1) → F)).hammingMinDist = q ^ 2 - q + 3 ∧
      hermitianHullDim q hq C = h := by
  let := Fintype.ofFinite F
  have hq3 : 3 ≤ q := by
    have : 2 ^ 3 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr3
    omega
  obtain ⟨C₀, hso₀, hmds₀, hfin₀⟩ := theorem_2_3 hq2 hr3 hrodd hq
  obtain ⟨C₁, hso₁, hmds₁, hfin₁⟩ := reindex_option_to_fin hq C₀ hso₀ hmds₀ hfin₀
  obtain ⟨u, hequiv, hhull⟩ := theorem_2_1 hq hq3 hso₁ (h := h) (by omega)
  have hmds : TauCeti.IsMDS (C₁.unitDiagScale u) := hequiv.isMDS_iff.mp hmds₁
  have hfin : Module.finrank F (C₁.unitDiagScale u) = q - 1 := hequiv.finrank_eq.symm.trans hfin₁
  have hq_sq : q ≤ q ^ 2 := Nat.le_self_pow (by decide) q
  have hdist : (C₁.unitDiagScale u : Set (Fin (q ^ 2 + 1) → F)).hammingMinDist = q ^ 2 - q + 3 := by
    have hd := hmds.hammingMinDist_eq
    rw [Fintype.card_fin, hfin] at hd
    omega
  exact ⟨C₁.unitDiagScale u, hmds, hfin, hdist, hhull⟩

end Corollary23

/-! ### 4. Corollaries 3.2 and 3.3 (`main.tex:203–211`) and Table 1, Rows 1–3 -/

section Corollaries32And33

/-- **Corollary 3.2(1) and Table 1, Row 1** (`main.tex`, lines 203, 249): for any prime power
`q ≥ 3` (`Nat.card F = q ^ 2`), `1 ≤ k ≤ q` with `k ≠ q - 1`, and `0 ≤ h ≤ k`, there exists an
MDS EAQEC `[[q ^ 2 + 1, q ^ 2 + 1 - k - h, k + 1, k - h]]_q` code over `fixedSubfield q hq`. -/
theorem corollary_3_2_part1 {F : Type*} [Field F] [Finite F] [DecidableEq F] {q k h : ℕ}
    (hq : Nat.card F = q ^ 2) (hq3 : 3 ≤ q) (hk1 : 1 ≤ k) (hkq : k ≤ q) (hkne : k ≠ q - 1)
    (hh : h ≤ k) :
    ∃ S : Submodule (fixedSubfield q hq)
        ((Fin (q ^ 2 + 1) → fixedSubfield q hq) × (Fin (q ^ 2 + 1) → fixedSubfield q hq)),
      TauCeti.IsEAQECCMDS S ∧
        TauCeti.eaqeccLogicalDim S = q ^ 2 + 1 - k - h ∧
        TauCeti.eaqeccMinDist S = k + 1 ∧
        TauCeti.eaqeccEbits S = k - h := by
  let := Fintype.ofFinite F
  obtain ⟨C₀, hso₀, hmds₀, hfin₀⟩ := theorem_2_2 hq hk1 hkq hkne
  obtain ⟨C₁, hso₁, hmds₁, hfin₁⟩ := reindex_option_to_fin hq C₀ hso₀ hmds₀ hfin₀
  exact mds_hermitianSO_to_eaqecc hq hq3 hso₁ hmds₁ hfin₁ hk1 hh

/-- **Corollary 3.2(2) and Table 1, Row 2** (`main.tex`, lines 205, 250): for `q = 2 ^ r` with
`3 ≤ r` odd (`Nat.card F = q ^ 2`) and `0 ≤ h ≤ q - 1`, there exists an MDS EAQEC
`[[q ^ 2 + 1, q ^ 2 + 2 - q - h, q, q - 1 - h]]_q` code over `fixedSubfield q hq`. -/
theorem corollary_3_2_part2 {F : Type*} [Field F] [Finite F] [DecidableEq F] {q r h : ℕ}
    (hq2 : q = 2 ^ r) (hr3 : 3 ≤ r) (hrodd : Odd r) (hq : Nat.card F = q ^ 2)
    (hh : h ≤ q - 1) :
    ∃ S : Submodule (fixedSubfield q hq)
        ((Fin (q ^ 2 + 1) → fixedSubfield q hq) × (Fin (q ^ 2 + 1) → fixedSubfield q hq)),
      TauCeti.IsEAQECCMDS S ∧
        TauCeti.eaqeccLogicalDim S = q ^ 2 + 2 - q - h ∧
        TauCeti.eaqeccMinDist S = q ∧
        TauCeti.eaqeccEbits S = q - 1 - h := by
  let := Fintype.ofFinite F
  have hq3 : 3 ≤ q := by
    have : 2 ^ 3 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr3
    omega
  have hq_sq : q ≤ q ^ 2 := Nat.le_self_pow (by decide) q
  obtain ⟨C₀, hso₀, hmds₀, hfin₀⟩ := theorem_2_3 hq2 hr3 hrodd hq
  obtain ⟨C₁, hso₁, hmds₁, hfin₁⟩ := reindex_option_to_fin hq C₀ hso₀ hmds₀ hfin₀
  obtain ⟨S, hS_mds, hS_dim, hS_dist, hS_ebits⟩ :=
    mds_hermitianSO_to_eaqecc hq hq3 hso₁ hmds₁ hfin₁ (by omega) hh
  exact ⟨S, hS_mds, by omega, by omega, hS_ebits⟩

/-- **Corollary 3.3(1)** (`main.tex`, line 209): for a prime power `q ≥ 3` (`Nat.card F = q ^ 2`),
`1 ≤ n ≤ q ^ 2`, `1 ≤ k ≤ q - 1`, and `0 ≤ h ≤ k`, if `g ∈ F[X]` has degree at most
`(q - k) * q - 1` and `g(x) + g(x) ^ q = 0` has `q ^ 2 - n` roots in `F`, then there exists an
MDS EAQEC `[[n, n - k - h, k + 1, k - h]]_q` code over `fixedSubfield q hq`. -/
theorem corollary_3_3_part1 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {q n k h : ℕ} (hq : Nat.card F = q ^ 2) (hq3 : 3 ≤ q)
    (hn1 : 1 ≤ n) (hnq : n ≤ q ^ 2) (hk1 : 1 ≤ k) (hkq : k ≤ q - 1) (hh : h ≤ k)
    (hg : ∃ g : F[X], g.natDegree ≤ (q - k) * q - 1 ∧
      (Finset.univ.filter fun x : F ↦ g.eval x + (g.eval x) ^ q = 0).card = q ^ 2 - n) :
    ∃ S : Submodule (fixedSubfield q hq)
        ((Fin n → fixedSubfield q hq) × (Fin n → fixedSubfield q hq)),
      TauCeti.IsEAQECCMDS S ∧
        TauCeti.eaqeccLogicalDim S = n - k - h ∧
        TauCeti.eaqeccMinDist S = k + 1 ∧
        TauCeti.eaqeccEbits S = k - h := by
  obtain ⟨α, v, _, hso, hmds, hfin⟩ := theorem_2_4_of_poly hq hn1 hnq hk1 hkq hg
  exact mds_hermitianSO_to_eaqecc hq hq3 hso hmds hfin hk1 hh

/-- **Corollary 3.3(2) and Table 1, Row 3** (`main.tex`, lines 211, 251, repaired):
for an odd prime power `q ≥ 3` (`Nat.card F = q ^ 2`), `1 ≤ k ≤ q - 1`, `1 ≤ t` with
`t ∣ (q + 1) / 2`, `1 + (q + 1) * u ≤ (q - k) * q - 1`, `1 + t * (q - 1) + u * (q + 1) < q ^ 2`,
and `0 ≤ h ≤ k`, there exists an MDS EAQEC `[[n, n - k - h, k + 1, k - h]]_q` code over
`fixedSubfield q hq` with length `n = q ^ 2 - 1 - t * (q - 1) - u * (q + 1)`. -/
theorem corollary_3_3_part2 {F : Type*} [Field F] [Finite F] [DecidableEq F]
    {q k t u h : ℕ} (hq : Nat.card F = q ^ 2) (hq3 : 3 ≤ q) (hq_odd : Odd q)
    (hk1 : 1 ≤ k) (hkq : k ≤ q - 1) (ht_dvd : t ∣ (q + 1) / 2) (ht1 : 1 ≤ t)
    (hdeg : 1 + (q + 1) * u ≤ (q - k) * q - 1)
    (hlen : 1 + t * (q - 1) + u * (q + 1) < q ^ 2) (hh : h ≤ k) :
    ∃ S : Submodule (fixedSubfield q hq)
        ((Fin (q ^ 2 - 1 - t * (q - 1) - u * (q + 1)) → fixedSubfield q hq) ×
          (Fin (q ^ 2 - 1 - t * (q - 1) - u * (q + 1)) → fixedSubfield q hq)),
      TauCeti.IsEAQECCMDS S ∧
        TauCeti.eaqeccLogicalDim S = q ^ 2 - 1 - t * (q - 1) - u * (q + 1) - k - h ∧
        TauCeti.eaqeccMinDist S = k + 1 ∧
        TauCeti.eaqeccEbits S = k - h := by
  obtain ⟨C, hso, hmds, hfin⟩ :=
    ballVilar_example_3_5 hq hq3 hq_odd hk1 hkq ht_dvd ht1 hdeg hlen
  exact mds_hermitianSO_to_eaqecc hq hq3 hso hmds hfin hk1 hh

end Corollaries32And33

end
end
end Papers.arxiv_2206_13995
