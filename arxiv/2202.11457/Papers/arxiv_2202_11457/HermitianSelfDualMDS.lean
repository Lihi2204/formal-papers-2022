module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanmin Guo, Ruihu Li, Yang Liu, Hao Song,
   "Duality of generalized twisted Reed-Solomon codes and Hermitian self-dual MDS or NMDS
   codes", arXiv:2202.11457 (v1), https://arxiv.org/abs/2202.11457. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_11457.Defs
public import Papers.arxiv_2202_11457.PlusGTRSDual
public import Papers.arxiv_2202_11457.FiniteFieldLemmas

import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Hermitian Self-Dual MDS and NMDS `(+)`-GTRS Codes

Formalizes Section 3.4 (Theorems 5–6, Remark 3, Corollary 7, and Corollary 8 with its sharp
NMDS/MDS characterization) of Guo, Li, Liu, and Song, *"Duality of generalized twisted Reed-Solomon
codes and Hermitian self-dual MDS or NMDS codes"* (`arXiv:2202.11457v1`), under standard Lean
axioms:

1. **Affine-coset Hermitian self-dual MDS codes (Theorem 5)**:
   * `exists_hermitianSelfDual_mds_of_mem_affineCoset_of_pow_q_ne` (general `β ^ q ≠ β`) and
     `exists_hermitianSelfDual_mds_of_mem_affineCoset` (primitive element `ω : Fˣ`): for
     `n = 2 * k ≤ q` and injective `α : ι → F` inside `a_l * β + 𝔽_q` (excluding `a = 0` in
     characteristic `2`), there exist `v : ι → Fˣ` and `η : Fˣ` such that `gtrsPlusCode α v k η`
     is Hermitian self-dual and MDS (`[2k, k, k + 1]`).
2. **Scaled affine-coset Hermitian self-dual MDS codes (Theorem 6)**:
   * `exists_hermitianSelfDual_mds_of_mem_scaledAffineCoset_of_pow_q_ne` and
     `exists_hermitianSelfDual_mds_of_mem_scaledAffineCoset` (`β_m = ω ^ m`, `1 ≤ m ≤ q`):
     corresponding construction for evaluation points in `a_l + β * 𝔽_q`.
3. **Euclidean non-self-duality when `a = 0` (Remark 3)**:
   * `not_isSelfDual_gtrsPlusCode_of_sum_eq_zero_and_sq_eq` (and scaled-weight form
     `not_isSelfDual_gtrsPlusCode_of_sum_eq_zero_and_sq_mul_eq`): when `∑ i, α i = 0`,
     `2 * k = n`, `(2 : F) ≠ 0`, and `(v i : F) ^ 2 = (grsNodalUnit hα i : F)`,
     `gtrsPlusCode α v k η` cannot be Euclidean self-dual.
4. **MDS criterion when `a = 0` (Corollary 7)**:
   * `isMDS_of_isHermitianSelfDual_sum_eq_zero_affineCoset` and
     `isMDS_of_isHermitianSelfDual_sum_eq_zero_scaledAffineCoset`: when `∑ i, α i = 0` and
     `(2 : F) ≠ 0`, any Hermitian self-dual `(+)`-GTRS code over `affineCoset` or
     `scaledAffineCoset` (for arbitrary `v : ι → Fˣ`) is MDS.
5. **MDS/NMDS characterization for `a ≠ 0` (Corollary 8 + sharp repair)**:
   * `isMDS_of_add_mul_two_ne_zero_affineCoset`,
     `isMDS_of_add_mul_two_ne_zero_scaledAffineCoset`,
     `isMDS_of_isHermitianSelfDual_add_mul_two_ne_zero_affineCoset`, and
     `isMDS_of_isHermitianSelfDual_add_mul_two_ne_zero_scaledAffineCoset`: when `a * η + 2 ≠ 0`,
     the code is MDS (derived directly from Hermitian self-duality and the weight formula).
   * `isNMDS_iff_exists_two_mul_sum_eq_of_add_mul_two_eq_zero` and
     `isMDS_iff_forall_two_mul_sum_ne_of_add_mul_two_eq_zero`: when `a * η + 2 = 0`, the code is
     NMDS if and only if some `k`-subset of evaluation points sums to `a / 2`, and MDS otherwise.
-/

public section

namespace Papers.arxiv_2202_11457

noncomputable section

open Polynomial TauCeti

/-! ### Shared characteristic, Frobenius, and root-avoidance helpers -/

section Helpers

/-- Over a finite field `F` of cardinality `q ^ 2`, `(2 : F) = 0` holds if and only if `q` is a
power of `2`. -/
theorem two_eq_zero_iff_exists_two_pow {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) :
    (2 : F) = 0 ↔ ∃ s : ℕ, q = 2 ^ s := by
  let _ := Fintype.ofFinite F
  obtain ⟨p, m, hp, _, hqm⟩ := FiniteField.isPrimePow_of_natCard_eq_sq hq
  have _ : Fact p.Prime := ⟨hp.nat_prime⟩
  have hcard : Fintype.card F = p ^ (2 * m) := by
    rw [← Nat.card_eq_fintype_card, hq, ← hqm, ← pow_mul, mul_comm]
  have _ : CharP F p := charP_of_card_eq_prime_pow hcard
  have h2cast : (2 : F) = ((2 : ℕ) : F) := by norm_num
  rw [h2cast, CharP.cast_eq_zero_iff F p 2]
  constructor
  · intro hp2
    obtain rfl | rfl := (Nat.dvd_prime Nat.prime_two).mp hp2
    · exact absurd rfl hp.nat_prime.ne_one
    · exact ⟨m, hqm.symm⟩
  · rintro ⟨s, hqs⟩
    have hq1 : 1 < q := FiniteField.one_lt_of_natCard_eq_sq hq
    have hs0 : s ≠ 0 := by rintro rfl; omega
    have h2dvd : 2 ∣ p ^ m := ⟨2 ^ (s - 1), by
      rw [hqm, hqs, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hs0)]⟩
    obtain h21 | rfl := (Nat.dvd_prime hp.nat_prime).mp (Nat.prime_two.dvd_of_dvd_pow h2dvd)
    · exact absurd h21 (by decide)
    · exact dvd_refl 2

private lemma pow_q_of_pow_pred_eq {F : Type*} [Field F] {q : ℕ} (hq1 : 1 < q) {x c : F}
    (hx : x ^ (q - 1) = c) : x ^ q = c * x := by
  nth_rw 1 [← Nat.sub_add_cancel hq1.le]
  rw [pow_succ, hx]

private lemma sum_pow_q_eq {F ι : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) (s : Finset ι) (x : ι → F) (hx : ∀ i : ι, (x i) ^ q = x i) :
    (∑ i ∈ s, x i) ^ q = ∑ i ∈ s, x i := by
  rw [← FiniteField.qFrobeniusEquiv_apply hq, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [FiniteField.qFrobeniusEquiv_apply, hx i]

private lemma sub_pow_q_eq_self {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) {x y : F} (hx : x ^ q = x) (hy : y ^ q = y) :
    (x - y) ^ q = x - y := by
  rw [← FiniteField.qFrobeniusEquiv_apply hq, map_sub,
    FiniteField.qFrobeniusEquiv_apply, FiniteField.qFrobeniusEquiv_apply, hx, hy]

private lemma inv_add_pow_q_inv_fixed {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) (β : F) :
    (β⁻¹ + (β ^ q)⁻¹) ^ q = β⁻¹ + (β ^ q)⁻¹ := by
  rw [← FiniteField.qFrobeniusEquiv_apply hq (β⁻¹ + (β ^ q)⁻¹), map_add, map_inv₀, map_inv₀,
    FiniteField.qFrobeniusEquiv_apply, ← FiniteField.qFrobeniusEquiv_apply hq β,
    FiniteField.qFrobeniusEquiv_involutive hq β, add_comm]

private lemma eq_C_of_mem_degreeLT_one {F : Type*} [CommRing F] {f : F[X]}
    (hf : f ∈ Polynomial.degreeLT F 1) : f = C (f.coeff 0) := by
  apply Polynomial.eq_C_of_natDegree_eq_zero
  by_cases hf0 : f = 0
  · simp [hf0]
  · have hlt := (Polynomial.natDegree_lt_iff_degree_lt hf0).mpr (Polynomial.mem_degreeLT.mp hf)
    omega

private lemma erase_eq_singleton_of_card_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : Fintype.card ι = 2) {i j : ι} (hij : i ≠ j) :
    Finset.univ.erase i = {j} := by
  have hsub : ({j} : Finset ι) ⊆ Finset.univ.erase i :=
    Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [Finset.card_singleton, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    hcard]

private lemma eq_zero_of_natDegree_lt_of_forall_eval_eq_zero {F ι : Type*} [Field F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) {P : F[X]} (hdeg : P.natDegree < Fintype.card ι)
    (heval : ∀ i : ι, P.eval (α i) = 0) : P = 0 := by
  by_contra hP
  classical
  have himg : Finset.image α Finset.univ ⊆ P.roots.toFinset := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot.def]
    exact heval i
  have hle : Fintype.card ι ≤ P.natDegree :=
    calc Fintype.card ι = (Finset.image α Finset.univ).card := by
          rw [Finset.card_image_of_injective _ hα, Finset.card_univ]
      _ ≤ P.roots.toFinset.card := Finset.card_le_card himg
      _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
  omega

private lemma sum_affineCoset_decomp {F ι : Type*} [Field F] {a_l β : F}
    {α x : ι → F} (hα_eq : ∀ i : ι, α i = a_l * β + x i) (s : Finset ι) :
    ∑ i ∈ s, α i = (s.card : F) * a_l * β + ∑ i ∈ s, x i := by
  calc ∑ i ∈ s, α i = ∑ i ∈ s, (a_l * β + x i) := Finset.sum_congr rfl fun i _ ↦ hα_eq i
    _ = (∑ _i ∈ s, a_l * β) + ∑ i ∈ s, x i := Finset.sum_add_distrib
    _ = (s.card : F) * a_l * β + ∑ i ∈ s, x i := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

private lemma sum_affineCoset_pow_q {F ι : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) {a_l β : F} (ha_l : a_l ^ q = a_l)
    {α x : ι → F} (hx_fix : ∀ i : ι, (x i) ^ q = x i)
    (hα_eq : ∀ i : ι, α i = a_l * β + x i) (s : Finset ι) :
    (∑ i ∈ s, α i) ^ q = (s.card : F) * a_l * β ^ q + ∑ i ∈ s, x i := by
  rw [sum_affineCoset_decomp hα_eq s, ← FiniteField.qFrobeniusEquiv_apply hq]
  simp only [map_add, map_mul, map_natCast, FiniteField.qFrobeniusEquiv_apply, ha_l]
  rw [sum_pow_q_eq hq s x hx_fix]

private lemma sum_scaledAffineCoset_decomp {F ι : Type*} [Field F] {a_l β : F}
    {α x : ι → F} (hα_eq : ∀ i : ι, α i = a_l + β * x i) (s : Finset ι) :
    ∑ i ∈ s, α i = (s.card : F) * a_l + β * ∑ i ∈ s, x i := by
  calc ∑ i ∈ s, α i = ∑ i ∈ s, (a_l + β * x i) := Finset.sum_congr rfl fun i _ ↦ hα_eq i
    _ = (∑ _i ∈ s, a_l) + ∑ i ∈ s, β * x i := Finset.sum_add_distrib
    _ = (s.card : F) * a_l + β * ∑ i ∈ s, x i := by
        rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]

private lemma sum_scaledAffineCoset_pow_q {F ι : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) {a_l β : F} (ha_l : a_l ^ q = a_l)
    {α x : ι → F} (hx_fix : ∀ i : ι, (x i) ^ q = x i)
    (hα_eq : ∀ i : ι, α i = a_l + β * x i) (s : Finset ι) :
    (∑ i ∈ s, α i) ^ q = (s.card : F) * a_l + β ^ q * ∑ i ∈ s, x i := by
  rw [sum_scaledAffineCoset_decomp hα_eq s, ← FiniteField.qFrobeniusEquiv_apply hq]
  simp only [map_add, map_mul, map_natCast, FiniteField.qFrobeniusEquiv_apply, ha_l]
  rw [sum_pow_q_eq hq s x hx_fix]

private lemma div_eq_neg_div_of_twisted_eq_zero {F : Type*} [Field F] {q k : ℕ} (hq1 : 1 < q)
    {a b c C₀ : F} (hb0 : b ≠ 0) (hkc : (k : F) * c = C₀ - a * b) (η : Fˣ)
    (hηeq : C₀ * (η : F) ^ q + b * (η : F) ^ (q - 1) + 1 = 0)
    (hne : 1 + a * (η : F) ≠ 0) :
    1 + (k : F) * c * (η : F) ^ q ≠ 0 ∧
      (η : F) ^ q * b / (1 + (k : F) * c * (η : F) ^ q) = -(η : F) / (1 + a * (η : F)) := by
  have hηq_eq : (η : F) ^ q = (η : F) ^ (q - 1) * (η : F) := by
    rw [← pow_succ, Nat.sub_add_cancel hq1.le]
  have hden_eq : 1 + (k : F) * c * (η : F) ^ q = -b * (η : F) ^ (q - 1) * (1 + a * (η : F)) := by
    rw [hkc]
    linear_combination hηeq - a * b * hηq_eq
  have hbη0 : b * (η : F) ^ (q - 1) ≠ 0 := mul_ne_zero hb0 (pow_ne_zero (q - 1) η.ne_zero)
  refine ⟨by
    rw [hden_eq]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hb0) (pow_ne_zero (q - 1) η.ne_zero)) hne, ?_⟩
  rw [hden_eq, hηq_eq,
    show (η : F) ^ (q - 1) * (η : F) * b = (b * (η : F) ^ (q - 1)) * (η : F) by ring,
    show -b * (η : F) ^ (q - 1) * (1 + a * (η : F)) =
      (b * (η : F) ^ (q - 1)) * -(1 + a * (η : F)) by ring,
    mul_div_mul_left _ _ hbη0, div_neg, neg_div]

private lemma isHermitianSelfDual_of_affine_div {F ι : Type*} [Field F] [Finite F] [Fintype ι]
    {q : ℕ} (hq : Nat.card F = q ^ 2) {k : ℕ} (hk1 : 1 ≤ k)
    (hcard : Fintype.card ι = 2 * k) {α : ι → F} (hα : Function.Injective α)
    (v : ι → Fˣ) (lam : F)
    (hv : ∀ i : ι, (v i : F) ^ (q + 1) = lam * (grsNodalUnit hα i : F))
    (r c : F) (hαq : ∀ i : ι, (α i) ^ q = r * α i + c)
    (η : Fˣ) (hne : 1 + (∑ i : ι, α i) * (η : F) ≠ 0)
    (hden : 1 + (k : F) * c * (η : F) ^ q ≠ 0)
    (hdiv : (η : F) ^ q * r / (1 + (k : F) * c * (η : F) ^ q) =
      -(η : F) / (1 + (∑ i : ι, α i) * (η : F))) :
    Submodule.IsHermitianSelfDual q hq (gtrsPlusCode α v k η) := by
  rw [isHermitianSelfDual_gtrsPlusCode_iff hq hk1 hcard hα v η hne]
  intro f hf
  let h_low : F[X] := f.map (FiniteField.qFrobeniusEquiv F q hq : F →+* F)
  have hh_low : h_low ∈ Polynomial.degreeLT F k := map_qFrobeniusEquiv_mem_degreeLT hq hf
  obtain ⟨g, hg, hg_eq⟩ := twistedPlusPoly_comp_affine_div hk1 hh_low ((η : F) ^ q) r c
    (-(η : F) / (1 + (∑ i : ι, α i) * (η : F))) lam hden hdiv
  refine ⟨g, hg, fun i ↦ ?_⟩
  have hfeval :
      ((f + C ((η : F) * f.coeff (k - 1)) * X ^ k).eval (α i)) ^ q =
        (h_low + C ((η : F) ^ q * h_low.coeff (k - 1)) * X ^ k).eval ((α i) ^ q) :=
    (twistedPlusPoly_frobenius_eval hq hf (η : F) (α i)).2.2
  have hcomp : (C r * X + C c).eval (α i) = (α i) ^ q := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact (hαq i).symm
  have hgeval := congrArg (fun p : F[X] ↦ p.eval (α i)) hg_eq
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, hcomp] at hgeval
  rw [hv i, mul_right_comm, hfeval, ← hgeval, mul_comm]

private lemma exists_unit_twisted_eq_zero_and_mds {F ι : Type*} [Field F] [Finite F] [Fintype ι]
    {q : ℕ} (hq : Nat.card F = q ^ 2) {k : ℕ} (hk1 : 1 ≤ k)
    (hcard : Fintype.card ι = 2 * k) (hnq : 2 * k ≤ q)
    {α : ι → F} (hα : Function.Injective α) (ha0 : ∑ i : ι, α i ≠ 0)
    {β' b C₀ : F} (hβ' : β' ≠ 0) (hb : b = β' ^ (q - 1))
    (hCfix : C₀ ≠ 0 → ((C₀ * b⁻¹) * β'⁻¹) ^ q = (C₀ * b⁻¹) * β'⁻¹)
    (hnot2 : ¬ (q = 2 ∧ C₀ = 0))
    (hdiff : ∀ s : Finset ι, s.card = k →
      (∑ i ∈ s, α i) ^ q - b * (∑ i ∈ s, α i) = C₀ - (∑ i : ι, α i) * b) :
    ∃ η : Fˣ,
      C₀ * (η : F) ^ q + b * (η : F) ^ (q - 1) + 1 = 0 ∧
        1 + (∑ i : ι, α i) * (η : F) ≠ 0 ∧
        ∀ s : Finset ι, s.card = k → (η : F) * ∑ i ∈ s, α i ≠ -1 := by
  classical
  set a : F := ∑ i : ι, α i
  have hq1 : 1 < q := FiniteField.one_lt_of_natCard_eq_sq hq
  have hb0 : b ≠ 0 := hb ▸ pow_ne_zero (q - 1) hβ'
  have hneg1 : (-1 : F) ^ q = -1 := neg_one_pow_q_of_natCard_eq_sq hq
  have hne_add : ∀ η₀ : F, η₀ ≠ -a⁻¹ → 1 + a * η₀ ≠ 0 := fun η₀ hne hsum ↦ hne <| by
    have hmul : a * η₀ = a * -a⁻¹ := by rw [eq_neg_of_add_eq_zero_right hsum]; field_simp
    exact mul_left_cancel₀ ha0 hmul
  have hmds_of : ∀ η₀ : F, C₀ * η₀ ^ q + b * η₀ ^ (q - 1) + 1 = 0 →
      ((2 : F) ≠ 0 → q ≠ 3 → η₀ ≠ -2 * a⁻¹) →
      ∀ s : Finset ι, s.card = k → η₀ * ∑ i ∈ s, α i ≠ -1 := by
    intro η₀ hηeq hne2 s hs hS
    obtain ⟨h2S, haη⟩ := two_mul_sum_eq_of_twisted_eq_zero hq1.le hneg1 hb0 hηeq hS (hdiff s hs)
    by_cases htwo : (2 : F) = 0
    · exact ha0 (by rw [htwo, zero_mul] at h2S; exact h2S.symm)
    · by_cases hq3 : q = 3
      · have hk_eq : k = 1 := by omega
        subst hk_eq
        obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hs
        have he : (Finset.univ.erase i).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, hcard]
        obtain ⟨j, hj⟩ := Finset.card_eq_one.mp he
        have hij : j ≠ i := Finset.ne_of_mem_erase (hj ▸ Finset.mem_singleton_self j)
        have ha_eq : a = α i + α j := by
          dsimp only [a]
          rw [← Finset.add_sum_erase Finset.univ α (Finset.mem_univ i), hj, Finset.sum_singleton]
        simp only [Finset.sum_singleton] at h2S
        exact hij.symm (hα (by linear_combination h2S + ha_eq))
      · refine hne2 htwo hq3 (mul_left_cancel₀ ha0 ?_)
        rw [eq_neg_of_add_eq_zero_left haη]; field_simp
  by_cases hC0 : C₀ ≠ 0
  · let B : F := C₀ * b⁻¹
    have hB0 : B ≠ 0 := mul_ne_zero hC0 (inv_ne_zero hb0)
    have hBb : B * b = C₀ := inv_mul_cancel_right₀ hb0 C₀
    have hBfix : (B * β'⁻¹) ^ q = B * β'⁻¹ := hCfix hC0
    by_cases htwo : (2 : F) = 0
    · obtain ⟨η₀, hη₀0, hηeq, hne1⟩ :=
        exists_scaled_pow_add_pow_pred_add_one_eq_zero_ne hq hβ' hb hB0 hBfix (-a⁻¹)
      rw [hBb] at hηeq
      exact ⟨Units.mk0 η₀ hη₀0, hηeq, hne_add η₀ hne1,
        hmds_of η₀ hηeq (fun h _ ↦ absurd htwo h)⟩
    · have hq2 : q ≠ 2 := by
        rintro rfl; exact htwo ((two_eq_zero_iff_exists_two_pow hq).mpr ⟨1, rfl⟩)
      obtain ⟨η₀, hη₀0, hηeq, hne1, hne2⟩ :=
        exists_scaled_pow_add_pow_pred_add_one_eq_zero_ne_two hq (by omega) hβ' hb hB0 hBfix
          (-a⁻¹) (-2 * a⁻¹)
      rw [hBb] at hηeq
      exact ⟨Units.mk0 η₀ hη₀0, hηeq, hne_add η₀ hne1, hmds_of η₀ hηeq (fun _ _ ↦ hne2)⟩
  · rw [not_not] at hC0
    have hq2 : q ≠ 2 := fun hq2 ↦ hnot2 ⟨hq2, hC0⟩
    by_cases hcase : (2 : F) = 0 ∨ q = 3
    · obtain ⟨η₀, hη₀0, hηeq, hne1⟩ :=
        exists_scaled_pow_pred_eq_neg_one_ne hq (by omega) hβ' hb (-a⁻¹)
      have hηeq' : C₀ * η₀ ^ q + b * η₀ ^ (q - 1) + 1 = 0 := by simpa [hC0] using hηeq
      refine ⟨Units.mk0 η₀ hη₀0, hηeq', hne_add η₀ hne1, hmds_of η₀ hηeq' (fun htwo hq3' ↦ ?_)⟩
      rcases hcase with h | h <;> contradiction
    · push Not at hcase
      have hq4 : q ≠ 4 := by
        rintro rfl; exact hcase.1 ((two_eq_zero_iff_exists_two_pow hq).mpr ⟨2, rfl⟩)
      obtain ⟨η₀, hη₀0, hηeq, hne1, hne2⟩ :=
        exists_scaled_pow_pred_eq_neg_one_ne_two hq (by omega) hβ' hb (-a⁻¹) (-2 * a⁻¹)
      have hηeq' : C₀ * η₀ ^ q + b * η₀ ^ (q - 1) + 1 = 0 := by simpa [hC0] using hηeq
      exact ⟨Units.mk0 η₀ hη₀0, hηeq', hne_add η₀ hne1, hmds_of η₀ hηeq' (fun _ _ ↦ hne2)⟩

private lemma isMDS_and_dim_of_forall_sum {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ) {k : ℕ}
    (hk1 : 1 ≤ k) (hcard : Fintype.card ι = 2 * k) (η : Fˣ)
    (hmds_sum : ∀ s : Finset ι, s.card = k → (η : F) * ∑ i ∈ s, α i ≠ -1) :
    IsMDS (gtrsPlusCode α v k η) ∧
      Module.finrank F (gtrsPlusCode α v k η) = k ∧
      (gtrsPlusCode α v k η : Set (ι → F)).hammingMinDist = k + 1 := by
  have hk : k < Fintype.card ι := by omega
  have hMDS := (isMDS_gtrsPlusCode_iff hα v hk1 hk η).mpr hmds_sum
  have hdim := finrank_gtrsPlusCode hα v hk1 hk η
  have hsum_dim := hMDS.finrank_add_hammingMinDist
  rw [hdim, hcard] at hsum_dim
  exact ⟨hMDS, hdim, by omega⟩

private lemma q2_card_two_x_props {F ι : Type*} [Field F] [Fintype ι]
    (hcard : Fintype.card ι = 2) {x : ι → F} (hx_inj : Function.Injective x)
    (hx_fix : ∀ i : ι, (x i) ^ 2 = x i) :
    (∀ i : ι, x i = 0 ∨ x i = 1) ∧ ∑ i : ι, x i = 1 := by
  have hx01 : ∀ i : ι, x i = 0 ∨ x i = 1 := fun i ↦
    (mul_eq_zero.mp (by linear_combination hx_fix i : x i * (x i - 1) = 0)).imp_right
      sub_eq_zero.mp
  refine ⟨hx01, ?_⟩
  let e : ι ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
  have hne : x (e.symm 0) ≠ x (e.symm 1) :=
    fun h ↦ absurd (e.symm.injective (hx_inj h)) (by decide)
  rw [(Equiv.sum_comp e.symm x).symm.trans (Fin.sum_univ_two _)]
  rcases hx01 (e.symm 0) with h0 | h0 <;> rcases hx01 (e.symm 1) with h1 | h1 <;> simp_all

private lemma q2_hermitianSelfDual_mds {F ι : Type*} [Field F] [DecidableEq F] [Finite F]
    [Fintype ι] (hq : Nat.card F = 2 ^ 2) (hcard : Fintype.card ι = 2 * 1)
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ) (η : Fˣ) (htwo : (2 : F) = 0)
    (hprod : ∀ i : ι, (v i : F) ^ 3 * (1 + (η : F) * α i) ^ 3 = 1)
    (hne1 : ∀ i : ι, (η : F) * α i ≠ -1) :
    Submodule.IsHermitianSelfDual 2 hq (gtrsPlusCode α v 1 η) ∧
      IsMDS (gtrsPlusCode α v 1 η) ∧
      Module.finrank F (gtrsPlusCode α v 1 η) = 1 ∧
      (gtrsPlusCode α v 1 η : Set (ι → F)).hammingMinDist = 1 + 1 := by
  have hmds_sum : ∀ s : Finset ι, s.card = 1 → (η : F) * ∑ i ∈ s, α i ≠ -1 := fun s hs ↦ by
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hs; simpa using hne1 i
  obtain ⟨hMDS, hdim, hdist⟩ := isMDS_and_dim_of_forall_sum hα v le_rfl hcard η hmds_sum
  refine ⟨?_, hMDS, hdim, hdist⟩
  rw [Submodule.isHermitianSelfDual_iff_isHermitianSelfOrthogonal_and_two_mul_finrank_eq hq,
    hdim, hcard]
  refine ⟨(Submodule.isHermitianSelfOrthogonal_iff hq).mpr fun y hy z hz ↦ ?_, rfl⟩
  obtain ⟨f, hf, hfy⟩ := (mem_gtrsPlusCode le_rfl).mp hy
  obtain ⟨g, hg, hgz⟩ := (mem_gtrsPlusCode le_rfl).mp hz
  rw [CodingTheory.hermitianInner_def]
  have hterm : ∀ i : ι, (y i) ^ 2 * z i = (f.coeff 0) ^ 2 * g.coeff 0 := fun i ↦ by
    have hyi := hfy i; have hzi := hgz i
    rw [eq_C_of_mem_degreeLT_one hf] at hyi; rw [eq_C_of_mem_degreeLT_one hg] at hzi
    simp only [Nat.sub_self, Polynomial.coeff_C_zero, pow_one, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X] at hyi hzi
    rw [← hyi, ← hzi]
    calc ((v i : F) * (f.coeff 0 + (η : F) * f.coeff 0 * α i)) ^ 2 *
            ((v i : F) * (g.coeff 0 + (η : F) * g.coeff 0 * α i))
        = (f.coeff 0) ^ 2 * g.coeff 0 * ((v i : F) ^ 3 * (1 + (η : F) * α i) ^ 3) := by ring
      _ = (f.coeff 0) ^ 2 * g.coeff 0 := by rw [hprod i, mul_one]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ, hcard]
  simp [htwo]

private lemma affineCoset_hαq {F ι : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) {a_l β : F} (ha_l : a_l ^ q = a_l) {α x : ι → F}
    (hx_fix : ∀ i : ι, (x i) ^ q = x i) (hα_eq : ∀ i : ι, α i = a_l * β + x i) (i : ι) :
    (α i) ^ q = 1 * α i + (β ^ q - β) * a_l := by
  rw [hα_eq i, ← FiniteField.qFrobeniusEquiv_apply hq]
  simp only [map_add, map_mul, FiniteField.qFrobeniusEquiv_apply, ha_l, hx_fix i]
  ring

private lemma scaledAffineCoset_hαq {F ι : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) (hq1 : 1 < q) {a_l β : F} (ha_l : a_l ^ q = a_l) {α x : ι → F}
    (hx_fix : ∀ i : ι, (x i) ^ q = x i) (hα_eq : ∀ i : ι, α i = a_l + β * x i) (i : ι) :
    (α i) ^ q = β ^ (q - 1) * α i + (1 - β ^ (q - 1)) * a_l := by
  have hβq : β ^ q = β ^ (q - 1) * β := pow_q_of_pow_pred_eq hq1 rfl
  rw [hα_eq i, ← FiniteField.qFrobeniusEquiv_apply hq]
  simp only [map_add, map_mul, FiniteField.qFrobeniusEquiv_apply, ha_l, hx_fix i, hβq]
  ring

private lemma affineCoset_ka_l_eq_zero {F ι : Type*} [Field F] [Finite F] [Fintype ι]
    {q k : ℕ} (hq : Nat.card F = q ^ 2) (hcard : Fintype.card ι = 2 * k) (htwo : (2 : F) ≠ 0)
    {a_l β : F} (ha_l : a_l ^ q = a_l) (hβ : β ^ q ≠ β) {α x : ι → F}
    (hx_fix : ∀ i : ι, (x i) ^ q = x i) (hα_eq : ∀ i : ι, α i = a_l * β + x i)
    (hsum : ∑ i : ι, α i = 0) : (k : F) * a_l = 0 := by
  have h := sum_affineCoset_decomp hα_eq Finset.univ
  rw [Finset.card_univ, hcard, hsum] at h; push_cast at h
  have hp := eq_zero_of_mul_add_eq_zero_of_pow_q_eq hq hβ
    (by rw [← FiniteField.qFrobeniusEquiv_apply hq, map_mul, map_mul, map_ofNat, map_natCast,
      FiniteField.qFrobeniusEquiv_apply, ha_l])
    (sum_pow_q_eq hq Finset.univ x hx_fix) h.symm
  exact mul_left_cancel₀ htwo (by linear_combination hp.1)

private lemma scaledAffineCoset_ka_l_eq_zero {F ι : Type*} [Field F] [Finite F] [Fintype ι]
    {q k : ℕ} (hq : Nat.card F = q ^ 2) (hcard : Fintype.card ι = 2 * k) (htwo : (2 : F) ≠ 0)
    {a_l β : F} (ha_l : a_l ^ q = a_l) (hβ : β ^ q ≠ β) {α x : ι → F}
    (hx_fix : ∀ i : ι, (x i) ^ q = x i) (hα_eq : ∀ i : ι, α i = a_l + β * x i)
    (hsum : ∑ i : ι, α i = 0) : (k : F) * a_l = 0 := by
  have ha_decomp : (∑ i : ι, x i) * β + (2 * k : F) * a_l = 0 := by
    have h := sum_scaledAffineCoset_decomp hα_eq Finset.univ
    rw [Finset.card_univ, hcard, hsum] at h; push_cast at h; linear_combination -h
  have hp := eq_zero_of_mul_add_eq_zero_of_pow_q_eq hq hβ
    (sum_pow_q_eq hq Finset.univ x hx_fix)
    (by rw [← FiniteField.qFrobeniusEquiv_apply hq, map_mul, map_mul, map_ofNat, map_natCast,
      FiniteField.qFrobeniusEquiv_apply, ha_l]) ha_decomp
  exact mul_left_cancel₀ htwo (by linear_combination hp.2)

end Helpers

/-! ### Theorem 5: Hermitian self-dual MDS codes from `a_l * β + 𝔽_q` -/

section Theorem5

private lemma affineCoset_q2_witness {F ι : Type*} [Field F] [DecidableEq F] [Finite F]
    [Fintype ι] {q : ℕ} (hq : Nat.card F = q ^ 2) (hq2 : q = 2) {k : ℕ} (hk1 : 1 ≤ k)
    (hcard : Fintype.card ι = 2 * k) (hnq : 2 * k ≤ q) {a_l β : F} (ha_l : a_l ^ q = a_l)
    (hβ : β ^ q ≠ β) {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    (hv : ∀ i : ι, (v i : F) ^ (q + 1) = (grsNodalUnit hα i : F))
    {x : ι → F} (hx_fix : ∀ i : ι, (x i) ^ q = x i) (hα_eq : ∀ i : ι, α i = a_l * β + x i)
    (hA0 : (k : F) * (β ^ q - β) * a_l + ∑ i : ι, α i = 0) :
    Submodule.IsHermitianSelfDual q hq (gtrsPlusCode α v k 1) ∧
      IsMDS (gtrsPlusCode α v k 1) ∧
      Module.finrank F (gtrsPlusCode α v k 1) = k ∧
      (gtrsPlusCode α v k 1 : Set (ι → F)).hammingMinDist = k + 1 := by
  subst hq2
  have hk_eq : k = 1 := by omega
  subst hk_eq; classical
  have htwo : (2 : F) = 0 := (two_eq_zero_iff_exists_two_pow hq).mpr ⟨1, rfl⟩
  have hneg_eq : ∀ y : F, -y = y := fun y ↦ by linear_combination -y * htwo
  obtain ⟨hx01, hx_sum⟩ := q2_card_two_x_props hcard
    (fun i j h ↦ hα (by rw [hα_eq i, hα_eq j, h])) hx_fix
  have ha_sum : ∑ i : ι, α i = 1 := by
    rw [sum_affineCoset_decomp hα_eq Finset.univ, Finset.card_univ, hcard, hx_sum]
    linear_combination a_l * β * htwo
  have ha_l_eq : a_l = 1 := by
    rcases mul_eq_zero.mp (by linear_combination ha_l : a_l * (a_l - 1) = 0) with rfl | h
    · simp [ha_sum] at hA0
    · exact sub_eq_zero.mp h
  have hβ_sq : β ^ 2 = β + 1 := by
    rw [ha_sum, ha_l_eq, Nat.cast_one, one_mul, mul_one] at hA0; linear_combination hA0 - htwo
  have hcube : ∀ y : F, y ^ 2 = y + 1 → y ^ 3 = 1 := fun y hy ↦ by
    linear_combination (y + 1) * hy + y * htwo
  refine q2_hermitianSelfDual_mds hq hcard hα v 1 htwo (fun i ↦ ?_) (fun i heq ↦ ?_)
  · have hc : (Finset.univ.erase i).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, hcard]
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hc
    have hsumij := Finset.add_sum_erase Finset.univ α (Finset.mem_univ i)
    rw [hj, Finset.sum_singleton, ha_sum] at hsumij
    have hvi : (v i : F) ^ 3 = 1 := by
      have hv3 := hv i
      rw [coe_grsNodalUnit hα i, hj, Finset.prod_singleton, sub_eq_add_neg, hneg_eq (α j),
        hsumij, inv_one] at hv3
      exact hv3
    have hone : (1 + ((1 : Fˣ) : F) * α i) ^ 3 = 1 := by
      rw [Units.val_one, one_mul, hα_eq i, ha_l_eq, one_mul]
      rcases hx01 i with hxi | hxi
      · rw [hxi, add_zero, add_comm]
        exact hcube (β + 1) (by linear_combination hβ_sq + β * htwo)
      · rw [hxi, show (1 : F) + (β + 1) = β by linear_combination htwo]; exact hcube β hβ_sq
    rw [hvi, hone, one_mul]
  · rw [Units.val_one, one_mul, hneg_eq 1, hα_eq i, ha_l_eq, one_mul] at heq
    rcases hx01 i with hxi | hxi
    · rw [hxi, add_zero] at heq; rw [heq, one_pow] at hβ; exact hβ rfl
    · have hβ0 : β = 0 := by rw [hxi] at heq; linear_combination heq
      rw [hβ0, zero_pow (by decide)] at hβ; exact hβ rfl

/-- **Theorem 5** (`arXiv:2202.11457v1`, general `β ^ q ≠ β` form): over a finite field `F` of
cardinality `q ^ 2`, if `n = 2 * k ≤ q`, `α : ι → F` is an injective family in `a_l * β + 𝔽_q`
(`a_l ∈ 𝔽_q`, `β ^ q ≠ β`), and `∑ i, α i = 0` and `q = 2 ^ s` do not hold simultaneously, then
there exist `v : ι → Fˣ` and `η : Fˣ` such that `gtrsPlusCode α v k η` is a Hermitian self-dual
`[2k, k, k + 1]` MDS code. -/
theorem exists_hermitianSelfDual_mds_of_mem_affineCoset_of_pow_q_ne
    {F ι : Type*} [Field F] [DecidableEq F] [Finite F] [Fintype ι]
    {q : ℕ} (hq : Nat.card F = q ^ 2) {k : ℕ} (hk1 : 1 ≤ k)
    (hcard : Fintype.card ι = 2 * k) (hnq : 2 * k ≤ q)
    {a_l β : F} (ha_l : a_l ^ q = a_l) (hβ : β ^ q ≠ β)
    {α : ι → F} (hα : Function.Injective α)
    (hα_mem : ∀ i : ι, α i ∈ affineCoset q a_l β)
    (hnot : ¬ (∑ i : ι, α i = 0 ∧ ∃ s : ℕ, q = 2 ^ s)) :
    ∃ (v : ι → Fˣ) (η : Fˣ),
      Submodule.IsHermitianSelfDual q hq (gtrsPlusCode α v k η) ∧
        IsMDS (gtrsPlusCode α v k η) ∧
        Module.finrank F (gtrsPlusCode α v k η) = k ∧
        (gtrsPlusCode α v k η : Set (ι → F)).hammingMinDist = k + 1 := by
  classical
  choose x hx_fix hα_eq using fun i ↦ (mem_affineCoset.mp (hα_mem i))
  have hv_ex : ∀ i : ι, ∃ u : Fˣ, (u : F) ^ (q + 1) = (grsNodalUnit hα i : F) := fun i ↦ by
    have hfix : ((grsNodalUnit hα i : F)) ^ q = (grsNodalUnit hα i : F) := by
      rw [coe_grsNodalUnit hα i, ← FiniteField.qFrobeniusEquiv_apply hq, map_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [map_inv₀, FiniteField.qFrobeniusEquiv_apply, hα_eq i, hα_eq j,
        show a_l * β + x i - (a_l * β + x j) = x i - x j by ring,
        sub_pow_q_eq_self hq (hx_fix i) (hx_fix j)]
    obtain ⟨t, ht0, ht⟩ :=
      FiniteField.exists_pow_succ_eq_of_pow_eq_ne_zero hq hfix (grsNodalUnit hα i).ne_zero
    exact ⟨Units.mk0 t ht0, ht⟩
  choose v hv using hv_ex
  have hq1 : 1 < q := FiniteField.one_lt_of_natCard_eq_sq hq
  let c : F := (β ^ q - β) * a_l
  have hαq := affineCoset_hαq hq ha_l hx_fix hα_eq
  set a : F := ∑ i : ι, α i
  have ha_decomp : a = (2 * k : F) * a_l * β + ∑ i : ι, x i := by
    simpa [a, Finset.card_univ, hcard] using sum_affineCoset_decomp hα_eq Finset.univ
  let A : F := (k : F) * c + a
  have hA_fix : A ^ q = A := by
    have hAd : A = (k : F) * (β ^ q + β) * a_l + ∑ i : ι, x i := by
      dsimp only [A, c]; rw [ha_decomp]; ring
    rw [hAd, ← FiniteField.qFrobeniusEquiv_apply hq, map_add, map_mul, map_mul, map_natCast,
      FiniteField.qFrobeniusEquiv_apply, add_q_pow_fixed_of_natCard_eq_sq hq β,
      FiniteField.qFrobeniusEquiv_apply, ha_l, FiniteField.qFrobeniusEquiv_apply,
      sum_pow_q_eq hq Finset.univ x hx_fix]
  by_cases ha0 : a = 0
  · have ha0' : ∑ i : ι, α i = 0 := ha0
    have htwo : (2 : F) ≠ 0 := fun h ↦ hnot ⟨ha0, (two_eq_zero_iff_exists_two_pow hq).mp h⟩
    have hka_l := affineCoset_ka_l_eq_zero hq hcard htwo ha_l hβ hx_fix hα_eq ha0
    have hkc0 : (k : F) * c = 0 := by dsimp only [c]; linear_combination (β ^ q - β) * hka_l
    have hq2 : q ≠ 2 := by rintro rfl; exact htwo ((two_eq_zero_iff_exists_two_pow hq).mpr ⟨1, rfl⟩)
    obtain ⟨η₀, hη₀0, hη_pred, _⟩ := exists_pow_pred_eq_neg_one_ne hq (by omega) 0
    let η : Fˣ := Units.mk0 η₀ hη₀0
    have hηq : (η : F) ^ q = -(η : F) := by
      simpa [η, neg_one_mul] using pow_q_of_pow_pred_eq hq1 hη_pred
    have hHSD := isHermitianSelfDual_of_affine_div hq hk1 hcard hα v 1
      (fun i ↦ by simpa using hv i) 1 c hαq η (by simp [ha0']) (by simp [hkc0])
      (by simp [hkc0, ha0', hηq])
    have hmds_sum : ∀ s : Finset ι, s.card = k → (η : F) * ∑ i ∈ s, α i ≠ -1 := fun s hs ↦ by
      rw [show ∑ i ∈ s, α i = ∑ i ∈ s, x i by
        rw [sum_affineCoset_decomp hα_eq s, hs, hka_l, zero_mul, zero_add]]
      exact not_mul_eq_neg_one_of_pow_q_eq_neg_and_fixed
        (neg_one_pow_q_of_natCard_eq_sq hq) htwo hηq (sum_pow_q_eq hq s x hx_fix)
    obtain ⟨hMDS, hdim, hdist⟩ := isMDS_and_dim_of_forall_sum hα v hk1 hcard η hmds_sum
    exact ⟨v, η, hHSD, hMDS, hdim, hdist⟩
  · by_cases h2A : q = 2 ∧ A = 0
    · obtain ⟨hHSD, hMDS, hdim, hdist⟩ := affineCoset_q2_witness hq h2A.1 hk1 hcard hnq ha_l hβ
        hα v hv hx_fix hα_eq (by dsimp only [A, c, a] at h2A; rw [← mul_assoc] at h2A; exact h2A.2)
      exact ⟨v, 1, hHSD, hMDS, hdim, hdist⟩
    · have hdiff : ∀ s : Finset ι, s.card = k →
          (∑ i ∈ s, α i) ^ q - 1 * (∑ i ∈ s, α i) = A - a * 1 := fun s hs ↦ by
        have hS := sum_affineCoset_decomp hα_eq s
        have hSq := sum_affineCoset_pow_q hq ha_l hx_fix hα_eq s
        rw [hs] at hS hSq; dsimp only [A, c]; linear_combination hSq - hS
      obtain ⟨η, hηeq, hne, hmds_sum⟩ :=
        exists_unit_twisted_eq_zero_and_mds hq hk1 hcard hnq hα ha0 one_ne_zero
          (one_pow (q - 1)).symm (fun _ ↦ by simpa using hA_fix) h2A hdiff
      obtain ⟨hden, hdiv⟩ := div_eq_neg_div_of_twisted_eq_zero hq1 one_ne_zero
        (show (k : F) * c = A - a * 1 by dsimp only [A]; ring) η hηeq hne
      have hHSD := isHermitianSelfDual_of_affine_div hq hk1 hcard hα v 1
        (fun i ↦ by simpa using hv i) 1 c hαq η hne hden hdiv
      obtain ⟨hMDS, hdim, hdist⟩ := isMDS_and_dim_of_forall_sum hα v hk1 hcard η hmds_sum
      exact ⟨v, η, hHSD, hMDS, hdim, hdist⟩

/-- **Theorem 5** (`arXiv:2202.11457v1`, primitive element `ω : Fˣ` form): over a finite field
`F` of cardinality `q ^ 2` with cyclic generator `ω : Fˣ`, if `n = 2 * k ≤ q`, `α : ι → F` is
an injective family in `a_l * ω + 𝔽_q` (`a_l ∈ 𝔽_q`), and `∑ i, α i = 0` and `q = 2 ^ s` do
not hold simultaneously, then there exist `v : ι → Fˣ` and `η : Fˣ` such that
`gtrsPlusCode α v k η` is a Hermitian self-dual `[2k, k, k + 1]` MDS code. -/
theorem exists_hermitianSelfDual_mds_of_mem_affineCoset
    {F ι : Type*} [Field F] [DecidableEq F] [Finite F] [Fintype ι]
    {q : ℕ} (hq : Nat.card F = q ^ 2) {k : ℕ} (hk1 : 1 ≤ k)
    (hcard : Fintype.card ι = 2 * k) (hnq : 2 * k ≤ q)
    {a_l : F} (ha_l : a_l ^ q = a_l)
    {ω : Fˣ} (hω : ∀ x : Fˣ, x ∈ Subgroup.zpowers ω)
    {α : ι → F} (hα : Function.Injective α)
    (hα_mem : ∀ i : ι, α i ∈ affineCoset q a_l (ω : F))
    (hnot : ¬ (∑ i : ι, α i = 0 ∧ ∃ s : ℕ, q = 2 ^ s)) :
    ∃ (v : ι → Fˣ) (η : Fˣ),
      Submodule.IsHermitianSelfDual q hq (gtrsPlusCode α v k η) ∧
        IsMDS (gtrsPlusCode α v k η) ∧
        Module.finrank F (gtrsPlusCode α v k η) = k ∧
        (gtrsPlusCode α v k η : Set (ι → F)).hammingMinDist = k + 1 :=
  exists_hermitianSelfDual_mds_of_mem_affineCoset_of_pow_q_ne
    hq hk1 hcard hnq ha_l (pow_q_ne_of_primitive hq hω) hα hα_mem hnot

end Theorem5

/-! ### Theorem 6: Hermitian self-dual MDS codes from `a_l + β * 𝔽_q` -/

section Theorem6

private lemma scaledAffineCoset_q2_witness {F ι : Type*} [Field F] [DecidableEq F] [Finite F]
    [Fintype ι] {q : ℕ} (hq : Nat.card F = q ^ 2) (hq2 : q = 2) {k : ℕ} (hk1 : 1 ≤ k)
    (hcard : Fintype.card ι = 2 * k) (hnq : 2 * k ≤ q) {a_l β : F} (ha_l : a_l ^ q = a_l)
    (hβ : β ^ q ≠ β) (hβ0 : β ≠ 0) {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    (hv : ∀ i : ι, (v i : F) ^ (q + 1) = β ^ (2 * k - 1) * (grsNodalUnit hα i : F))
    {x : ι → F} (hx_fix : ∀ i : ι, (x i) ^ q = x i) (hα_eq : ∀ i : ι, α i = a_l + β * x i)
    (hC0 : (k : F) * (1 - β ^ (q - 1)) * a_l + (∑ i : ι, α i) * β ^ (q - 1) = 0) :
    let η : Fˣ := (Units.mk0 (β ^ (q - 1)) (pow_ne_zero (q - 1) hβ0))⁻¹
    Submodule.IsHermitianSelfDual q hq (gtrsPlusCode α v k η) ∧
      IsMDS (gtrsPlusCode α v k η) ∧
      Module.finrank F (gtrsPlusCode α v k η) = k ∧
      (gtrsPlusCode α v k η : Set (ι → F)).hammingMinDist = k + 1 := by
  subst hq2
  have hk_eq : k = 1 := by omega
  subst hk_eq; classical
  have htwo : (2 : F) = 0 := (two_eq_zero_iff_exists_two_pow hq).mpr ⟨1, rfl⟩
  have hneg_eq : ∀ y : F, -y = y := fun y ↦ by linear_combination -y * htwo
  let η : Fˣ := (Units.mk0 (β ^ (2 - 1)) (pow_ne_zero 1 hβ0))⁻¹
  have hη_val : (η : F) = β⁻¹ := by simp [η]
  obtain ⟨hx01, hx_sum⟩ := q2_card_two_x_props hcard
    (fun i j h ↦ hα (by rw [hα_eq i, hα_eq j, h])) hx_fix
  have ha_sum : ∑ i : ι, α i = β := by
    rw [sum_scaledAffineCoset_decomp hα_eq Finset.univ, Finset.card_univ, hcard, hx_sum]
    linear_combination a_l * htwo
  have ha_l_eq : a_l = 1 := by
    rcases mul_eq_zero.mp (by linear_combination ha_l : a_l * (a_l - 1) = 0) with rfl | h
    · simp only [Nat.cast_one, one_mul, mul_zero, zero_add] at hC0
      rw [ha_sum, show 2 - 1 = 1 from rfl, pow_one, ← sq] at hC0
      exact absurd (sq_eq_zero_iff.mp hC0) hβ0
    · exact sub_eq_zero.mp h
  have hβ_sq : β ^ 2 = β + 1 := by
    rw [ha_sum, ha_l_eq, Nat.cast_one, one_mul, mul_one, pow_one] at hC0
    linear_combination -hC0 + (β ^ 2 - β) * htwo
  have hcube : ∀ y : F, y ^ 2 = y + 1 → y ^ 3 = 1 := fun y hy ↦ by
    linear_combination (y + 1) * hy + y * htwo
  refine q2_hermitianSelfDual_mds hq hcard hα v η htwo (fun i ↦ ?_) (fun i heq ↦ ?_)
  · have hc : (Finset.univ.erase i).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, hcard]
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hc
    have hsumij := Finset.add_sum_erase Finset.univ α (Finset.mem_univ i)
    rw [hj, Finset.sum_singleton, ha_sum] at hsumij
    have hvi : (v i : F) ^ 3 = 1 := by
      have hv3 := hv i
      rw [coe_grsNodalUnit hα i, hj, Finset.prod_singleton, sub_eq_add_neg, hneg_eq (α j),
        hsumij, pow_one, mul_inv_cancel₀ hβ0] at hv3
      exact hv3
    have hone : (1 + (η : F) * α i) ^ 3 = 1 := by
      rw [hη_val, hα_eq i, ha_l_eq]
      rcases hx01 i with hxi | hxi
      · rw [hxi, mul_zero, add_zero, mul_one, show (1 : F) + β⁻¹ = β by
          field_simp; linear_combination -hβ_sq]
        exact hcube β hβ_sq
      · rw [hxi, mul_one, mul_add, inv_mul_cancel₀ hβ0,
          show (1 : F) + (β⁻¹ * 1 + 1) = β⁻¹ by linear_combination htwo, inv_pow, hcube β hβ_sq,
          inv_one]
    rw [hvi, hone, one_mul]
  · rw [hη_val, hneg_eq 1, hα_eq i, ha_l_eq] at heq
    rcases hx01 i with hxi | hxi
    · rw [hxi, mul_zero, add_zero, mul_one] at heq
      rw [inv_eq_one.mp heq, one_pow] at hβ; exact hβ rfl
    · rw [hxi, mul_one, mul_add, inv_mul_cancel₀ hβ0] at heq
      exact inv_ne_zero hβ0 (by linear_combination heq)

/-- **Theorem 6** (`arXiv:2202.11457v1`, general `β ^ q ≠ β` form): over a finite field `F` of
cardinality `q ^ 2`, if `n = 2 * k ≤ q`, `α : ι → F` is an injective family in `a_l + β * 𝔽_q`
(`a_l ∈ 𝔽_q`, `β ^ q ≠ β`), and `∑ i, α i = 0` and `q = 2 ^ s` do not hold simultaneously, then
there exist `v : ι → Fˣ` and `η : Fˣ` such that `gtrsPlusCode α v k η` is a Hermitian self-dual
`[2k, k, k + 1]` MDS code. -/
theorem exists_hermitianSelfDual_mds_of_mem_scaledAffineCoset_of_pow_q_ne
    {F ι : Type*} [Field F] [DecidableEq F] [Finite F] [Fintype ι]
    {q : ℕ} (hq : Nat.card F = q ^ 2) {k : ℕ} (hk1 : 1 ≤ k)
    (hcard : Fintype.card ι = 2 * k) (hnq : 2 * k ≤ q)
    {a_l β : F} (ha_l : a_l ^ q = a_l) (hβ : β ^ q ≠ β)
    {α : ι → F} (hα : Function.Injective α)
    (hα_mem : ∀ i : ι, α i ∈ scaledAffineCoset q a_l β)
    (hnot : ¬ (∑ i : ι, α i = 0 ∧ ∃ s : ℕ, q = 2 ^ s)) :
    ∃ (v : ι → Fˣ) (η : Fˣ),
      Submodule.IsHermitianSelfDual q hq (gtrsPlusCode α v k η) ∧
        IsMDS (gtrsPlusCode α v k η) ∧
        Module.finrank F (gtrsPlusCode α v k η) = k ∧
        (gtrsPlusCode α v k η : Set (ι → F)).hammingMinDist = k + 1 := by
  classical
  have hq1 : 1 < q := FiniteField.one_lt_of_natCard_eq_sq hq
  have hβ0 : β ≠ 0 := by rintro rfl; rw [zero_pow (Nat.ne_zero_of_lt hq1)] at hβ; exact hβ rfl
  choose x hx_fix hα_eq using fun i ↦ (mem_scaledAffineCoset.mp (hα_mem i))
  have hv_ex : ∀ i : ι,
      ∃ u : Fˣ, (u : F) ^ (q + 1) = β ^ (2 * k - 1) * (grsNodalUnit hα i : F) := fun i ↦ by
    have hprod_eq : β ^ (2 * k - 1) * (grsNodalUnit hα i : F) =
        ∏ j ∈ Finset.univ.erase i, (x i - x j)⁻¹ := by
      have he : (Finset.univ.erase i).card = 2 * k - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, hcard]
      rw [coe_grsNodalUnit hα i]
      calc β ^ (2 * k - 1) * ∏ j ∈ Finset.univ.erase i, (α i - α j)⁻¹
          = (∏ _j ∈ Finset.univ.erase i, β) *
              ∏ j ∈ Finset.univ.erase i, (β * (x i - x j))⁻¹ := by
            rw [Finset.prod_const, he]
            refine congrArg (β ^ (2 * k - 1) * ·) (Finset.prod_congr rfl fun j _ ↦ ?_)
            rw [hα_eq i, hα_eq j, show a_l + β * x i - (a_l + β * x j) = β * (x i - x j) by ring]
        _ = ∏ j ∈ Finset.univ.erase i, (x i - x j)⁻¹ := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hβ0, one_mul]
    have hfix : (β ^ (2 * k - 1) * (grsNodalUnit hα i : F)) ^ q =
        β ^ (2 * k - 1) * (grsNodalUnit hα i : F) := by
      rw [hprod_eq, ← FiniteField.qFrobeniusEquiv_apply hq, map_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [map_inv₀, FiniteField.qFrobeniusEquiv_apply, sub_pow_q_eq_self hq (hx_fix i) (hx_fix j)]
    obtain ⟨t, ht0, ht⟩ := FiniteField.exists_pow_succ_eq_of_pow_eq_ne_zero hq hfix
      (mul_ne_zero (pow_ne_zero _ hβ0) (grsNodalUnit hα i).ne_zero)
    exact ⟨Units.mk0 t ht0, ht⟩
  choose v hv using hv_ex
  let b : F := β ^ (q - 1)
  have hb0 : b ≠ 0 := pow_ne_zero (q - 1) hβ0
  have hβq_eq : β ^ q = b * β := pow_q_of_pow_pred_eq hq1 rfl
  let c : F := (1 - b) * a_l
  have hαq := scaledAffineCoset_hαq hq hq1 ha_l hx_fix hα_eq
  set a : F := ∑ i : ι, α i
  have ha_decomp : a = (2 * k : F) * a_l + β * ∑ i : ι, x i := by
    simpa [a, Finset.card_univ, hcard] using sum_scaledAffineCoset_decomp hα_eq Finset.univ
  let C₀ : F := (k : F) * c + a * b
  by_cases ha0 : a = 0
  · have ha0' : ∑ i : ι, α i = 0 := ha0
    have htwo : (2 : F) ≠ 0 := fun h ↦ hnot ⟨ha0, (two_eq_zero_iff_exists_two_pow hq).mp h⟩
    have hka_l := scaledAffineCoset_ka_l_eq_zero hq hcard htwo ha_l hβ hx_fix hα_eq ha0
    have hkc0 : (k : F) * c = 0 := by dsimp only [c]; linear_combination (1 - b) * hka_l
    have hq2 : q ≠ 2 := by rintro rfl; exact htwo ((two_eq_zero_iff_exists_two_pow hq).mpr ⟨1, rfl⟩)
    obtain ⟨η₀, hη₀0, hη_pred, _⟩ := exists_scaled_pow_pred_eq_neg_one_ne hq (by omega) hβ0 rfl 0
    let η : Fˣ := Units.mk0 η₀ hη₀0
    have hβη_pred : (β * (η : F)) ^ (q - 1) = -1 := by
      rw [mul_pow]; exact eq_neg_of_add_eq_zero_left hη_pred
    have hβη_q : (β * (η : F)) ^ q = -(β * (η : F)) := by
      simpa [neg_one_mul] using pow_q_of_pow_pred_eq hq1 hβη_pred
    have hdiv : (η : F) ^ q * b / (1 + (k : F) * c * (η : F) ^ q) =
        -(η : F) / (1 + a * (η : F)) := by
      have hbη_eq : (η : F) ^ q * b = -(η : F) := by
        have h1 : (η : F) ^ q = (η : F) * (η : F) ^ (q - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hq1.le]
        have hbη : b * (η : F) ^ (q - 1) = -1 := eq_neg_of_add_eq_zero_left hη_pred
        rw [h1, mul_assoc, mul_comm ((η : F) ^ (q - 1)) b, hbη, mul_neg_one]
      simp [hkc0, ha0, hbη_eq]
    have hHSD := isHermitianSelfDual_of_affine_div hq hk1 hcard hα v (β ^ (2 * k - 1)) hv
      b c hαq η (by simp [ha0']) (by simp [hkc0]) hdiv
    have hmds_sum : ∀ s : Finset ι, s.card = k → (η : F) * ∑ i ∈ s, α i ≠ -1 := fun s hs ↦ by
      rw [show ∑ i ∈ s, α i = β * ∑ i ∈ s, x i by
        rw [sum_scaledAffineCoset_decomp hα_eq s, hs, hka_l, zero_add],
        ← mul_assoc, mul_comm (η : F) β]
      exact not_mul_eq_neg_one_of_pow_q_eq_neg_and_fixed
        (neg_one_pow_q_of_natCard_eq_sq hq) htwo hβη_q (sum_pow_q_eq hq s x hx_fix)
    obtain ⟨hMDS, hdim, hdist⟩ := isMDS_and_dim_of_forall_sum hα v hk1 hcard η hmds_sum
    exact ⟨v, η, hHSD, hMDS, hdim, hdist⟩
  · by_cases h2C : q = 2 ∧ C₀ = 0
    · obtain ⟨hHSD, hMDS, hdim, hdist⟩ :=
        scaledAffineCoset_q2_witness hq h2C.1 hk1 hcard hnq ha_l hβ hβ0 hα v hv hx_fix hα_eq
          (by dsimp only [C₀, c, b, a] at h2C; rw [← mul_assoc] at h2C; exact h2C.2)
      exact ⟨v, _, hHSD, hMDS, hdim, hdist⟩
    · have hCfix : C₀ ≠ 0 → ((C₀ * b⁻¹) * β⁻¹) ^ q = (C₀ * b⁻¹) * β⁻¹ := fun _ ↦ by
        have hexpr : (C₀ * b⁻¹) * β⁻¹ = (k : F) * a_l * (β⁻¹ + (β ^ q)⁻¹) + ∑ i : ι, x i := by
          dsimp only [C₀, c]; rw [ha_decomp, hβq_eq]
          have hbβ0 : b * β ≠ 0 := mul_ne_zero hb0 hβ0
          field_simp; ring
        rw [hexpr, ← FiniteField.qFrobeniusEquiv_apply hq, map_add, map_mul, map_mul, map_natCast,
          FiniteField.qFrobeniusEquiv_apply, ha_l, FiniteField.qFrobeniusEquiv_apply,
          inv_add_pow_q_inv_fixed hq β, FiniteField.qFrobeniusEquiv_apply,
          sum_pow_q_eq hq Finset.univ x hx_fix]
      have hdiff : ∀ s : Finset ι, s.card = k →
          (∑ i ∈ s, α i) ^ q - b * (∑ i ∈ s, α i) = C₀ - a * b := fun s hs ↦ by
        have hS := sum_scaledAffineCoset_decomp hα_eq s
        have hSq := sum_scaledAffineCoset_pow_q hq ha_l hx_fix hα_eq s
        rw [hs] at hS hSq; rw [hβq_eq] at hSq; dsimp only [C₀, c]
        linear_combination hSq - b * hS
      obtain ⟨η, hηeq, hne, hmds_sum⟩ :=
        exists_unit_twisted_eq_zero_and_mds hq hk1 hcard hnq hα ha0 hβ0 rfl hCfix h2C hdiff
      obtain ⟨hden, hdiv⟩ := div_eq_neg_div_of_twisted_eq_zero hq1 hb0
        (show (k : F) * c = C₀ - a * b by dsimp only [C₀]; ring) η hηeq hne
      have hHSD := isHermitianSelfDual_of_affine_div hq hk1 hcard hα v (β ^ (2 * k - 1)) hv
        b c hαq η hne hden hdiv
      obtain ⟨hMDS, hdim, hdist⟩ := isMDS_and_dim_of_forall_sum hα v hk1 hcard η hmds_sum
      exact ⟨v, η, hHSD, hMDS, hdim, hdist⟩

/-- **Theorem 6** (`arXiv:2202.11457v1`, `β_m = ω ^ m` form): over a finite field `F` of
cardinality `q ^ 2` with cyclic generator `ω : Fˣ` and `1 ≤ m ≤ q`, if `n = 2 * k ≤ q`,
`α : ι → F` is an injective family in `a_l + ω ^ m * 𝔽_q` (`a_l ∈ 𝔽_q`), and `∑ i, α i = 0` and
`q = 2 ^ s` do not hold simultaneously, then there exist `v : ι → Fˣ` and `η : Fˣ` such that
`gtrsPlusCode α v k η` is a Hermitian self-dual `[2k, k, k + 1]` MDS code. -/
theorem exists_hermitianSelfDual_mds_of_mem_scaledAffineCoset
    {F ι : Type*} [Field F] [DecidableEq F] [Finite F] [Fintype ι]
    {q : ℕ} (hq : Nat.card F = q ^ 2) {k : ℕ} (hk1 : 1 ≤ k)
    (hcard : Fintype.card ι = 2 * k) (hnq : 2 * k ≤ q)
    {a_l : F} (ha_l : a_l ^ q = a_l)
    {ω : Fˣ} (hω : ∀ x : Fˣ, x ∈ Subgroup.zpowers ω)
    {m : ℕ} (hm1 : 1 ≤ m) (hmq : m ≤ q)
    {α : ι → F} (hα : Function.Injective α)
    (hα_mem : ∀ i : ι, α i ∈ scaledAffineCoset q a_l ((ω : F) ^ m))
    (hnot : ¬ (∑ i : ι, α i = 0 ∧ ∃ s : ℕ, q = 2 ^ s)) :
    ∃ (v : ι → Fˣ) (η : Fˣ),
      Submodule.IsHermitianSelfDual q hq (gtrsPlusCode α v k η) ∧
        IsMDS (gtrsPlusCode α v k η) ∧
        Module.finrank F (gtrsPlusCode α v k η) = k ∧
        (gtrsPlusCode α v k η : Set (ι → F)).hammingMinDist = k + 1 :=
  exists_hermitianSelfDual_mds_of_mem_scaledAffineCoset_of_pow_q_ne
    hq hk1 hcard hnq ha_l (pow_q_ne_of_primitive_pow hq hω hm1 hmq) hα hα_mem hnot

end Theorem6

/-! ### Remark 3: Non-existence of Euclidean self-dual `(+)`-GTRS codes when `a = 0` -/

section Remark3

private lemma not_gtrsPlusCode_eq_smul_neg_twist {F ι : Type*} [Field F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ) {k : ℕ}
    (hk1 : 1 ≤ k) (hcard : Fintype.card ι = 2 * k) (htwo : (2 : F) ≠ 0) (c : Fˣ) (η : Fˣ) :
    gtrsPlusCode α v k η ≠ gtrsPlusCode α (fun i ↦ c * v i) k (-η) := by
  intro heq
  have hk : k < Fintype.card ι := by omega
  let f : F[X] := X ^ (k - 1)
  have hf : f ∈ Polynomial.degreeLT F k := by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_X_pow]
    exact Nat.cast_lt.mpr (by omega)
  have hf_coeff : f.coeff (k - 1) = 1 := by simp [f]
  let x : ι → F := fun i ↦ (v i : F) * (f + C ((η : F) * f.coeff (k - 1)) * X ^ k).eval (α i)
  have hx_mem : x ∈ gtrsPlusCode α (fun i ↦ c * v i) k (-η) :=
    heq ▸ (mem_gtrsPlusCode hk1).mpr ⟨f, hf, fun _ ↦ rfl⟩
  obtain ⟨g, hg, hgx⟩ := (mem_gtrsPlusCode hk1).mp hx_mem
  let P : F[X] := (f - C (c : F) * g) + C ((η : F) * (1 + (c : F) * g.coeff (k - 1))) * X ^ k
  have hP_deg : P.natDegree < Fintype.card ι := by
    have hle : P.natDegree ≤ k := by
      refine (Polynomial.natDegree_add_le _ _).trans
        (max_le ?_ (Polynomial.natDegree_C_mul_X_pow_le _ _))
      exact (Polynomial.natDegree_sub_le _ _).trans (max_le
        (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLT.mp hf).le)
        ((Polynomial.natDegree_C_mul_le _ _).trans
          (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLT.mp hg).le)))
    omega
  have hP0 : P = 0 := eq_zero_of_natDegree_lt_of_forall_eval_eq_zero hα hP_deg fun i ↦ by
    have hi : ((c * v i : Fˣ) : F) *
        (g + C ((-(η : F)) * g.coeff (k - 1)) * X ^ k).eval (α i) =
        (v i : F) * (f + C ((η : F) * f.coeff (k - 1)) * X ^ k).eval (α i) := by
      simpa [x] using hgx i
    rw [Units.val_mul, mul_comm (c : F) (v i : F), mul_assoc] at hi
    have hi' := mul_left_cancel₀ (v i).ne_zero hi
    simp only [P, hf_coeff, mul_one, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X_pow] at hi' ⊢
    linear_combination -hi'
  have hPk : P.coeff k = 0 := by rw [hP0, Polynomial.coeff_zero]
  have hPpred : P.coeff (k - 1) = 0 := by rw [hP0, Polynomial.coeff_zero]
  have hg_k : g.coeff k = 0 := Polynomial.coeff_eq_zero_of_degree_lt (Polynomial.mem_degreeLT.mp hg)
  have hf_k : f.coeff k = 0 := Polynomial.coeff_eq_zero_of_degree_lt (Polynomial.mem_degreeLT.mp hf)
  rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hf_k, hg_k, mul_zero,
    sub_zero, zero_add, Polynomial.coeff_C_mul_X_pow,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hPk
  have hcg_neg : (c : F) * g.coeff (k - 1) = -1 := by
    have h1 : 1 + (c : F) * g.coeff (k - 1) = 0 := (mul_eq_zero.mp hPk).resolve_left η.ne_zero
    linear_combination h1
  rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hf_coeff,
    Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
    add_zero] at hPpred
  exact htwo (by linear_combination hPpred + hcg_neg)

/-- Scaled-weight form of **Remark 3** (`arXiv:2202.11457v1`): when `a = ∑ i, α i = 0`,
`n = 2 * k` (`1 ≤ k`), `(2 : F) ≠ 0`, and `(v i : F) ^ 2 = (c : F) * (grsNodalUnit hα i : F)`,
`gtrsPlusCode α v k η` cannot be Euclidean self-dual. -/
theorem not_isSelfDual_gtrsPlusCode_of_sum_eq_zero_and_sq_mul_eq
    {F ι : Type*} [Field F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk1 : 1 ≤ k) (hcard : Fintype.card ι = 2 * k)
    (htwo : (2 : F) ≠ 0) (hsum : ∑ i : ι, α i = 0) (c : Fˣ)
    (hsq : ∀ i : ι, (v i : F) ^ 2 = (c : F) * (grsNodalUnit hα i : F)) (η : Fˣ) :
    ¬ (gtrsPlusCode α v k η).IsSelfDual := by
  intro hSD
  rw [Submodule.isSelfDual_iff] at hSD
  have hne : 1 + (∑ i : ι, α i) * (η : F) ≠ 0 := by simp [hsum]
  have hdual := euclideanDual_gtrsPlusCode hk1 (by omega) hα v η hne
  have hmult : grsDualMultiplier hα v = fun i ↦ c⁻¹ * v i := by
    ext i; simp only [coe_grsDualMultiplier, Units.val_mul, Units.val_inv_eq_inv_val]
    have h := hsq i; rw [sq] at h
    have hvi : (v i : F) ≠ 0 := (v i).ne_zero; have hc : (c : F) ≠ 0 := c.ne_zero
    field_simp; linear_combination -h
  have hη : -η * (Units.mk0 (1 + (∑ i : ι, α i) * (η : F)) hne)⁻¹ = -η :=
    Units.ext (by simp [hsum])
  have hnk : Fintype.card ι - k = k := by omega
  rw [hmult, hη, hnk] at hdual
  exact not_gtrsPlusCode_eq_smul_neg_twist hα v hk1 hcard htwo c⁻¹ η (hSD.trans hdual)

/-- **Remark 3** (`arXiv:2202.11457v1`): when `a = ∑ i, α i = 0`, `n = 2 * k` (`1 ≤ k`),
`(2 : F) ≠ 0`, and `(v i : F) ^ 2 = (grsNodalUnit hα i : F)`, `gtrsPlusCode α v k η` cannot be
Euclidean self-dual (contrasting with the Hermitian self-dual MDS codes in Theorems 5 and 6). -/
theorem not_isSelfDual_gtrsPlusCode_of_sum_eq_zero_and_sq_eq
    {F ι : Type*} [Field F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk1 : 1 ≤ k) (hcard : Fintype.card ι = 2 * k)
    (htwo : (2 : F) ≠ 0) (hsum : ∑ i : ι, α i = 0)
    (hsq : ∀ i : ι, (v i : F) ^ 2 = (grsNodalUnit hα i : F)) (η : Fˣ) :
    ¬ (gtrsPlusCode α v k η).IsSelfDual :=
  not_isSelfDual_gtrsPlusCode_of_sum_eq_zero_and_sq_mul_eq hα v hk1 hcard htwo hsum 1
    (fun i ↦ by simpa using hsq i) η

end Remark3

/-! ### Corollary 7: Hermitian self-dual `(+)`-GTRS codes with `a = 0` are MDS -/

section Corollary7

private lemma hermitianInner_gtrsPlus_eq_zero {F ι : Type*} [Field F] [Finite F] [Fintype ι]
    {q : ℕ} (hq : Nat.card F = q ^ 2) {k : ℕ} (hk1 : 1 ≤ k) {α : ι → F} (v : ι → Fˣ) (η : Fˣ)
    (hHSD : Submodule.IsHermitianSelfDual q hq (gtrsPlusCode α v k η))
    {f h : F[X]} (hf : f ∈ Polynomial.degreeLT F k) (hh : h ∈ Polynomial.degreeLT F k) :
    ∑ i : ι, (v i : F) ^ (q + 1) *
        ((f + C ((η : F) * f.coeff (k - 1)) * X ^ k).eval (α i)) ^ q *
        (h + C ((η : F) * h.coeff (k - 1)) * X ^ k).eval (α i) = 0 := by
  have hSO := (Submodule.isHermitianSelfOrthogonal_iff hq).mp hHSD.isHermitianSelfOrthogonal
  have hinner := hSO
    (fun i ↦ (v i : F) * (f + C ((η : F) * f.coeff (k - 1)) * X ^ k).eval (α i))
    ((mem_gtrsPlusCode hk1).mpr ⟨f, hf, fun _ ↦ rfl⟩)
    (fun i ↦ (v i : F) * (h + C ((η : F) * h.coeff (k - 1)) * X ^ k).eval (α i))
    ((mem_gtrsPlusCode hk1).mpr ⟨h, hh, fun _ ↦ rfl⟩)
  rw [CodingTheory.hermitianInner_def] at hinner
  refine Eq.trans ?_ hinner
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, pow_succ]; ring

private lemma sum_grsNodalUnit_mul_twisted_pow_q_mul {F ι : Type*} [Field F] [Finite F]
    [Fintype ι] {q : ℕ} (hq : Nat.card F = q ^ 2) {k : ℕ} (hk1 : 1 ≤ k)
    (hcard : Fintype.card ι = 2 * k) {α : ι → F} (hα : Function.Injective α)
    (r c : F) (hαq : ∀ i : ι, (α i) ^ q = r * α i + c) (η : Fˣ) :
    ∑ i : ι, (grsNodalUnit hα i : F) *
        (((X ^ (k - 1) + C (η : F) * X ^ k).eval (α i)) ^ q *
          (X ^ (k - 1) + C (η : F) * X ^ k).eval (α i)) =
      r ^ (k - 1) *
        (((k : F) * c + (∑ i : ι, α i) * r) * (η : F) ^ (q + 1) +
          r * (η : F) ^ q + (η : F)) := by
  have _ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let pf : F[X] := X ^ (k - 1) + C (η : F) * X ^ k
  let Q : F[X] := (X ^ (k - 1) + C ((η : F) ^ q) * X ^ k).comp (C r * X + C c)
  have hQ_eval : ∀ i : ι, (pf.eval (α i)) ^ q = Q.eval (α i) := fun i ↦ by
    rw [← FiniteField.qFrobeniusEquiv_apply hq]
    simp only [pf, Q, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, map_add, map_mul, map_pow,
      FiniteField.qFrobeniusEquiv_apply, hαq i]
  have hQ_nat : Q.natDegree ≤ k := Polynomial.natDegree_comp_le.trans <| (Nat.mul_le_mul
    ((Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_X_pow (k - 1)).le.trans (Nat.sub_le k 1))
      (Polynomial.natDegree_C_mul_X_pow_le _ _)))
    ((Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)
      (by rw [Polynomial.natDegree_C]; exact Nat.zero_le 1)))).trans_eq (mul_one k)
  let A₁ : F := r ^ (k - 1) * (1 + (k : F) * c * (η : F) ^ q)
  let A₂ : F := r ^ (k - 1) * (r * (η : F) ^ q)
  have hQ_k : Q.coeff k = A₂ := by
    have hpred : (X ^ (k - 1) : F[X]) ∈ Polynomial.degreeLT F k := by
      rw [Polynomial.mem_degreeLT, Polynomial.degree_X_pow]
      exact Nat.cast_lt.mpr (by omega : k - 1 < k)
    have h0 : ((X ^ (k - 1) : F[X]).comp (C r * X + C c)).coeff k = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt
        (Polynomial.mem_degreeLT.mp (comp_affine_mem_degreeLT hpred r c))
    have hrk : r ^ k = r ^ (k - 1) * r := by rw [← pow_succ, Nat.sub_add_cancel hk1]
    dsimp only [Q, A₂]
    rw [Polynomial.add_comp, Polynomial.coeff_add, h0, zero_add, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.coeff_C_mul, coeff_X_pow_comp_affine_self, hrk]; ring
  have hQ_pred : Q.coeff (k - 1) = A₁ := by
    dsimp only [Q, A₁]
    rw [Polynomial.add_comp, Polynomial.coeff_add, coeff_X_pow_comp_affine_self,
      Polynomial.mul_comp, Polynomial.C_comp, Polynomial.coeff_C_mul,
      coeff_X_pow_comp_affine_pred hk1]; ring
  let rem : F[X] := Q - C A₁ * X ^ (k - 1) - C A₂ * X ^ k
  have hrem_le : rem.natDegree ≤ k :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_sub_le _ _).trans
      (max_le hQ_nat ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le k 1))))
      (Polynomial.natDegree_C_mul_X_pow_le _ _))
  have hrem_k : rem.coeff k = 0 := by
    dsimp only [rem]; simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, hQ_k]
    split_ifs <;> first | omega | ring
  have hrem_pred : rem.coeff (k - 1) = 0 := by
    dsimp only [rem]; simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, hQ_pred]
    split_ifs <;> first | omega | ring
  let low : F[X] := rem * pf + C A₁ * X ^ (2 * k - 2)
  have hlow_deg : low.degree < ↑(Fintype.card ι - 1) := by
    rw [hcard]
    refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · by_cases hrp : rem * pf = 0
      · rw [hrp, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
      · have hrem0 : rem ≠ 0 := fun h ↦ hrp (by rw [h, zero_mul])
        have hlc := Polynomial.leadingCoeff_ne_zero.mpr hrem0
        have hrem_nat : rem.natDegree < k - 1 := by
          have h1 : rem.natDegree ≠ k :=
            fun h ↦ by rw [Polynomial.leadingCoeff, h, hrem_k] at hlc; exact hlc rfl
          have h2 : rem.natDegree ≠ k - 1 :=
            fun h ↦ by rw [Polynomial.leadingCoeff, h, hrem_pred] at hlc; exact hlc rfl
          omega
        have hpf_nat : pf.natDegree ≤ k := (Polynomial.natDegree_add_le _ _).trans (max_le
          ((Polynomial.natDegree_X_pow (k - 1)).le.trans (Nat.sub_le k 1))
          (Polynomial.natDegree_C_mul_X_pow_le _ _))
        exact (Polynomial.natDegree_lt_iff_degree_lt hrp).mp
          (Polynomial.natDegree_mul_le.trans_lt (by omega))
    · exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
        (Nat.cast_lt.mpr (by omega : 2 * k - 2 < 2 * k - 1))
  have hmul_eq : Q * pf =
      low + C (A₁ * (η : F) + A₂) * X ^ (2 * k - 1) + C (A₂ * (η : F)) * X ^ (2 * k) := by
    have h1 : (X ^ (k - 1) : F[X]) * X ^ (k - 1) = X ^ (2 * k - 2) := by
      rw [← pow_add]; congr 1; omega
    have h2 : (X ^ (k - 1) : F[X]) * X ^ k = X ^ (2 * k - 1) := by rw [← pow_add]; congr 1; omega
    have h3 : (X ^ k : F[X]) * X ^ k = X ^ (2 * k) := by rw [← pow_add]; congr 1; omega
    have hQ : Q = rem + C A₁ * X ^ (k - 1) + C A₂ * X ^ k := by dsimp only [rem]; ring
    calc Q * pf = rem * pf + C A₁ * (X ^ (k - 1) * X ^ (k - 1)) +
            C (A₁ * (η : F)) * (X ^ (k - 1) * X ^ k) +
            C A₂ * (X ^ k * X ^ (k - 1)) + C (A₂ * (η : F)) * (X ^ k * X ^ k) := by
          rw [hQ]; dsimp only [pf]; simp only [map_mul]; ring
      _ = _ := by
          rw [h1, mul_comm (X ^ k) (X ^ (k - 1)), h2, h3]
          dsimp only [low]; simp only [map_add]; ring
  have hpred := sum_grsNodalUnit_mul_pow_card_pred hα
  have hfull := sum_grsNodalUnit_mul_pow_card hα
  rw [hcard] at hpred hfull
  have hsplit : (∑ i : ι, (grsNodalUnit hα i : F) * ((pf.eval (α i)) ^ q * pf.eval (α i))) =
      (∑ i : ι, (grsNodalUnit hα i : F) * low.eval (α i)) +
        (A₁ * (η : F) + A₂) * (∑ i : ι, (grsNodalUnit hα i : F) * α i ^ (2 * k - 1)) +
        (A₂ * (η : F)) * (∑ i : ι, (grsNodalUnit hα i : F) * α i ^ (2 * k)) := by
    simp_rw [hQ_eval, ← Polynomial.eval_mul, hmul_eq, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X_pow, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    · exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsplit, sum_grsNodalUnit_mul_eval_eq_zero hα hlow_deg, hpred, hfull, zero_add, mul_one]
  dsimp only [A₁, A₂]; rw [pow_succ]; ring

private lemma twisted_eq_zero_of_isHermitianSelfDual {F ι : Type*} [Field F] [Finite F]
    [Fintype ι] {q : ℕ} (hq : Nat.card F = q ^ 2) {k : ℕ} (hk1 : 1 ≤ k)
    (hcard : Fintype.card ι = 2 * k) {α : ι → F} (hα : Function.Injective α)
    (v : ι → Fˣ) (lam : F) (hlam : lam ≠ 0)
    (hv : ∀ i : ι, (v i : F) ^ (q + 1) = lam * (grsNodalUnit hα i : F))
    (r c : F) (hr : r ≠ 0) (hαq : ∀ i : ι, (α i) ^ q = r * α i + c)
    (η : Fˣ) (hHSD : Submodule.IsHermitianSelfDual q hq (gtrsPlusCode α v k η)) :
    ((k : F) * c + (∑ i : ι, α i) * r) * (η : F) ^ q + r * (η : F) ^ (q - 1) + 1 = 0 := by
  have hq1 : 1 < q := FiniteField.one_lt_of_natCard_eq_sq hq
  have hf_mem : (X ^ (k - 1) : F[X]) ∈ Polynomial.degreeLT F k := by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_X_pow]
    exact Nat.cast_lt.mpr (by omega : k - 1 < k)
  have hinner := hermitianInner_gtrsPlus_eq_zero hq hk1 v η hHSD hf_mem hf_mem
  simp only [Polynomial.coeff_X_pow_self, mul_one] at hinner
  have hsum_lam : lam * ∑ i : ι, (grsNodalUnit hα i : F) *
      (((X ^ (k - 1) + C (η : F) * X ^ k).eval (α i)) ^ q *
        (X ^ (k - 1) + C (η : F) * X ^ k).eval (α i)) = 0 := by
    rw [Finset.mul_sum]; refine Eq.trans ?_ hinner; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hv i]; ring
  rw [sum_grsNodalUnit_mul_twisted_pow_q_mul hq hk1 hcard hα r c hαq η] at hsum_lam
  have hpow0 :
      ((k : F) * c + (∑ i : ι, α i) * r) * (η : F) ^ (q + 1) + r * (η : F) ^ q + (η : F) = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hsum_lam).resolve_left hlam)).resolve_left
      (pow_ne_zero (k - 1) hr)
  have hηq_eq : (η : F) ^ q = (η : F) ^ (q - 1) * (η : F) := by
    rw [← pow_succ, Nat.sub_add_cancel hq1.le]
  refine mul_right_cancel₀ η.ne_zero ?_
  calc (((k : F) * c + (∑ i : ι, α i) * r) * (η : F) ^ q + r * (η : F) ^ (q - 1) + 1) * (η : F)
      = ((k : F) * c + (∑ i : ι, α i) * r) * (η : F) ^ (q + 1) + r * (η : F) ^ q + (η : F) := by
        rw [pow_succ, add_mul, add_mul, one_mul, mul_assoc r, ← hηq_eq]; ring
    _ = 0 * (η : F) := by rw [hpow0, zero_mul]

private lemma not_isMDS_contradiction_k_eq_one {F ι : Type*} [Field F] [Finite F] [Fintype ι]
    {q : ℕ} (hq : Nat.card F = q ^ 2) (hcard : Fintype.card ι = 2 * 1) (htwo : (2 : F) ≠ 0)
    {α : ι → F} (hsum : ∑ i : ι, α i = 0) (v : ι → Fˣ) (η : Fˣ)
    (hHSD : Submodule.IsHermitianSelfDual q hq (gtrsPlusCode α v 1 η))
    {s : Finset ι} (hs : s.card = 1) (hS : (η : F) * ∑ i ∈ s, α i = -1) : False := by
  classical
  obtain ⟨i₁, rfl⟩ := Finset.card_eq_one.mp hs
  have he : (Finset.univ.erase i₁).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_univ, hcard]
  obtain ⟨i₂, hi₂⟩ := Finset.card_eq_one.mp he
  have h1 : 1 + (η : F) * α i₁ = 0 := by
    simp only [Finset.sum_singleton] at hS; linear_combination hS
  have hsum12 : α i₁ + α i₂ = 0 := by
    rw [← Finset.add_sum_erase Finset.univ α (Finset.mem_univ i₁), hi₂,
      Finset.sum_singleton] at hsum; exact hsum
  have h2 : 1 + (η : F) * α i₂ = 2 := by linear_combination (η : F) * hsum12 - h1
  have hf1 : (1 : F[X]) ∈ Polynomial.degreeLT F 1 := by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_one]; exact Nat.cast_lt.mpr (by decide : 0 < 1)
  have hinner := hermitianInner_gtrsPlus_eq_zero hq le_rfl v η hHSD hf1 hf1
  simp only [Nat.sub_self, AddMonoidAlgebra.coeff_one_zero, mul_one, pow_one, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    mul_assoc] at hinner
  simp_rw [fun i ↦ (pow_succ (1 + (η : F) * α i) q).symm] at hinner
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁), hi₂, Finset.sum_singleton, h1, h2,
    zero_pow (Nat.succ_ne_zero q), mul_zero, zero_add] at hinner
  exact mul_ne_zero (pow_ne_zero _ (v i₂).ne_zero) (pow_ne_zero _ htwo) hinner

private lemma not_isMDS_contradiction_k_eq_two {F ι : Type*} [Field F] [Finite F] [Fintype ι]
    {q : ℕ} (hq : Nat.card F = q ^ 2) (hcard : Fintype.card ι = 2 * 2) (htwo : (2 : F) ≠ 0)
    {α : ι → F} (hα : Function.Injective α) (hsum : ∑ i : ι, α i = 0) (v : ι → Fˣ)
    (r c : F) (hr : r ≠ 0) (hkc : (2 : F) * c = 0) (hαq : ∀ i : ι, (α i) ^ q = r * α i + c)
    (η : Fˣ) (hHSD : Submodule.IsHermitianSelfDual q hq (gtrsPlusCode α v 2 η))
    {s : Finset ι} (hs : s.card = 2) (hS : (η : F) * ∑ i ∈ s, α i = -1)
    (hηq_r : (η : F) ^ q * r = (η : F)) : False := by
  classical
  have hc0 : c = 0 := mul_left_cancel₀ htwo (by simpa using hkc)
  have hαq' : ∀ i : ι, (α i) ^ q = r * α i := fun i ↦ by simpa [hc0] using hαq i
  let d : ι → F := fun i ↦ (v i : F) ^ (q + 1)
  have hd0 : ∀ i : ι, d i ≠ 0 := fun i ↦ pow_ne_zero (q + 1) (v i).ne_zero
  let row₁ : ι → F := fun i ↦ α i + (η : F) * (α i) ^ 2
  have hrow₁_q : ∀ i : ι, (row₁ i) ^ q = r * row₁ i := fun i ↦ by
    rw [← FiniteField.qFrobeniusEquiv_apply hq]
    simp only [row₁, map_add, map_mul, map_pow, FiniteField.qFrobeniusEquiv_apply, hαq' i]
    calc r * α i + (η : F) ^ q * (r * α i) ^ 2
        = r * α i + ((η : F) ^ q * r) * r * (α i) ^ 2 := by ring
      _ = r * (α i + (η : F) * (α i) ^ 2) := by rw [hηq_r]; ring
  have hf1 : (1 : F[X]) ∈ Polynomial.degreeLT F 2 := by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_one]; exact Nat.cast_lt.mpr (by decide : 0 < 2)
  have hfX : (X : F[X]) ∈ Polynomial.degreeLT F 2 := by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_X]; exact Nat.cast_lt.mpr (by decide : 1 < 2)
  have h1c : (1 : F[X]).coeff (2 - 1) = 0 := by simp [Polynomial.coeff_one]
  have hXc : (X : F[X]).coeff (2 - 1) = 1 := by simp [Polynomial.coeff_X]
  have hsum0 : ∑ i : ι, d i = 0 := by
    simpa [d, h1c] using hermitianInner_gtrsPlus_eq_zero hq (by decide) v η hHSD hf1 hf1
  have hsum1 : ∑ i : ι, d i * row₁ i = 0 := by
    simpa [d, row₁, h1c, hXc] using
      hermitianInner_gtrsPlus_eq_zero hq (by decide) v η hHSD hf1 hfX
  have hsum2 : ∑ i : ι, d i * (row₁ i) ^ 2 = 0 := by
    have h := hermitianInner_gtrsPlus_eq_zero hq (by decide) v η hHSD hfX hfX
    have h' : r * ∑ i : ι, d i * (row₁ i) ^ 2 = 0 := by
      rw [Finset.mul_sum]; refine Eq.trans ?_ h; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [hXc, mul_one, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X_pow]
      change r * (d i * (row₁ i) ^ 2) = d i * (row₁ i) ^ q * row₁ i
      rw [hrow₁_q i]; ring
    exact (mul_eq_zero.mp h').resolve_left hr
  obtain ⟨i₁, i₂, hi12, hs_eq⟩ := Finset.card_eq_two.mp hs
  have ht_card : (Finset.univ \ s).card = 2 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ s)
    rw [Finset.card_univ, hcard, hs] at h; omega
  obtain ⟨i₃, i₄, hi34, ht_eq⟩ := Finset.card_eq_two.mp ht_card
  have hi3_not : i₃ ∉ s := (Finset.mem_sdiff.mp (ht_eq ▸ Finset.mem_insert_self i₃ {i₄})).2
  have hi31 : i₃ ≠ i₁ := fun h ↦ hi3_not (hs_eq ▸ h ▸ Finset.mem_insert_self i₁ {i₂})
  have hi32 : i₃ ≠ i₂ := fun h ↦
    hi3_not (hs_eq ▸ h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton.mpr rfl))
  have hdecomp : ∀ g : ι → F, ∑ i : ι, g i = g i₁ + g i₂ + g i₃ + g i₄ := fun g ↦ by
    have h := Finset.sum_sdiff (f := g) (Finset.subset_univ s)
    rw [ht_eq, Finset.sum_pair hi34, hs_eq, Finset.sum_pair hi12] at h; linear_combination -h
  have hS12 : (η : F) * (α i₁ + α i₂) = -1 := by rw [hs_eq, Finset.sum_pair hi12] at hS; exact hS
  have hrow_diff : ∀ x y : ι, row₁ x - row₁ y = (α x - α y) * (1 + (η : F) * (α x + α y)) :=
    fun x y ↦ by dsimp only [row₁]; ring
  have hrow12 : row₁ i₁ = row₁ i₂ := sub_eq_zero.mp <| by
    rw [hrow_diff i₁ i₂, hS12, add_neg_cancel, mul_zero]
  have hrow34 : row₁ i₃ ≠ row₁ i₄ := fun heq ↦ by
    have ha1234 : α i₁ + α i₂ + α i₃ + α i₄ = 0 := hdecomp α ▸ hsum
    have h2 : 1 + (η : F) * (α i₃ + α i₄) = 2 := by linear_combination (η : F) * ha1234 - hS12
    have hd := hrow_diff i₃ i₄; rw [sub_eq_zero.mpr heq, h2] at hd
    exact mul_ne_zero (sub_ne_zero.mpr (hα.ne hi34)) htwo hd.symm
  have hrow31 : row₁ i₃ ≠ row₁ i₁ := fun heq ↦ by
    have hd := hrow_diff i₃ i₁; rw [sub_eq_zero.mpr heq] at hd
    have hfac := (mul_eq_zero.mp hd.symm).resolve_left (sub_ne_zero.mpr (hα.ne hi31))
    have hη_eq : (η : F) * (α i₃ + α i₁) = (η : F) * (α i₁ + α i₂) := by
      linear_combination hfac - hS12
    exact hi32 (hα (by linear_combination mul_left_cancel₀ η.ne_zero hη_eq))
  have h0 := hdecomp d ▸ hsum0
  have h1 := hdecomp (fun i ↦ d i * row₁ i) ▸ hsum1
  have h2 := hdecomp (fun i ↦ d i * (row₁ i) ^ 2) ▸ hsum2
  rw [hrow12] at h1 h2
  have hzero : d i₃ * (row₁ i₃ - row₁ i₂) * (row₁ i₃ - row₁ i₄) = 0 := by
    linear_combination h2 - (row₁ i₂ + row₁ i₄) * h1 + row₁ i₂ * row₁ i₄ * h0
  exact mul_ne_zero (mul_ne_zero (hd0 i₃) (sub_ne_zero.mpr (hrow12 ▸ hrow31)))
    (sub_ne_zero.mpr hrow34) hzero

private lemma not_isMDS_contradiction_three_le_k {F ι : Type*} [Field F] [Finite F] [Fintype ι]
    {q k : ℕ} (hq : Nat.card F = q ^ 2) (hk3 : 3 ≤ k) (hcard : Fintype.card ι = 2 * k)
    (htwo : (2 : F) ≠ 0) {α : ι → F} (hα : Function.Injective α) (hsum : ∑ i : ι, α i = 0)
    (v : ι → Fˣ) (r c : F) (hr : r ≠ 0) (hkc : (k : F) * c = 0)
    (hαq : ∀ i : ι, (α i) ^ q = r * α i + c) (η : Fˣ)
    (hHSD : Submodule.IsHermitianSelfDual q hq (gtrsPlusCode α v k η))
    (hηq_r : (η : F) ^ q * r = (η : F)) : False := by
  have hk1 : 1 ≤ k := by omega
  let d : ι → F := fun i ↦ (v i : F) ^ (q + 1)
  have hd0 : ∀ i : ι, d i ≠ 0 := fun i ↦ pow_ne_zero (q + 1) (v i).ne_zero
  have hdegX : ∀ m n : ℕ, m < n → (X ^ m : F[X]) ∈ Polynomial.degreeLT F n := fun m n hm ↦ by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_X_pow]; exact Nat.cast_lt.mpr hm
  have hpair : ∀ P ∈ Polynomial.degreeLT F (k - 1), ∀ h ∈ Polynomial.degreeLT F k,
      ∑ i : ι, d i * P.eval (α i) *
        (h + C ((η : F) * h.coeff (k - 1)) * X ^ k).eval (α i) = 0 := by
    intro P hP h hh
    let σ : F ≃+* F := FiniteField.qFrobeniusEquiv F q hq
    let g : F[X] := P.comp (C r⁻¹ * X + C (-r⁻¹ * c))
    let f : F[X] := g.map (σ : F →+* F)
    have hf_lt : f ∈ Polynomial.degreeLT F (k - 1) :=
      map_qFrobeniusEquiv_mem_degreeLT hq (comp_affine_mem_degreeLT hP r⁻¹ (-r⁻¹ * c))
    have hf_coeff : f.coeff (k - 1) = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt (Polynomial.mem_degreeLT.mp hf_lt)
    have hfq : ∀ i : ι, (f.eval (α i)) ^ q = P.eval (α i) := fun i ↦ by
      rw [eval_pow_q_eq_eval_map_qFrobeniusEquiv hq f (α i)]
      have hfg : f.map (σ : F →+* F) = g := by
        ext m; simp only [f, Polynomial.coeff_map, RingHom.coe_coe, σ,
          FiniteField.qFrobeniusEquiv_involutive hq _]
      rw [hfg, hαq i]; dsimp only [g]; rw [Polynomial.eval_comp]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      congr 1; field_simp; ring
    have hinner := hermitianInner_gtrsPlus_eq_zero hq hk1 v η hHSD
      (Polynomial.degreeLT_mono (Nat.sub_le k 1) hf_lt) hh
    simp_rw [hf_coeff, mul_zero, map_zero, zero_mul, add_zero, hfq] at hinner; exact hinner
  have hlow_pow : ∀ m ≤ 2 * k - 4, ∑ i : ι, d i * (α i) ^ m = 0 := fun m hm ↦ by
    let a : ℕ := min m (k - 2); let b : ℕ := m - a
    have hXb_lt := hdegX b (k - 1) (by omega)
    have hXb_coeff : (X ^ b : F[X]).coeff (k - 1) = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt (Polynomial.mem_degreeLT.mp hXb_lt)
    have hres := hpair (X ^ a) (hdegX a (k - 1) (by omega))
      (X ^ b) (Polynomial.degreeLT_mono (Nat.sub_le k 1) hXb_lt)
    simp only [hXb_coeff, mul_zero, map_zero, zero_mul, add_zero, Polynomial.eval_X_pow] at hres
    refine Eq.trans ?_ hres
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_assoc, ← pow_add, show a + b = m by omega]
  have hstep : ∀ j < k - 1,
      ∑ i : ι, d i * (α i) ^ (j + (k - 1)) + (η : F) * ∑ i : ι, d i * (α i) ^ (j + k) = 0 :=
    fun j hj ↦ by
      have hres :=
        hpair (X ^ j) (hdegX j (k - 1) hj) (X ^ (k - 1)) (hdegX (k - 1) k (by omega))
      simp only [Polynomial.coeff_X_pow_self, mul_one, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X_pow] at hres
      rw [← hres, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_add, pow_add]; ring
  have hpow_2k3 : ∑ i : ι, d i * (α i) ^ (2 * k - 3) = 0 := by
    have hs1 := hstep (k - 3) (by omega)
    rw [show k - 3 + (k - 1) = 2 * k - 4 by omega, show k - 3 + k = 2 * k - 3 by omega,
      hlow_pow (2 * k - 4) le_rfl, zero_add] at hs1
    exact (mul_eq_zero.mp hs1).resolve_left η.ne_zero
  have hpow_2k2 : ∑ i : ι, d i * (α i) ^ (2 * k - 2) = 0 := by
    have hs2 := hstep (k - 2) (by omega)
    rw [show k - 2 + (k - 1) = 2 * k - 3 by omega, show k - 2 + k = 2 * k - 2 by omega,
      hpow_2k3, zero_add] at hs2
    exact (mul_eq_zero.mp hs2).resolve_left η.ne_zero
  have hpow_lt : ∀ m < 2 * k - 1, ∑ i : ι, d i * (α i) ^ m = 0 := fun m hm ↦ by
    rcases (by omega : m ≤ 2 * k - 4 ∨ m = 2 * k - 3 ∨ m = 2 * k - 2) with hm4 | rfl | rfl
    exacts [hlow_pow m hm4, hpow_2k3, hpow_2k2]
  have hd_dual : d ∈ (reedSolomonCode α (Fintype.card ι - 1)).euclideanDual := by
    rw [Submodule.mem_euclideanDual]; intro x hx; rw [mem_reedSolomonCode] at hx
    obtain ⟨p, hp, hpx⟩ := hx
    by_cases hp0 : p = 0
    · have hx0 : x = 0 := funext fun i ↦ (hpx i).symm.trans (by simp [hp0])
      simp [hx0]
    · have hlt := (Polynomial.natDegree_lt_iff_degree_lt hp0).mpr (Polynomial.mem_degreeLT.mp hp)
      have hp_nat : p.natDegree < 2 * k - 1 := by omega
      have heval : ∀ i : ι, x i = ∑ m ∈ Finset.range (2 * k - 1), p.coeff m * (α i) ^ m :=
        fun i ↦ by rw [← hpx i, Polynomial.eval_eq_sum_range' hp_nat]
      simp_rw [dotProduct, heval, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hterm : (∑ i : ι, p.coeff m * (α i) ^ m * d i) =
          p.coeff m * ∑ i : ι, d i * (α i) ^ m := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hterm, hpow_lt m (Finset.mem_range.mp hm), mul_zero]
  rw [euclideanDual_reedSolomonCode hα (Nat.sub_le (Fintype.card ι) 1),
    show Fintype.card ι - (Fintype.card ι - 1) = 1 by omega, mem_grsCode] at hd_dual
  obtain ⟨g, hg, hgd⟩ := hd_dual
  rw [eq_C_of_mem_degreeLT_one hg] at hgd
  let lam : F := g.coeff 0
  have hdv : ∀ i : ι, d i = lam * (grsNodalUnit hα i : F) := fun i ↦ by
    simpa [lam, mul_comm] using (hgd i).symm
  have _ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hlam : lam ≠ 0 := fun h ↦
    hd0 (Classical.arbitrary ι) (by rw [hdv (Classical.arbitrary ι), h, zero_mul])
  have hηeq := twisted_eq_zero_of_isHermitianSelfDual hq hk1 hcard hα v lam hlam hdv r c hr
    hαq η hHSD
  rw [hkc, hsum, zero_mul, add_zero, zero_mul, zero_add] at hηeq
  have hηq_eq : (η : F) ^ q = (η : F) ^ (q - 1) * (η : F) := by
    rw [← pow_succ, Nat.sub_add_cancel (FiniteField.one_lt_of_natCard_eq_sq hq).le]
  have hmul_η := congrArg (· * (η : F)) hηeq
  simp only [add_mul, one_mul, zero_mul, mul_assoc, ← hηq_eq] at hmul_η
  rw [mul_comm r ((η : F) ^ q), hηq_r] at hmul_η
  exact mul_ne_zero htwo η.ne_zero (by linear_combination hmul_η)

private lemma isMDS_of_isHermitianSelfDual_sum_eq_zero_general {F ι : Type*} [Field F]
    [DecidableEq F] [Finite F] [Fintype ι] {q : ℕ} (hq : Nat.card F = q ^ 2) {k : ℕ}
    (hk1 : 1 ≤ k) (hcard : Fintype.card ι = 2 * k) (htwo : (2 : F) ≠ 0)
    {α : ι → F} (hα : Function.Injective α) (hsum : ∑ i : ι, α i = 0)
    (v : ι → Fˣ) (r c : F) (hr : r ≠ 0) (hkc : (k : F) * c = 0)
    (hαq : ∀ i : ι, (α i) ^ q = r * α i + c) (γ : F) (hγq : γ ^ q = r * γ)
    (hS_coset : ∀ s : Finset ι, s.card = k → ∃ X_s : F, X_s ^ q = X_s ∧ ∑ i ∈ s, α i = γ * X_s)
    (η : Fˣ) (hHSD : Submodule.IsHermitianSelfDual q hq (gtrsPlusCode α v k η)) :
    IsMDS (gtrsPlusCode α v k η) := by
  by_contra hnot
  have hk : k < Fintype.card ι := by omega
  rw [isMDS_gtrsPlusCode_iff hα v hk1 hk η] at hnot; push Not at hnot
  obtain ⟨s, hs, hS⟩ := hnot
  obtain ⟨X_s, hX_fix, hS_eq⟩ := hS_coset s hs
  have hmul : (η : F) * (γ * X_s) = -1 := hS_eq ▸ hS
  have hne0 : γ * X_s ≠ 0 := right_ne_zero_of_mul (by rw [hmul]; exact neg_ne_zero.mpr one_ne_zero)
  have hpow : ((η : F) ^ q * r) * (γ * X_s) = (η : F) * (γ * X_s) := by
    calc ((η : F) ^ q * r) * (γ * X_s)
        = (η : F) ^ q * γ ^ q * X_s ^ q := by rw [hγq, hX_fix]; ring
      _ = ((η : F) * (γ * X_s)) ^ q := by ring
      _ = -1 := by rw [hmul, neg_one_pow_q_of_natCard_eq_sq hq]
      _ = (η : F) * (γ * X_s) := hmul.symm
  have hηq_r : (η : F) ^ q * r = (η : F) := mul_right_cancel₀ hne0 hpow
  rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | hk3
  · exact not_isMDS_contradiction_k_eq_one hq hcard htwo hsum v η hHSD hs hS
  · exact not_isMDS_contradiction_k_eq_two
      hq hcard htwo hα hsum v r c hr hkc hαq η hHSD hs hS hηq_r
  · exact not_isMDS_contradiction_three_le_k
      hq hk3 hcard htwo hα hsum v r c hr hkc hαq η hHSD hηq_r

/-- **Corollary 7** (`arXiv:2202.11457v1`, `affineCoset` version): for any `v : ι → Fˣ`, if
`α : ι → F` lies in `affineCoset q a_l β` with `∑ i, α i = 0` and `(2 : F) ≠ 0`, then any `η : Fˣ`
making `gtrsPlusCode α v k η` Hermitian self-dual produces an MDS code. -/
theorem isMDS_of_isHermitianSelfDual_sum_eq_zero_affineCoset
    {F ι : Type*} [Field F] [DecidableEq F] [Finite F] [Fintype ι]
    {q : ℕ} (hq : Nat.card F = q ^ 2) {k : ℕ} (hk1 : 1 ≤ k)
    (hcard : Fintype.card ι = 2 * k) (htwo : (2 : F) ≠ 0)
    {a_l β : F} (ha_l : a_l ^ q = a_l) (hβ : β ^ q ≠ β)
    {α : ι → F} (hα : Function.Injective α)
    (hα_mem : ∀ i : ι, α i ∈ affineCoset q a_l β)
    (hsum : ∑ i : ι, α i = 0)
    (v : ι → Fˣ) (η : Fˣ)
    (hHSD : Submodule.IsHermitianSelfDual q hq (gtrsPlusCode α v k η)) :
    IsMDS (gtrsPlusCode α v k η) := by
  choose x hx_fix hα_eq using fun i ↦ (mem_affineCoset.mp (hα_mem i))
  have hka_l := affineCoset_ka_l_eq_zero hq hcard htwo ha_l hβ hx_fix hα_eq hsum
  refine isMDS_of_isHermitianSelfDual_sum_eq_zero_general hq hk1 hcard htwo hα hsum v
    1 ((β ^ q - β) * a_l) one_ne_zero (by linear_combination (β ^ q - β) * hka_l)
    (affineCoset_hαq hq ha_l hx_fix hα_eq) 1 (by simp) (fun s hs ↦ ?_) η hHSD
  refine ⟨∑ i ∈ s, x i, sum_pow_q_eq hq s x hx_fix, ?_⟩
  rw [sum_affineCoset_decomp hα_eq s, hs, hka_l, zero_mul, zero_add, one_mul]

/-- **Corollary 7** (`arXiv:2202.11457v1`, `scaledAffineCoset` version): for any `v : ι → Fˣ`, if
`α : ι → F` lies in `scaledAffineCoset q a_l β` with `∑ i, α i = 0` and `(2 : F) ≠ 0`, then any
`η : Fˣ` making `gtrsPlusCode α v k η` Hermitian self-dual produces an MDS code. -/
theorem isMDS_of_isHermitianSelfDual_sum_eq_zero_scaledAffineCoset
    {F ι : Type*} [Field F] [DecidableEq F] [Finite F] [Fintype ι]
    {q : ℕ} (hq : Nat.card F = q ^ 2) {k : ℕ} (hk1 : 1 ≤ k)
    (hcard : Fintype.card ι = 2 * k) (htwo : (2 : F) ≠ 0)
    {a_l β : F} (ha_l : a_l ^ q = a_l) (hβ : β ^ q ≠ β)
    {α : ι → F} (hα : Function.Injective α)
    (hα_mem : ∀ i : ι, α i ∈ scaledAffineCoset q a_l β)
    (hsum : ∑ i : ι, α i = 0)
    (v : ι → Fˣ) (η : Fˣ)
    (hHSD : Submodule.IsHermitianSelfDual q hq (gtrsPlusCode α v k η)) :
    IsMDS (gtrsPlusCode α v k η) := by
  have hq1 : 1 < q := FiniteField.one_lt_of_natCard_eq_sq hq
  have hβ0 : β ≠ 0 := by rintro rfl; rw [zero_pow (Nat.ne_zero_of_lt hq1)] at hβ; exact hβ rfl
  choose x hx_fix hα_eq using fun i ↦ (mem_scaledAffineCoset.mp (hα_mem i))
  have hka_l := scaledAffineCoset_ka_l_eq_zero hq hcard htwo ha_l hβ hx_fix hα_eq hsum
  refine isMDS_of_isHermitianSelfDual_sum_eq_zero_general hq hk1 hcard htwo hα hsum v
    (β ^ (q - 1)) ((1 - β ^ (q - 1)) * a_l) (pow_ne_zero (q - 1) hβ0)
    (by linear_combination (1 - β ^ (q - 1)) * hka_l)
    (scaledAffineCoset_hαq hq hq1 ha_l hx_fix hα_eq)
    β (pow_q_of_pow_pred_eq hq1 rfl) (fun s hs ↦ ?_) η hHSD
  refine ⟨∑ i ∈ s, x i, sum_pow_q_eq hq s x hx_fix, ?_⟩
  rw [sum_scaledAffineCoset_decomp hα_eq s, hs, hka_l, zero_add]

end Corollary7

/-! ### Corollary 8: Positive MDS criterion and sharp NMDS/MDS characterization -/

section Corollary8

private lemma isMDS_of_add_mul_two_ne_zero_general {F ι : Type*} [Field F] [DecidableEq F]
    [Finite F] [Fintype ι] {q : ℕ} (hq : Nat.card F = q ^ 2) {k : ℕ} (hk1 : 1 ≤ k)
    (hcard : Fintype.card ι = 2 * k) {α : ι → F} (hα : Function.Injective α)
    (v : ι → Fˣ) (η : Fˣ) {b C₀ : F} (hb0 : b ≠ 0)
    (hηeq : C₀ * (η : F) ^ q + b * (η : F) ^ (q - 1) + 1 = 0)
    (hdiff : ∀ s : Finset ι, s.card = k →
      (∑ i ∈ s, α i) ^ q - b * ∑ i ∈ s, α i = C₀ - (∑ i : ι, α i) * b)
    (hadd2 : (∑ i : ι, α i) * (η : F) + 2 ≠ 0) :
    IsMDS (gtrsPlusCode α v k η) := by
  have hq1 : 1 < q := FiniteField.one_lt_of_natCard_eq_sq hq
  have hneg1 : (-1 : F) ^ q = -1 := neg_one_pow_q_of_natCard_eq_sq hq
  rw [isMDS_gtrsPlusCode_iff hα v hk1 (by omega) η]
  intro s hs hS
  exact hadd2 (two_mul_sum_eq_of_twisted_eq_zero hq1.le hneg1 hb0 hηeq hS (hdiff s hs)).2

/-- **Corollary 8** (`arXiv:2202.11457v1`, positive `"Otherwise"` part for `affineCoset`): for `η`
solving Theorem 5's equation `((k : F) * (β ^ q - β) * a_l + a) * η ^ q + η ^ (q - 1) + 1 = 0`
with `a * η + 2 ≠ 0` (where `a = ∑ i, α i`), `gtrsPlusCode α v k η` is MDS. -/
theorem isMDS_of_add_mul_two_ne_zero_affineCoset
    {F ι : Type*} [Field F] [DecidableEq F] [Finite F] [Fintype ι]
    {q : ℕ} (hq : Nat.card F = q ^ 2) {k : ℕ} (hk1 : 1 ≤ k)
    (hcard : Fintype.card ι = 2 * k)
    {a_l β : F} (ha_l : a_l ^ q = a_l)
    {α : ι → F} (hα : Function.Injective α)
    (hα_mem : ∀ i : ι, α i ∈ affineCoset q a_l β)
    (v : ι → Fˣ) (η : Fˣ)
    (hηeq : ((k : F) * (β ^ q - β) * a_l + ∑ i : ι, α i) * (η : F) ^ q +
      (η : F) ^ (q - 1) + 1 = 0)
    (hadd2 : (∑ i : ι, α i) * (η : F) + 2 ≠ 0) :
    IsMDS (gtrsPlusCode α v k η) := by
  choose x hx_fix hα_eq using fun i ↦ (mem_affineCoset.mp (hα_mem i))
  refine isMDS_of_add_mul_two_ne_zero_general hq hk1 hcard hα v η one_ne_zero
    (by simpa only [one_mul] using hηeq) (fun s hs ↦ ?_) hadd2
  have hS_decomp := sum_affineCoset_decomp hα_eq s
  have hSq := sum_affineCoset_pow_q hq ha_l hx_fix hα_eq s
  rw [hs] at hS_decomp hSq; linear_combination hSq - hS_decomp

/-- **Corollary 8** (`arXiv:2202.11457v1`, positive `"Otherwise"` part for `scaledAffineCoset`):
for `η` solving Theorem 6's equation
`((k : F) * (1 - β ^ (q - 1)) * a_l + a * β ^ (q - 1)) * η ^ q + β ^ (q - 1) * η ^ (q - 1) + 1 = 0`
with `a * η + 2 ≠ 0` (where `a = ∑ i, α i` and `β ^ q ≠ β`), `gtrsPlusCode α v k η` is MDS. -/
theorem isMDS_of_add_mul_two_ne_zero_scaledAffineCoset
    {F ι : Type*} [Field F] [DecidableEq F] [Finite F] [Fintype ι]
    {q : ℕ} (hq : Nat.card F = q ^ 2) {k : ℕ} (hk1 : 1 ≤ k)
    (hcard : Fintype.card ι = 2 * k)
    {a_l β : F} (ha_l : a_l ^ q = a_l) (hβ : β ^ q ≠ β)
    {α : ι → F} (hα : Function.Injective α)
    (hα_mem : ∀ i : ι, α i ∈ scaledAffineCoset q a_l β)
    (v : ι → Fˣ) (η : Fˣ)
    (hηeq : ((k : F) * (1 - β ^ (q - 1)) * a_l + (∑ i : ι, α i) * β ^ (q - 1)) * (η : F) ^ q +
      β ^ (q - 1) * (η : F) ^ (q - 1) + 1 = 0)
    (hadd2 : (∑ i : ι, α i) * (η : F) + 2 ≠ 0) :
    IsMDS (gtrsPlusCode α v k η) := by
  have hq1 : 1 < q := FiniteField.one_lt_of_natCard_eq_sq hq
  have hβ0 : β ≠ 0 := by rintro rfl; rw [zero_pow (Nat.ne_zero_of_lt hq1)] at hβ; exact hβ rfl
  choose x hx_fix hα_eq using fun i ↦ (mem_scaledAffineCoset.mp (hα_mem i))
  refine isMDS_of_add_mul_two_ne_zero_general hq hk1 hcard hα v η (pow_ne_zero (q - 1) hβ0)
    hηeq (fun s hs ↦ ?_) hadd2
  have hS_decomp := sum_scaledAffineCoset_decomp hα_eq s
  have hSq := sum_scaledAffineCoset_pow_q hq ha_l hx_fix hα_eq s
  have hβq : β ^ q = β ^ (q - 1) * β := pow_q_of_pow_pred_eq hq1 rfl
  rw [hs] at hS_decomp hSq; rw [hβq] at hSq; linear_combination hSq - β ^ (q - 1) * hS_decomp

/-- **Corollary 8** (`arXiv:2202.11457v1`, positive `"Otherwise"` part for `affineCoset` directly
from Hermitian self-duality): under Theorem 5's weight relation `v_i ^ (q + 1) = u_i`, if
`gtrsPlusCode α v k η` is Hermitian self-dual and `a * η + 2 ≠ 0`, then `gtrsPlusCode α v k η`
is MDS. -/
theorem isMDS_of_isHermitianSelfDual_add_mul_two_ne_zero_affineCoset
    {F ι : Type*} [Field F] [DecidableEq F] [Finite F] [Fintype ι]
    {q : ℕ} (hq : Nat.card F = q ^ 2) {k : ℕ} (hk1 : 1 ≤ k)
    (hcard : Fintype.card ι = 2 * k)
    {a_l β : F} (ha_l : a_l ^ q = a_l)
    {α : ι → F} (hα : Function.Injective α)
    (hα_mem : ∀ i : ι, α i ∈ affineCoset q a_l β)
    (v : ι → Fˣ) (hv : ∀ i : ι, (v i : F) ^ (q + 1) = (grsNodalUnit hα i : F))
    (η : Fˣ) (hHSD : Submodule.IsHermitianSelfDual q hq (gtrsPlusCode α v k η))
    (hadd2 : (∑ i : ι, α i) * (η : F) + 2 ≠ 0) :
    IsMDS (gtrsPlusCode α v k η) := by
  choose x hx_fix hα_eq using fun i ↦ (mem_affineCoset.mp (hα_mem i))
  have hηeq := twisted_eq_zero_of_isHermitianSelfDual hq hk1 hcard hα v 1 one_ne_zero
    (fun i ↦ by simpa using hv i) 1 ((β ^ q - β) * a_l) one_ne_zero
    (affineCoset_hαq hq ha_l hx_fix hα_eq) η hHSD
  exact isMDS_of_add_mul_two_ne_zero_affineCoset hq hk1 hcard ha_l hα hα_mem v η
    (by simpa [mul_assoc] using hηeq) hadd2

/-- **Corollary 8** (`arXiv:2202.11457v1`, positive `"Otherwise"` part for `scaledAffineCoset`
directly from Hermitian self-duality): under Theorem 6's weight relation
`v_i ^ (q + 1) = β ^ (n - 1) * u_i`, if `gtrsPlusCode α v k η` is Hermitian self-dual and
`a * η + 2 ≠ 0`, then `gtrsPlusCode α v k η` is MDS. -/
theorem isMDS_of_isHermitianSelfDual_add_mul_two_ne_zero_scaledAffineCoset
    {F ι : Type*} [Field F] [DecidableEq F] [Finite F] [Fintype ι]
    {q : ℕ} (hq : Nat.card F = q ^ 2) {k : ℕ} (hk1 : 1 ≤ k)
    (hcard : Fintype.card ι = 2 * k)
    {a_l β : F} (ha_l : a_l ^ q = a_l) (hβ : β ^ q ≠ β)
    {α : ι → F} (hα : Function.Injective α)
    (hα_mem : ∀ i : ι, α i ∈ scaledAffineCoset q a_l β)
    (v : ι → Fˣ) (hv : ∀ i : ι, (v i : F) ^ (q + 1) = β ^ (2 * k - 1) * (grsNodalUnit hα i : F))
    (η : Fˣ) (hHSD : Submodule.IsHermitianSelfDual q hq (gtrsPlusCode α v k η))
    (hadd2 : (∑ i : ι, α i) * (η : F) + 2 ≠ 0) :
    IsMDS (gtrsPlusCode α v k η) := by
  have hq1 : 1 < q := FiniteField.one_lt_of_natCard_eq_sq hq
  have hβ0 : β ≠ 0 := by rintro rfl; rw [zero_pow (Nat.ne_zero_of_lt hq1)] at hβ; exact hβ rfl
  choose x hx_fix hα_eq using fun i ↦ (mem_scaledAffineCoset.mp (hα_mem i))
  have hηeq := twisted_eq_zero_of_isHermitianSelfDual hq hk1 hcard hα v (β ^ (2 * k - 1))
    (pow_ne_zero _ hβ0) hv (β ^ (q - 1)) ((1 - β ^ (q - 1)) * a_l) (pow_ne_zero (q - 1) hβ0)
    (scaledAffineCoset_hαq hq hq1 ha_l hx_fix hα_eq) η hHSD
  exact isMDS_of_add_mul_two_ne_zero_scaledAffineCoset hq hk1 hcard ha_l hβ hα hα_mem v η
    (by simpa [mul_assoc] using hηeq) hadd2

/-- **Corollary 8** (`arXiv:2202.11457v1`, sharp NMDS repair when `a * η + 2 = 0`): for any
`η : Fˣ` with `a * η + 2 = 0` and `(2 : F) ≠ 0`, `gtrsPlusCode α v k η` is Near-MDS if and
only if there exists a `k`-element subset `s : Finset ι` with `2 * ∑ i ∈ s, α i = a` (refuting the
paper's unconditional `a * η + 2 = 0 → NMDS` claim when no `k`-subset sums to `a / 2`). -/
theorem isNMDS_iff_exists_two_mul_sum_eq_of_add_mul_two_eq_zero
    {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k < Fintype.card ι) (η : Fˣ) {a : F}
    (htwo : (2 : F) ≠ 0) (hadd : a * (η : F) + 2 = 0) :
    IsNMDS (gtrsPlusCode α v k η) ↔
      ∃ s : Finset ι, s.card = k ∧ 2 * ∑ i ∈ s, α i = a := by
  rw [isNMDS_gtrsPlusCode_iff hα v hk1 hk η]
  refine exists_congr fun s ↦ and_congr_right fun _ ↦ ?_
  set S : F := ∑ i ∈ s, α i
  exact ⟨fun hS ↦ by linear_combination S * hadd - a * hS,
    fun h2S ↦ mul_left_cancel₀ htwo (by linear_combination (η : F) * h2S + hadd)⟩

/-- Companion MDS characterization when `a * η + 2 = 0`: under `a * η + 2 = 0` and `(2 : F) ≠ 0`,
`gtrsPlusCode α v k η` is MDS if and only if no `k`-element subset `s : Finset ι` satisfies
`2 * ∑ i ∈ s, α i = a`. -/
theorem isMDS_iff_forall_two_mul_sum_ne_of_add_mul_two_eq_zero
    {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k < Fintype.card ι) (η : Fˣ) {a : F}
    (htwo : (2 : F) ≠ 0) (hadd : a * (η : F) + 2 = 0) :
    IsMDS (gtrsPlusCode α v k η) ↔
      ∀ s : Finset ι, s.card = k → 2 * ∑ i ∈ s, α i ≠ a := by
  rw [← not_iff_not, ← isNMDS_gtrsPlusCode_iff_not_isMDS hα v hk1 hk η,
    isNMDS_iff_exists_two_mul_sum_eq_of_add_mul_two_eq_zero hα v hk1 hk η htwo hadd]
  push Not; rfl

end Corollary8

end

end Papers.arxiv_2202_11457
