module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. R. Filimoshina, D. S. Shirokov, "On
   generalization of Lipschitz groups and spin groups", arXiv:2205.06045,
   https://arxiv.org/abs/2205.06045, DOI: https://doi.org/10.1002/mma.8530. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_06045.Defs
public import TauCeti.LinearAlgebra.CliffordAlgebra.Lipschitz.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.RealForm.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic

import TauCeti.LinearAlgebra.CliffordAlgebra.Center
import TauCeti.LinearAlgebra.CliffordAlgebra.CentralSimple.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
import TauCeti.LinearAlgebra.CliffordAlgebra.Lipschitz.Action
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthogonalBasis
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalBasis

/-!
# Reflection Formula, Representation Kernels, and Parity-Type Stabilizer Groups

This module proves the twisted adjoint reflection formula on vectors, the bilinear form on standard
generators, the kernels of `ad` and `twistedAd`, the parity/norm subgroup inclusions, the full
characterization of `Γ^0`, `Γ^n`, `Γ̌^0`, `Γ̌^n`, `Γ^{0n}`, `Γ̌^{0n}`, `Γ^{(0)}`, `Γ^{(1)}`,
`Γ̌^{(0)}`, and `Γ̌^{(1)}`, and the odd-product and quaternion-norm lemmas.

## Source correspondence

Corresponds to Section 1 (`L154–203`), Section 2 (`\label{sectionP*}`, Lemmas 2.1–2.3 and
Theorem 2.4, `L232–456`), and Section 3 (Lemma 3.1 and `(\ref{nfunc})`, `L480–520`) in
`wileyNJD-Doc.tex`.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2205_06045
open CliffordAlgebra Module TauCeti

section ReflectionAndInclusions
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Twisted conjugation by `unitι Q s` acts on vectors `ι Q v` by `QuadraticMap.reflection Q s`. -/
theorem twistedAd_unitι_ι_eq_reflection {Q : QuadraticForm R M} (s v : M) [Invertible (Q s)] :
    twistedAd Q (unitι Q s) (ι Q v) = ι Q (QuadraticMap.reflection Q s v) := by
  rw [twistedAd_apply, coe_unitι, involute_ι, neg_mul, neg_mul, ← coe_unitι (Q := Q) s,
    unitι_mul_ι_mul_inv_eq_neg_ι_reflection, neg_neg]

/-- Explicit reflection formula for `twistedAd Q (unitι Q s) (ι Q v)` via `Q.associated`. -/
theorem twistedAd_unitι_ι [Invertible (2 : R)] {Q : QuadraticForm R M} (s v : M)
    [Invertible (Q s)] : twistedAd Q (unitι Q s) (ι Q v) =
      ι Q v - (2 * QuadraticMap.associated Q v s * ⅟(Q s)) • ι Q s := by
  rw [twistedAd_unitι_ι_eq_reflection, QuadraticMap.reflection_apply, map_sub, map_smul, mul_comm]
  congr 3
  rw [QuadraticMap.polar, ← QuadraticMap.associated_eq_self_apply R Q (s + v),
    ← QuadraticMap.associated_eq_self_apply R Q s, ← QuadraticMap.associated_eq_self_apply R Q v]
  simp only [map_add, LinearMap.add_apply, QuadraticMap.associated_isSymm R Q s v]; ring

/-- On standard generators `e_i`, `QuadraticMap.associated` of `realCliffordForm p q` is `η`. -/
theorem associated_realCliffordForm_single (p q : ℕ) (i j : Fin (p + q)) :
    QuadraticMap.associated (realCliffordForm p q) (Pi.single i 1) (Pi.single j 1) =
      if i = j then realCliffordWeight p q i else 0 := by
  split_ifs with hij
  · subst hij; simp [QuadraticMap.associated_eq_self_apply]
  · exact QuadraticMap.associated_isOrtho.mpr (isOrtho_realCliffordForm_single hij 1 1)

/-- On standard generators `e_i`, `QuadraticMap.associated` of `complexCliffordForm n` is `δ`. -/
theorem associated_complexCliffordForm_single (n : ℕ) (i j : Fin n) :
    QuadraticMap.associated (complexCliffordForm n) (Pi.single i 1) (Pi.single j 1) =
      if i = j then 1 else 0 := by
  split_ifs with hij
  · subst hij; simp [QuadraticMap.associated_eq_self_apply]
  · exact QuadraticMap.associated_isOrtho.mpr (isOrtho_complexCliffordForm_single hij 1 1)

/-- The kernel of the adjoint representation `ad Q` is `centerUnits Q`. -/
theorem ker_ad_eq_centerUnits (Q : QuadraticForm R M) :
    {T : (CliffordAlgebra Q)ˣ | ∀ U, ad Q T U = U} = (centerUnits Q : Set _) := by
  ext T; simp only [Set.mem_ofPred_eq, SetLike.mem_coe, mem_centerUnits_iff,
    Subalgebra.mem_center_iff, ad_apply]
  refine ⟨fun h U ↦ ?_, fun h U ↦ by rw [← h U, mul_assoc, Units.mul_inv, mul_one]⟩
  calc U * T.val = T.val * U * T⁻¹.val * T.val := by rw [h U]
    _ = T.val * U := by rw [mul_assoc, Units.inv_mul, mul_one]

/-- Inclusion `P^+ ≤ P^±`. -/
theorem pPlus_le_pPlusMinus [Invertible (2 : R)] (Q : QuadraticForm R M) :
    pPlus Q ≤ pPlusMinus Q := fun _ hT ↦ mem_pPlusMinus_iff.mpr (Or.inl (mem_pPlus_iff.mp hT))

/-- Inclusion `P^± ≤ P`. -/
theorem pPlusMinus_le_pGroup [Invertible (2 : R)] (Q : QuadraticForm R M) :
    pPlusMinus Q ≤ pGroup Q := pGroup_def Q ▸ le_sup_right
end ReflectionAndInclusions

section FieldStabilizers
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Inclusion `A_± ≤ A`. -/
theorem aPlusMinus_le_aGroup (Q : QuadraticForm K V) : aPlusMinus Q ≤ aGroup Q := fun _ hT ↦ by
  obtain ⟨r, hr⟩ := Submodule.mem_one.mp (mem_aPlusMinus_iff.mp hT)
  exact mem_aGroup_iff.mpr (hr ▸ Subalgebra.algebraMap_mem _ r)

/-- Inclusion `B_± ≤ B`. -/
theorem bPlusMinus_le_bGroup (Q : QuadraticForm K V) : bPlusMinus Q ≤ bGroup Q := fun _ hT ↦ by
  obtain ⟨r, hr⟩ := Submodule.mem_one.mp (mem_bPlusMinus_iff.mp hT)
  exact mem_bGroup_iff.mpr (hr ▸ Subalgebra.algebraMap_mem _ r)

/-- Inclusion `Q^± ≤ Q`. -/
theorem qPlusMinus_le_qGroup [Invertible (2 : K)] (Q : QuadraticForm K V) :
    qPlusMinus Q ≤ qGroup Q :=
  qPlusMinus_def Q ▸ qGroup_def Q ▸ inf_le_inf (pPlusMinus_le_pGroup Q) (aPlusMinus_le_aGroup Q)

private def involuteUnit {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {Q : QuadraticForm R M} (T : (CliffordAlgebra Q)ˣ) : (CliffordAlgebra Q)ˣ :=
  ⟨involute T.val, involute T⁻¹.val, by rw [← map_mul, Units.mul_inv, map_one],
    by rw [← map_mul, Units.inv_mul, map_one]⟩
private lemma eq_mul_of_mul_val_inv_eq {A : Type*} [Ring A] {a b : A} {T : Aˣ}
    (h : a * T⁻¹.val = b) : a = b * T.val := by rw [← h, mul_assoc, Units.inv_mul, mul_one]
private lemma involute_inv_mul_comm_of_ad_involute {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {Q : QuadraticForm R M} {T : (CliffordAlgebra Q)ˣ} {Y : CliffordAlgebra Q}
    (h : involute T.val * Y * involute T⁻¹.val = T.val * Y * T⁻¹.val) :
    (involute T⁻¹.val * T.val) * Y = Y * (involute T⁻¹.val * T.val) := by
  calc (involute T⁻¹.val * T.val) * Y
      = involute T⁻¹.val * (T.val * Y * T⁻¹.val) * T.val := by simp [mul_assoc]
    _ = (involute T⁻¹.val * involute T.val) * Y * (involute T⁻¹.val * T.val) := by
        rw [← h]; simp only [mul_assoc]
    _ = Y * (involute T⁻¹.val * T.val) := by rw [← map_mul, Units.inv_mul, map_one, one_mul]
private lemma natCast_zmod2_of_even {n : ℕ} (h : Even n) : (n : ZMod 2) = 0 := by
  rw [← ZMod.natCast_mod n 2, Nat.even_iff.mp h, Nat.cast_zero]
private lemma natCast_zmod2_of_odd {n : ℕ} (h : Odd n) : (n : ZMod 2) = 1 := by
  rw [← ZMod.natCast_mod n 2, Nat.odd_iff.mp h, Nat.cast_one]
private lemma isUnit_ι_of_ne_zero {Q : QuadraticForm K V} {v : V} (hv : Q v ≠ 0) :
    IsUnit (ι Q v) := by
  let _ : Invertible (Q v) := invertibleOfNonzero hv
  exact coe_unitι (Q := Q) v ▸ (unitι Q v).isUnit
private lemma involute_basis_mul_ι [Invertible (2 : K)] {I : Type*} [LinearOrder I]
    {Q : QuadraticForm K V} {b : Basis I K V} (hb : (QuadraticMap.associated Q).IsOrthoᵢ b)
    (s : Finset I) (i : I) : involute (basis Q b s) * ι Q (b i) =
      (if i ∈ s then (-1 : K) else 1) • (ι Q (b i) * basis Q b s) := by
  classical rw [involute_basis hb s, Algebra.smul_mul_assoc]; split_ifs with hi
  · rw [basis_mul_ι_of_mem hb hi, smul_smul]; congr 1; have := Finset.card_pos.mpr ⟨i, hi⟩
    rw [← pow_add, show s.card + (s.card - 1) = 2 * (s.card - 1) + 1 by omega,
      pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
  · rw [basis_mul_ι_of_notMem hb hi, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
private lemma basis_mul_bivector [Invertible (2 : K)] {I : Type*} [LinearOrder I]
    {Q : QuadraticForm K V} {b : Basis I K V} (hb : (QuadraticMap.associated Q).IsOrthoᵢ b)
    (s : Finset I) (i j : I) : basis Q b s * (ι Q (b i) * ι Q (b j)) =
      ((if i ∈ s then (-1 : K) else 1) * (if j ∈ s then (-1 : K) else 1)) •
        ((ι Q (b i) * ι Q (b j)) * basis Q b s) := by
  classical
  have hsq : (-1 : K) ^ s.card * (-1 : K) ^ s.card = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have h1 (k : I) : basis Q b s * ι Q (b k) =
      ((-1 : K) ^ s.card * if k ∈ s then (-1 : K) else 1) • (ι Q (b k) * basis Q b s) := by
    have hm := congrArg (((-1 : K) ^ s.card) • ·) (involute_basis_mul_ι hb s k)
    rwa [involute_basis hb s, Algebra.smul_mul_assoc, smul_smul, hsq, one_smul, smul_smul] at hm
  rw [← mul_assoc, h1 i, Algebra.smul_mul_assoc, mul_assoc, h1 j, Algebra.mul_smul_comm, smul_smul]
  simp only [mul_assoc]; congr 1
  linear_combination (if i ∈ s then (-1 : K) else 1) * (if j ∈ s then (-1 : K) else 1) * hsq
private lemma repr_eq_zero_of_linear_basis_eq [Invertible (2 : K)] {I : Type*} [Finite I]
    [LinearOrder I] {Q : QuadraticForm K V} (b : Basis I K V) {u : CliffordAlgebra Q}
    (hu : IsUnit u) (f : CliffordAlgebra Q →ₗ[K] CliffordAlgebra Q) (c : Finset I → K)
    (hf : ∀ s, f (basis Q b s) = c s • (u * basis Q b s)) {X : CliffordAlgebra Q}
    (hX : f X = 0) {t : Finset I} (ht : c t ≠ 0) : (basis Q b).repr X t = 0 := by
  cases nonempty_fintype I
  obtain ⟨u₀, rfl⟩ := hu
  have hsum : f (∑ s, (basis Q b).repr X s • basis Q b s) = 0 := by rwa [(basis Q b).sum_repr X]
  simp_rw [map_sum, map_smul, hf, smul_smul, ← Algebra.mul_smul_comm, ← Finset.mul_sum] at hsum
  exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp (basis Q b).linearIndependent _
    ((Units.mul_right_inj u₀).mp (by simpa using hsum)) t)).resolve_right ht
private lemma mem_gradePair_iff_exists_volume [Invertible (2 : K)] {Q : QuadraticForm K V}
    {n : ℕ} {ω : CliffordAlgebra Q} (hspan : gradeSubmodule Q n = K ∙ ω)
    {x : CliffordAlgebra Q} : x ∈ gradePair Q 0 n ↔ ∃ α β : K, x = algebraMap K _ α + β • ω := by
  rw [mem_gradePair_iff, gradeSubmodule_zero, Submodule.mem_sup, hspan]
  simp only [Submodule.mem_one]
  exact ⟨fun ⟨_, ⟨α, rfl⟩, _, hz, h⟩ ↦ by
    obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.mp hz; exact ⟨α, β, h.symm⟩,
    fun ⟨α, β, h⟩ ↦ ⟨_, ⟨α, rfl⟩, _, Submodule.mem_span_singleton.mpr ⟨β, rfl⟩, h.symm⟩⟩
private lemma forall_mem_span_singleton_iff {Q : QuadraticForm K V}
    {g : CliffordAlgebra Q → CliffordAlgebra Q} (hg : ∀ (c : K) x, g (c • x) = c • g x)
    (ω : CliffordAlgebra Q) : (∀ u ∈ K ∙ ω, g u ∈ K ∙ ω) ↔ g ω ∈ K ∙ ω :=
  ⟨fun h ↦ h ω (Submodule.mem_span_singleton_self ω), fun h _ hu ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu; rw [hg]; exact Submodule.smul_mem _ c h⟩
private lemma unit_mul_mem_span_iff {Q : QuadraticForm K V} (u : (CliffordAlgebra Q)ˣ)
    {x : CliffordAlgebra Q} :
    u.val * x ∈ K ∙ u.val ↔ x ∈ (1 : Submodule K (CliffordAlgebra Q)) := by
  rw [Submodule.mem_span_singleton, Submodule.mem_one]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, (Units.mul_right_inj u).mp ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩⟩
  · change u.val * _ = u.val * _
    rw [← hc, ← Algebra.commutes c u.val, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  · rw [← hc, ← Algebra.commutes c u.val, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
private lemma quad_mul_conj {Q : QuadraticForm K V} {ω : CliffordAlgebra Q} {s : K}
    (hω_sq : ω * ω = algebraMap K _ s) (c d : K) :
    (algebraMap K _ c + d • ω) * (algebraMap K _ c - d • ω) =
      (c ^ 2 - d ^ 2 * s) • (1 : CliffordAlgebra Q) := by
  simp only [Algebra.algebraMap_eq_smul_one, add_mul, mul_sub, smul_mul_assoc,
    Algebra.mul_smul_comm, one_mul, mul_one, smul_smul, hω_sq]; module
private def quadUnit {Q : QuadraticForm K V} {ω : CliffordAlgebra Q} {s : K}
    (hω_sq : ω * ω = algebraMap K _ s) (c d : K) (hd : c ^ 2 - d ^ 2 * s ≠ 0) :
    (CliffordAlgebra Q)ˣ :=
  ⟨algebraMap K _ c + d • ω, (c ^ 2 - d ^ 2 * s)⁻¹ • (algebraMap K _ c - d • ω),
    by rw [Algebra.mul_smul_comm, quad_mul_conj hω_sq, smul_smul, inv_mul_cancel₀ hd, one_smul],
    by rw [Algebra.smul_mul_assoc, show algebraMap K _ c - d • ω = algebraMap K _ c + (-d) • ω by
      rw [neg_smul, sub_eq_add_neg], show algebraMap K _ c + d • ω = algebraMap K _ c - (-d) • ω by
      rw [neg_smul, sub_neg_eq_add], quad_mul_conj hω_sq c (-d), neg_sq, smul_smul,
      inv_mul_cancel₀ hd, one_smul]⟩

section FiniteDim
variable [Invertible (2 : K)] [FiniteDimensional K V] {Q : QuadraticForm K V}

/-- `involute X * ι Q v = ι Q v * X` holds for all vectors `v` iff `X` has grade `0`. -/
theorem mem_gradeSubmodule_zero_of_involute_mul_ι_eq (hQ : Q.Nondegenerate)
    {X : CliffordAlgebra Q} :
    (∀ v : V, involute X * ι Q v = ι Q v * X) ↔ X ∈ gradeSubmodule Q 0 := by
  refine ⟨fun hX ↦ ?_, fun hX v ↦ ?_⟩
  · classical
    obtain ⟨b, hortho, haniso⟩ := hQ.exists_orthogonal_basis
    have hb : (QuadraticMap.associated Q).IsOrthoᵢ b := fun i j hij ↦
      QuadraticMap.associated_isOrtho.mpr (hortho i j hij)
    rw [mem_gradeSubmodule_iff_basis_repr_eq_zero Q b]; intro t ht
    obtain ⟨i, hi⟩ := Finset.card_ne_zero.mp ht
    refine repr_eq_zero_of_linear_basis_eq b (isUnit_ι_of_ne_zero (haniso i))
      (LinearMap.mulRight K (ι Q (b i)) ∘ₗ involute.toLinearMap - LinearMap.mulLeft K (ι Q (b i)))
      (fun s ↦ if i ∈ s then (-2 : K) else 0) (fun s ↦ ?_) (sub_eq_zero.mpr (hX (b i)))
      (by simp [hi, Invertible.ne_zero (2 : K)])
    change involute (basis Q b s) * ι Q (b i) - ι Q (b i) * basis Q b s = _
    rw [involute_basis_mul_ι hb s i]; split_ifs <;> module
  · rw [gradeSubmodule_zero] at hX; obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hX
    rw [AlgHom.commutes, Algebra.commutes]

/-- A unit `T` lies in `scalarUnits Q` iff `twistedAd Q T` fixes every vector `ι Q v`. -/
theorem mem_scalarUnits_iff_forall_twistedAd_ι (hQ : Q.Nondegenerate) {T : (CliffordAlgebra Q)ˣ} :
    T ∈ scalarUnits Q ↔ ∀ v : V, twistedAd Q T (ι Q v) = ι Q v := by
  rw [mem_scalarUnits_iff, ← gradeSubmodule_zero Q,
    ← mem_gradeSubmodule_zero_of_involute_mul_ι_eq hQ]
  exact ⟨fun h v ↦ by rw [twistedAd_apply, h v, mul_assoc, Units.mul_inv, mul_one],
    fun h v ↦ eq_mul_of_mul_val_inv_eq (by simpa [twistedAd_apply] using h v)⟩

/-- The kernel of the twisted adjoint representation `twistedAd Q` is `scalarUnits Q`. -/
theorem ker_twistedAd_eq_scalarUnits (hQ : Q.Nondegenerate) :
    {T : (CliffordAlgebra Q)ˣ | ∀ U, twistedAd Q T U = U} = (scalarUnits Q : Set _) := by
  ext T; simp only [Set.mem_ofPred_eq, SetLike.mem_coe, mem_scalarUnits_iff_forall_twistedAd_ι hQ]
  refine ⟨fun h v ↦ h (ι Q v), fun h U ↦ ?_⟩
  obtain ⟨r, hr⟩ := Submodule.mem_one.mp
    (mem_scalarUnits_iff.mp ((mem_scalarUnits_iff_forall_twistedAd_ι hQ).mpr h))
  rw [twistedAd_apply, ← hr, AlgHom.commutes, Algebra.commutes r U, hr, mul_assoc, Units.mul_inv,
    mul_one]

/-- In even dimension, `centerUnits Q` coincides with `scalarUnits Q`. -/
theorem centerUnits_eq_scalarUnits_of_even (hQ : Q.Nondegenerate) (heven : Even (finrank K V)) :
    centerUnits Q = scalarUnits Q := by
  have hcent : Algebra.IsCentral K (CliffordAlgebra Q) := isCentral_of_even_finrank hQ heven
  ext T; rw [mem_centerUnits_iff, mem_scalarUnits_iff]; refine ⟨fun hT ↦ ?_, fun hT ↦ ?_⟩
  · obtain ⟨r, hr⟩ := Algebra.mem_bot.mp (hcent.out hT); exact Submodule.mem_one.mpr ⟨r, hr⟩
  · obtain ⟨r, hr⟩ := Submodule.mem_one.mp hT; rw [← hr]; exact Subalgebra.algebraMap_mem _ r

/-- In even dimension, `pPlusMinus Q` coincides with `pGroup Q`. -/
theorem pPlusMinus_eq_pGroup_of_even (hQ : Q.Nondegenerate) (heven : Even (finrank K V)) :
    pPlusMinus Q = pGroup Q := by
  rw [pGroup_def, centerUnits_eq_scalarUnits_of_even hQ heven, eq_comm, sup_eq_right]
  exact fun _ h ↦ pPlus_le_pPlusMinus Q (mem_pPlus_iff.mpr
    (one_le_evenOdd_zero Q (mem_scalarUnits_iff.mp h)))
private lemma volume_basis_data (hQ : Q.Nondegenerate) :
    ∃ ω : CliffordAlgebra Q, ω ∈ gradeSubmodule Q (finrank K V) ∧
      gradeSubmodule Q (finrank K V) = K ∙ ω ∧ IsUnit ω ∧
      (∃ s : K, s ≠ 0 ∧ ω * ω = algebraMap K (CliffordAlgebra Q) s) ∧
      (Even (finrank K V) → (∀ X : CliffordAlgebra Q, involute X * ω = ω * X) ∧
        (∀ X : CliffordAlgebra Q, X * ω = ω * involute X)) ∧
      (Odd (finrank K V) → ω ∈ evenOdd Q 1 ∧ ω ∈ Subalgebra.center K (CliffordAlgebra Q)) := by
  obtain ⟨b, hortho, haniso⟩ := hQ.exists_orthogonal_basis
  have hb : (QuadraticMap.associated Q).IsOrthoᵢ b := fun i j hij ↦
    QuadraticMap.associated_isOrtho.mpr (hortho i j hij)
  let ω : CliffordAlgebra Q := basis Q b Finset.univ
  have hω_mem : ω ∈ gradeSubmodule Q (finrank K V) := by
    simpa [ω] using basis_mem_gradeSubmodule Q b Finset.univ
  have hunit : IsUnit ω := isUnit_basis hb Finset.univ fun i _ ↦ (haniso i).isUnit
  have hspan : gradeSubmodule Q (finrank K V) = K ∙ ω := by
    rw [gradeSubmodule_eq_span_basis Q b (finrank K V)]; congr 1; ext y
    simp only [Set.mem_range, Set.mem_singleton_iff]; exact ⟨fun ⟨⟨s, hs⟩, h⟩ ↦ h ▸ congrArg
      (basis Q b) (Finset.eq_univ_of_card s (by simpa using hs)),
      fun h ↦ ⟨⟨Finset.univ, by simp⟩, h.symm⟩⟩
  obtain ⟨s, hsq⟩ : ∃ s : K, ω * ω = algebraMap K (CliffordAlgebra Q) s := ⟨_, by
    rw [show ω = basis Q b Finset.univ from rfl, basis_mul_basis hb, symmDiff_self,
      Finset.bot_eq_empty, basis_empty, Algebra.algebraMap_eq_smul_one]⟩
  refine ⟨ω, hω_mem, hspan, hunit, ⟨s, fun h0 ↦ (hunit.mul hunit).ne_zero
    (by rw [hsq, h0, map_zero]), hsq⟩, fun heven ↦ ?_, fun hodd ↦
    ⟨natCast_zmod2_of_odd hodd ▸ gradeSubmodule_le_evenOdd Q (finrank K V) hω_mem,
      basis_univ_mem_center_of_odd_card hb (by simpa using hodd)⟩⟩
  have hω_ι (v : V) : ω * ι Q v = -(ι Q v * ω) := by
    let g := (LinearMap.mulLeft K ω + LinearMap.mulRight K ω) ∘ₗ ι Q
    refine eq_neg_of_add_eq_zero_left (LinearMap.congr_fun (f := g) (g := 0) (b.ext fun i ↦ ?_) v)
    change ω * ι Q (b i) + ι Q (b i) * ω = 0
    have hcard : Odd ((Finset.univ : Finset (Fin (finrank K V))).card - 1) := by
      rw [Finset.card_fin]; obtain ⟨k, hk⟩ := heven; have := i.isLt
      cases k with | zero => omega | succ k => exact ⟨k, by omega⟩
    rw [basis_mul_ι_of_mem hb (Finset.mem_univ i), hcard.neg_one_pow, neg_one_smul, neg_add_cancel]
  have hinv_ω (X : CliffordAlgebra Q) : involute X * ω = ω * X := by
    induction X using CliffordAlgebra.induction with
    | algebraMap r => rw [AlgHom.commutes, Algebra.commutes]
    | ι v => rw [involute_ι, neg_mul, hω_ι v]
    | mul x z hx hz => rw [map_mul, mul_assoc, hz, ← mul_assoc, hx, mul_assoc]
    | add x z hx hz => rw [map_add, add_mul, mul_add, hx, hz]
  exact ⟨hinv_ω, fun X ↦ by simpa [involute_involute] using hinv_ω (involute X)⟩

/-- The stabilizer `Γ̌(C^0)` of scalars under `twistedAd` equals `pPlusMinus Q`. -/
theorem gammaCheck_gradeSubmodule_zero (Q : QuadraticForm K V) :
    gammaCheck Q (gradeSubmodule Q 0) = pPlusMinus Q := by
  ext T; rw [mem_gammaCheck_iff, gradeSubmodule_zero, mem_pPlusMinus_iff_involute]
  refine ⟨fun hT ↦ ?_, fun hT u hu ↦ ?_⟩
  · obtain ⟨α, hα⟩ := Submodule.mem_one.mp (hT 1 (Submodule.mem_one.mpr ⟨1, map_one _⟩))
    have hinvT : involute T.val = α • T.val := by
      rw [twistedAd_apply, mul_one] at hα
      rw [eq_mul_of_mul_val_inv_eq hα.symm, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    have hsq : (1 - α * α) • T.val = 0 := by
      have h2 := congrArg involute hinvT; rw [involute_involute, map_smul, hinvT, smul_smul] at h2
      linear_combination (norm := module) h2
    rcases smul_eq_zero.mp hsq with h1 | h0
    · exact (mul_self_eq_one_iff.mp (sub_eq_zero.mp h1).symm).imp
        (fun h ↦ by simpa [h] using hinvT) (fun h ↦ by simpa [h] using hinvT)
    · exact Or.inl (by simp [h0])
  · obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hu; rcases hT with hpos | hneg
    · rw [twistedAd_apply, hpos, ← Algebra.commutes r, mul_assoc, Units.mul_inv, mul_one]
      exact Submodule.mem_one.mpr ⟨r, rfl⟩
    · rw [twistedAd_apply, hneg, neg_mul, neg_mul, ← Algebra.commutes r, mul_assoc, Units.mul_inv,
        mul_one, ← map_neg]; exact Submodule.mem_one.mpr ⟨-r, rfl⟩
private lemma mem_pPlusMinus_iff_involute_mul_inv {T : (CliffordAlgebra Q)ˣ} :
    T ∈ pPlusMinus Q ↔ involute T.val * T⁻¹.val ∈ (1 : Submodule K (CliffordAlgebra Q)) := by
  rw [← gammaCheck_gradeSubmodule_zero Q, mem_gammaCheck_iff, gradeSubmodule_zero]
  refine ⟨fun hT ↦ by simpa [twistedAd_apply] using hT 1 (Submodule.mem_one.mpr ⟨1, map_one _⟩),
    fun h u hu ↦ ?_⟩
  obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hu; obtain ⟨c, hc⟩ := Submodule.mem_one.mp h
  rw [twistedAd_apply, ← Algebra.commutes r, mul_assoc, ← hc, ← map_mul]
  exact Submodule.mem_one.mpr ⟨r * c, rfl⟩

/-- In odd dimension, `Γ̌(C^n) = pPlusMinus Q`. -/
theorem gammaCheck_gradeSubmodule_top_of_odd (hQ : Q.Nondegenerate) (hodd : Odd (finrank K V)) :
    gammaCheck Q (gradeSubmodule Q (finrank K V)) = pPlusMinus Q := by
  obtain ⟨ω, _, hspan, ⟨ω_u, rfl⟩, _, _, hod⟩ := volume_basis_data hQ
  obtain ⟨_, hω_c⟩ := hod hodd; ext T
  rw [mem_gammaCheck_iff, hspan, forall_mem_span_singleton_iff (map_smul (twistedAd Q T)) ω_u.val,
    twistedAd_apply, Subalgebra.mem_center_iff.mp hω_c, mul_assoc, unit_mul_mem_span_iff ω_u,
    mem_pPlusMinus_iff_involute_mul_inv]

/-- In even dimension, `Γ̌(C^n) = ⊤`. -/
theorem gammaCheck_gradeSubmodule_top_of_even (hQ : Q.Nondegenerate) (heven : Even (finrank K V)) :
    gammaCheck Q (gradeSubmodule Q (finrank K V)) = ⊤ := by
  obtain ⟨ω, _, hspan, _, _, hev, _⟩ := volume_basis_data hQ; obtain ⟨hinv_ω, _⟩ := hev heven
  rw [eq_top_iff]; intro T _; rw [mem_gammaCheck_iff, hspan,
    forall_mem_span_singleton_iff (map_smul (twistedAd Q T)) ω, twistedAd_apply, hinv_ω, mul_assoc,
    Units.mul_inv, mul_one]; exact Submodule.mem_span_singleton_self ω

/-- The stabilizer `Γ(C^0)` of scalars under `ad` is `⊤`. -/
theorem gammaAdj_gradeSubmodule_zero (Q : QuadraticForm K V) :
    gammaAdj Q (gradeSubmodule Q 0) = ⊤ := eq_top_iff.mpr fun _ _ ↦
  mem_gammaAdj_iff.mpr fun _ hu ↦ by
    rw [gradeSubmodule_zero] at hu ⊢; obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hu
    rw [AlgEquiv.commutes]; exact Submodule.mem_one.mpr ⟨r, rfl⟩

/-- In odd dimension, `Γ(C^n) = ⊤`. -/
theorem gammaAdj_gradeSubmodule_top_of_odd (hQ : Q.Nondegenerate) (hodd : Odd (finrank K V)) :
    gammaAdj Q (gradeSubmodule Q (finrank K V)) = ⊤ := by
  obtain ⟨ω, _, hspan, _, _, _, hod⟩ := volume_basis_data hQ; obtain ⟨_, hω_cent⟩ := hod hodd
  rw [eq_top_iff]; intro T _; rw [mem_gammaAdj_iff, hspan,
    forall_mem_span_singleton_iff (map_smul (ad Q T)) ω, ad_apply,
    Subalgebra.mem_center_iff.mp hω_cent T.val, mul_assoc, Units.mul_inv, mul_one]
  exact Submodule.mem_span_singleton_self ω

/-- In even dimension, `Γ(C^n) = pPlusMinus Q`. -/
theorem gammaAdj_gradeSubmodule_top_of_even (hQ : Q.Nondegenerate) (heven : Even (finrank K V)) :
    gammaAdj Q (gradeSubmodule Q (finrank K V)) = pPlusMinus Q := by
  obtain ⟨ω, _, hspan, ⟨ω_u, rfl⟩, _, hev, _⟩ := volume_basis_data hQ
  obtain ⟨_, hX_ω⟩ := hev heven; ext T
  rw [mem_gammaAdj_iff, hspan, forall_mem_span_singleton_iff (map_smul (ad Q T)) ω_u.val,
    ad_apply, hX_ω, mul_assoc, unit_mul_mem_span_iff ω_u, mem_pPlusMinus_iff_involute_mul_inv]

/-- In odd dimension, `Γ(C^0 ⊕ C^n) = ⊤`. -/
theorem gammaAdj_gradePair_zero_top_of_odd (hQ : Q.Nondegenerate) (hodd : Odd (finrank K V)) :
    gammaAdj Q (gradePair Q 0 (finrank K V)) = ⊤ := eq_top_iff.mpr fun T _ ↦
  mem_gammaAdj_iff.mpr fun _ hu ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (mem_gradePair_iff.mp hu); rw [map_add]
    exact mem_gradePair_iff.mpr (Submodule.add_mem_sup
      (mem_gammaAdj_iff.mp (eq_top_iff.mp (gammaAdj_gradeSubmodule_zero Q) ⟨⟩) a ha)
      (mem_gammaAdj_iff.mp (eq_top_iff.mp (gammaAdj_gradeSubmodule_top_of_odd hQ hodd) ⟨⟩) b hb))

/-- In even dimension, `T ∈ Γ(C^0 ⊕ C^n)` iff `involute T * T⁻¹ ∈ gradePair Q 0 (finrank K V)`. -/
theorem mem_gammaAdj_gradePair_zero_top_iff_of_even (hQ : Q.Nondegenerate)
    (heven : Even (finrank K V)) {T : (CliffordAlgebra Q)ˣ} :
    T ∈ gammaAdj Q (gradePair Q 0 (finrank K V)) ↔
      involute (T : CliffordAlgebra Q) * ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈
        gradePair Q 0 (finrank K V) := by
  obtain ⟨ω, _, hspan, _, ⟨s, hs, hω_sq⟩, hev, _⟩ := volume_basis_data hQ
  obtain ⟨_, hX_ω⟩ := hev heven; rw [mem_gammaAdj_iff]; refine ⟨fun hT ↦ ?_, fun hW u hu ↦ ?_⟩
  · obtain ⟨α, β, hαβ⟩ := (mem_gradePair_iff_exists_volume hspan).mp
      (hT ω ((mem_gradePair_iff_exists_volume hspan).mpr ⟨0, 1, by simp⟩))
    rw [ad_apply, hX_ω, mul_assoc] at hαβ; have hmul := congrArg ((s⁻¹ • ω) * ·) hαβ
    rw [← mul_assoc, smul_mul_assoc, hω_sq, Algebra.algebraMap_eq_smul_one, smul_smul,
      inv_mul_cancel₀ hs, one_smul, one_mul] at hmul
    rw [hmul]; refine (mem_gradePair_iff_exists_volume hspan).mpr ⟨β, s⁻¹ * α, ?_⟩
    simp only [Algebra.algebraMap_eq_smul_one, mul_add, smul_mul_assoc, Algebra.mul_smul_comm,
      mul_one, smul_smul, hω_sq, inv_mul_cancel₀ hs]; rw [mul_comm α s⁻¹]; abel
  · obtain ⟨a, b, rfl⟩ := (mem_gradePair_iff_exists_volume hspan).mp hu
    obtain ⟨α, β, hαβ⟩ := (mem_gradePair_iff_exists_volume hspan).mp hW
    rw [map_add, AlgEquiv.commutes, ad_apply, mul_smul_comm, smul_mul_assoc, hX_ω, mul_assoc, hαβ]
    refine (mem_gradePair_iff_exists_volume hspan).mpr ⟨a + b * β * s, b * α, ?_⟩
    simp only [Algebra.algebraMap_eq_smul_one, mul_add, Algebra.mul_smul_comm, mul_one,
      smul_add, smul_smul, hω_sq]; module
omit [FiniteDimensional K V] in
private lemma exists_quadUnit_or_pure_volume {ω : CliffordAlgebra Q} {s α β : K}
    (hω_sq : ω * ω = algebraMap K _ s) {T : (CliffordAlgebra Q)ˣ}
    (hWT : involute T.val = (algebraMap K _ α + β • ω) * T.val) :
    (∃ c d : K, ∃ hd : c ^ 2 - d ^ 2 * s ≠ 0, quadUnit hω_sq c d hd * T ∈ pPlusMinus Q) ∨
      (α = 0 ∧ β ^ 2 * s = 1) := by
  by_cases hd₁ : (1 + α) ^ 2 - β ^ 2 * s ≠ 0
  · refine Or.inl ⟨1 + α, β, hd₁, mem_pPlusMinus_iff_involute.mpr (Or.inl ?_)⟩
    rw [show (quadUnit hω_sq (1 + α) β hd₁ * T).val = T.val + involute T.val by
      change (algebraMap K _ (1 + α) + β • ω) * T.val = _
      rw [map_add, map_one, add_assoc, add_mul, one_mul, ← hWT], map_add, involute_involute,
      add_comm]
  · by_cases hd₂ : (1 - α) ^ 2 - (-β) ^ 2 * s ≠ 0
    · refine Or.inl ⟨1 - α, -β, hd₂, mem_pPlusMinus_iff_involute.mpr (Or.inr ?_)⟩
      rw [show (quadUnit hω_sq (1 - α) (-β) hd₂ * T).val = T.val - involute T.val by
        change (algebraMap K _ (1 - α) + (-β) • ω) * T.val = _
        rw [map_sub, map_one, neg_smul, sub_eq_add_neg, add_assoc, ← neg_add, add_mul, one_mul,
          neg_mul, ← hWT, ← sub_eq_add_neg], map_sub, involute_involute, neg_sub]
    · push Not at hd₁ hd₂; have h2ne : (2 : K) ≠ 0 := Invertible.ne_zero (2 : K)
      have hα0 : α = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp
        (show (2 : K) * ((2 : K) * α) = 0 by linear_combination hd₁ - hd₂)).resolve_left
        h2ne)).resolve_left h2ne
      exact Or.inr ⟨hα0, by linear_combination -hd₁ + (2 + α) * hα0⟩
private lemma mem_pPlusMinus_of_involute_mul_inv_mem_gradePair_even (hQ : Q.Nondegenerate)
    (heven : Even (finrank K V)) {T : (CliffordAlgebra Q)ˣ}
    (hW : involute T.val * T⁻¹.val ∈ gradePair Q 0 (finrank K V)) : T ∈ pPlusMinus Q := by
  obtain ⟨ω, hω_mem, hspan, _, ⟨s, _, hω_sq⟩, hev, _⟩ := volume_basis_data hQ
  obtain ⟨hinv_ω, _⟩ := hev heven
  obtain ⟨α, β, hαβ⟩ := (mem_gradePair_iff_exists_volume hspan).mp hW
  have hWT := eq_mul_of_mul_val_inv_eq hαβ
  rcases exists_quadUnit_or_pure_volume hω_sq hWT with ⟨c, d, hd, huT⟩ | ⟨rfl, _⟩
  · have hu : quadUnit hω_sq c d hd ∈ pPlusMinus Q := mem_pPlusMinus_iff.mpr (Or.inl
      (Submodule.add_mem _ (one_le_evenOdd_zero Q (Submodule.mem_one.mpr ⟨c, rfl⟩))
        (Submodule.smul_mem _ d (natCast_zmod2_of_even heven ▸
          gradeSubmodule_le_evenOdd Q (finrank K V) hω_mem))))
    simpa using (pPlusMinus Q).mul_mem ((pPlusMinus Q).inv_mem hu) huT
  · have hWT' : involute T.val = (β • ω) * T.val := by simpa using hWT
    have h1 : (1 : CliffordAlgebra Q) = β • ω := (Units.mul_right_inj (involuteUnit T)).mp (by
      change involute T.val * 1 = involute T.val * (β • ω)
      rw [mul_one, Algebra.mul_smul_comm, hinv_ω, ← smul_mul_assoc, ← hWT'])
    exact mem_pPlusMinus_iff_involute.mpr (Or.inl (by rw [hWT', ← h1, one_mul]))

/-- In even dimension, `Γ(C^0 ⊕ C^n) = pPlusMinus Q`. -/
theorem gammaAdj_gradePair_zero_top_of_even (hQ : Q.Nondegenerate) (heven : Even (finrank K V)) :
    gammaAdj Q (gradePair Q 0 (finrank K V)) = pPlusMinus Q := by
  ext T; rw [mem_gammaAdj_gradePair_zero_top_iff_of_even hQ heven]
  exact ⟨mem_pPlusMinus_of_involute_mul_inv_mem_gradePair_even hQ heven, fun hT ↦
    mem_gradePair_iff.mpr (Submodule.mem_sup_left
      (gradeSubmodule_zero Q ▸ mem_pPlusMinus_iff_involute_mul_inv.mp hT))⟩

/-- `T ∈ Γ̌(C^0 ⊕ C^n)` iff `involute T * T⁻¹ ∈ gradePair Q 0 (finrank K V)`. -/
theorem mem_gammaCheck_gradePair_zero_top_iff (hQ : Q.Nondegenerate) {T : (CliffordAlgebra Q)ˣ} :
    T ∈ gammaCheck Q (gradePair Q 0 (finrank K V)) ↔
      involute (T : CliffordAlgebra Q) * ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈
        gradePair Q 0 (finrank K V) := by
  rw [mem_gammaCheck_iff]
  refine ⟨fun hT ↦ by simpa [twistedAd_apply] using hT 1 (mem_gradePair_iff.mpr
    (Submodule.mem_sup_left (gradeSubmodule_zero Q ▸ Submodule.mem_one.mpr ⟨1, map_one _⟩))),
    fun hW u hu ↦ ?_⟩
  rcases Nat.even_or_odd (finrank K V) with heven | hodd
  · obtain ⟨ω, hω_mem, hspan, _, _, hev, _⟩ := volume_basis_data hQ; obtain ⟨hinv_ω, _⟩ := hev heven
    obtain ⟨a, b, rfl⟩ := (mem_gradePair_iff_exists_volume hspan).mp hu
    rw [map_add, map_smul, twistedAd_apply, ← Algebra.commutes a, mul_assoc, twistedAd_apply,
      hinv_ω, mul_assoc, Units.mul_inv, mul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ a hW)
      (Submodule.smul_mem _ b (mem_gradePair_iff.mpr (Submodule.mem_sup_right hω_mem)))
  · rw [gradePair_zero_top_eq_center Q hQ hodd, Subalgebra.mem_toSubmodule] at hu hW ⊢
    rw [twistedAd_apply, Subalgebra.mem_center_iff.mp hu (involute T.val), mul_assoc]
    exact Subalgebra.mul_mem _ hu hW

/-- For any nondegenerate quadratic form, `Γ̌(C^0 ⊕ C^n) = pGroup Q`. -/
theorem gammaCheck_gradePair_zero_top (hQ : Q.Nondegenerate) :
    gammaCheck Q (gradePair Q 0 (finrank K V)) = pGroup Q := by
  rcases Nat.even_or_odd (finrank K V) with heven | hodd
  · rw [← pPlusMinus_eq_pGroup_of_even hQ heven, ← gammaAdj_gradePair_zero_top_of_even hQ heven]
    ext T; rw [mem_gammaCheck_gradePair_zero_top_iff hQ,
      mem_gammaAdj_gradePair_zero_top_iff_of_even hQ heven]
  · refine le_antisymm (fun T hT ↦ ?_) ?_
    · obtain ⟨ω, _, hspan, _, ⟨s, _, hω_sq⟩, _, hod⟩ := volume_basis_data hQ
      obtain ⟨hω_o, hω_cent⟩ := hod hodd
      obtain ⟨α, β, hαβ⟩ := (mem_gradePair_iff_exists_volume hspan).mp
        ((mem_gammaCheck_gradePair_zero_top_iff hQ).mp hT)
      rcases exists_quadUnit_or_pure_volume hω_sq (eq_mul_of_mul_val_inv_eq hαβ) with
        ⟨c, d, hd, huT⟩ | ⟨rfl, hβs⟩
      · exact mem_pGroup_iff.mpr ⟨(quadUnit hω_sq c d hd)⁻¹, (centerUnits Q).inv_mem
          (mem_centerUnits_iff.mpr (Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ c)
            (Subalgebra.smul_mem _ hω_cent d))), quadUnit hω_sq c d hd * T, huT, by simp⟩
      · have hWβ : involute T.val * T⁻¹.val = β • ω := by simpa using hαβ
        have h1 : (1 : CliffordAlgebra Q) = -1 := by
          calc (1 : CliffordAlgebra Q) = (T.val * involute T⁻¹.val) * (involute T.val * T⁻¹.val) :=
                by simp only [mul_assoc, ← mul_assoc (involute T⁻¹.val), ← map_mul, Units.inv_mul,
                  map_one, one_mul, Units.mul_inv]
            _ = involute (β • ω) * (β • ω) := by rw [← hWβ, map_mul, involute_involute]
            _ = -1 := by
                rw [map_smul, involute_eq_of_mem_odd hω_o, smul_neg, neg_mul, smul_mul_assoc,
                  Algebra.mul_smul_comm, hω_sq, Algebra.algebraMap_eq_smul_one, smul_smul,
                  smul_smul, ← sq, hβs, one_smul]
        have h20 : (2 : K) • T.val = 0 := by
          rw [two_smul]; conv_lhs => enter [2]; rw [← one_mul T.val, h1, neg_one_mul]
          exact add_neg_cancel _
        exact pPlusMinus_le_pGroup Q (mem_pPlusMinus_iff_involute.mpr
          (Or.inl (by simp [(smul_eq_zero.mp h20).resolve_left (Invertible.ne_zero (2 : K))])))
    · rw [pGroup_def, sup_le_iff]; refine ⟨fun W hW ↦ ?_, fun U hU ↦
        (mem_gammaCheck_gradePair_zero_top_iff hQ).mpr (mem_gradePair_iff.mpr
          (Submodule.mem_sup_left
            (gradeSubmodule_zero Q ▸ mem_pPlusMinus_iff_involute_mul_inv.mp hU)))⟩
      rw [mem_gammaCheck_gradePair_zero_top_iff hQ, gradePair_zero_top_eq_center Q hQ hodd,
        Subalgebra.mem_toSubmodule]
      exact Subalgebra.mul_mem _ (Subalgebra.mem_center_iff.mpr fun y ↦ by
        simpa [involute_involute] using congrArg involute
          (Subalgebra.mem_center_iff.mp (mem_centerUnits_iff.mp hW) (involute y)))
        (mem_centerUnits_iff.mp ((centerUnits Q).inv_mem hW))

/-- The centralizer of `evenOdd Q 0` in `CliffordAlgebra Q` is `gradePair Q 0 (finrank K V)`. -/
theorem centralizer_evenOdd_zero (hQ : Q.Nondegenerate) :
    {X : CliffordAlgebra Q | ∀ Y ∈ evenOdd Q 0, X * Y = Y * X} =
      (gradePair Q 0 (finrank K V) : Set _) := by
  classical obtain ⟨b, hortho, haniso⟩ := hQ.exists_orthogonal_basis
  have hb : (QuadraticMap.associated Q).IsOrthoᵢ b := fun i j hij ↦
    QuadraticMap.associated_isOrtho.mpr (hortho i j hij)
  ext X; simp only [Set.mem_ofPred_eq, SetLike.mem_coe]; refine ⟨fun hX ↦ ?_, fun hX Y hY ↦ ?_⟩
  · rw [← (basis Q b).sum_repr X]; refine Submodule.sum_mem _ fun s _ ↦ ?_
    by_cases hcs : (basis Q b).repr X s = 0
    · simp [hcs]
    · by_cases hempty : s = ∅
      · subst hempty; exact Submodule.smul_mem _ _
          (mem_gradePair_iff.mpr (Submodule.mem_sup_left (basis_mem_gradeSubmodule Q b ∅)))
      · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
        have huniv : s = Finset.univ := by
          ext j; simp only [Finset.mem_univ, iff_true]; by_contra hj
          let B : CliffordAlgebra Q := ι Q (b i) * ι Q (b j)
          have hB : B ∈ evenOdd Q 0 := by
            simpa [B, show (0 : ZMod 2) = 1 + 1 from rfl] using evenOdd_mul_le Q 1 1
              (Submodule.mul_mem_mul (ι_mem_evenOdd_one Q _) (ι_mem_evenOdd_one Q _))
          refine hcs (repr_eq_zero_of_linear_basis_eq b
            ((isUnit_ι_of_ne_zero (haniso i)).mul (isUnit_ι_of_ne_zero (haniso j)))
            (LinearMap.mulRight K B - LinearMap.mulLeft K B)
            (fun t ↦ ((if i ∈ t then (-1 : K) else 1) * (if j ∈ t then (-1 : K) else 1)) - 1)
            (fun t ↦ ?_) (sub_eq_zero.mpr (hX B hB)) (by simp only [hi, hj, ↓reduceIte, mul_one,
              show (-1 : K) - 1 = -2 by ring, neg_ne_zero]; exact Invertible.ne_zero (2 : K)))
          change basis Q b t * B - B * basis Q b t = _; rw [basis_mul_bivector hb t i j]; module
        subst huniv; exact Submodule.smul_mem _ _ (mem_gradePair_iff.mpr
          (Submodule.mem_sup_right (by simpa using basis_mem_gradeSubmodule Q b Finset.univ)))
  · rcases Nat.even_or_odd (finrank K V) with heven | hodd
    · obtain ⟨ω, _, hspan, _, _, hev, _⟩ := volume_basis_data hQ; obtain ⟨hinv_ω, _⟩ := hev heven
      obtain ⟨α, β, rfl⟩ := (mem_gradePair_iff_exists_volume hspan).mp hX
      rw [add_mul, mul_add, Algebra.commutes α Y, smul_mul_assoc, ← hinv_ω Y,
        involute_eq_of_mem_even hY, Algebra.mul_smul_comm]
    · rw [gradePair_zero_top_eq_center Q hQ hodd, Subalgebra.mem_toSubmodule] at hX
      exact (Subalgebra.mem_center_iff.mp hX Y).symm

private lemma mem_gradePair_and_involute_of_twistedCentralizer (hQ : Q.Nondegenerate)
    {X : CliffordAlgebra Q} (hX : ∀ Y ∈ evenOdd Q 0, involute X * Y = Y * X) :
    involute X = X ∧ X ∈ gradePair Q 0 (finrank K V) := by
  have hinv : involute X = X := by
    simpa using hX 1 (one_le_evenOdd_zero Q (Submodule.mem_one.mpr ⟨1, map_one _⟩))
  have hc : X ∈ {Z : CliffordAlgebra Q | ∀ Y ∈ evenOdd Q 0, Z * Y = Y * Z} :=
    fun Y hY ↦ (congrArg (· * Y) hinv).symm.trans (hX Y hY)
  exact ⟨hinv, by rwa [centralizer_evenOdd_zero hQ] at hc⟩

/-- In even dimension, `{X | ∀ Y ∈ evenOdd Q 0, involute X * Y = Y * X}` is `C^0 ⊕ C^n`. -/
theorem twistedCentralizer_evenOdd_zero_of_even (hQ : Q.Nondegenerate)
    (heven : Even (finrank K V)) :
    {X : CliffordAlgebra Q | ∀ Y ∈ evenOdd Q 0, involute X * Y = Y * X} =
      (gradePair Q 0 (finrank K V) : Set _) := by
  ext X; simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
  refine ⟨fun hX ↦ (mem_gradePair_and_involute_of_twistedCentralizer hQ hX).2, fun hX Y hY ↦ ?_⟩
  obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp (mem_gradePair_iff.mp hX)
  rw [involute_eq_of_mem_even (Submodule.add_mem _ (gradeSubmodule_le_evenOdd Q 0 ha)
    (natCast_zmod2_of_even heven ▸ gradeSubmodule_le_evenOdd Q (finrank K V) hc))]
  have hmem : a + c ∈ (gradePair Q 0 (finrank K V) : Set (CliffordAlgebra Q)) :=
    mem_gradePair_iff.mpr (Submodule.add_mem_sup ha hc)
  rw [← centralizer_evenOdd_zero hQ] at hmem; exact hmem Y hY

/-- In odd dimension, `{X | ∀ Y ∈ evenOdd Q 0, involute X * Y = Y * X}` is `gradeSubmodule Q 0`. -/
theorem twistedCentralizer_evenOdd_zero_of_odd (hQ : Q.Nondegenerate) (hodd : Odd (finrank K V)) :
    {X : CliffordAlgebra Q | ∀ Y ∈ evenOdd Q 0, involute X * Y = Y * X} =
      (gradeSubmodule Q 0 : Set _) := by
  ext X; simp only [Set.mem_ofPred_eq, SetLike.mem_coe]; refine ⟨fun hX ↦ ?_, fun hX Y _ ↦ ?_⟩
  · obtain ⟨hinv, hcent⟩ := mem_gradePair_and_involute_of_twistedCentralizer hQ hX
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp (mem_gradePair_iff.mp hcent)
    have hbot : c ∈ evenOdd Q 0 ⊓ evenOdd Q 1 := ⟨by
      simpa using Submodule.sub_mem _ (involute_eq_self_iff.mp hinv)
        (gradeSubmodule_le_evenOdd Q 0 ha),
      natCast_zmod2_of_odd hodd ▸ gradeSubmodule_le_evenOdd Q (finrank K V) hc⟩
    rw [(evenOdd_isCompl Q).inf_eq_bot, Submodule.mem_bot] at hbot; simpa [hbot] using ha
  · rw [gradeSubmodule_zero] at hX; obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hX
    rw [AlgHom.commutes, Algebra.commutes]

private lemma pPlusMinus_le_gammaAdj_evenOdd (p : ZMod 2) :
    pPlusMinus Q ≤ gammaAdj Q (evenOdd Q p) := by
  intro T hT; rw [mem_gammaAdj_iff]; intro u hu; rcases mem_pPlusMinus_iff.mp hT with h0 | h1
  · simpa [ad_apply] using evenOdd_mul_le Q (0 + p) 0 (Submodule.mul_mem_mul
      (evenOdd_mul_le Q 0 p (Submodule.mul_mem_mul h0 hu))
      (mem_pPlus_iff.mp ((pPlus Q).inv_mem (mem_pPlus_iff.mpr h0))))
  · have hinv1 : T⁻¹.val ∈ evenOdd Q 1 := involute_eq_neg_iff.mp (by
      calc involute T⁻¹.val = -(involute T⁻¹.val * involute T.val) * T⁻¹.val := by
            rw [involute_eq_of_mem_odd h1, mul_neg, neg_neg, mul_assoc, Units.mul_inv, mul_one]
        _ = -T⁻¹.val := by rw [← map_mul, Units.inv_mul, map_one, neg_one_mul])
    have hp : ∀ q : ZMod 2, 1 + q + 1 = q := by decide
    simpa [ad_apply, hp p] using evenOdd_mul_le Q (1 + p) 1 (Submodule.mul_mem_mul
      (evenOdd_mul_le Q 1 p (Submodule.mul_mem_mul h1 hu)) hinv1)
private lemma pPlusMinus_le_gammaCheck_evenOdd (p : ZMod 2) :
    pPlusMinus Q ≤ gammaCheck Q (evenOdd Q p) := fun T hT ↦ mem_gammaCheck_iff.mpr fun u hu ↦ by
  have hadj := mem_gammaAdj_iff.mp (pPlusMinus_le_gammaAdj_evenOdd p hT) u hu; rw [ad_apply] at hadj
  rcases mem_pPlusMinus_iff_involute.mp hT with he | ho
  · simpa [twistedAd_apply, he] using hadj
  · rw [twistedAd_apply, ho, neg_mul, neg_mul]; exact Submodule.neg_mem _ hadj

/-- The stabilizer `Γ̌(C^{(0)})` of the even subspace under `twistedAd` equals `pPlusMinus Q`. -/
theorem gammaCheck_evenOdd_zero (hQ : Q.Nondegenerate) :
    gammaCheck Q (evenOdd Q 0) = pPlusMinus Q := by
  refine le_antisymm (fun T hT ↦ ?_) (pPlusMinus_le_gammaCheck_evenOdd 0)
  let X : CliffordAlgebra Q := involute T.val * T⁻¹.val
  have hX : X ∈ {Z : CliffordAlgebra Q | ∀ Y ∈ evenOdd Q 0, involute Z * Y = Y * Z} := fun Y hY ↦ by
    have hinv := involute_eq_of_mem_even
      (mem_gammaCheck_iff.mp ((gammaCheck Q (evenOdd Q 0)).inv_mem hT) Y hY)
    rw [twistedAd_apply, inv_inv, map_mul, map_mul, involute_involute,
      involute_eq_of_mem_even hY] at hinv
    calc involute X * Y = T.val * (involute T⁻¹.val * Y * T.val) * T⁻¹.val := by
          dsimp [X]; rw [map_mul, involute_involute]; simp [mul_assoc]
      _ = (T.val * T⁻¹.val) * Y * X := by rw [← hinv]; simp only [X, mul_assoc]
      _ = Y * X := by rw [Units.mul_inv, one_mul]
  rcases Nat.even_or_odd (finrank K V) with heven | hodd
  · rw [twistedCentralizer_evenOdd_zero_of_even hQ heven] at hX
    exact mem_pPlusMinus_of_involute_mul_inv_mem_gradePair_even hQ heven hX
  · rw [twistedCentralizer_evenOdd_zero_of_odd hQ hodd, gradeSubmodule_zero] at hX
    exact mem_pPlusMinus_iff_involute_mul_inv.mpr hX

/-- The stabilizer `Γ̌(C^{(1)})` of the odd subspace under `twistedAd` equals `pPlusMinus Q`. -/
theorem gammaCheck_evenOdd_one (hQ : Q.Nondegenerate) :
    gammaCheck Q (evenOdd Q 1) = pPlusMinus Q := by
  refine le_antisymm (fun T hT ↦ ?_) (pPlusMinus_le_gammaCheck_evenOdd 1)
  let S : (CliffordAlgebra Q)ˣ := T * (involuteUnit T)⁻¹
  have hS : S ∈ scalarUnits Q := (mem_scalarUnits_iff_forall_twistedAd_ι hQ).mpr fun v ↦ by
    have hinv := involute_eq_neg_iff.mpr (mem_gammaCheck_iff.mp
      ((gammaCheck Q (evenOdd Q 1)).inv_mem hT) (ι Q v) (ι_mem_evenOdd_one Q v))
    rw [twistedAd_apply, inv_inv, map_mul, map_mul, involute_involute, involute_ι, mul_neg,
      neg_mul, neg_inj] at hinv
    calc twistedAd Q S (ι Q v) = involute T.val * (T⁻¹.val * ι Q v * involute T.val) * T⁻¹.val := by
          rw [twistedAd_apply, show involute S.val = involute T.val * T⁻¹.val by
            simp [S, involuteUnit], show S⁻¹.val = involute T.val * T⁻¹.val by
            simp [S, mul_inv_rev, involuteUnit]]; simp only [mul_assoc]
      _ = (involute T.val * involute T⁻¹.val) * ι Q v * (T.val * T⁻¹.val) := by
          rw [hinv]; simp only [mul_assoc]
      _ = ι Q v := by rw [← map_mul, Units.mul_inv, map_one, one_mul, mul_one]
  obtain ⟨r, hr⟩ := Submodule.mem_one.mp (mem_scalarUnits_iff.mp hS)
  exact mem_pPlusMinus_iff_involute_mul_inv.mpr (Submodule.mem_one.mpr
    ⟨r, by simpa [S, involuteUnit, map_mul, involute_involute] using congrArg involute hr⟩)

private lemma gammaAdj_evenOdd_eq_pGroup_of (hQ : Q.Nondegenerate) (p : ZMod 2)
    (hcomm : ∀ T ∈ gammaAdj Q (evenOdd Q p), ∀ Y ∈ evenOdd Q 0,
      (involute T⁻¹.val * T.val) * Y = Y * (involute T⁻¹.val * T.val)) :
    gammaAdj Q (evenOdd Q p) = pGroup Q := by
  refine le_antisymm (fun T hT ↦ ?_) (fun T hT ↦ ?_)
  · suffices hinv : T⁻¹ ∈ pGroup Q by simpa using (pGroup Q).inv_mem hinv
    rw [← gammaCheck_gradePair_zero_top hQ, mem_gammaCheck_gradePair_zero_top_iff hQ, inv_inv]
    change involute T⁻¹.val * T.val ∈ (gradePair Q 0 (finrank K V) : Set (CliffordAlgebra Q))
    rw [← centralizer_evenOdd_zero hQ]; exact hcomm T hT
  · rw [mem_gammaAdj_iff]; intro u hu; obtain ⟨W, hW, U, hU, rfl⟩ := mem_pGroup_iff.mp hT
    have hW' : W ∈ (centerUnits Q : Set (CliffordAlgebra Q)ˣ) := hW
    rw [← ker_ad_eq_centerUnits Q] at hW'; rw [ad_mul, AlgEquiv.trans_apply, hW' (ad Q U u)]
    exact mem_gammaAdj_iff.mp (pPlusMinus_le_gammaAdj_evenOdd p hU) u hu

/-- The stabilizer `Γ(C^{(0)})` of the even subspace under `ad` equals `pGroup Q`. -/
theorem gammaAdj_evenOdd_zero (hQ : Q.Nondegenerate) : gammaAdj Q (evenOdd Q 0) = pGroup Q :=
  gammaAdj_evenOdd_eq_pGroup_of hQ 0 fun T hT Y hY ↦ involute_inv_mul_comm_of_ad_involute (by
    have h := involute_eq_of_mem_even (mem_gammaAdj_iff.mp hT Y hY)
    rwa [ad_apply, map_mul, map_mul, involute_eq_of_mem_even hY] at h)

/-- The stabilizer `Γ(C^{(1)})` of the odd subspace under `ad` equals `pGroup Q`. -/
theorem gammaAdj_evenOdd_one (hQ : Q.Nondegenerate) : gammaAdj Q (evenOdd Q 1) = pGroup Q :=
  gammaAdj_evenOdd_eq_pGroup_of hQ 1 fun T hT Y _ ↦ by
    suffices hc : ∀ U, U * (involute T⁻¹.val * T.val) = (involute T⁻¹.val * T.val) * U from
      (hc Y).symm
    intro U; induction U using CliffordAlgebra.induction with
    | algebraMap r => exact Algebra.commutes r _
    | ι v =>
      have h := involute_eq_neg_iff.mpr (mem_gammaAdj_iff.mp hT (ι Q v) (ι_mem_evenOdd_one Q v))
      rw [ad_apply, map_mul, map_mul, involute_ι, mul_neg, neg_mul, neg_inj] at h
      exact (involute_inv_mul_comm_of_ad_involute h).symm
    | mul a b ha hb => rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
    | add a b ha hb => rw [add_mul, mul_add, ha, hb]
end FiniteDim
end FieldStabilizers

section FoundationalLemmas
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- For `T ∈ pPlusMinus Q`, `twistedAd Q T` agrees globally with `ad Q T` or `-ad Q T`. -/
theorem twistedAd_eq_ad_or_neg_of_mem_pPlusMinus [Invertible (2 : R)] {Q : QuadraticForm R M}
    {T : (CliffordAlgebra Q)ˣ} (hT : T ∈ pPlusMinus Q) :
    (∀ U, twistedAd Q T U = ad Q T U) ∨ (∀ U, twistedAd Q T U = -ad Q T U) :=
  (mem_pPlusMinus_iff_involute.mp hT).imp (fun h U ↦ by rw [twistedAd_apply, ad_apply, h])
    (fun h U ↦ by rw [twistedAd_apply, ad_apply, h, neg_mul, neg_mul])

private lemma mul_list_prod_even_odd_of_involute_mul_eq {Q : QuadraticForm R M}
    {X : CliffordAlgebra Q} {H : Set (CliffordAlgebra Q)}
    (hH : ∀ U ∈ H, U ∈ evenOdd Q 0 ∨ U ∈ evenOdd Q 1) (hX : ∀ U ∈ H, involute X * U = U * X) :
    ∀ {l : List (CliffordAlgebra Q)}, (∀ U ∈ l, U ∈ H) →
      (Even l.length → X * l.prod = l.prod * X) ∧ (Odd l.length → involute X * l.prod = l.prod * X)
  | [], _ => ⟨fun _ ↦ by simp, fun hodd ↦ absurd hodd Nat.not_odd_zero⟩
  | u :: tl, hl => by
    have hu : u ∈ H := hl u List.mem_cons_self
    have hXu : X * u = u * involute X := by
      have hinv := congrArg involute (hX u hu); rw [map_mul, map_mul, involute_involute] at hinv
      rcases hH u hu with h0 | h1
      · rwa [involute_eq_of_mem_even h0] at hinv
      · rw [involute_eq_of_mem_odd h1, mul_neg, neg_mul] at hinv; exact neg_inj.mp hinv
    obtain ⟨ihe, iho⟩ := mul_list_prod_even_odd_of_involute_mul_eq hH hX
      (fun v hv ↦ hl v (List.mem_cons_of_mem u hv))
    refine ⟨fun hev ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
    · rw [List.length_cons, Nat.even_add_one] at hev
      rw [List.prod_cons, ← mul_assoc, hXu, mul_assoc, iho (Nat.not_even_iff_odd.mp hev), mul_assoc]
    · rw [List.prod_cons, ← mul_assoc, hX u hu, mul_assoc,
        ihe ⟨k, by rw [List.length_cons] at hk; omega⟩, mul_assoc]

/-- If `H ⊆ C^{(0)} ∪ C^{(1)}` and `involute X * U = U * X` for all `U ∈ H`, then
`involute X * l.prod = l.prod * X` for every odd-length list `l` in `H`. -/
theorem involute_mul_list_prod_eq {Q : QuadraticForm R M} {X : CliffordAlgebra Q}
    {H : Set (CliffordAlgebra Q)} (hH : ∀ U ∈ H, U ∈ evenOdd Q 0 ∨ U ∈ evenOdd Q 1)
    (hX : ∀ U ∈ H, involute X * U = U * X) {l : List (CliffordAlgebra Q)}
    (hl : ∀ U ∈ l, U ∈ H) (hodd : Odd l.length) : involute X * l.prod = l.prod * X :=
  (mul_list_prod_even_odd_of_involute_mul_eq hH hX hl).2 hodd

/-- If `X` commutes with every element of `H`, then `X` commutes with `l.prod` for `l` in `H`. -/
theorem commute_list_prod_of_mem {Q : QuadraticForm R M} {X : CliffordAlgebra Q}
    {H : Set (CliffordAlgebra Q)} (hX : ∀ U ∈ H, X * U = U * X)
    {l : List (CliffordAlgebra Q)} (hl : ∀ U ∈ l, U ∈ H) : X * l.prod = l.prod * X := by
  induction l with
  | nil => simp
  | cons u tl ih =>
    rw [List.prod_cons, ← mul_assoc, hX u (hl u List.mem_cons_self), mul_assoc,
      ih (fun v hv ↦ hl v (List.mem_cons_of_mem u hv)), mul_assoc]

/-- For every `T : CliffordAlgebra Q`, `reverse T * T ∈ quatSubspace Q 0 ⊔ quatSubspace Q 1`. -/
theorem reverse_mul_self_mem_quatSubspace_zero_sup_one [Invertible (2 : R)]
    {Q : QuadraticForm R M} (T : CliffordAlgebra Q) :
    reverse T * T ∈ quatSubspace Q 0 ⊔ quatSubspace Q 1 := by
  rw [mem_quatSubspace_zero_sup_one_iff, reverse.map_mul, reverse_reverse]

/-- For every `T : CliffordAlgebra Q`, `star T * T ∈ quatSubspace Q 0 ⊔ quatSubspace Q 3`. -/
theorem star_mul_self_mem_quatSubspace_zero_sup_three [Invertible (2 : R)]
    {Q : QuadraticForm R M} (T : CliffordAlgebra Q) :
    star T * T ∈ quatSubspace Q 0 ⊔ quatSubspace Q 3 := by
  rw [mem_quatSubspace_zero_sup_three_iff, star_mul, star_star]
end FoundationalLemmas
end Papers.arxiv_2205_06045
