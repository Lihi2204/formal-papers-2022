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

public import Papers.arxiv_2205_06045.ParityStabilizers

import TauCeti.LinearAlgebra.CliffordAlgebra.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthogonalBasis
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalBasis

/-!
# Norm Functions and Stabilizer Groups of Quaternion-Pair Subspaces

This module formalizes the norm maps `ψ(T) = reverse T * T` and `χ(T) = star T * T`, the
dimension-dependent coincidences and strict separations among `P^±`, `P`, `A_±`, `A`, `B_±`, and
`B`, and the characterizations of the twisted-adjoint and adjoint stabilizer subgroups of
`C^{\overline{12}}`, `C^{\overline{03}}`, `C^{\overline{01}}`, and `C^{\overline{23}}` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2205_06045.psiNorm`, `chiNorm`, `psiNorm_mem_quatSubspace_zero_sup_one`,
  `chiNorm_mem_quatSubspace_zero_sup_three`.
* `Papers.arxiv_2205_06045.gammaCheck_quatSubspace_one_sup_two`,
  `gammaCheck_quatSubspace_zero_sup_three`,
  `aPlusMinus_eq_gammaCheck_quatSubspace_one_two_and_zero_three`,
  `gammaAdj_quatSubspace_one_sup_two`, `gammaAdj_quatSubspace_zero_sup_three`,
  `bGroup_eq_gammaAdj_quatSubspace_one_two_and_zero_three`.
* `Papers.arxiv_2205_06045.aPlusMinus_eq_aGroup_of_mod_four`,
  `bPlusMinus_eq_bGroup_of_mod_four`, `aPlusMinus_eq_pPlusMinus_of_finrank_le_two`,
  `pGroup_eq_aPlusMinus_and_aGroup_of_finrank_eq_three`, `bPlusMinus_eq_top_of_finrank_le_two`,
  `pPlusMinus_ne_bPlusMinus`, `pPlusMinus_aPlusMinus_bPlusMinus_pairwise_ne`.
* `Papers.arxiv_2205_06045.gammaCheck_quatSubspace_zero_sup_one`,
  `gammaCheck_quatSubspace_two_sup_three`,
  `bPlusMinus_eq_gammaCheck_quatSubspace_zero_one_and_two_three`,
  `gammaAdj_quatSubspace_zero_sup_one`, `gammaAdj_quatSubspace_two_sup_three`,
  `aGroup_eq_gammaAdj_quatSubspace_zero_one_and_two_three`.

## Source correspondence

Corresponds to Section 3 (`\label{grA*}`, Equations `(\ref{normfunc})`–`(\ref{a*ap})` and
Theorem 3.2 `\label{Acoincide}`, `L461–601`) and Section 4 (`\label{grB*}`, Equation `(\ref{bbc})`,
Lemma 4.1 `\label{pab23}`, and Theorem 4.2 `\label{Bcoincide}`, `L607–709`) in
`wileyNJD-Doc.tex` (`arXiv:2205.06045`).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2205_06045
open CliffordAlgebra Module TauCeti
open scoped symmDiff

section NormFunctions
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The reversion norm map `ψ(T) = reverse T * T` on `CliffordAlgebra Q`. -/
def psiNorm (Q : QuadraticForm R M) (T : CliffordAlgebra Q) : CliffordAlgebra Q :=
  reverse T * T

/-- Unapplied unfolding equation for `psiNorm`. -/
theorem psiNorm_def (Q : QuadraticForm R M) : psiNorm Q = fun T ↦ reverse T * T := by rfl

@[simp]
theorem psiNorm_apply (Q : QuadraticForm R M) (T : CliffordAlgebra Q) :
    psiNorm Q T = reverse T * T := by rfl

/-- The Clifford-conjugation norm map `χ(T) = star T * T` on `CliffordAlgebra Q`. -/
def chiNorm (Q : QuadraticForm R M) (T : CliffordAlgebra Q) : CliffordAlgebra Q :=
  star T * T

/-- Unapplied unfolding equation for `chiNorm`. -/
theorem chiNorm_def (Q : QuadraticForm R M) : chiNorm Q = fun T ↦ star T * T := by rfl

@[simp]
theorem chiNorm_apply (Q : QuadraticForm R M) (T : CliffordAlgebra Q) :
    chiNorm Q T = star T * T := by rfl

/-- Every value `psiNorm Q T` lies in `quatSubspace Q 0 ⊔ quatSubspace Q 1`. -/
theorem psiNorm_mem_quatSubspace_zero_sup_one [Invertible (2 : R)] {Q : QuadraticForm R M}
    (T : CliffordAlgebra Q) : psiNorm Q T ∈ quatSubspace Q 0 ⊔ quatSubspace Q 1 := by
  rw [psiNorm_apply]; exact reverse_mul_self_mem_quatSubspace_zero_sup_one T

/-- Every value `chiNorm Q T` lies in `quatSubspace Q 0 ⊔ quatSubspace Q 3`. -/
theorem chiNorm_mem_quatSubspace_zero_sup_three [Invertible (2 : R)] {Q : QuadraticForm R M}
    (T : CliffordAlgebra Q) : chiNorm Q T ∈ quatSubspace Q 0 ⊔ quatSubspace Q 3 := by
  rw [chiNorm_apply]; exact star_mul_self_mem_quatSubspace_zero_sup_three T

private def reverseUnit {Q : QuadraticForm R M} (T : (CliffordAlgebra Q)ˣ) :
    (CliffordAlgebra Q)ˣ :=
  ⟨reverse T.val, reverse T⁻¹.val, by rw [← reverse.map_mul, Units.inv_mul, reverse.map_one],
    by rw [← reverse.map_mul, Units.mul_inv, reverse.map_one]⟩

private def starUnit {Q : QuadraticForm R M} (T : (CliffordAlgebra Q)ˣ) :
    (CliffordAlgebra Q)ˣ :=
  ⟨star T.val, star T⁻¹.val, by rw [← star_mul, Units.inv_mul, star_one],
    by rw [← star_mul, Units.mul_inv, star_one]⟩

private lemma inv_eq_mul_mul_inv {G : Type*} [Group G] (M T : G) : M⁻¹ = T * (M * T)⁻¹ := by
  rw [mul_inv_rev, mul_inv_cancel_left]

private lemma star_twistedAd_eq {Q : QuadraticForm R M} (T : (CliffordAlgebra Q)ˣ)
    (U : CliffordAlgebra Q) :
    star (twistedAd Q T U) = twistedAd Q T (twistedAd Q (reverseUnit T * T)⁻¹ (star U)) := by
  rw [ ← LinearEquiv.trans_apply, ← twistedAd_mul, ← inv_eq_mul_mul_inv (reverseUnit T) T,
    twistedAd_apply, twistedAd_apply, star_mul, star_mul, mul_assoc, star_def',
    star_def (involute T.val), involute_involute]; rfl

private lemma reverse_twistedAd_eq {Q : QuadraticForm R M} (T : (CliffordAlgebra Q)ˣ)
    (U : CliffordAlgebra Q) :
    reverse (twistedAd Q T U) = twistedAd Q T (twistedAd Q (starUnit T * T)⁻¹ (reverse U)) := by
  rw [← LinearEquiv.trans_apply, ← twistedAd_mul, ← inv_eq_mul_mul_inv (starUnit T) T,
    twistedAd_apply, twistedAd_apply, reverse.map_mul, reverse.map_mul, mul_assoc,
    ← involute_involute (reverse T⁻¹.val), ← star_def', ← star_def]; rfl

private lemma star_ad_eq {Q : QuadraticForm R M} (T : (CliffordAlgebra Q)ˣ)
    (U : CliffordAlgebra Q) :
    star (ad Q T U) = ad Q T (ad Q (starUnit T * T)⁻¹ (star U)) := by
  rw [← AlgEquiv.trans_apply, ← ad_mul, ← inv_eq_mul_mul_inv (starUnit T) T,
    ad_apply, ad_apply, star_mul, star_mul, mul_assoc]; rfl

private lemma reverse_ad_eq {Q : QuadraticForm R M} (T : (CliffordAlgebra Q)ˣ)
    (U : CliffordAlgebra Q) :
    reverse (ad Q T U) = ad Q T (ad Q (reverseUnit T * T)⁻¹ (reverse U)) := by
  rw [← AlgEquiv.trans_apply, ← ad_mul, ← inv_eq_mul_mul_inv (reverseUnit T) T,
    ad_apply, ad_apply, reverse.map_mul, reverse.map_mul, mul_assoc]; rfl

private lemma eq_mul_of_mul_inv_eq {A : Type*} [Ring A] {a b : A} {T : Aˣ}
    (h : a * T⁻¹.val = b) : a = b * T.val := by rw [← h, mul_assoc, Units.inv_mul, mul_one]

private lemma involute_norm_mul_eq_of_twistedAd_eq {Q : QuadraticForm R M}
    {Z T : (CliffordAlgebra Q)ˣ} {u : CliffordAlgebra Q}
    (heq : twistedAd Q T (twistedAd Q Z⁻¹ u) = twistedAd Q T u) :
    involute Z.val * u = u * Z.val := by
  have hinv : twistedAd Q Z⁻¹ u = u := (twistedAd Q T).injective heq
  rw [← twistedAd_symm_eq_inv, LinearEquiv.symm_apply_eq] at hinv
  exact eq_mul_of_mul_inv_eq (by simpa [twistedAd_apply] using hinv.symm)

private lemma norm_mul_eq_of_ad_eq {Q : QuadraticForm R M} {Z T : (CliffordAlgebra Q)ˣ}
    {u : CliffordAlgebra Q} (heq : ad Q T (ad Q Z⁻¹ u) = ad Q T u) :
    Z.val * u = u * Z.val := by
  have hinv : ad Q Z⁻¹ u = u := (ad Q T).injective heq
  rw [← ad_symm_eq_inv, AlgEquiv.symm_apply_eq] at hinv
  exact eq_mul_of_mul_inv_eq (by simpa [ad_apply] using hinv.symm)

private lemma reverse_mem_center_of_mem_center {Q : QuadraticForm R M} {x : CliffordAlgebra Q}
    (hx : x ∈ Subalgebra.center R (CliffordAlgebra Q)) :
    reverse x ∈ Subalgebra.center R (CliffordAlgebra Q) := by
  rw [Subalgebra.mem_center_iff] at hx ⊢; intro y
  calc y * reverse x = reverse (x * reverse y) := by rw [reverse.map_mul, reverse_reverse]
    _ = reverse (reverse y * x) := by rw [hx (reverse y)]
    _ = reverse x * y := by rw [reverse.map_mul, reverse_reverse]

private lemma reverse_mul_self_mem_quatSubspace_zero_of_mem_pPlusMinus [Invertible (2 : R)]
    {Q : QuadraticForm R M} {T : (CliffordAlgebra Q)ˣ} (hT : T ∈ pPlusMinus Q) :
    reverse (T : CliffordAlgebra Q) * T ∈ quatSubspace Q 0 := by
  rw [mem_quatSubspace_zero_iff]
  refine ⟨?_, by rw [reverse.map_mul, reverse_reverse]⟩
  rw [map_mul, ← reverse_involute]
  rcases mem_pPlusMinus_iff_involute.mp hT with h | h <;> simp [h]

private lemma gradeSubmodule_mem_even_or_odd [Invertible (2 : R)] {Q : QuadraticForm R M}
    {k : ℕ} {u : CliffordAlgebra Q} (hu : u ∈ gradeSubmodule Q k) :
    u ∈ evenOdd Q 0 ∨ u ∈ evenOdd Q 1 := by
  have h := gradeSubmodule_le_evenOdd Q k hu
  rcases (by decide : ∀ p : ZMod 2, p = 0 ∨ p = 1) (k : ZMod 2) with hp | hp
  · exact Or.inl (hp ▸ h)
  · exact Or.inr (hp ▸ h)
end NormFunctions

section PrivateFieldHelpers
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma reverseUnit_mul_self_mem_scalarUnits_iff {Q : QuadraticForm K V}
    {T : (CliffordAlgebra Q)ˣ} : reverseUnit T * T ∈ scalarUnits Q ↔ T ∈ aPlusMinus Q := by
  rw [mem_scalarUnits_iff, mem_aPlusMinus_iff]; rfl

private lemma starUnit_mul_self_mem_scalarUnits_iff {Q : QuadraticForm K V}
    {T : (CliffordAlgebra Q)ˣ} : starUnit T * T ∈ scalarUnits Q ↔ T ∈ bPlusMinus Q := by
  rw [mem_scalarUnits_iff, mem_bPlusMinus_iff]; rfl

private lemma twistedAd_eq_self_of_mem_scalarUnits {Q : QuadraticForm K V}
    {S : (CliffordAlgebra Q)ˣ} (hS : S ∈ scalarUnits Q) (U : CliffordAlgebra Q) :
    twistedAd Q S U = U := by
  obtain ⟨r, hr⟩ := Submodule.mem_one.mp (mem_scalarUnits_iff.mp hS)
  rw [twistedAd_apply, ← hr, AlgHom.commutes, Algebra.commutes r U, hr, mul_assoc, Units.mul_inv,
    mul_one]

private lemma mem_center_of_commute_ι {Q : QuadraticForm K V} {X : CliffordAlgebra Q}
    (hX : ∀ v : V, X * ι Q v = ι Q v * X) : X ∈ Subalgebra.center K (CliffordAlgebra Q) := by
  rw [Subalgebra.mem_center_iff]; intro U
  induction U using CliffordAlgebra.induction with
  | algebraMap r => exact Algebra.commutes r X
  | ι v => exact (hX v).symm
  | mul a b ha hb => rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  | add a b ha hb => rw [add_mul, mul_add, ha, hb]

private lemma forall_involute_mul_ι_of_basis {I : Type*} {Q : QuadraticForm K V} (b : Basis I K V)
    {X : CliffordAlgebra Q} (hb : ∀ i, involute X * ι Q (b i) = ι Q (b i) * X) (v : V) :
    involute X * ι Q v = ι Q v * X := by
  let f := (LinearMap.mulLeft K (involute X) - LinearMap.mulRight K X) ∘ₗ ι Q
  exact sub_eq_zero.mp (LinearMap.congr_fun (f := f) (g := 0)
    (b.ext fun i ↦ sub_eq_zero.mpr (hb i)) v)

private lemma forall_commute_ι_of_basis {I : Type*} {Q : QuadraticForm K V} (b : Basis I K V)
    {X : CliffordAlgebra Q} (hb : ∀ i, X * ι Q (b i) = ι Q (b i) * X) (v : V) :
    X * ι Q v = ι Q v * X := by
  let f := (LinearMap.mulLeft K X - LinearMap.mulRight K X) ∘ₗ ι Q
  exact sub_eq_zero.mp (LinearMap.congr_fun (f := f) (g := 0)
    (b.ext fun i ↦ sub_eq_zero.mpr (hb i)) v)

private lemma ι_mul_ι_of_isOrtho {Q : QuadraticForm K V} {x y : V} (h : Q.IsOrtho x y) :
    ι Q x * ι Q y = -(ι Q y * ι Q x) := by
  have hp : QuadraticMap.polar Q x y = 0 := by
    rw [QuadraticMap.polar, QuadraticMap.isOrtho_def.mp h]; ring
  exact eq_neg_of_add_eq_zero_left (by rw [ι_mul_ι_add_swap, hp, map_zero])

private def commDiffSqUnit {Q : QuadraticForm K V} {u w : CliffordAlgebra Q} {a b : K}
    (hcomm : u * w = w * u) (hu : u * u = a • 1) (hw : w * w = b • 1) (hd : a - b ≠ 0) :
    (CliffordAlgebra Q)ˣ :=
  have h1 : (u + w) * (u - w) = (a - b) • (1 : CliffordAlgebra Q) := by
    simp only [add_mul, mul_sub, hcomm, hu, hw]; module
  have h2 : (u - w) * (u + w) = (a - b) • (1 : CliffordAlgebra Q) := by
    simp only [sub_mul, mul_add, hcomm, hu, hw]; module
  ⟨u + w, (a - b)⁻¹ • (u - w),
    by rw [Algebra.mul_smul_comm, h1, smul_smul, inv_mul_cancel₀ hd, one_smul],
    by rw [Algebra.smul_mul_assoc, h2, smul_smul, inv_mul_cancel₀ hd, one_smul]⟩

section CharZeroHelpers
variable [CharZero K]

private lemma exists_ne_zero_one_sub_sq_mul (s : K) : ∃ t : K, t ≠ 0 ∧ 1 - t ^ 2 * s ≠ 0 := by
  by_cases h1 : 1 - (1 : K) ^ 2 * s ≠ 0
  · exact ⟨1, one_ne_zero, h1⟩
  · push Not at h1; have hs : s = 1 := by linear_combination -h1
    exact ⟨2, two_ne_zero, by rw [hs]; norm_num⟩

private lemma exists_ne_zero_add_sq_mul {a : K} (ha : a ≠ 0) (b : K) :
    ∃ t : K, t ≠ 0 ∧ a + t ^ 2 * b ≠ 0 := by
  obtain ⟨t, ht, hd⟩ := exists_ne_zero_one_sub_sq_mul (-(a⁻¹ * b))
  have heq : a + t ^ 2 * b = a * (1 - t ^ 2 * -(a⁻¹ * b)) := by
    calc a + t ^ 2 * b = a + t ^ 2 * (a * (a⁻¹ * b)) := by rw [mul_inv_cancel_left₀ ha]
      _ = a * (1 - t ^ 2 * -(a⁻¹ * b)) := by ring
  exact ⟨t, ht, heq ▸ mul_ne_zero ha hd⟩

private lemma not_mem_pPlusMinus_of_even_add_odd [Invertible (2 : K)] {Q : QuadraticForm K V}
    {u w : CliffordAlgebra Q} (hu0 : u ≠ 0) (hw0 : w ≠ 0) (hu : involute u = u)
    (hw : involute w = -w) {S : (CliffordAlgebra Q)ˣ} (hS : S.val = u + w) :
    S ∉ pPlusMinus Q := fun hSp ↦ by
  rcases mem_pPlusMinus_iff_involute.mp hSp with hp | hn
  · rw [hS, map_add, hu, hw] at hp
    exact hw0 ((smul_eq_zero.mp (show (2 : K) • w = 0 by
      linear_combination (norm := module) -hp)).resolve_left two_ne_zero)
  · rw [hS, map_add, hu, hw] at hn
    exact hu0 ((smul_eq_zero.mp (show (2 : K) • u = 0 by
      linear_combination (norm := module) hn)).resolve_left two_ne_zero)
end CharZeroHelpers

section FiniteDimHelpers
variable [Invertible (2 : K)] [FiniteDimensional K V] {Q : QuadraticForm K V}

private lemma quatSubspace_eq_gradeSubmodule_of_finrank_le_three (hn : finrank K V ≤ 3)
    (k : ZMod 4) : quatSubspace Q k = gradeSubmodule Q k.val := by
  rw [quatSubspace_eq_iSup_gradeSubmodule]
  refine le_antisymm (iSup_le fun j ↦ ?_)
    (le_iSup_of_le ⟨k.val, ZMod.natCast_zmod_val k⟩ le_rfl)
  by_cases hj : j.1 < 4
  · have hmod := congrArg ZMod.val j.2
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hj] at hmod
    exact le_of_eq (congrArg (gradeSubmodule Q) hmod)
  · rw [gradeSubmodule_eq_bot_of_finrank_lt Q (by omega)]; exact bot_le

private lemma mem_center_of_finrank_le_one (hQ : Q.Nondegenerate) (hn : finrank K V ≤ 1)
    (x : CliffordAlgebra Q) : x ∈ Subalgebra.center K (CliffordAlgebra Q) := by
  obtain ⟨b, hortho, _⟩ := hQ.exists_orthogonal_basis
  have hb : (QuadraticMap.associated Q).IsOrthoᵢ b := fun i j hij ↦
    QuadraticMap.associated_isOrtho.mpr (hortho i j hij)
  rw [← (basis Q b).sum_repr x]
  refine Subalgebra.sum_mem _ fun s _ ↦ Subalgebra.smul_mem _ ?_ _
  have hsc : s.card ≤ 1 := (Finset.card_le_univ s).trans (by simpa using hn)
  rcases Nat.eq_zero_or_pos s.card with hc0 | hcpos
  · rw [Finset.card_eq_zero.mp hc0, basis_empty]; exact Subalgebra.one_mem _
  · have hn1 : finrank K V = 1 := by
      have := Finset.card_le_univ s; rw [Fintype.card_fin] at this; omega
    have hs_eq : s = Finset.univ := Finset.eq_univ_of_card s (by rw [Fintype.card_fin]; omega)
    rw [hs_eq]
    exact basis_univ_mem_center_of_odd_card hb (by rw [Fintype.card_fin, hn1]; decide)

private lemma odd_zmod4_eq_one_or_three {n : ℕ} (hodd : Odd n) :
    (n : ZMod 4) = 1 ∨ (n : ZMod 4) = 3 := by
  obtain ⟨k, rfl⟩ := hodd
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · left; rw [show 2 * (m + m) + 1 = 4 * m + 1 by omega, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, show (4 : ZMod 4) = 0 by decide, zero_mul, zero_add, Nat.cast_one]
  · right; rw [show 2 * (2 * m + 1) + 1 = 4 * m + 3 by omega, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, show (4 : ZMod 4) = 0 by decide, zero_mul, zero_add]; rfl

private lemma even_zmod4_ne_one_and_three {n : ℕ} (heven : Even n) :
    (n : ZMod 4) ≠ 1 ∧ (n : ZMod 4) ≠ 3 := by
  obtain ⟨k, rfl⟩ := heven
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m + (m + m) = 4 * m by omega, Nat.cast_mul, Nat.cast_ofNat,
      show (4 : ZMod 4) = 0 by decide, zero_mul]; decide
  · rw [show 2 * m + 1 + (2 * m + 1) = 4 * m + 2 by omega, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, show (4 : ZMod 4) = 0 by decide, zero_mul, zero_add]; decide

omit [FiniteDimensional K V] in
private lemma triple_basis_prod_eq_ι {I : Type*} [LinearOrder I] {b : Basis I K V}
    (hb : (QuadraticMap.associated Q).IsOrthoᵢ b) (haniso : ∀ k, Q (b k) ≠ 0)
    {s₁ s₂ s₃ : Finset I} {i : I} (hs : (s₁ ∆ s₂) ∆ s₃ = {i}) :
    ∃ c : K, c ≠ 0 ∧ [c⁻¹ • basis Q b s₁, basis Q b s₂, basis Q b s₃].prod = ι Q (b i) := by
  have hne1 : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  let c₁ : K := (-1 : K) ^ (∑ x ∈ s₁, (s₂.filter (· < x)).card) * ∏ x ∈ s₁ ∩ s₂, Q (b x)
  let c₂ : K := (-1 : K) ^ (∑ x ∈ s₁ ∆ s₂, (s₃.filter (· < x)).card) *
    ∏ x ∈ (s₁ ∆ s₂) ∩ s₃, Q (b x)
  have hc : c₁ * c₂ ≠ 0 := mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ hne1) (Finset.prod_ne_zero_iff.mpr fun x _ ↦ haniso x))
    (mul_ne_zero (pow_ne_zero _ hne1) (Finset.prod_ne_zero_iff.mpr fun x _ ↦ haniso x))
  have hbi : basis Q b {i} = ι Q (b i) := by
    rw [show ({i} : Finset I) = insert i ∅ from rfl,
      basis_insert_of_forall_lt hb (by simp), basis_empty, mul_one]
  refine ⟨c₁ * c₂, hc, ?_⟩
  simp only [List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]
  rw [Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, basis_mul_basis hb s₁ s₂,
    Algebra.smul_mul_assoc, basis_mul_basis hb (s₁ ∆ s₂) s₃, hs, hbi, smul_smul, smul_smul]
  change ((c₁ * c₂)⁻¹ * c₁ * c₂) • ι Q (b i) = ι Q (b i)
  rw [mul_assoc (c₁ * c₂)⁻¹ c₁ c₂, inv_mul_cancel₀ hc, one_smul]

omit [FiniteDimensional K V] in
private lemma exists_list_grade_three_prod_eq_ι {b : Basis (Fin (finrank K V)) K V}
    (hb : (QuadraticMap.associated Q).IsOrthoᵢ b) (haniso : ∀ k, Q (b k) ≠ 0)
    (hn : 4 ≤ finrank K V) (i : Fin (finrank K V)) :
    ∃ l : List (CliffordAlgebra Q),
      Odd l.length ∧ (∀ u ∈ l, u ∈ gradeSubmodule Q 3) ∧ l.prod = ι Q (b i) := by
  obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq (n := 3)
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; omega)
  obtain ⟨j₁, j₂, j₃, hj₁₂, hj₁₃, hj₂₃, rfl⟩ := Finset.card_eq_three.mp ht_card
  have hi₁ : i ≠ j₁ := fun h ↦ (Finset.mem_erase.mp (ht_sub (by simp))).1 h.symm
  have hi₂ : i ≠ j₂ := fun h ↦ (Finset.mem_erase.mp (ht_sub (by simp))).1 h.symm
  have hi₃ : i ≠ j₃ := fun h ↦ (Finset.mem_erase.mp (ht_sub (by simp))).1 h.symm
  let s₁ : Finset (Fin (finrank K V)) := {i, j₁, j₂}
  let s₂ : Finset (Fin (finrank K V)) := {i, j₁, j₃}
  let s₃ : Finset (Fin (finrank K V)) := {i, j₂, j₃}
  have hs : (s₁ ∆ s₂) ∆ s₃ = {i} := by
    ext x; simp only [s₁, s₂, s₃, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
    by_cases hxi : x = i <;> by_cases hx1 : x = j₁ <;>
      by_cases hx2 : x = j₂ <;> by_cases hx3 : x = j₃ <;> simp_all
  obtain ⟨c, _, hprod⟩ := triple_basis_prod_eq_ι hb haniso hs
  have hc1 : s₁.card = 3 := Finset.card_eq_three.mpr ⟨i, j₁, j₂, hi₁, hi₂, hj₁₂, rfl⟩
  have hc2 : s₂.card = 3 := Finset.card_eq_three.mpr ⟨i, j₁, j₃, hi₁, hi₃, hj₁₃, rfl⟩
  have hc3 : s₃.card = 3 := Finset.card_eq_three.mpr ⟨i, j₂, j₃, hi₂, hi₃, hj₂₃, rfl⟩
  refine ⟨[c⁻¹ • basis Q b s₁, basis Q b s₂, basis Q b s₃], ⟨1, rfl⟩, ?_, hprod⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨Submodule.smul_mem _ _ (hc1 ▸ basis_mem_gradeSubmodule Q b s₁),
    hc2 ▸ basis_mem_gradeSubmodule Q b s₂, hc3 ▸ basis_mem_gradeSubmodule Q b s₃⟩

omit [FiniteDimensional K V] in
private lemma exists_list_grade_two_three_prod_eq_ι {b : Basis (Fin (finrank K V)) K V}
    (hb : (QuadraticMap.associated Q).IsOrthoᵢ b) (haniso : ∀ k, Q (b k) ≠ 0)
    (hn : 3 ≤ finrank K V) (i : Fin (finrank K V)) :
    ∃ l : List (CliffordAlgebra Q),
      Odd l.length ∧ (∀ u ∈ l, u ∈ gradeSubmodule Q 2 ∨ u ∈ gradeSubmodule Q 3) ∧
        l.prod = ι Q (b i) := by
  obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq (n := 2)
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; omega)
  obtain ⟨j₁, j₂, hj₁₂, rfl⟩ := Finset.card_eq_two.mp ht_card
  have hi₁ : i ≠ j₁ := fun h ↦ (Finset.mem_erase.mp (ht_sub (by simp))).1 h.symm
  have hi₂ : i ≠ j₂ := fun h ↦ (Finset.mem_erase.mp (ht_sub (by simp))).1 h.symm
  let s₁ : Finset (Fin (finrank K V)) := {i, j₁}
  let s₂ : Finset (Fin (finrank K V)) := {i, j₂}
  let s₃ : Finset (Fin (finrank K V)) := {i, j₁, j₂}
  have hs : (s₁ ∆ s₂) ∆ s₃ = {i} := by
    ext x; simp only [s₁, s₂, s₃, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
    by_cases hxi : x = i <;> by_cases hx1 : x = j₁ <;> by_cases hx2 : x = j₂ <;> simp_all
  obtain ⟨c, _, hprod⟩ := triple_basis_prod_eq_ι hb haniso hs
  have hc1 : s₁.card = 2 := Finset.card_pair hi₁
  have hc2 : s₂.card = 2 := Finset.card_pair hi₂
  have hc3 : s₃.card = 3 := Finset.card_eq_three.mpr ⟨i, j₁, j₂, hi₁, hi₂, hj₁₂, rfl⟩
  refine ⟨[c⁻¹ • basis Q b s₁, basis Q b s₂, basis Q b s₃], ⟨1, rfl⟩, ?_, hprod⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨Or.inl (Submodule.smul_mem _ _ (hc1 ▸ basis_mem_gradeSubmodule Q b s₁)),
    Or.inl (hc2 ▸ basis_mem_gradeSubmodule Q b s₂),
    Or.inr (hc3 ▸ basis_mem_gradeSubmodule Q b s₃)⟩

private lemma mem_one_and_center_of_grade_three (hQ : Q.Nondegenerate) (hn : 4 ≤ finrank K V)
    {X : CliffordAlgebra Q} :
    ((∀ u ∈ gradeSubmodule Q 3, involute X * u = u * X) →
      X ∈ (1 : Submodule K (CliffordAlgebra Q))) ∧
      ((∀ u ∈ gradeSubmodule Q 3, X * u = u * X) →
        X ∈ Subalgebra.center K (CliffordAlgebra Q)) := by
  obtain ⟨b, hortho, haniso⟩ := hQ.exists_orthogonal_basis
  have hb : (QuadraticMap.associated Q).IsOrthoᵢ b := fun i j hij ↦
    QuadraticMap.associated_isOrtho.mpr (hortho i j hij)
  refine ⟨fun hX ↦ gradeSubmodule_zero Q ▸ (mem_gradeSubmodule_zero_of_involute_mul_ι_eq hQ).mp
    (forall_involute_mul_ι_of_basis b fun i ↦ ?_),
    fun hX ↦ mem_center_of_commute_ι (forall_commute_ι_of_basis b fun i ↦ ?_)⟩
  · obtain ⟨l, hodd, hl, hprod⟩ := exists_list_grade_three_prod_eq_ι hb haniso hn i
    exact hprod ▸ involute_mul_list_prod_eq (H := (gradeSubmodule Q 3 : Set _))
      (fun _ hu ↦ gradeSubmodule_mem_even_or_odd hu) hX hl hodd
  · obtain ⟨l, _, hl, hprod⟩ := exists_list_grade_three_prod_eq_ι hb haniso hn i
    exact hprod ▸ commute_list_prod_of_mem hX hl

private lemma mem_one_and_center_of_grade_two_three (hQ : Q.Nondegenerate) (hn : 3 ≤ finrank K V)
    {X : CliffordAlgebra Q} :
    ((∀ u, u ∈ gradeSubmodule Q 2 ∨ u ∈ gradeSubmodule Q 3 → involute X * u = u * X) →
      X ∈ (1 : Submodule K (CliffordAlgebra Q))) ∧
      ((∀ u, u ∈ gradeSubmodule Q 2 ∨ u ∈ gradeSubmodule Q 3 → X * u = u * X) →
        X ∈ Subalgebra.center K (CliffordAlgebra Q)) := by
  obtain ⟨b, hortho, haniso⟩ := hQ.exists_orthogonal_basis
  have hb : (QuadraticMap.associated Q).IsOrthoᵢ b := fun i j hij ↦
    QuadraticMap.associated_isOrtho.mpr (hortho i j hij)
  let H : Set (CliffordAlgebra Q) := {u | u ∈ gradeSubmodule Q 2 ∨ u ∈ gradeSubmodule Q 3}
  refine ⟨fun hX ↦ gradeSubmodule_zero Q ▸ (mem_gradeSubmodule_zero_of_involute_mul_ι_eq hQ).mp
    (forall_involute_mul_ι_of_basis b fun i ↦ ?_),
    fun hX ↦ mem_center_of_commute_ι (forall_commute_ι_of_basis b fun i ↦ ?_)⟩
  · obtain ⟨l, hodd, hl, hprod⟩ := exists_list_grade_two_three_prod_eq_ι hb haniso hn i
    exact hprod ▸ involute_mul_list_prod_eq (H := H)
      (fun _ hu ↦ hu.elim gradeSubmodule_mem_even_or_odd gradeSubmodule_mem_even_or_odd)
      hX hl hodd
  · obtain ⟨l, _, hl, hprod⟩ := exists_list_grade_two_three_prod_eq_ι hb haniso hn i
    exact hprod ▸ commute_list_prod_of_mem (H := H) hX fun u hu ↦ hl u hu
end FiniteDimHelpers
end PrivateFieldHelpers

/-! ### Section 3: The groups `A_±`, `Γ̌^{\overline{12}}`, `Γ̌^{\overline{03}}`, and `B` -/

section SectionThree
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Invertible (2 : K)] [FiniteDimensional K V] {Q : QuadraticForm K V}

/-- Whenever `finrank K V ≢ 1 (mod 4)` (`n ≡ 0, 2, 3 (mod 4)`), `aPlusMinus Q = aGroup Q`. -/
theorem aPlusMinus_eq_aGroup_of_mod_four (hQ : Q.Nondegenerate)
    (hmod : (finrank K V : ZMod 4) ≠ 1) : aPlusMinus Q = aGroup Q := by
  refine le_antisymm (aPlusMinus_le_aGroup Q) fun T hT ↦ ?_
  rcases Nat.even_or_odd (finrank K V) with heven | hodd
  · have hcent : reverseUnit T * T ∈ centerUnits Q := mem_centerUnits_iff.mpr (mem_aGroup_iff.mp hT)
    rwa [centerUnits_eq_scalarUnits_of_even hQ heven,
      reverseUnit_mul_self_mem_scalarUnits_iff] at hcent
  · have hn3 : (finrank K V : ZMod 4) = 3 := (odd_zmod4_eq_one_or_three hodd).resolve_left hmod
    have hmem : reverse T.val * T.val ∈ gradePair Q 0 (finrank K V) := by
      rw [gradePair_zero_top_eq_center Q hQ hodd, Subalgebra.mem_toSubmodule]
      exact mem_aGroup_iff.mp hT
    obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.mp (mem_gradePair_iff.mp hmem)
    have hrev_x : reverse (a + c) = a + c := hac.symm ▸ mem_quatSubspace_zero_sup_one_iff.mp
      (reverse_mul_self_mem_quatSubspace_zero_sup_one T.val)
    have hrev_a : reverse a = a :=
      (mem_quatSubspace_zero_iff.mp (gradeSubmodule_le_quatSubspace Q 0 ha)).2
    have hrev_c : reverse c = -c := (mem_quatSubspace_three_iff.mp
      (hn3 ▸ gradeSubmodule_le_quatSubspace Q (finrank K V) hc)).2
    rw [map_add, hrev_a, hrev_c] at hrev_x
    have hc0 : c = 0 := (isUnit_of_invertible (2 : K)).smul_eq_zero.mp
      (by rw [two_smul]; linear_combination (norm := module) -hrev_x)
    rwa [mem_aPlusMinus_iff, ← gradeSubmodule_zero Q, ← hac, hc0, add_zero]

/-- For `finrank K V ≤ 3`, `pPlusMinus Q ≤ aPlusMinus Q`. -/
theorem pPlusMinus_le_aPlusMinus_of_finrank_le_three (hn : finrank K V ≤ 3) :
    pPlusMinus Q ≤ aPlusMinus Q := fun _ hT ↦ by
  have hmem := reverse_mul_self_mem_quatSubspace_zero_of_mem_pPlusMinus hT
  rwa [quatSubspace_eq_gradeSubmodule_of_finrank_le_three hn 0, ZMod.val_zero,
    gradeSubmodule_zero, ← mem_aPlusMinus_iff] at hmem

/-- The twisted-adjoint stabilizer `Γ̌(C^{\overline{12}})` equals `aPlusMinus Q`. -/
theorem gammaCheck_quatSubspace_one_sup_two (hQ : Q.Nondegenerate) :
    gammaCheck Q (quatSubspace Q 1 ⊔ quatSubspace Q 2) = aPlusMinus Q := by
  refine le_antisymm (fun T hT ↦ ?_) (fun T hT ↦ mem_gammaCheck_iff.mpr fun U hU ↦ ?_)
  · refine mem_aPlusMinus_iff.mpr (gradeSubmodule_zero Q ▸
      (mem_gradeSubmodule_zero_of_involute_mul_ι_eq hQ).mp fun v ↦ ?_)
    have hv : ι Q v ∈ quatSubspace Q 1 ⊔ quatSubspace Q 2 :=
      mem_quatSubspace_one_sup_two_iff.mpr (star_ι v)
    have h := mem_quatSubspace_one_sup_two_iff.mp (mem_gammaCheck_iff.mp hT _ hv)
    rw [star_twistedAd_eq, star_ι, map_neg, map_neg, neg_inj] at h
    exact involute_norm_mul_eq_of_twistedAd_eq (Z := reverseUnit T * T) h
  · have hZ := (scalarUnits Q).inv_mem (reverseUnit_mul_self_mem_scalarUnits_iff.mpr hT)
    rw [mem_quatSubspace_one_sup_two_iff] at hU ⊢
    rw [star_twistedAd_eq, twistedAd_eq_self_of_mem_scalarUnits hZ, hU, map_neg]

/-- The twisted-adjoint stabilizer `Γ̌(C^{\overline{03}})` equals `aPlusMinus Q`. -/
theorem gammaCheck_quatSubspace_zero_sup_three (hQ : Q.Nondegenerate) :
    gammaCheck Q (quatSubspace Q 0 ⊔ quatSubspace Q 3) = aPlusMinus Q := by
  refine le_antisymm ?_ (fun T hT ↦ mem_gammaCheck_iff.mpr fun U hU ↦ ?_)
  · by_cases hn2 : finrank K V ≤ 2
    · rw [quatSubspace_eq_gradeSubmodule_of_finrank_le_three (by omega) 0,
        quatSubspace_eq_gradeSubmodule_of_finrank_le_three (by omega) 3, ZMod.val_zero,
        show (3 : ZMod 4).val = 3 from rfl,
        gradeSubmodule_eq_bot_of_finrank_lt Q (by omega : finrank K V < 3), sup_bot_eq,
        gammaCheck_gradeSubmodule_zero Q]
      exact pPlusMinus_le_aPlusMinus_of_finrank_le_three (by omega)
    · by_cases hn3 : finrank K V = 3
      · rw [quatSubspace_eq_gradeSubmodule_of_finrank_le_three (by omega) 0,
          quatSubspace_eq_gradeSubmodule_of_finrank_le_three (by omega) 3, ZMod.val_zero,
          show (3 : ZMod 4).val = 3 from rfl, ← hn3, ← gradePair_def,
          gammaCheck_gradePair_zero_top hQ, pGroup_def, sup_le_iff]
        refine ⟨?_, pPlusMinus_le_aPlusMinus_of_finrank_le_three (by omega)⟩
        rw [aPlusMinus_eq_aGroup_of_mod_four hQ (by rw [hn3]; decide)]
        exact fun W hW ↦ mem_aGroup_iff.mpr (Subalgebra.mul_mem _
          (reverse_mem_center_of_mem_center (mem_centerUnits_iff.mp hW))
          (mem_centerUnits_iff.mp hW))
      · exact fun T hT ↦ mem_aPlusMinus_iff.mpr
          ((mem_one_and_center_of_grade_three hQ (by omega)).1 fun u hu ↦ by
            have hu03 : u ∈ quatSubspace Q 0 ⊔ quatSubspace Q 3 :=
              Submodule.mem_sup_right (gradeSubmodule_le_quatSubspace Q 3 hu)
            have h := mem_quatSubspace_zero_sup_three_iff.mp (mem_gammaCheck_iff.mp hT u hu03)
            rw [star_twistedAd_eq, mem_quatSubspace_zero_sup_three_iff.mp hu03] at h
            exact involute_norm_mul_eq_of_twistedAd_eq (Z := reverseUnit T * T) h)
  · have hZ := (scalarUnits Q).inv_mem (reverseUnit_mul_self_mem_scalarUnits_iff.mpr hT)
    rw [mem_quatSubspace_zero_sup_three_iff] at hU ⊢
    rw [star_twistedAd_eq, twistedAd_eq_self_of_mem_scalarUnits hZ, hU]

/-- Combined equality `A_± = Γ̌(C^{\overline{12}}) = Γ̌(C^{\overline{03}})`. -/
theorem aPlusMinus_eq_gammaCheck_quatSubspace_one_two_and_zero_three (hQ : Q.Nondegenerate) :
    aPlusMinus Q = gammaCheck Q (quatSubspace Q 1 ⊔ quatSubspace Q 2) ∧
      aPlusMinus Q = gammaCheck Q (quatSubspace Q 0 ⊔ quatSubspace Q 3) :=
  ⟨(gammaCheck_quatSubspace_one_sup_two hQ).symm,
    (gammaCheck_quatSubspace_zero_sup_three hQ).symm⟩

/-- For `finrank K V ≤ 2`, `aPlusMinus Q` coincides with `pPlusMinus Q`. -/
theorem aPlusMinus_eq_pPlusMinus_of_finrank_le_two (hQ : Q.Nondegenerate)
    (hn : finrank K V ≤ 2) : aPlusMinus Q = pPlusMinus Q := by
  rw [← gammaCheck_quatSubspace_zero_sup_three hQ,
    quatSubspace_eq_gradeSubmodule_of_finrank_le_three (by omega) 0,
    quatSubspace_eq_gradeSubmodule_of_finrank_le_three (by omega) 3, ZMod.val_zero,
    show (3 : ZMod 4).val = 3 from rfl,
    gradeSubmodule_eq_bot_of_finrank_lt Q (by omega : finrank K V < 3), sup_bot_eq,
    gammaCheck_gradeSubmodule_zero Q]

/-- For even dimension `finrank K V ≤ 2` (`n = 0, 2`), `P^± = P = A_± = A`. -/
theorem pPlusMinus_eq_pGroup_eq_aPlusMinus_eq_aGroup_of_even_le_two (hQ : Q.Nondegenerate)
    (heven : Even (finrank K V)) (hn : finrank K V ≤ 2) :
    pPlusMinus Q = pGroup Q ∧ pGroup Q = aPlusMinus Q ∧ aPlusMinus Q = aGroup Q := by
  have hp := pPlusMinus_eq_pGroup_of_even hQ heven
  have ha := aPlusMinus_eq_pPlusMinus_of_finrank_le_two hQ hn
  exact ⟨hp, hp.symm.trans ha.symm,
    aPlusMinus_eq_aGroup_of_mod_four hQ (even_zmod4_ne_one_and_three heven).1⟩

/-- In dimension `finrank K V = 3`, `P = A_± = A`. -/
theorem pGroup_eq_aPlusMinus_and_aGroup_of_finrank_eq_three (hQ : Q.Nondegenerate)
    (hn : finrank K V = 3) : pGroup Q = aPlusMinus Q ∧ aPlusMinus Q = aGroup Q := by
  refine ⟨?_, aPlusMinus_eq_aGroup_of_mod_four hQ (by rw [hn]; decide)⟩
  rw [← gammaCheck_gradePair_zero_top hQ, gradePair_def, hn, ← ZMod.val_zero,
    ← show (3 : ZMod 4).val = 3 from rfl,
    ← quatSubspace_eq_gradeSubmodule_of_finrank_le_three (by omega) 0,
    ← quatSubspace_eq_gradeSubmodule_of_finrank_le_three (by omega) 3,
    gammaCheck_quatSubspace_zero_sup_three hQ]

/-- For `finrank K V ≤ 3`, `aGroup Q` coincides with `pGroup Q`. -/
theorem aGroup_eq_pGroup_of_finrank_le_three (hQ : Q.Nondegenerate) (hn : finrank K V ≤ 3) :
    aGroup Q = pGroup Q := by
  rcases Nat.even_or_odd (finrank K V) with heven | hodd
  · obtain ⟨_, hpa, haa⟩ := pPlusMinus_eq_pGroup_eq_aPlusMinus_eq_aGroup_of_even_le_two hQ heven
      (by obtain ⟨k, hk⟩ := heven; omega)
    exact haa.symm.trans hpa.symm
  · rcases (show finrank K V = 1 ∨ finrank K V = 3 by obtain ⟨k, hk⟩ := hodd; omega) with hn1 | hn3
    · have ha : aGroup Q = ⊤ := eq_top_iff.mpr fun T _ ↦
        mem_aGroup_iff.mpr (mem_center_of_finrank_le_one hQ (by omega) _)
      have hp : pGroup Q = ⊤ := eq_top_iff.mpr fun T _ ↦
        (pGroup_def Q ▸ le_sup_left : centerUnits Q ≤ pGroup Q)
          (mem_centerUnits_iff.mpr (mem_center_of_finrank_le_one hQ (by omega) _))
      exact ha.trans hp.symm
    · obtain ⟨hpa, haa⟩ := pGroup_eq_aPlusMinus_and_aGroup_of_finrank_eq_three hQ hn3
      exact haa.symm.trans hpa.symm

/-- For `finrank K V ≤ 2`, `bPlusMinus Q = ⊤`. -/
theorem bPlusMinus_eq_top_of_finrank_le_two (hn : finrank K V ≤ 2) : bPlusMinus Q = ⊤ := by
  rw [eq_top_iff]; intro T _
  have hmem := star_mul_self_mem_quatSubspace_zero_sup_three T.val
  rwa [quatSubspace_eq_gradeSubmodule_of_finrank_le_three (by omega) 0,
    quatSubspace_eq_gradeSubmodule_of_finrank_le_three (by omega) 3, ZMod.val_zero,
    show (3 : ZMod 4).val = 3 from rfl,
    gradeSubmodule_eq_bot_of_finrank_lt Q (by omega : finrank K V < 3), sup_bot_eq,
    gradeSubmodule_zero, ← mem_bPlusMinus_iff] at hmem

/-- For `finrank K V ≤ 2`, `bGroup Q = ⊤`. -/
theorem bGroup_eq_top_of_finrank_le_two (hn : finrank K V ≤ 2) : bGroup Q = ⊤ :=
  eq_top_iff.mpr (bPlusMinus_eq_top_of_finrank_le_two (Q := Q) hn ▸ bPlusMinus_le_bGroup Q)

/-- For `finrank K V ≤ 3` and nondegenerate `Q`, `bGroup Q = ⊤`. -/
theorem bGroup_eq_top_of_finrank_le_three (hQ : Q.Nondegenerate) (hn : finrank K V ≤ 3) :
    bGroup Q = ⊤ := by
  by_cases hn2 : finrank K V ≤ 2
  · exact bGroup_eq_top_of_finrank_le_two hn2
  · have hn3 : finrank K V = 3 := by omega
    rw [eq_top_iff]; intro T _
    have hmem := star_mul_self_mem_quatSubspace_zero_sup_three T.val
    rwa [quatSubspace_eq_gradeSubmodule_of_finrank_le_three hn 0,
      quatSubspace_eq_gradeSubmodule_of_finrank_le_three hn 3, ZMod.val_zero,
      show (3 : ZMod 4).val = 3 from rfl, ← hn3, ← gradePair_def,
      gradePair_zero_top_eq_center Q hQ (by rw [hn3]; decide), Subalgebra.mem_toSubmodule,
      ← mem_bGroup_iff] at hmem

/-- The adjoint stabilizer `Γ(C^{\overline{12}})` equals `bGroup Q`. -/
theorem gammaAdj_quatSubspace_one_sup_two (Q : QuadraticForm K V) :
    gammaAdj Q (quatSubspace Q 1 ⊔ quatSubspace Q 2) = bGroup Q := by
  refine le_antisymm (fun T hT ↦ ?_) (fun T hT ↦ mem_gammaAdj_iff.mpr fun U hU ↦ ?_)
  · refine mem_bGroup_iff.mpr (mem_center_of_commute_ι fun v ↦ ?_)
    have hv : ι Q v ∈ quatSubspace Q 1 ⊔ quatSubspace Q 2 :=
      mem_quatSubspace_one_sup_two_iff.mpr (star_ι v)
    have h := mem_quatSubspace_one_sup_two_iff.mp (mem_gammaAdj_iff.mp hT _ hv)
    rw [star_ad_eq, star_ι, map_neg, map_neg, neg_inj] at h
    exact norm_mul_eq_of_ad_eq (Z := starUnit T * T) h
  · have hZ : (starUnit T * T)⁻¹ ∈ (centerUnits Q : Set _) :=
      (centerUnits Q).inv_mem (mem_centerUnits_iff.mpr (mem_bGroup_iff.mp hT))
    rw [← ker_ad_eq_centerUnits Q] at hZ
    rw [mem_quatSubspace_one_sup_two_iff] at hU ⊢; rw [star_ad_eq, hZ (star U), hU, map_neg]

/-- The adjoint stabilizer `Γ(C^{\overline{03}})` equals `bGroup Q`. -/
theorem gammaAdj_quatSubspace_zero_sup_three (hQ : Q.Nondegenerate) :
    gammaAdj Q (quatSubspace Q 0 ⊔ quatSubspace Q 3) = bGroup Q := by
  refine le_antisymm ?_ (fun T hT ↦ mem_gammaAdj_iff.mpr fun U hU ↦ ?_)
  · by_cases hn3 : finrank K V ≤ 3
    · rw [bGroup_eq_top_of_finrank_le_three hQ hn3]; exact le_top
    · exact fun T hT ↦ mem_bGroup_iff.mpr
        ((mem_one_and_center_of_grade_three hQ (by omega)).2 fun u hu ↦ by
          have hu03 : u ∈ quatSubspace Q 0 ⊔ quatSubspace Q 3 :=
            Submodule.mem_sup_right (gradeSubmodule_le_quatSubspace Q 3 hu)
          have h := mem_quatSubspace_zero_sup_three_iff.mp (mem_gammaAdj_iff.mp hT u hu03)
          rw [star_ad_eq, mem_quatSubspace_zero_sup_three_iff.mp hu03] at h
          exact norm_mul_eq_of_ad_eq (Z := starUnit T * T) h)
  · have hZ : (starUnit T * T)⁻¹ ∈ (centerUnits Q : Set _) :=
      (centerUnits Q).inv_mem (mem_centerUnits_iff.mpr (mem_bGroup_iff.mp hT))
    rw [← ker_ad_eq_centerUnits Q] at hZ
    rw [mem_quatSubspace_zero_sup_three_iff] at hU ⊢; rw [star_ad_eq, hZ (star U), hU]

/-- Combined equality `B = Γ(C^{\overline{12}}) = Γ(C^{\overline{03}})`. -/
theorem bGroup_eq_gammaAdj_quatSubspace_one_two_and_zero_three (hQ : Q.Nondegenerate) :
    bGroup Q = gammaAdj Q (quatSubspace Q 1 ⊔ quatSubspace Q 2) ∧
      bGroup Q = gammaAdj Q (quatSubspace Q 0 ⊔ quatSubspace Q 3) :=
  ⟨(gammaAdj_quatSubspace_one_sup_two Q).symm,
    (gammaAdj_quatSubspace_zero_sup_three hQ).symm⟩
end SectionThree

/-! ### Section 4: The groups `B_±`, `Γ̌^{\overline{01}}`, `Γ̌^{\overline{23}}`, and `A` -/

section SectionFour
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Invertible (2 : K)] [FiniteDimensional K V] {Q : QuadraticForm K V}

/-- Whenever `finrank K V ≢ 3 (mod 4)` (`n ≡ 0, 1, 2 (mod 4)`), `bPlusMinus Q = bGroup Q`. -/
theorem bPlusMinus_eq_bGroup_of_mod_four (hQ : Q.Nondegenerate)
    (hmod : (finrank K V : ZMod 4) ≠ 3) : bPlusMinus Q = bGroup Q := by
  refine le_antisymm (bPlusMinus_le_bGroup Q) fun T hT ↦ ?_
  rcases Nat.even_or_odd (finrank K V) with heven | hodd
  · have hcent : starUnit T * T ∈ centerUnits Q := mem_centerUnits_iff.mpr (mem_bGroup_iff.mp hT)
    rwa [centerUnits_eq_scalarUnits_of_even hQ heven,
      starUnit_mul_self_mem_scalarUnits_iff] at hcent
  · have hn1 : (finrank K V : ZMod 4) = 1 := (odd_zmod4_eq_one_or_three hodd).resolve_right hmod
    have hmem : star T.val * T.val ∈ gradePair Q 0 (finrank K V) := by
      rw [gradePair_zero_top_eq_center Q hQ hodd, Subalgebra.mem_toSubmodule]
      exact mem_bGroup_iff.mp hT
    obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.mp (mem_gradePair_iff.mp hmem)
    have hstar_x : star (a + c) = a + c := hac.symm ▸ mem_quatSubspace_zero_sup_three_iff.mp
      (star_mul_self_mem_quatSubspace_zero_sup_three T.val)
    have hstar_a : star a = a := mem_quatSubspace_zero_sup_three_iff.mp
      (Submodule.mem_sup_left (gradeSubmodule_le_quatSubspace Q 0 ha))
    have hstar_c : star c = -c := mem_quatSubspace_one_sup_two_iff.mp
      (Submodule.mem_sup_left (hn1 ▸ gradeSubmodule_le_quatSubspace Q (finrank K V) hc))
    rw [star_add, hstar_a, hstar_c] at hstar_x
    have hc0 : c = 0 := (isUnit_of_invertible (2 : K)).smul_eq_zero.mp
      (by rw [two_smul]; linear_combination (norm := module) -hstar_x)
    rwa [mem_bPlusMinus_iff, ← gradeSubmodule_zero Q, ← hac, hc0, add_zero]

/-- In characteristic zero and dimension `finrank K V ≥ 1`, `pPlusMinus Q ≠ bPlusMinus Q`. -/
theorem pPlusMinus_ne_bPlusMinus (hQ : Q.Nondegenerate) [CharZero K] (hn : 1 ≤ finrank K V) :
    pPlusMinus Q ≠ bPlusMinus Q := by
  obtain ⟨b, _, haniso⟩ := hQ.exists_orthogonal_basis
  let i₀ : Fin (finrank K V) := ⟨0, hn⟩
  let e₀ : CliffordAlgebra Q := ι Q (b i₀)
  let s : K := Q (b i₀)
  have he₀_sq : e₀ * e₀ = s • (1 : CliffordAlgebra Q) := by
    rw [ι_sq_scalar, Algebra.algebraMap_eq_smul_one]
  obtain ⟨t, ht, hd⟩ := exists_ne_zero_one_sub_sq_mul s
  let S : (CliffordAlgebra Q)ˣ := commDiffSqUnit (u := 1) (w := t • e₀) (a := 1) (b := t ^ 2 * s)
    (by rw [one_mul, mul_one]) (by simp)
    (by rw [smul_mul_assoc, Algebra.mul_smul_comm, he₀_sq, smul_smul, smul_smul, sq, mul_assoc]) hd
  have hS_b : S ∈ bPlusMinus Q := mem_bPlusMinus_iff.mpr (Submodule.mem_one.mpr ⟨1 - t ^ 2 * s, by
    change algebraMap K _ _ = star (1 + t • ι Q (b i₀)) * (1 + t • e₀)
    rw [star_add, star_one, CliffordAlgebra.star_smul, star_ι, smul_neg, ← sub_eq_add_neg,
      show ι Q (b i₀) = e₀ from rfl]
    simp only [sub_mul, mul_add, one_mul, mul_one, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      smul_smul, he₀_sq, Algebra.algebraMap_eq_smul_one]; module⟩)
  have h1_ne : (1 : CliffordAlgebra Q) ≠ 0 := fun h ↦
    one_ne_zero (algebraMap_injective Q ((map_one _).trans (h.trans (map_zero _).symm)))
  have hw_ne : t • e₀ ≠ 0 := smul_ne_zero ht fun h ↦ haniso i₀ (algebraMap_injective Q (by
    rw [map_zero, Algebra.algebraMap_eq_smul_one, ← he₀_sq, h, mul_zero]))
  have hS_not_p := not_mem_pPlusMinus_of_even_add_odd h1_ne hw_ne (map_one involute)
    (by change involute (t • ι Q (b i₀)) = _; rw [map_smul, involute_ι, smul_neg])
    (S := S) rfl
  exact fun heq ↦ hS_not_p (heq.symm ▸ hS_b)

/-- In characteristic zero and dimension `n = 1` or `n = 2`,
`pPlusMinus Q = aPlusMinus Q ≠ bPlusMinus Q = ⊤`. -/
theorem pPlusMinus_eq_aPlusMinus_ne_bPlusMinus_eq_top_of_one_or_two (hQ : Q.Nondegenerate)
    [CharZero K] (hn : finrank K V = 1 ∨ finrank K V = 2) :
    pPlusMinus Q = aPlusMinus Q ∧ aPlusMinus Q ≠ bPlusMinus Q ∧ bPlusMinus Q = ⊤ := by
  have hpa := (aPlusMinus_eq_pPlusMinus_of_finrank_le_two hQ (by omega)).symm
  exact ⟨hpa, hpa ▸ pPlusMinus_ne_bPlusMinus hQ (by omega),
    bPlusMinus_eq_top_of_finrank_le_two (by omega)⟩

/-- In characteristic zero and dimension `finrank K V ≥ 3`, `pPlusMinus Q`, `aPlusMinus Q`, and
`bPlusMinus Q` are pairwise distinct. -/
theorem pPlusMinus_aPlusMinus_bPlusMinus_pairwise_ne (hQ : Q.Nondegenerate) [CharZero K]
    (hn : 3 ≤ finrank K V) :
    pPlusMinus Q ≠ aPlusMinus Q ∧ pPlusMinus Q ≠ bPlusMinus Q ∧ aPlusMinus Q ≠ bPlusMinus Q := by
  obtain ⟨b, hortho, haniso⟩ := hQ.exists_orthogonal_basis
  have hb : (QuadraticMap.associated Q).IsOrthoᵢ b := fun i j hij ↦
    QuadraticMap.associated_isOrtho.mpr (hortho i j hij)
  let i₀ : Fin (finrank K V) := ⟨0, by omega⟩
  let i₁ : Fin (finrank K V) := ⟨1, by omega⟩
  let i₂ : Fin (finrank K V) := ⟨2, by omega⟩
  have h01 : i₀ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₀, i₁])
  have h02 : i₀ ≠ i₂ := Fin.ne_of_val_ne (by simp [i₀, i₂])
  have h12 : i₁ ≠ i₂ := Fin.ne_of_val_ne (by simp [i₁, i₂])
  let e₀ : CliffordAlgebra Q := ι Q (b i₀)
  let B : CliffordAlgebra Q := ι Q (b i₁) * ι Q (b i₂)
  let q₁₂ : K := Q (b i₁) * Q (b i₂)
  have he₀_B : e₀ * B = B * e₀ := by
    dsimp only [e₀, B]; rw [← mul_assoc, ι_mul_ι_of_isOrtho (hortho i₀ i₁ h01), neg_mul, mul_assoc,
      ι_mul_ι_of_isOrtho (hortho i₀ i₂ h02), mul_neg, neg_neg, ← mul_assoc]
  have he₀_sq : e₀ * e₀ = Q (b i₀) • (1 : CliffordAlgebra Q) := by
    rw [ι_sq_scalar, Algebra.algebraMap_eq_smul_one]
  have hB_sq : B * B = (-q₁₂) • (1 : CliffordAlgebra Q) := by
    dsimp only [B, q₁₂]
    calc (ι Q (b i₁) * ι Q (b i₂)) * (ι Q (b i₁) * ι Q (b i₂))
        = ι Q (b i₁) * (ι Q (b i₂) * ι Q (b i₁)) * ι Q (b i₂) := by simp only [mul_assoc]
      _ = -(ι Q (b i₁) * (ι Q (b i₁) * ι Q (b i₂)) * ι Q (b i₂)) := by
          rw [ι_mul_ι_of_isOrtho (hortho i₂ i₁ h12.symm), mul_neg, neg_mul]
      _ = -((ι Q (b i₁) * ι Q (b i₁)) * (ι Q (b i₂) * ι Q (b i₂))) := by simp only [mul_assoc]
      _ = (-q₁₂) • (1 : CliffordAlgebra Q) := by
          rw [ι_sq_scalar, ι_sq_scalar, ← map_mul, ← map_neg, Algebra.algebraMap_eq_smul_one]
  obtain ⟨t, ht, hd⟩ := exists_ne_zero_add_sq_mul (haniso i₀) q₁₂
  let T : (CliffordAlgebra Q)ˣ := commDiffSqUnit (u := e₀) (w := t • B)
    (a := Q (b i₀)) (b := -(t ^ 2 * q₁₂))
    (by rw [Algebra.mul_smul_comm, he₀_B, Algebra.smul_mul_assoc]) he₀_sq
    (by rw [smul_mul_assoc, Algebra.mul_smul_comm, hB_sq, smul_smul, smul_smul]; module)
    (by rwa [sub_neg_eq_add])
  have hT_a : T ∈ aPlusMinus Q := mem_aPlusMinus_iff.mpr
    (Submodule.mem_one.mpr ⟨Q (b i₀) + t ^ 2 * q₁₂, by
      have hrev : reverse T.val = e₀ - t • B := by
        change reverse (ι Q (b i₀) + t • (ι Q (b i₁) * ι Q (b i₂))) = e₀ - t • B
        rw [map_add, map_smul, reverse_ι, reverse.map_mul, reverse_ι, reverse_ι,
          ι_mul_ι_of_isOrtho (hortho i₂ i₁ h12.symm), smul_neg, sub_eq_add_neg]
      change algebraMap K _ _ = reverse T.val * T.val
      rw [hrev, show T.val = e₀ + t • B from rfl]
      simp only [sub_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, he₀_B,
        he₀_sq, hB_sq, smul_smul, Algebra.algebraMap_eq_smul_one]; module⟩)
  have hu_ne : t • B ≠ 0 := smul_ne_zero ht fun h ↦
    mul_ne_zero (haniso i₁) (haniso i₂) (neg_eq_zero.mp (algebraMap_injective Q (by
      rw [map_zero, Algebra.algebraMap_eq_smul_one, ← hB_sq, h, mul_zero])))
  have hw_ne : e₀ ≠ 0 := fun h ↦ haniso i₀ (algebraMap_injective Q (by
    rw [map_zero, Algebra.algebraMap_eq_smul_one, ← he₀_sq, h, mul_zero]))
  have hT_not_p := not_mem_pPlusMinus_of_even_add_odd hu_ne hw_ne
    (by change involute (t • (ι Q (b i₁) * ι Q (b i₂))) = _
        rw [map_smul, map_mul, involute_ι, involute_ι, neg_mul_neg])
    (involute_ι (b i₀)) (S := T) (add_comm e₀ (t • B))
  refine ⟨fun heq ↦ hT_not_p (heq.symm ▸ hT_a), pPlusMinus_ne_bPlusMinus hQ (by omega),
    fun heq ↦ ?_⟩
  obtain ⟨r, hr⟩ := Submodule.mem_one.mp (mem_bPlusMinus_iff.mp (heq ▸ hT_a))
  have hstar : star T.val = -(e₀ + t • B) := by
    change star (ι Q (b i₀) + t • (ι Q (b i₁) * ι Q (b i₂))) = -(e₀ + t • B)
    rw [star_add, CliffordAlgebra.star_smul, star_ι, star_mul, star_ι, star_ι, neg_mul_neg,
      ι_mul_ι_of_isOrtho (hortho i₂ i₁ h12.symm), smul_neg, neg_add]
  have hbasis012 : basis Q b {i₀, i₁, i₂} = e₀ * B := by
    have hlt0 : ∀ x ∈ ({i₁, i₂} : Finset (Fin (finrank K V))), i₀ < x := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro x (rfl | rfl) <;> exact Fin.mk_lt_mk.mpr (by omega)
    have hlt1 : ∀ x ∈ ({i₂} : Finset (Fin (finrank K V))), i₁ < x := by
      simp only [Finset.mem_singleton]; rintro x rfl; exact Fin.mk_lt_mk.mpr (by omega)
    rw [basis_insert_of_forall_lt hb hlt0, basis_insert_of_forall_lt hb hlt1,
      show ({i₂} : Finset _) = insert i₂ ∅ from rfl,
      basis_insert_of_forall_lt hb (by simp), basis_empty, mul_one]
  have hsq : star T.val * T.val =
      (-(Q (b i₀) - t ^ 2 * q₁₂)) • basis Q b ∅ - (2 * t) • basis Q b {i₀, i₁, i₂} := by
    rw [hstar, show T.val = e₀ + t • B from rfl, hbasis012, basis_empty]
    simp only [neg_mul, add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      he₀_B, he₀_sq, hB_sq, smul_smul]; module
  have hrepr := congrArg (fun x ↦ (basis Q b).repr x {i₀, i₁, i₂}) (hr.trans hsq)
  have hne_empty : (∅ : Finset (Fin (finrank K V))) ≠ {i₀, i₁, i₂} :=
    (Finset.insert_ne_empty _ _).symm
  rw [Algebra.algebraMap_eq_smul_one, ← basis_empty b] at hrepr
  simp only [map_sub, map_smul, Basis.repr_self, smul_eq_mul, Finsupp.coe_sub, Finsupp.coe_smul,
    Pi.sub_apply, Pi.smul_apply, Finsupp.single_apply, ite_true, ite_eq_right hne_empty,
    mul_zero, mul_one, zero_sub] at hrepr
  exact mul_ne_zero two_ne_zero ht (neg_eq_zero.mp hrepr.symm)

/-- In characteristic zero and dimension `finrank K V = 3`, `pPlusMinus Q < pGroup Q`. -/
theorem pPlusMinus_lt_pGroup_of_finrank_eq_three (hQ : Q.Nondegenerate) [CharZero K]
    (hn : finrank K V = 3) : pPlusMinus Q < pGroup Q := by
  refine lt_of_le_of_ne (pPlusMinus_le_pGroup Q) ?_
  rw [(pGroup_eq_aPlusMinus_and_aGroup_of_finrank_eq_three hQ hn).1]
  exact (pPlusMinus_aPlusMinus_bPlusMinus_pairwise_ne hQ (by omega)).1

/-- The twisted-adjoint stabilizer `Γ̌(C^{\overline{01}})` equals `bPlusMinus Q`. -/
theorem gammaCheck_quatSubspace_zero_sup_one (hQ : Q.Nondegenerate) :
    gammaCheck Q (quatSubspace Q 0 ⊔ quatSubspace Q 1) = bPlusMinus Q := by
  refine le_antisymm (fun T hT ↦ ?_) (fun T hT ↦ mem_gammaCheck_iff.mpr fun U hU ↦ ?_)
  · refine mem_bPlusMinus_iff.mpr (gradeSubmodule_zero Q ▸
      (mem_gradeSubmodule_zero_of_involute_mul_ι_eq hQ).mp fun v ↦ ?_)
    have hv : ι Q v ∈ quatSubspace Q 0 ⊔ quatSubspace Q 1 :=
      mem_quatSubspace_zero_sup_one_iff.mpr (reverse_ι v)
    have h := mem_quatSubspace_zero_sup_one_iff.mp (mem_gammaCheck_iff.mp hT _ hv)
    rw [reverse_twistedAd_eq, reverse_ι] at h
    exact involute_norm_mul_eq_of_twistedAd_eq (Z := starUnit T * T) h
  · have hZ := (scalarUnits Q).inv_mem (starUnit_mul_self_mem_scalarUnits_iff.mpr hT)
    rw [mem_quatSubspace_zero_sup_one_iff] at hU ⊢
    rw [reverse_twistedAd_eq, twistedAd_eq_self_of_mem_scalarUnits hZ, hU]

/-- The twisted-adjoint stabilizer `Γ̌(C^{\overline{23}})` equals `bPlusMinus Q`. -/
theorem gammaCheck_quatSubspace_two_sup_three (hQ : Q.Nondegenerate) :
    gammaCheck Q (quatSubspace Q 2 ⊔ quatSubspace Q 3) = bPlusMinus Q := by
  refine le_antisymm ?_ (fun T hT ↦ mem_gammaCheck_iff.mpr fun U hU ↦ ?_)
  · by_cases hn2 : finrank K V ≤ 2
    · rw [bPlusMinus_eq_top_of_finrank_le_two hn2]; exact le_top
    · exact fun T hT ↦ mem_bPlusMinus_iff.mpr
        ((mem_one_and_center_of_grade_two_three hQ (by omega)).1 fun u hu ↦ by
          have hu23 : u ∈ quatSubspace Q 2 ⊔ quatSubspace Q 3 := hu.elim
            (fun h2 ↦ Submodule.mem_sup_left (gradeSubmodule_le_quatSubspace Q 2 h2))
            (fun h3 ↦ Submodule.mem_sup_right (gradeSubmodule_le_quatSubspace Q 3 h3))
          have h := mem_quatSubspace_two_sup_three_iff.mp (mem_gammaCheck_iff.mp hT u hu23)
          rw [reverse_twistedAd_eq, mem_quatSubspace_two_sup_three_iff.mp hu23,
            map_neg, map_neg, neg_inj] at h
          exact involute_norm_mul_eq_of_twistedAd_eq (Z := starUnit T * T) h)
  · have hZ := (scalarUnits Q).inv_mem (starUnit_mul_self_mem_scalarUnits_iff.mpr hT)
    rw [mem_quatSubspace_two_sup_three_iff] at hU ⊢
    rw [reverse_twistedAd_eq, twistedAd_eq_self_of_mem_scalarUnits hZ, hU, map_neg]

/-- Combined equality `B_± = Γ̌(C^{\overline{01}}) = Γ̌(C^{\overline{23}})`. -/
theorem bPlusMinus_eq_gammaCheck_quatSubspace_zero_one_and_two_three (hQ : Q.Nondegenerate) :
    bPlusMinus Q = gammaCheck Q (quatSubspace Q 0 ⊔ quatSubspace Q 1) ∧
      bPlusMinus Q = gammaCheck Q (quatSubspace Q 2 ⊔ quatSubspace Q 3) :=
  ⟨(gammaCheck_quatSubspace_zero_sup_one hQ).symm,
    (gammaCheck_quatSubspace_two_sup_three hQ).symm⟩

/-- The adjoint stabilizer `Γ(C^{\overline{01}})` equals `aGroup Q`. -/
theorem gammaAdj_quatSubspace_zero_sup_one (Q : QuadraticForm K V) :
    gammaAdj Q (quatSubspace Q 0 ⊔ quatSubspace Q 1) = aGroup Q := by
  refine le_antisymm (fun T hT ↦ ?_) (fun T hT ↦ mem_gammaAdj_iff.mpr fun U hU ↦ ?_)
  · refine mem_aGroup_iff.mpr (mem_center_of_commute_ι fun v ↦ ?_)
    have hv : ι Q v ∈ quatSubspace Q 0 ⊔ quatSubspace Q 1 :=
      mem_quatSubspace_zero_sup_one_iff.mpr (reverse_ι v)
    have h := mem_quatSubspace_zero_sup_one_iff.mp (mem_gammaAdj_iff.mp hT _ hv)
    rw [reverse_ad_eq, reverse_ι] at h
    exact norm_mul_eq_of_ad_eq (Z := reverseUnit T * T) h
  · have hZ : (reverseUnit T * T)⁻¹ ∈ (centerUnits Q : Set _) :=
      (centerUnits Q).inv_mem (mem_centerUnits_iff.mpr (mem_aGroup_iff.mp hT))
    rw [← ker_ad_eq_centerUnits Q] at hZ
    rw [mem_quatSubspace_zero_sup_one_iff] at hU ⊢; rw [reverse_ad_eq, hZ (reverse U), hU]

/-- The adjoint stabilizer `Γ(C^{\overline{23}})` equals `aGroup Q`. -/
theorem gammaAdj_quatSubspace_two_sup_three (hQ : Q.Nondegenerate) :
    gammaAdj Q (quatSubspace Q 2 ⊔ quatSubspace Q 3) = aGroup Q := by
  refine le_antisymm ?_ (fun T hT ↦ mem_gammaAdj_iff.mpr fun U hU ↦ ?_)
  · by_cases hn1 : finrank K V ≤ 1
    · have ha_top : aGroup Q = ⊤ := eq_top_iff.mpr fun T _ ↦
        mem_aGroup_iff.mpr (mem_center_of_finrank_le_one hQ hn1 _)
      rw [ha_top]; exact le_top
    · by_cases hn2 : finrank K V = 2
      · rw [quatSubspace_eq_gradeSubmodule_of_finrank_le_three (by omega) 2,
          quatSubspace_eq_gradeSubmodule_of_finrank_le_three (by omega) 3,
          show (2 : ZMod 4).val = 2 from rfl, show (3 : ZMod 4).val = 3 from rfl,
          gradeSubmodule_eq_bot_of_finrank_lt Q (by omega : finrank K V < 3), sup_bot_eq, ← hn2,
          gammaAdj_gradeSubmodule_top_of_even hQ (by rw [hn2]; decide)]
        exact (pPlusMinus_le_aPlusMinus_of_finrank_le_three (by omega)).trans
          (aPlusMinus_le_aGroup Q)
      · exact fun T hT ↦ mem_aGroup_iff.mpr
          ((mem_one_and_center_of_grade_two_three hQ (by omega)).2 fun u hu ↦ by
            have hu23 : u ∈ quatSubspace Q 2 ⊔ quatSubspace Q 3 := hu.elim
              (fun h2 ↦ Submodule.mem_sup_left (gradeSubmodule_le_quatSubspace Q 2 h2))
              (fun h3 ↦ Submodule.mem_sup_right (gradeSubmodule_le_quatSubspace Q 3 h3))
            have h := mem_quatSubspace_two_sup_three_iff.mp (mem_gammaAdj_iff.mp hT u hu23)
            rw [reverse_ad_eq, mem_quatSubspace_two_sup_three_iff.mp hu23,
              map_neg, map_neg, neg_inj] at h
            exact norm_mul_eq_of_ad_eq (Z := reverseUnit T * T) h)
  · have hZ : (reverseUnit T * T)⁻¹ ∈ (centerUnits Q : Set _) :=
      (centerUnits Q).inv_mem (mem_centerUnits_iff.mpr (mem_aGroup_iff.mp hT))
    rw [← ker_ad_eq_centerUnits Q] at hZ
    rw [mem_quatSubspace_two_sup_three_iff] at hU ⊢
    rw [reverse_ad_eq, hZ (reverse U), hU, map_neg]

/-- Combined equality `A = Γ(C^{\overline{01}}) = Γ(C^{\overline{23}})`. -/
theorem aGroup_eq_gammaAdj_quatSubspace_zero_one_and_two_three (hQ : Q.Nondegenerate) :
    aGroup Q = gammaAdj Q (quatSubspace Q 0 ⊔ quatSubspace Q 1) ∧
      aGroup Q = gammaAdj Q (quatSubspace Q 2 ⊔ quatSubspace Q 3) :=
  ⟨(gammaAdj_quatSubspace_zero_sup_one Q).symm,
    (gammaAdj_quatSubspace_two_sup_three hQ).symm⟩
end SectionFour
end Papers.arxiv_2205_06045
