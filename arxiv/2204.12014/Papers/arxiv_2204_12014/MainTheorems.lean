module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Bender, Debraj Chakrabarti,
   "Polarization identities", arXiv:2204.12014, https://arxiv.org/abs/2204.12014, DOI:
   https://doi.org/10.1016/j.laa.2023.02.006. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_12014.MatrixInvolutions
public import Papers.arxiv_2204_12014.MatrixMoments

import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.RingTheory.SimpleRing.Matrix
import TauCeti.RingTheory.Semisimple.Wedderburn.Presentation

/-!
# Structure of Polarizable Algebras and the Main Polarization Theorems

This module formalizes the structural classification of polarizable real `$*$-algebras`, the
computation of polarization constants, and the two principal theorems of Chase Bender and Debraj
Chakrabarti, *Polarization identities* (`arXiv:2204.12014`):

1. **Proposition 2.5 (`\ref{prop-kappa1}`, `\ref{eq-isom1}`)**:
   `isSemisimpleRing_of_isPolarizable` and `exists_starAlgEquiv_pi_matrix_realDivAlgTag`,
   proving via invariant inner products, Artin--Wedderburn decomposition, Frobenius' theorem,
   central-idempotent block preservation, and `starAlgEquiv_conjTranspose_of_isPolarizable` that
   every polarizable real `$*$-algebra` is `$*$-isomorphic` to a finite `$*$-direct` sum of
   matrix algebras over `ℝ`, `ℂ`, and `ℍ[ℝ]` with standard conjugate-transpose involutions.
2. **Properties and explicit formulas for `polarizationConst` (`\ref{eq-1plusmu}`,
   `\ref{eq-kappa3}`, `\ref{eq-kappacomp}`, `\ref{eq-kappa2}`)**:
   `isUnit_one_add_algebraSecondMoment`, `star_polarizationConst`,
   `polarizationConst_mem_center`, `polarizationConst_eq_of_starAlgEquiv`, and
   `polarizationConst_realDivAlgTag`.
3. **Theorem 1.3 (`\ref{thm-main}`, `\ref{eq-polarization}`) and Theorem 1.4
   (`\ref{thm-kappa}`)**: `polarization_identity_const`, `thm_main`, and `thm_kappa`.

## Main declarations

* `Papers.arxiv_2204_12014.isSemisimpleRing_of_isPolarizable`
* `Papers.arxiv_2204_12014.exists_starAlgEquiv_pi_matrix_realDivAlgTag`
* `Papers.arxiv_2204_12014.isUnit_one_add_algebraSecondMoment`
* `Papers.arxiv_2204_12014.star_polarizationConst`
* `Papers.arxiv_2204_12014.polarizationConst_mem_center`
* `Papers.arxiv_2204_12014.polarizationConst_eq_of_starAlgEquiv`
* `Papers.arxiv_2204_12014.polarizationConst_realDivAlgTag`
* `Papers.arxiv_2204_12014.polarization_identity_const`
* `Papers.arxiv_2204_12014.thm_main`
* `Papers.arxiv_2204_12014.thm_kappa`

## Source correspondence

* `polarization.tex` (`arXiv:2204.12014`):
  - Proposition `\label{prop-kappa1}` / `\label{eq-isom1}` (lines 736–775):
    `isSemisimpleRing_of_isPolarizable`, `exists_starAlgEquiv_pi_matrix_realDivAlgTag`.
  - Section 3.4, Equations `\label{eq-1plusmu}` and `\label{eq-kappa3}` (lines 1105–1140):
    `isUnit_one_add_algebraSecondMoment`, `polarizationConst_eq_of_starAlgEquiv`.
  - Theorem `\label{thm-main}` / `\label{eq-polarization}` (lines 313–327, 1105–1138):
    `polarization_identity_const`, `thm_main`.
  - Theorem `\label{thm-kappa}` / `\label{eq-isom}` / `\label{eq-kappacomp}` (lines 364–374,
    1123–1140) and Equation `\label{eq-kappa2}` (lines 1311–1315):
    `thm_kappa`, `polarizationConst_realDivAlgTag`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Topology
open scoped Matrix Quaternion

namespace Papers.arxiv_2204_12014

/-! ### 1. Semisimplicity and Wedderburn `$*$-decomposition` (Proposition 2.5) -/

section StructureTheorem

/-- Every polarizable real `$*$-algebra` is semisimple as a left module over itself
(`IsSemisimpleRing A`, proof of Proposition 2.5 `\ref{prop-kappa1}`). -/
theorem isSemisimpleRing_of_isPolarizable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    (hA : IsPolarizable A) : IsSemisimpleRing A := by
  have _ : CompactSpace (unitary A) := ((isPolarizable_def A).mp hA).1
  have _ : CompactSpace (⊤ : Subgroup (unitary A)) :=
    (Homeomorph.Set.univ (unitary A)).symm.compactSpace
  have hgen : GeneratesStarAlgebra (⊤ : Subgroup (unitary A)) :=
    ((isPolarizable_def A).mp hA).2
  obtain ⟨B, hB_symm, hB_pos, hB_adj⟩ :=
    exists_invariant_inner_product (⊤ : Subgroup (unitary A)) hgen
  refine (isSemisimpleModule_iff A A).mpr ⟨fun J ↦ ?_⟩
  let J₀ : Submodule ℝ A := J.restrictScalars ℝ
  let K₀ : Submodule ℝ A := B.orthogonal J₀
  let K : Submodule A A :=
    { carrier := (K₀ : Set A)
      zero_mem' := K₀.zero_mem
      add_mem' := K₀.add_mem
      smul_mem' := fun η x hx ↦ by
        rw [SetLike.mem_coe, LinearMap.BilinForm.mem_orthogonal_iff] at hx ⊢
        intro y hy
        change B y (η * x) = 0
        rw [hB_symm.eq y (η * x), hB_adj η x y, hB_symm.eq x (star η * y)]
        exact hx (star η * y) (J.smul_mem (star η) hy) }
  have hdisj : Disjoint J₀ K₀ := by
    rw [disjoint_iff, Submodule.eq_bot_iff]
    intro x ⟨hxJ, hxK⟩
    rw [SetLike.mem_coe, LinearMap.BilinForm.mem_orthogonal_iff] at hxK
    by_contra hx0
    exact (hB_pos x hx0).ne' (hxK x hxJ)
  have hcompl₀ : IsCompl J₀ K₀ :=
    (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint hB_symm.isRefl).mpr hdisj
  refine ⟨K, ⟨disjoint_iff.mpr ((Submodule.eq_bot_iff _).mpr fun x ⟨hxJ, hxK⟩ ↦ ?_),
    codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr fun x ↦ ?_)⟩⟩
  · have hbot : J₀ ⊓ K₀ = ⊥ := hcompl₀.disjoint.eq_bot
    have hx0 : x ∈ (⊥ : Submodule ℝ A) := hbot ▸ (⟨hxJ, hxK⟩ : x ∈ J₀ ⊓ K₀)
    exact (Submodule.mem_bot A).mpr ((Submodule.mem_bot ℝ).mp hx0)
  · have htop : J₀ ⊔ K₀ = ⊤ := hcompl₀.codisjoint.eq_top
    have hx : x ∈ J₀ ⊔ K₀ := htop ▸ trivial
    obtain ⟨j, hj, k, hk, rfl⟩ := Submodule.mem_sup.mp hx
    exact Submodule.add_mem _ (Submodule.mem_sup_left hj) (Submodule.mem_sup_right hk)

private lemma central_idempotent_eq_zero_or_one {R : Type*} [Ring R] [IsSimpleRing R]
    {e : R} (hidem : e * e = e) (hcomm : ∀ x : R, x * e = e * x) : e = 0 ∨ e = 1 := by
  let I : Ideal R :=
    { carrier := {r : R | r * e = 0}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        change (a + b) * e = 0; change a * e = 0 at ha; change b * e = 0 at hb
        rw [add_mul, ha, hb, add_zero]
      smul_mem' := fun c {a} ha ↦ by
        change (c * a) * e = 0; change a * e = 0 at ha
        rw [mul_assoc, ha, mul_zero] }
  have hI : I.IsTwoSided := ⟨fun {a} b ha ↦ by
    change (a * b) * e = 0; change a * e = 0 at ha
    rw [mul_assoc, hcomm b, ← mul_assoc, ha, zero_mul]⟩
  rcases (isSimpleRing_iff_isTwoSided_imp.mp ‹IsSimpleRing R›).2 I hI with hbot | htop
  · right
    have h1e : (1 - e) * e = 0 := by rw [sub_mul, one_mul, hidem, sub_self]
    have hmem : (1 - e) ∈ I := h1e
    have hzero : 1 - e = 0 := Ideal.mem_bot.mp (hbot ▸ hmem)
    exact (sub_eq_zero.mp hzero).symm
  · left
    have hmem : (1 : R) ∈ I := htop ▸ trivial
    exact one_mul e ▸ (show (1 : R) * e = 0 from hmem)

private def realPartTag : (d : RealDivAlgTag) → d.Carrier → ℝ
  | .real => id
  | .complex => Complex.re
  | .quaternion => fun q ↦ q.re

private lemma continuous_realPartTag (d : RealDivAlgTag) : Continuous (realPartTag d) := by
  cases d
  · exact continuous_id
  · exact Complex.continuous_re
  · exact Quaternion.continuous_re

private lemma realPartTag_smul_one (d : RealDivAlgTag) (r : ℝ) :
    realPartTag d (r • (1 : d.Carrier)) = r := by
  cases d
  · change r • (1 : ℝ) = r
    simp [smul_eq_mul]
  · change (r • (1 : ℂ)).re = r
    simp [Complex.real_smul]
  · change (r • (1 : ℍ[ℝ])).re = r
    simp [Algebra.smul_def]

private lemma star_pi_single_one_eq_self {N : ℕ} (n : Fin N → ℕ) (d : Fin N → RealDivAlgTag)
    (hn : ∀ j, NeZero (n j))
    (R : StarRing (∀ j, Matrix (Fin (n j)) (Fin (n j)) (d j).Carrier))
    (hM : @StarModule ℝ (∀ j, Matrix (Fin (n j)) (Fin (n j)) (d j).Carrier) _ R.toStar _)
    (hcomp : CompactSpace
      (@unitary (∀ j, Matrix (Fin (n j)) (Fin (n j)) (d j).Carrier) _ R.toStarMul)) :
    ∀ k : Fin N, @Star.star _ R.toStar (Pi.single k 1) = Pi.single k 1 := by
  classical
  let M : Fin N → Type := fun j ↦ Matrix (Fin (n j)) (Fin (n j)) (d j).Carrier
  let starB : (∀ j, M j) → (∀ j, M j) := @Star.star (∀ j, M j) R.toStar
  let e : Fin N → (∀ j, M j) := fun k ↦ Pi.single k 1
  have hstar_mul : ∀ x y : ∀ j, M j, starB (x * y) = starB y * starB x := R.star_mul
  have hstar_add : ∀ x y : ∀ j, M j, starB (x + y) = starB x + starB y := R.star_add
  have hstar_invol : ∀ x : ∀ j, M j, starB (starB x) = x := R.star_involutive
  have hstar_smul : ∀ (r : ℝ) (x : ∀ j, M j), starB (r • x) = r • starB x := fun r x ↦ by
    have h := hM.star_smul r x
    rwa [star_trivial r] at h
  have hstar_zero : starB 0 = 0 := by
    calc starB 0 = starB ((0 : ℝ) • (0 : ∀ j, M j)) := by rw [zero_smul]
      _ = (0 : ℝ) • starB 0 := hstar_smul 0 0
      _ = 0 := zero_smul ℝ _
  have hstar_one : starB 1 = 1 := by
    calc starB 1 = starB 1 * 1 := (mul_one _).symm
      _ = starB 1 * starB (starB 1) := by rw [hstar_invol 1]
      _ = starB (starB 1 * 1) := (hstar_mul (starB 1) 1).symm
      _ = starB (starB 1) := by rw [mul_one]
      _ = 1 := hstar_invol 1
  have hstar_sub : ∀ x y : ∀ j, M j, starB (x - y) = starB x - starB y := fun x y ↦ by
    rw [sub_eq_add_neg, hstar_add, ← neg_one_smul ℝ y, hstar_smul, neg_one_smul, sub_eq_add_neg]
  have hM_simple : ∀ j : Fin N, IsSimpleRing (M j) := fun j ↦ by
    have _ : NeZero (n j) := hn j
    exact IsSimpleRing.matrix (Fin (n j)) (d j).Carrier
  have hM_nontriv : ∀ j : Fin N, Nontrivial (M j) := fun j ↦
    (isSimpleRing_iff_isTwoSided_imp.mp (hM_simple j)).1
  have hcomm : ∀ (k : Fin N) (x : ∀ j, M j), x * starB (e k) = starB (e k) * x := fun k x ↦ by
    have hec : ∀ y : ∀ j, M j, e k * y = y * e k := fun y ↦ by
      funext j
      by_cases hj : j = k
      · subst hj; simp [e]
      · simp [e, hj]
    calc x * starB (e k)
        = starB (e k * starB x) := by rw [hstar_mul, hstar_invol]
      _ = starB (starB x * e k) := by rw [hec]
      _ = starB (e k) * x := by rw [hstar_mul, hstar_invol]
  have hidem : ∀ k : Fin N, starB (e k) * starB (e k) = starB (e k) := fun k ↦ by
    rw [← hstar_mul]
    congr 1
    funext j
    by_cases hj : j = k
    · subst hj; simp [e]
    · simp [e, hj]
  have h01 : ∀ j k : Fin N, (starB (e k)) j = 0 ∨ (starB (e k)) j = 1 := fun j k ↦ by
    have _ : IsSimpleRing (M j) := hM_simple j
    refine central_idempotent_eq_zero_or_one (congrFun (hidem k) j) fun m ↦ ?_
    have hc := congrFun (hcomm k (Pi.single j m)) j
    simpa only [Pi.mul_apply, Pi.single_eq_same] using hc
  have hsum : ∑ k : Fin N, starB (e k) = 1 := by
    have hs : ∑ k : Fin N, e k = 1 := by
      funext j
      simp [e]
    have hsum_star : ∀ s : Finset (Fin N), ∑ k ∈ s, starB (e k) = starB (∑ k ∈ s, e k) := by
      intro s
      induction s using Finset.induction with
      | empty => simp [hstar_zero]
      | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hstar_add, ih]
    rw [hsum_star Finset.univ, hs, hstar_one]
  have hdisj : ∀ j k₁ k₂ : Fin N, k₁ ≠ k₂ → (starB (e k₁)) j * (starB (e k₂)) j = 0 := by
    intro j k₁ k₂ hne
    have hm : e k₂ * e k₁ = 0 := by
      funext l
      by_cases hl : l = k₂
      · subst hl; simp [e, hne]
      · simp [e, hl]
    have hsm : starB (e k₁) * starB (e k₂) = 0 := by rw [← hstar_mul, hm, hstar_zero]
    exact congrFun hsm j
  have hex : ∀ j : Fin N, ∃! k : Fin N, (starB (e k)) j = 1 := fun j ↦ by
    have hsum_j : ∑ k : Fin N, (starB (e k)) j = 1 := by
      simpa only [Finset.sum_apply, Pi.one_apply] using congrFun hsum j
    have _ : Nontrivial (M j) := hM_nontriv j
    have hne0 : ∃ k : Fin N, (starB (e k)) j ≠ 0 := by
      by_contra! hall
      have hz : (∑ k : Fin N, (starB (e k)) j) = 0 := Finset.sum_eq_zero fun k _ ↦ hall k
      exact one_ne_zero (hsum_j.symm.trans hz)
    rcases hne0 with ⟨k, hk⟩
    refine ⟨k, (h01 j k).resolve_left hk, fun k' hk' ↦ ?_⟩
    by_contra hne
    have hmul := hdisj j k' k hne
    rw [hk', (h01 j k).resolve_left hk, mul_one] at hmul
    exact one_ne_zero hmul
  choose τ hτ_one hτ_uniq using hex
  have hτ_surj : Function.Surjective τ := fun k ↦ by
    have hne0 : starB (e k) ≠ 0 := fun hz ↦ by
      have he0 : e k = 0 := by
        calc e k = starB (starB (e k)) := (hstar_invol (e k)).symm
          _ = starB 0 := by rw [hz]
          _ = 0 := hstar_zero
      have _ : Nontrivial (M k) := hM_nontriv k
      have h10 : (1 : M k) = 0 := by simpa [e] using congrFun he0 k
      exact one_ne_zero h10
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne0
    exact ⟨j, (hτ_uniq j k ((h01 j k).resolve_left hj)).symm⟩
  let gBij : Fin N ≃ Fin N :=
    Equiv.ofBijective τ ⟨Finite.injective_iff_surjective.mpr hτ_surj, hτ_surj⟩
  let σ : Equiv.Perm (Fin N) := gBij.symm
  have hstar_e : ∀ k : Fin N, starB (e k) = e (σ k) := fun k ↦ by
    funext j
    have hj_iff : k = τ j ↔ j = σ k :=
      eq_comm.trans ((Equiv.eq_symm_apply gBij).symm)
    by_cases hjk : j = σ k
    · subst hjk
      have hτσ : k = τ (σ k) := hj_iff.mpr rfl
      have h1 := hτ_one (σ k)
      rw [← hτσ] at h1
      simp [e, h1]
    · have hkτ : k ≠ τ j := fun h ↦ hjk (hj_iff.mp h)
      have hne1 : (starB (e k)) j ≠ 1 := fun h1 ↦ hkτ (hτ_uniq j k h1)
      have h0 : (starB (e k)) j = 0 := (h01 j k).resolve_right hne1
      simp [e, h0, hjk]
  have hσ_invol : ∀ k : Fin N, σ (σ k) = k := fun k ↦ by
    have heq : e (σ (σ k)) = e k := by
      calc e (σ (σ k)) = starB (e (σ k)) := (hstar_e (σ k)).symm
        _ = starB (starB (e k)) := by rw [hstar_e k]
        _ = e k := hstar_invol (e k)
    have hval := congrFun heq k
    by_contra hne
    have _ : Nontrivial (M k) := hM_nontriv k
    simp [e, Ne.symm hne] at hval
  have hσ_id : ∀ j : Fin N, σ j = j := fun j ↦ by
    by_contra hne
    let _ : CompactSpace (@unitary (∀ i, M i) _ R.toStarMul) := hcomp
    let _ : NeZero (n j) := hn j
    let f : ∀ i, M i := 1 - e j - e (σ j)
    have hf_star : starB f = f := by
      dsimp only [f]
      rw [hstar_sub, hstar_sub, hstar_one, hstar_e j, hstar_e (σ j), hσ_invol j]
      abel
    let uSeq : ℕ → ∀ i, M i := fun m ↦ ((m : ℝ) + 1) • e j + ((m : ℝ) + 1)⁻¹ • e (σ j) + f
    have hu_mem : ∀ m : ℕ, uSeq m ∈ @unitary (∀ i, M i) _ R.toStarMul := fun m ↦ by
      have hm0 : (m : ℝ) + 1 ≠ 0 := by positivity
      let v : ∀ i, M i := ((m : ℝ) + 1) • e (σ j) + ((m : ℝ) + 1)⁻¹ • e j + f
      have hs : starB (uSeq m) = v := by
        dsimp only [uSeq, v]
        rw [hstar_add, hstar_add, hstar_smul, hstar_smul, hstar_e j, hstar_e (σ j),
          hσ_invol j, hf_star]
      have hu_eval : ∀ l : Fin N, (uSeq m) l =
          if l = j then ((m : ℝ) + 1) • (1 : M l)
          else if l = σ j then ((m : ℝ) + 1)⁻¹ • (1 : M l)
          else 1 := fun l ↦ by
        change ((m : ℝ) + 1) • (Pi.single j (1 : M j) : ∀ i, M i) l +
          ((m : ℝ) + 1)⁻¹ • (Pi.single (σ j) (1 : M (σ j)) : ∀ i, M i) l +
          ((1 : M l) - (Pi.single j (1 : M j) : ∀ i, M i) l -
            (Pi.single (σ j) (1 : M (σ j)) : ∀ i, M i) l) = _
        by_cases hlj : l = j
        · subst hlj
          rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne)]
          simp
        · by_cases hlσ : l = σ j
          · subst hlσ
            rw [Pi.single_eq_same, Pi.single_eq_of_ne hlj]
            simp [hlj]
          · rw [Pi.single_eq_of_ne hlj, Pi.single_eq_of_ne hlσ]
            simp [hlj, hlσ]
      have hv_eval : ∀ l : Fin N, v l =
          if l = j then ((m : ℝ) + 1)⁻¹ • (1 : M l)
          else if l = σ j then ((m : ℝ) + 1) • (1 : M l)
          else 1 := fun l ↦ by
        change ((m : ℝ) + 1) • (Pi.single (σ j) (1 : M (σ j)) : ∀ i, M i) l +
          ((m : ℝ) + 1)⁻¹ • (Pi.single j (1 : M j) : ∀ i, M i) l +
          ((1 : M l) - (Pi.single j (1 : M j) : ∀ i, M i) l -
            (Pi.single (σ j) (1 : M (σ j)) : ∀ i, M i) l) = _
        by_cases hlj : l = j
        · subst hlj
          rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne)]
          simp
        · by_cases hlσ : l = σ j
          · subst hlσ
            rw [Pi.single_eq_same, Pi.single_eq_of_ne hlj]
            simp [hlj]
          · rw [Pi.single_eq_of_ne hlj, Pi.single_eq_of_ne hlσ]
            simp [hlj, hlσ]
      have hu_mul : uSeq m * v = 1 := funext fun l ↦ by
        change (uSeq m) l * v l = 1
        rw [hu_eval l, hv_eval l]
        split_ifs <;> simp [hm0]
      have hstar_u_mul : v * uSeq m = 1 := funext fun l ↦ by
        change v l * (uSeq m) l = 1
        rw [hu_eval l, hv_eval l]
        split_ifs <;> simp [hm0]
      exact (@Unitary.mem_iff (∀ i, M i) _ R.toStarMul (uSeq m)).mpr
        ⟨by change starB (uSeq m) * uSeq m = 1; rw [hs]; exact hstar_u_mul,
         by change uSeq m * starB (uSeq m) = 1; rw [hs]; exact hu_mul⟩
    let φ : @unitary (∀ i, M i) _ R.toStarMul → ℝ :=
      fun u ↦ realPartTag (d j) (((u : ∀ i, M i) j) 0 0)
    have hφ : Continuous φ :=
      (continuous_realPartTag (d j)).comp
        (Continuous.matrix_elem ((continuous_apply j).comp continuous_subtype_val) 0 0)
    obtain ⟨C, hC⟩ := (isCompact_univ.image hφ).bddAbove
    obtain ⟨m, hm⟩ := exists_nat_gt C
    have hbound := hC ⟨⟨uSeq m, hu_mem m⟩, Set.mem_univ _, rfl⟩
    have hval : φ ⟨uSeq m, hu_mem m⟩ = (m : ℝ) + 1 := by
      have huj : (uSeq m) j =
          ((m : ℝ) + 1) • (1 : Matrix (Fin (n j)) (Fin (n j)) (d j).Carrier) := by
        change ((m : ℝ) + 1) • (Pi.single j (1 : M j) : ∀ i, M i) j +
          ((m : ℝ) + 1)⁻¹ • (Pi.single (σ j) (1 : M (σ j)) : ∀ i, M i) j +
          ((1 : M j) - (Pi.single j (1 : M j) : ∀ i, M i) j -
            (Pi.single (σ j) (1 : M (σ j)) : ∀ i, M i) j) = _
        rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne)]
        simp
      change realPartTag (d j) (((uSeq m) j) 0 0) = (m : ℝ) + 1
      rw [huj]
      simp [realPartTag_smul_one]
    linarith
  intro k
  change starB (e k) = e k
  rw [hstar_e k, hσ_id k]

@[instance_reducible]
private noncomputable def blockStarRing {N : ℕ} (n : Fin N → ℕ) (d : Fin N → RealDivAlgTag)
    (R : StarRing (∀ j, Matrix (Fin (n j)) (Fin (n j)) (d j).Carrier))
    (hsingle : ∀ k : Fin N, @Star.star _ R.toStar (Pi.single k 1) = Pi.single k 1)
    (j : Fin N) : StarRing (Matrix (Fin (n j)) (Fin (n j)) (d j).Carrier) :=
  let starB : (∀ k, Matrix (Fin (n k)) (Fin (n k)) (d k).Carrier) →
      (∀ k, Matrix (Fin (n k)) (Fin (n k)) (d k).Carrier) := @Star.star _ R.toStar
  have hstar_mul : ∀ x y, starB (x * y) = starB y * starB x := R.star_mul
  have hstar_add : ∀ x y, starB (x + y) = starB x + starB y := R.star_add
  have hstar_invol : ∀ x, starB (starB x) = x := R.star_involutive
  have hsingleB : ∀ k : Fin N, starB (Pi.single k 1) = Pi.single k 1 := hsingle
  have hsingle_mul : ∀ (k : Fin N)
      (y : ∀ l, Matrix (Fin (n l)) (Fin (n l)) (d l).Carrier),
      starB (Pi.single k (y k)) = Pi.single k ((starB y) k) := fun k y ↦ by
    have hmul : Pi.single k (y k) = (Pi.single k 1 : ∀ l, _) * y := by
      funext l
      by_cases hl : l = k
      · subst hl; simp
      · simp [hl]
    have hmul' : starB y * (Pi.single k 1 : ∀ l, _) = Pi.single k ((starB y) k) := by
      funext l
      by_cases hl : l = k
      · subst hl; simp
      · simp [hl]
    rw [hmul, hstar_mul, hsingleB k, hmul']
  { star := fun m ↦ (starB (Pi.single j m)) j
    star_involutive := fun m ↦ by
      have h1 : starB (Pi.single j ((starB (Pi.single j m)) j)) =
          Pi.single j (starB (starB (Pi.single j m)) j) :=
        hsingle_mul j (starB (Pi.single j m))
      have h2 : Pi.single j ((starB (Pi.single j m)) j) = starB (Pi.single j m) := by
        rw [hstar_invol, Pi.single_eq_same] at h1
        have h1s := congrArg starB h1
        rwa [hstar_invol] at h1s
      change (starB (Pi.single j ((starB (Pi.single j m)) j))) j = m
      rw [h2, hstar_invol, Pi.single_eq_same]
    star_mul := fun m₁ m₂ ↦ by
      have hm : (Pi.single j (m₁ * m₂) :
          ∀ k, Matrix (Fin (n k)) (Fin (n k)) (d k).Carrier) =
          (Pi.single j m₁ : ∀ k, Matrix (Fin (n k)) (Fin (n k)) (d k).Carrier) *
            (Pi.single j m₂ : ∀ k, Matrix (Fin (n k)) (Fin (n k)) (d k).Carrier) := by
        funext l
        by_cases hl : l = j
        · subst hl; simp
        · simp [hl]
      change (starB (Pi.single j (m₁ * m₂))) j =
        (starB (Pi.single j m₂)) j * (starB (Pi.single j m₁)) j
      rw [hm, hstar_mul, Pi.mul_apply]
    star_add := fun m₁ m₂ ↦ by
      change (starB (Pi.single j (m₁ + m₂))) j =
        (starB (Pi.single j m₁)) j + (starB (Pi.single j m₂)) j
      rw [Pi.single_add, hstar_add, Pi.add_apply] }

private lemma blockStarRing_star_eq {N : ℕ} (n : Fin N → ℕ) (d : Fin N → RealDivAlgTag)
    (R : StarRing (∀ j, Matrix (Fin (n j)) (Fin (n j)) (d j).Carrier))
    (hsingle : ∀ k : Fin N, @Star.star _ R.toStar (Pi.single k 1) = Pi.single k 1)
    (x : ∀ j, Matrix (Fin (n j)) (Fin (n j)) (d j).Carrier) (j : Fin N) :
    (@Star.star _ (blockStarRing n d R hsingle j).toStar (x j)) =
      (@Star.star _ R.toStar x) j := by
  have hmul : Pi.single j (x j) = (Pi.single j 1 : ∀ k, _) * x := by
    funext l
    by_cases hl : l = j
    · subst hl; simp
    · simp [hl]
  have hstar_mul : ∀ a b, @Star.star _ R.toStar (a * b) =
      @Star.star _ R.toStar b * @Star.star _ R.toStar a := R.star_mul
  change (@Star.star _ R.toStar (Pi.single j (x j))) j = (@Star.star _ R.toStar x) j
  rw [hmul, hstar_mul, hsingle j, Pi.mul_apply, Pi.single_eq_same, mul_one]

private lemma blockStarModule {N : ℕ} (n : Fin N → ℕ) (d : Fin N → RealDivAlgTag)
    (R : StarRing (∀ j, Matrix (Fin (n j)) (Fin (n j)) (d j).Carrier))
    (hM : @StarModule ℝ (∀ j, Matrix (Fin (n j)) (Fin (n j)) (d j).Carrier) _ R.toStar _)
    (hsingle : ∀ k : Fin N, @Star.star _ R.toStar (Pi.single k 1) = Pi.single k 1)
    (j : Fin N) :
    @StarModule ℝ (Matrix (Fin (n j)) (Fin (n j)) (d j).Carrier) _
      (blockStarRing n d R hsingle j).toStar _ := by
  refine @StarModule.mk ℝ _ _ (blockStarRing n d R hsingle j).toStar _ fun r m ↦ ?_
  rw [star_trivial r]
  change (@Star.star _ R.toStar (Pi.single j (r • m))) j =
    r • (@Star.star _ R.toStar (Pi.single j m)) j
  have hs : (Pi.single j (r • m) : ∀ k, Matrix (Fin (n k)) (Fin (n k)) (d k).Carrier) =
      r • (Pi.single j m : ∀ k, Matrix (Fin (n k)) (Fin (n k)) (d k).Carrier) := by
    funext l
    by_cases hl : l = j
    · subst hl; simp
    · simp [hl]
  rw [hs]
  have hrm := hM.star_smul r
    (Pi.single j m : ∀ k, Matrix (Fin (n k)) (Fin (n k)) (d k).Carrier)
  rw [star_trivial r] at hrm
  exact congrFun hrm j

private lemma isPolarizable_pi_of_starAlgEquiv {N : ℕ} {B : Type*}
    [Ring B] [StarRing B] [Algebra ℝ B] [StarModule ℝ B] [TopologicalSpace B]
    [IsModuleTopology ℝ B]
    (M : Fin N → Type) [∀ j, Ring (M j)] (R_M : ∀ j, StarRing (M j))
    [∀ j, Algebra ℝ (M j)] (hM_M : ∀ j, @StarModule ℝ (M j) _ (R_M j).toStar _)
    [∀ j, TopologicalSpace (M j)] [∀ j, IsModuleTopology ℝ (M j)]
    (hB : IsPolarizable B)
    (e : B ≃ₐ[ℝ] ∀ j, M j)
    (he : ∀ (b : B) (j : Fin N),
      (e (star b)) j = @Star.star _ (R_M j).toStar ((e b) j)) :
    ∀ j : Fin N, @IsPolarizable (M j) _ (R_M j) _ (hM_M j) _ := by
  let _ : ∀ j, StarRing (M j) := R_M
  let _ : ∀ j, StarModule ℝ (M j) := hM_M
  let eStar : B ≃⋆ₐ[ℝ] ∀ j, M j := StarAlgEquiv.ofAlgEquiv e fun b ↦ funext (he b)
  exact (isPolarizable_pi_iff M).mpr (IsPolarizable.of_starAlgEquiv hB eStar)

/-- **Proposition 2.5 (`\ref{prop-kappa1}`, `\ref{eq-isom1}`)**: every polarizable
finite-dimensional real `$*$-algebra` `A` is `$*$-isomorphic` to a finite `$*$-direct` sum of
matrix algebras over `ℝ`, `ℂ`, and `ℍ[ℝ]` with standard conjugate-transpose involutions. -/
theorem exists_starAlgEquiv_pi_matrix_realDivAlgTag {A : Type*} [Ring A] [StarRing A]
    [Algebra ℝ A] [StarModule ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
    [IsModuleTopology ℝ A] (hA : IsPolarizable A) :
    ∃ (N : ℕ) (n : Fin N → ℕ) (d : Fin N → RealDivAlgTag),
      (∀ j, NeZero (n j)) ∧
      Nonempty ((∀ j, Matrix (Fin (n j)) (Fin (n j)) (d j).Carrier) ≃⋆ₐ[ℝ] A) := by
  have _ : IsSemisimpleRing A := isSemisimpleRing_of_isPolarizable hA
  let P := IsSemisimpleRing.wedderburnAlgebraPresentation ℝ A
  let N := P.blockCount
  let n : Fin N → ℕ := P.degree
  have hn : ∀ j, NeZero (n j) := P.instNeZeroDegree
  have hfin_pi : FiniteDimensional ℝ
      (∀ j, Matrix (Fin (n j)) (Fin (n j)) (P.divisionRing j)) :=
    Module.Finite.equiv P.equiv.toLinearEquiv
  have hfin_D : ∀ j : Fin N, FiniteDimensional ℝ (P.divisionRing j) := fun j ↦ by
    have _ : NeZero (n j) := hn j
    let l : (∀ k, Matrix (Fin (n k)) (Fin (n k)) (P.divisionRing k)) →ₗ[ℝ]
        P.divisionRing j :=
      (Matrix.entryLinearMap ℝ (P.divisionRing j) 0 0).comp (LinearMap.proj j)
    refine Module.Finite.of_surjective l fun x ↦ ?_
    refine ⟨Pi.single j (Matrix.of fun _ _ ↦ x), ?_⟩
    change (Pi.single j (Matrix.of fun _ _ ↦ x) :
      ∀ k, Matrix (Fin (n k)) (Fin (n k)) (P.divisionRing k)) j 0 0 = x
    rw [Pi.single_eq_same]
    rfl
  have hfrob : ∀ j : Fin N,
      ∃ dj : RealDivAlgTag, Nonempty (P.divisionRing j ≃ₐ[ℝ] dj.Carrier) := fun j ↦
    @divisionRing_exists_algEquiv_realDivAlgTag (P.divisionRing j) _ _ (hfin_D j)
  choose d hd using hfrob
  let ψ : ∀ j : Fin N, P.divisionRing j ≃ₐ[ℝ] (d j).Carrier := fun j ↦ Classical.choice (hd j)
  let M : Fin N → Type := fun j ↦ Matrix (Fin (n j)) (Fin (n j)) (d j).Carrier
  let B := ∀ j : Fin N, M j
  let φ : A ≃ₐ[ℝ] B := P.equiv.trans (AlgEquiv.piCongrRight fun j ↦ (ψ j).mapMatrix)
  let R_B : StarRing B :=
    { star := fun x ↦ φ (star (φ.symm x))
      star_involutive := fun x ↦ by simp
      star_mul := fun x y ↦ by simp
      star_add := fun x y ↦ by simp }
  let hM_B : @StarModule ℝ B _ R_B.toStar _ :=
    @StarModule.mk ℝ B _ R_B.toStar _ fun r x ↦ by
      rw [star_trivial r]
      change φ (star (φ.symm (r • x))) = r • φ (star (φ.symm x))
      rw [map_smul, star_smul, star_trivial r, map_smul]
  let φStar : @StarAlgEquiv ℝ A B _ _ _ _ _ _ _ R_B.toStar :=
    @StarAlgEquiv.ofAlgEquiv ℝ A B _ _ _ _ _ _ R_B.toStar φ fun a ↦ by
      change φ (star a) = φ (star (φ.symm (φ a)))
      simp
  have hpol_B : @IsPolarizable B _ R_B _ hM_B _ :=
    @IsPolarizable.of_starAlgEquiv A B _ _ _ _ _ _ _ R_B _ hM_B _ _ hA φStar
  have hcomp_B : CompactSpace (@unitary B _ R_B.toStarMul) :=
    ((@isPolarizable_def B _ R_B _ hM_B _).mp hpol_B).1
  have hsingle := star_pi_single_one_eq_self n d hn R_B hM_B hcomp_B
  let Rj : ∀ j : Fin N, StarRing (M j) := fun j ↦ blockStarRing n d R_B hsingle j
  let hMj : ∀ j : Fin N, @StarModule ℝ (M j) _ (Rj j).toStar _ :=
    fun j ↦ blockStarModule n d R_B hM_B hsingle j
  have hphi_star : ∀ (a : A) (j : Fin N),
      (φ (star a)) j = @Star.star (M j) (Rj j).toStar ((φ a) j) := fun a j ↦ by
    have hb := blockStarRing_star_eq n d R_B hsingle (φ a) j
    have hfa : φ (star a) = @Star.star B R_B.toStar (φ a) := by
      change φ (star a) = φ (star (φ.symm (φ a)))
      simp
    rw [hfa]
    exact hb.symm
  have hpol_j : ∀ j : Fin N, @IsPolarizable (M j) _ (Rj j) _ (hMj j) _ :=
    isPolarizable_pi_of_starAlgEquiv M Rj hMj hA φ hphi_star
  have hej : ∀ j : Fin N, Nonempty (@StarAlgEquiv ℝ (M j) (M j) _ _ _ _ _ _ (Rj j).toStar
      (@Matrix.instStarRing (Fin (n j)) (d j).Carrier _ _ (d j).instStarRing).toStar) :=
    fun j ↦ by
      have _ : NeZero (n j) := hn j
      exact starAlgEquiv_conjTranspose_of_isPolarizable (d j) (Rj j) (hMj j) (hpol_j j)
  let ej : ∀ j : Fin N, @StarAlgEquiv ℝ (M j) (M j) _ _ _ _ _ _ (Rj j).toStar
      (@Matrix.instStarRing (Fin (n j)) (d j).Carrier _ _ (d j).instStarRing).toStar :=
    fun j ↦ Classical.choice (hej j)
  let eAlg : A ≃ₐ[ℝ] B :=
    φ.trans (AlgEquiv.piCongrRight fun j ↦
      @StarAlgEquiv.toAlgEquiv ℝ _ _ _ _ _ _ _ (Rj j).toStar _ (ej j))
  let eStar : A ≃⋆ₐ[ℝ] B :=
    StarAlgEquiv.ofAlgEquiv eAlg fun a ↦ by
      funext j
      change (ej j) ((φ (star a)) j) = star ((ej j) ((φ a) j))
      rw [hphi_star a j]
      exact @StarRingEquiv.map_star' _ _ _ _ _ _ (Rj j).toStar
        (@Matrix.instStarRing (Fin (n j)) (d j).Carrier _ _ (d j).instStarRing).toStar
        (@StarAlgEquiv.toStarRingEquiv ℝ _ _ _ _ _ _ _ _ (Rj j).toStar _ (ej j)) ((φ a) j)
  exact ⟨N, n, d, hn, ⟨eStar.symm⟩⟩

end StructureTheorem

/-! ### 2. Invertibility and explicit formulas for `polarizationConst` -/

section PolarizationConstants

private lemma one_add_blockCoeff_ge_half (d : RealDivAlgTag) (n : ℕ) [NeZero n] :
    (1 / 2 : ℝ) ≤ 1 + (n : ℝ)⁻¹ * (2 / (Module.finrank ℝ d.Carrier : ℝ) - 1) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast NeZero.one_le
  have hinv_le : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn1
  have hinv_nonneg : 0 ≤ (n : ℝ)⁻¹ := by positivity
  rcases d.finrank_carrier_mem with hδ | hδ | hδ <;> rw [hδ] <;> nlinarith

private lemma inv_one_add_blockCoeff (d : RealDivAlgTag) (n : ℕ) [NeZero n] :
    (1 + (n : ℝ)⁻¹ * (2 / (Module.finrank ℝ d.Carrier : ℝ) - 1))⁻¹ =
      ((n : ℝ) * (Module.finrank ℝ d.Carrier : ℝ)) /
        (((n : ℝ) - 1) * (Module.finrank ℝ d.Carrier : ℝ) + 2) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hδ0 : (Module.finrank ℝ d.Carrier : ℝ) ≠ 0 := by
    rcases d.finrank_carrier_mem with h | h | h <;> rw [h] <;> norm_num
  have heq : 1 + (n : ℝ)⁻¹ * (2 / (Module.finrank ℝ d.Carrier : ℝ) - 1) =
      (((n : ℝ) - 1) * (Module.finrank ℝ d.Carrier : ℝ) + 2) /
        ((n : ℝ) * (Module.finrank ℝ d.Carrier : ℝ)) := by
    field_simp [hn0, hδ0]
    ring
  rw [heq, inv_div]

private noncomputable def piBlockUnit {N : ℕ} (n : Fin N → ℕ) (d : Fin N → RealDivAlgTag)
    (hn : ∀ j, NeZero (n j)) :
    (∀ j, Matrix (Fin (n j)) (Fin (n j)) (d j).Carrier)ˣ :=
  let M : Fin N → Type := fun j ↦ Matrix (Fin (n j)) (Fin (n j)) (d j).Carrier
  let c : Fin N → ℝ := fun j ↦
    1 + (n j : ℝ)⁻¹ * (2 / (Module.finrank ℝ (d j).Carrier : ℝ) - 1)
  have hc_ne : ∀ j : Fin N, c j ≠ 0 := fun j ↦ by
    have _ : NeZero (n j) := hn j
    linarith [one_add_blockCoeff_ge_half (d j) (n j)]
  { val := fun j ↦ c j • (1 : M j)
    inv := fun j ↦ (c j)⁻¹ • (1 : M j)
    val_inv := funext fun j ↦ by
      rw [Pi.mul_apply, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul,
        mul_inv_cancel₀ (hc_ne j), one_smul, Pi.one_apply]
    inv_val := funext fun j ↦ by
      rw [Pi.mul_apply, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul,
        inv_mul_cancel₀ (hc_ne j), one_smul, Pi.one_apply] }

private lemma one_add_algebraSecondMoment_pi_eq {N : ℕ} (n : Fin N → ℕ)
    (d : Fin N → RealDivAlgTag) (hn : ∀ j, NeZero (n j)) :
    1 + algebraSecondMoment (∀ j, Matrix (Fin (n j)) (Fin (n j)) (d j).Carrier) =
      (piBlockUnit n d hn : ∀ j, Matrix (Fin (n j)) (Fin (n j)) (d j).Carrier) := by
  let M : Fin N → Type := fun j ↦ Matrix (Fin (n j)) (Fin (n j)) (d j).Carrier
  have _ : ∀ j, CompactSpace (unitary (M j)) := fun j ↦
    ((isPolarizable_def (M j)).mp (isPolarizable_matrix_realDivAlgTag (d j) (n j))).1
  rw [algebraSecondMoment_pi M]
  funext j
  have _ : NeZero (n j) := hn j
  rw [Pi.add_apply, Pi.one_apply, algebraSecondMoment_matrix_realDivAlgTag (d j) (n j)]
  calc (1 : M j) +
        ((n j : ℝ)⁻¹ * (2 / (Module.finrank ℝ (d j).Carrier : ℝ) - 1)) • (1 : M j)
      = (1 : ℝ) • (1 : M j) +
          ((n j : ℝ)⁻¹ * (2 / (Module.finrank ℝ (d j).Carrier : ℝ) - 1)) • (1 : M j) := by
          rw [one_smul]
    _ = (1 + (n j : ℝ)⁻¹ * (2 / (Module.finrank ℝ (d j).Carrier : ℝ) - 1)) • (1 : M j) :=
          (add_smul _ _ _).symm

/-- **Equation `\ref{eq-kappacomp}`**: for any `$*$-isomorphism`
`e : (∀ j, Matrix (Fin (n j)) (Fin (n j)) (d j).Carrier) ≃⋆ₐ[ℝ] A` with positive block sizes
`∀ j, NeZero (n j)`, `polarizationConst A` equals
`e (fun j ↦ (n_j δ_j / ((n_j - 1) δ_j + 2)) • 1)`. -/
theorem polarizationConst_eq_of_starAlgEquiv {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    {N : ℕ} {n : Fin N → ℕ} {d : Fin N → RealDivAlgTag} (hn : ∀ j, NeZero (n j))
    (e : (∀ j, Matrix (Fin (n j)) (Fin (n j)) (d j).Carrier) ≃⋆ₐ[ℝ] A) :
    polarizationConst A = e fun j ↦
      (((n j : ℝ) * (Module.finrank ℝ (d j).Carrier : ℝ)) /
        (((n j : ℝ) - 1) * (Module.finrank ℝ (d j).Carrier : ℝ) + 2)) • 1 := by
  let B := ∀ j : Fin N, Matrix (Fin (n j)) (Fin (n j)) (d j).Carrier
  have hpol_B : polarizationConst B = fun j ↦
      (((n j : ℝ) * (Module.finrank ℝ (d j).Carrier : ℝ)) /
        (((n j : ℝ) - 1) * (Module.finrank ℝ (d j).Carrier : ℝ) + 2)) •
        (1 : Matrix (Fin (n j)) (Fin (n j)) (d j).Carrier) := by
    rw [polarizationConst_def, one_add_algebraSecondMoment_pi_eq n d hn, Ring.inverse_unit]
    funext j
    have _ : NeZero (n j) := hn j
    change (1 + (n j : ℝ)⁻¹ * (2 / (Module.finrank ℝ (d j).Carrier : ℝ) - 1))⁻¹ •
      (1 : Matrix (Fin (n j)) (Fin (n j)) (d j).Carrier) = _
    rw [inv_one_add_blockCoeff (d j) (n j)]
  rw [← map_polarizationConst e, hpol_B]

/-- **Equation `\ref{eq-1plusmu}`**: for any polarizable real `$*$-algebra` `A`, the element
`1 + algebraSecondMoment A` is a unit of `A`. -/
theorem isUnit_one_add_algebraSecondMoment {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    (hA : IsPolarizable A) : IsUnit (1 + algebraSecondMoment A) := by
  obtain ⟨N, n, d, hn, ⟨e⟩⟩ := exists_starAlgEquiv_pi_matrix_realDivAlgTag hA
  have heq : 1 + algebraSecondMoment A =
      e (piBlockUnit n d hn : ∀ j, Matrix (Fin (n j)) (Fin (n j)) (d j).Carrier) := by
    rw [← one_add_algebraSecondMoment_pi_eq n d hn, map_add, map_one, map_algebraSecondMoment e]
  rw [heq]
  exact (Units.isUnit (piBlockUnit n d hn)).map e.toAlgEquiv.toAlgHom.toMonoidHom

/-- Right inverse property `(1 + algebraSecondMoment A) * polarizationConst A = 1` for any
polarizable real `$*$-algebra` `A`. -/
theorem mul_polarizationConst_of_isPolarizable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    (hA : IsPolarizable A) :
    (1 + algebraSecondMoment A) * polarizationConst A = 1 := by
  rw [polarizationConst_def]
  exact Ring.mul_inverse_cancel _ (isUnit_one_add_algebraSecondMoment hA)

/-- Left inverse property `polarizationConst A * (1 + algebraSecondMoment A) = 1` for any
polarizable real `$*$-algebra` `A`. -/
theorem polarizationConst_mul_of_isPolarizable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    (hA : IsPolarizable A) :
    polarizationConst A * (1 + algebraSecondMoment A) = 1 := by
  rw [polarizationConst_def]
  exact Ring.inverse_mul_cancel _ (isUnit_one_add_algebraSecondMoment hA)

private lemma star_algebraSecondMoment_of_isPolarizable {A : Type*} [Ring A] [StarRing A]
    [Algebra ℝ A] [StarModule ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
    [IsModuleTopology ℝ A] (hA : IsPolarizable A) :
    star (algebraSecondMoment A) = algebraSecondMoment A := by
  have _ : CompactSpace (unitary A) := ((isPolarizable_def A).mp hA).1
  have _ := isTopologicalGroup_unitary A
  have _ := isTopologicalRing_of_isModuleTopology A
  have hcont : Continuous (fun u : unitary A ↦ (u : A) ^ 2) := continuous_subtype_val.pow 2
  rw [algebraSecondMoment_of_compactSpace A, star_haarIntegral hcont]
  have hfun : (fun u : unitary A ↦ star ((u : A) ^ 2)) =
      fun u : unitary A ↦ (((u⁻¹ : unitary A) : A) ^ 2) := by
    funext u
    have hu : star (u : A) = ((u⁻¹ : unitary A) : A) := by
      rw [← Unitary.coe_star, Unitary.star_eq_inv]
    rw [sq, star_mul, hu, sq]
  rw [hfun]
  exact haarIntegral_inv (unitary A) (fun u : unitary A ↦ (u : A) ^ 2)

private lemma star_ringInverse {A : Type*} [Ring A] [StarRing A] (x : A) :
    star (Ring.inverse x) = Ring.inverse (star x) := by
  by_cases hx : IsUnit x
  · rcases hx with ⟨u, rfl⟩
    let v : Aˣ :=
      { val := star (u : A)
        inv := star (u⁻¹ : Aˣ).1
        val_inv := by rw [← star_mul, u.inv_mul, star_one]
        inv_val := by rw [← star_mul, u.mul_inv, star_one] }
    have hv : (v : A) = star (u : A) := rfl
    rw [Ring.inverse_unit, ← hv, Ring.inverse_unit]
    rfl
  · have hsx : ¬ IsUnit (star x) := by
      rintro ⟨v, hv⟩
      apply hx
      have h1 : (v⁻¹ : Aˣ).1 * star x = 1 := by rw [← hv]; exact v.inv_mul
      have h2 : star x * (v⁻¹ : Aˣ).1 = 1 := by rw [← hv]; exact v.mul_inv
      refine ⟨{ val := x, inv := star (v⁻¹ : Aˣ).1, val_inv := ?_, inv_val := ?_ }, rfl⟩
      · simpa [star_mul] using congrArg star h1
      · simpa [star_mul] using congrArg star h2
    rw [Ring.inverse_non_unit _ hx, Ring.inverse_non_unit _ hsx, star_zero]

/-- For every polarizable real `$*$-algebra` `A`, `polarizationConst A` is self-adjoint
(`κ^* = κ`). -/
theorem star_polarizationConst {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    (hA : IsPolarizable A) :
    star (polarizationConst A) = polarizationConst A := by
  rw [polarizationConst_def, star_ringInverse, star_add, star_one,
    star_algebraSecondMoment_of_isPolarizable hA]

/-- For every polarizable real `$*$-algebra` `A`, `polarizationConst A` lies in the center
`Subalgebra.center ℝ A`. -/
theorem polarizationConst_mem_center {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    (hA : IsPolarizable A) :
    polarizationConst A ∈ Subalgebra.center ℝ A := by
  have _ : CompactSpace (unitary A) := ((isPolarizable_def A).mp hA).1
  have hgen : GeneratesStarAlgebra (⊤ : Subgroup (unitary A)) :=
    ((isPolarizable_def A).mp hA).2
  have _ : CompactSpace (⊤ : Subgroup (unitary A)) :=
    (Homeomorph.Set.univ (unitary A)).symm.compactSpace
  have hcomm_mu : ∀ a : A, a * (1 + algebraSecondMoment A) = (1 + algebraSecondMoment A) * a := by
    intro a
    rw [mul_add, add_mul, mul_one, one_mul, algebraSecondMoment_eq_unitaryMoment_top A,
      unitaryMoment_commute_of_generatesStarAlgebra hgen 2 a]
  refine Subalgebra.mem_center_iff.mpr fun a ↦ ?_
  obtain ⟨u, hu⟩ := isUnit_one_add_algebraSecondMoment hA
  rw [polarizationConst_def, ← hu, Ring.inverse_unit]
  have hua : a * (u : A) = (u : A) * a := hu ▸ hcomm_mu a
  calc a * (u⁻¹ : Aˣ).1
      = (u⁻¹ : Aˣ).1 * ((u : A) * a) * (u⁻¹ : Aˣ).1 := by
          simp only [← mul_assoc, Units.inv_mul, one_mul]
    _ = (u⁻¹ : Aˣ).1 * (a * (u : A)) * (u⁻¹ : Aˣ).1 := by rw [hua]
    _ = (u⁻¹ : Aˣ).1 * a := by simp only [mul_assoc, Units.mul_inv, mul_one]

/-- **Equation `\ref{eq-kappa2}`** (unified): for each real division `$*$-algebra` `d.Carrier`,
`polarizationConst d.Carrier = ((Module.finrank ℝ d.Carrier : ℝ) / 2) • 1`. -/
theorem polarizationConst_realDivAlgTag (d : RealDivAlgTag) :
    polarizationConst d.Carrier =
      (((Module.finrank ℝ d.Carrier : ℝ) / 2) • (1 : d.Carrier)) := by
  rw [polarizationConst_def, algebraSecondMoment_realDivAlgTag d]
  let c : ℝ := (2 : ℝ) / (Module.finrank ℝ d.Carrier : ℝ)
  have hc0 : c ≠ 0 := by
    rcases d.finrank_carrier_mem with h | h | h <;> simp [c, h]
  have h1 : (1 : d.Carrier) + ((2 : ℝ) / (Module.finrank ℝ d.Carrier : ℝ) - 1) • (1 : d.Carrier) =
      c • (1 : d.Carrier) := by
    calc (1 : d.Carrier) + ((2 : ℝ) / (Module.finrank ℝ d.Carrier : ℝ) - 1) • (1 : d.Carrier)
        = (1 : ℝ) • (1 : d.Carrier) +
            ((2 : ℝ) / (Module.finrank ℝ d.Carrier : ℝ) - 1) • (1 : d.Carrier) := by
            rw [one_smul]
      _ = c • (1 : d.Carrier) := by
            rw [← add_smul]
            congr 1
            dsimp [c]
            ring
  let u : d.Carrierˣ :=
    { val := c • (1 : d.Carrier)
      inv := c⁻¹ • (1 : d.Carrier)
      val_inv := by rw [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, mul_inv_cancel₀ hc0,
        one_smul]
      inv_val := by rw [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, inv_mul_cancel₀ hc0,
        one_smul] }
  rw [h1]
  change Ring.inverse (u : d.Carrier) = _
  rw [Ring.inverse_unit]
  change c⁻¹ • (1 : d.Carrier) = _
  simp [c, inv_div]

/-- Equation `\ref{eq-kappa2}` for `ℝ`: `polarizationConst ℝ = 1 / 2`. -/
theorem polarizationConst_real : polarizationConst ℝ = (1 / 2 : ℝ) := by
  have h := polarizationConst_realDivAlgTag .real
  rw [RealDivAlgTag.finrank_carrier] at h
  change polarizationConst ℝ = (((1 : ℕ) : ℝ) / 2) • (1 : ℝ) at h
  rw [h]
  norm_num

/-- Equation `\ref{eq-kappa2}` for `ℂ`: `polarizationConst ℂ = 1`. -/
theorem polarizationConst_complex : polarizationConst ℂ = (1 : ℂ) := by
  have h := polarizationConst_realDivAlgTag .complex
  rw [RealDivAlgTag.finrank_carrier] at h
  change polarizationConst ℂ = (((2 : ℕ) : ℝ) / 2) • (1 : ℂ) at h
  rw [h, show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, one_smul]

/-- Equation `\ref{eq-kappa2}` for `ℍ[ℝ]`: `polarizationConst ℍ[ℝ] = 2`. -/
theorem polarizationConst_quaternion : polarizationConst ℍ[ℝ] = (2 : ℍ[ℝ]) := by
  have h := polarizationConst_realDivAlgTag .quaternion
  rw [RealDivAlgTag.finrank_carrier] at h
  change polarizationConst ℍ[ℝ] = (((4 : ℕ) : ℝ) / 2) • (1 : ℍ[ℝ]) at h
  rw [h, show ((4 : ℕ) : ℝ) / 2 = 2 by norm_num, two_smul, one_add_one_eq_two]

end PolarizationConstants

/-! ### 3. Main polarization and structure theorems (Theorems 1.3 and 1.4) -/

section MainTheorems

universe u v

/-- A polarizing subgroup `G ≤ unitary A` is compact. -/
theorem IsPolarizing.compactSpace {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Subgroup (unitary A)} (hG : IsPolarizing G) : CompactSpace G :=
  let ⟨hcomp, _⟩ := (isPolarizing_iff G).mp hG
  hcomp

/-- **Theorem 1.3 (`\ref{thm-main}`, `\ref{eq-polarization}`)** in explicit constant form:
for any Hermitian form `Q : X → X → A` on a left `A`-module `X` and any polarizing subgroup
`G ≤ unitary A`, `Q x y = polarizationConst A * \int_G Q(x + g y, x + g y) g dg`. -/
theorem polarization_identity_const {A : Type u} {X : Type v}
    [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    [AddCommGroup X] [Module A X]
    {Q : X → X → A} (hQ : IsHermitianForm Q)
    {G : Subgroup (unitary A)} (hG : IsPolarizing G) (x y : X) :
    Q x y = polarizationConst A *
      @haarIntegral G _ _ (by have _ := isTopologicalGroup_unitary A; infer_instance)
        hG.compactSpace A _ _ _
        (fun g : G ↦ Q (x + (g.1 : A) • y) (x + (g.1 : A) • y) * (g.1 : A)) := by
  have hA : IsPolarizable A := hG.isPolarizable
  have _ : CompactSpace G := hG.compactSpace
  rcases (isPolarizing_iff G).mp hG with ⟨_, hspan, hint⟩
  have hgen : GeneratesStarAlgebra G := (generatesStarAlgebra_iff_span_eq_top G).mpr hspan
  have hpre := prepolarization_identity hgen hQ x y
  have hmu1 : unitaryMoment G 1 = 0 := by
    simpa [unitaryMoment_def] using hint
  rw [hmu1, mul_zero, zero_add] at hpre
  change Q x y = polarizationConst A *
    @haarIntegral G _ _ (by have _ := isTopologicalGroup_unitary A; infer_instance) _
      A _ _ _ (fun g : G ↦ Q (x + (g.1 : A) • y) (x + (g.1 : A) • y) * (g.1 : A))
  rw [hpre, ← mul_assoc]
  have hcomm : Q x y * polarizationConst A = polarizationConst A * Q x y :=
    Subalgebra.mem_center_iff.mp (polarizationConst_mem_center hA) (Q x y)
  rw [← hcomm, mul_assoc, polarizationConst_mul_of_isPolarizable hA, mul_one]

/-- **Theorem 1.3 (`\ref{thm-main}`, `\ref{eq-polarization}`)**: for every polarizable real
`$*$-algebra` `A`, there exists a central self-adjoint unit `κ : A` (`κ = polarizationConst A`)
independent of `X`, `Q`, and `G` such that `Q x y = κ * \int_G Q(x + g y, x + g y) g dg` holds
for all left `A`-modules `X`, Hermitian forms `Q : X → X → A`, and polarizing subgroups
`G ≤ unitary A`. -/
theorem thm_main {A : Type u} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    (hA : IsPolarizable A) :
    ∃ κ : A,
      IsUnit κ ∧ star κ = κ ∧ κ ∈ Subalgebra.center ℝ A ∧
      ∀ {X : Type v} [AddCommGroup X] [Module A X] {Q : X → X → A},
        IsHermitianForm Q →
        ∀ {G : Subgroup (unitary A)} (hG : IsPolarizing G) (x y : X),
          Q x y = κ *
            @haarIntegral G _ _ (by have _ := isTopologicalGroup_unitary A; infer_instance)
              hG.compactSpace A _ _ _
              (fun g : G ↦ Q (x + (g.1 : A) • y) (x + (g.1 : A) • y) * (g.1 : A)) := by
  refine ⟨polarizationConst A, ?_, star_polarizationConst hA, polarizationConst_mem_center hA, ?_⟩
  · exact ⟨⟨polarizationConst A, 1 + algebraSecondMoment A,
        polarizationConst_mul_of_isPolarizable hA, mul_polarizationConst_of_isPolarizable hA⟩, rfl⟩
  · intro X _ _ Q hQ G hG x y
    exact polarization_identity_const hQ hG x y

/-- **Theorem 1.4 (`\ref{thm-kappa}`, `\ref{eq-isom}`, `\ref{eq-kappacomp}`)**:
a finite-dimensional real `$*$-algebra` `A` is polarizable if and only if it is `$*$-isomorphic`
to a finite `$*$-direct` sum of matrix algebras over `ℝ`, `ℂ`, and `ℍ[ℝ]` with standard
conjugate-transpose involutions (`\ref{eq-isom}`), and for any such `$*$-isomorphism` `e`, its
polarization constant equals `e (fun j ↦ (n_j δ_j / ((n_j - 1) δ_j + 2)) • 1)`
(`\ref{eq-kappacomp}`). -/
theorem thm_kappa (A : Type*) [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A] :
    (IsPolarizable A ↔
      ∃ (N : ℕ) (n : Fin N → ℕ) (d : Fin N → RealDivAlgTag),
        (∀ j, NeZero (n j)) ∧
        Nonempty ((∀ j, Matrix (Fin (n j)) (Fin (n j)) (d j).Carrier) ≃⋆ₐ[ℝ] A)) ∧
    ∀ {N : ℕ} {n : Fin N → ℕ} {d : Fin N → RealDivAlgTag},
      (∀ j, NeZero (n j)) →
      ∀ e : (∀ j, Matrix (Fin (n j)) (Fin (n j)) (d j).Carrier) ≃⋆ₐ[ℝ] A,
        polarizationConst A = e fun j ↦
          (((n j : ℝ) * (Module.finrank ℝ (d j).Carrier : ℝ)) /
            (((n j : ℝ) - 1) * (Module.finrank ℝ (d j).Carrier : ℝ) + 2)) • 1 :=
  ⟨⟨exists_starAlgEquiv_pi_matrix_realDivAlgTag, fun ⟨_, n, d, _, ⟨e⟩⟩ ↦
    isPolarizable_pi_matrix_realDivAlgTag n d e.symm⟩,
   fun hn e ↦ polarizationConst_eq_of_starAlgEquiv hn e⟩

end MainTheorems

end Papers.arxiv_2204_12014
