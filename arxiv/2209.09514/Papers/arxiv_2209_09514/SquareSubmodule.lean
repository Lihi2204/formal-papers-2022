module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rudra Narayan Padhan, Ibrahem Yakzan Hasan,
   Sushree Sangeeta Pradhan, "On the dimension of non-abelian tensor square of Lie
   superalgebras", arXiv:2209.09514 (v1), https://arxiv.org/abs/2209.09514v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_09514.ExteriorSquare

import Mathlib.Tactic.Abel

/-!
# Exact Sequences with `Γ` and Square Submodule Isomorphisms

This module formalizes the canonical homomorphisms `ψ : Γ(M^{ab}) → M ⊗ M` and
`ψ_{I,J} : Γ((I ⊓ J) / [I, J]) → I ⊗ J`, exactness of `Γ(M^{ab}) → M ⊗ M → M ∧ M → 0` and
`Γ((I ⊓ J) / [I, J]) → I ⊗ J → I ∧ J → 0`, injectivity of `ψ` when `(M^{ab})_0` and `(M^{ab})_1`
are free, and the Section 4 structural isomorphisms `M □ M ≃ₗ[R] Γ(M^{ab})`,
`M □ M ≃ₗ[R] M^{ab} □ M^{ab}`, and `(M ⊕ N) □ (M ⊕ N) ≃ₗ[R] (M □ M) × (N □ N) × (M ⊗ N)` from
Padhan, Hasan, and Pradhan, *On the dimension of non-abelian tensor square of Lie superalgebras*
(`arXiv:2209.09514v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_09514.psi`, `Papers.arxiv_2209_09514.exact_gamma_exteriorSquare`,
  `Papers.arxiv_2209_09514.psiIdeal`, `Papers.arxiv_2209_09514.exact_gamma_idealExterior`,
  `Papers.arxiv_2209_09514.injective_psi_of_free`,
  `Papers.arxiv_2209_09514.shortExact_gamma_exteriorSquare_of_free`.
- `Papers.arxiv_2209_09514.squareSubmoduleEquivGamma`,
  `Papers.arxiv_2209_09514.hasSuperdim_squareSubmodule`,
  `Papers.arxiv_2209_09514.gammaAbelianizationEquivSquareSubmodule`,
  `Papers.arxiv_2209_09514.squareSubmoduleEquivAbelianizationSquare`,
  `Papers.arxiv_2209_09514.squareSubmoduleProdAbelianEquiv`.

## Source correspondence

- `main.tex` (`arXiv:2209.09514v1`): Section 3 (Proposition 3.7
  `\label{eq31}`, Proposition 3.12 `\label{th3.12}`, Corollary 3.13 `\label{cor313}`) and
  Section 4 (Lemma 4.1 `\label{lemm4.2}`, Lemma 4.2 `\label{lem41}`, Corollary 4.3
  `\label{cor4.3}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_09514

open scoped TensorProduct

private lemma map_units_smul_ext {R A B F : Type*} [Semiring R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [FunLike F A B] [LinearMapClass F R A B]
    (f : F) (u : ℤˣ) (x : A) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp
private lemma units_smul_linearMap_apply_ext {R A B : Type*} [Semiring R] [AddCommMonoid A]
    [Module R A] [AddCommGroup B] [Module R B] (u : ℤˣ) (f : A →ₗ[R] B) (x : A) :
    (u • f) x = u • f x := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp
private lemma coe_units_smul_ext {R A : Type*} [Ring R] [AddCommGroup A] [Module R A]
    {S : Submodule R A} (u : ℤˣ) (x : ↥S) : ((u • x : ↥S) : A) = u • (x : A) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp
private lemma add_eq_zero_of_eq_add_neg_sub_ext {G : Type*} [AddCommGroup G] {a b c : G}
    (h : a = a + -b - c) : b + c = 0 := by
  have h0 := sub_eq_zero.mpr h
  exact eq_of_sub_eq_zero (by convert h0 using 1; abel)

private lemma gamma_range_le_ext {R N P : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] (𝒩 : ZMod 2 → Submodule R N) [DirectSum.Decomposition 𝒩]
    (f : Gamma 𝒩 →ₗ[R] P) (S : Submodule R P)
    (h0 : ∀ n₀ : ↥(𝒩 0), f (gammaZero 𝒩 n₀) ∈ S)
    (hb : ∀ (i j : ZMod 2), ∀ x ∈ 𝒩 i, ∀ y ∈ 𝒩 j, f (bGamma 𝒩 x y) ∈ S) :
    LinearMap.range f ≤ S := by
  rw [← Submodule.ker_mkQ S, LinearMap.range_le_ker_iff]
  refine gamma_hom_ext_of_mem 𝒩 (fun n₀ ↦ ?_) (fun i j x hx y hy ↦ ?_)
  · simp only [LinearMap.comp_apply, LinearMap.zero_apply, Submodule.mkQ_apply]
    exact (Submodule.Quotient.mk_eq_zero S).mpr (h0 n₀)
  · simp only [LinearMap.comp_apply, LinearMap.zero_apply, Submodule.mkQ_apply]
    exact (Submodule.Quotient.mk_eq_zero S).mpr (hb i j x hx y hy)

/-! ### 1. Exact Sequences Linking `Γ` to `M ⊗ M → M ∧ M` and `I ⊗ J → I ∧ J` -/

section ExactSequencePsi

section PsiAndIdealPsi
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] [LieSuperalgebra R ℳ]

private lemma ideal_tmul_bracket_add_swap_eq_zero {I J : Submodule R M}
    (hI : IsGradedIdeal ℳ I) (hJ : IsGradedIdeal ℳ J)
    {i j k : ZMod 2} {a b x : M} (haI : a ∈ I) (hbJ : b ∈ J) (hxI : x ∈ I) (hxJ : x ∈ J)
    (hai : a ∈ ℳ i) (hbj : b ∈ ℳ j) (hxk : x ∈ ℳ k) :
    let _ := idealDecomposition ℳ hI; let _ := idealDecomposition ℳ hJ
    let _ := idealLieSuperalgebra ℳ hI; let _ := idealLieSuperalgebra ℳ hJ
    tmul (idealAction ℳ hI hJ) (idealAction ℳ hJ hI)
        ⟨LieSuperalgebra.bracket ℳ a b, hI.2 a haI b⟩ ⟨x, hxJ⟩ +
      Superalgebra.koszulSign (i + j) k • tmul (idealAction ℳ hI hJ) (idealAction ℳ hJ hI)
        ⟨x, hxI⟩ ⟨LieSuperalgebra.bracket ℳ a b, hJ.bracket_mem_right ℳ a hbJ⟩ = 0 := by
  let _ := idealDecomposition ℳ hI; let _ := idealDecomposition ℳ hJ
  let _ := idealLieSuperalgebra ℳ hI; let _ := idealLieSuperalgebra ℳ hJ
  have h1 := tmul_bracket_left_of_mem (idealAction ℳ hI hJ) (idealAction ℳ hJ hI)
    (m := ⟨a, haI⟩) (m' := ⟨x, hxI⟩) ⟨b, hbJ⟩
    (Superalgebra.mem_subGrading_iff.mpr hai) (Superalgebra.mem_subGrading_iff.mpr hxk)
  have h2 := tmul_bracket_right_of_mem (idealAction ℳ hI hJ) (idealAction ℳ hJ hI)
    (m := ⟨a, haI⟩) (n := ⟨b, hbJ⟩) (n' := ⟨x, hxJ⟩)
    (Superalgebra.mem_subGrading_iff.mpr hai) (Superalgebra.mem_subGrading_iff.mpr hbj)
    (Superalgebra.mem_subGrading_iff.mpr hxk)
  have hxb : idealAction ℳ hI hJ ⟨x, hxI⟩ ⟨b, hbJ⟩ =
      -(Superalgebra.koszulSign k j •
        LieSuperalgebra.bracket (Superalgebra.subGrading ℳ J) ⟨b, hbJ⟩ ⟨x, hxJ⟩) :=
    Subtype.ext <| by
      rw [Submodule.coe_neg, coe_units_smul_ext, coe_idealAction_apply,
        coe_idealLieSuperalgebra_bracket, LieSuperalgebra.bracket_skew hxk hbj]
  have hxa : idealAction ℳ hJ hI ⟨x, hxJ⟩ ⟨a, haI⟩ =
      -(Superalgebra.koszulSign k i •
        LieSuperalgebra.bracket (Superalgebra.subGrading ℳ I) ⟨a, haI⟩ ⟨x, hxI⟩) :=
    Subtype.ext <| by
      rw [Submodule.coe_neg, coe_units_smul_ext, coe_idealAction_apply,
        coe_idealLieSuperalgebra_bracket, LieSuperalgebra.bracket_skew hxk hai]
  have hba : idealAction ℳ hJ hI ⟨b, hbJ⟩ ⟨a, haI⟩ =
      -(Superalgebra.koszulSign j i • (⟨LieSuperalgebra.bracket ℳ a b, hI.2 a haI b⟩ : ↥I)) :=
    Subtype.ext <| by
      rw [Submodule.coe_neg, coe_units_smul_ext, coe_idealAction_apply,
        LieSuperalgebra.bracket_skew hbj hai]
  have habJ : idealAction ℳ hI hJ ⟨a, haI⟩ ⟨b, hbJ⟩ =
      ⟨LieSuperalgebra.bracket ℳ a b, hJ.bracket_mem_right ℳ a hbJ⟩ := Subtype.ext rfl
  rw [hxb, habJ, map_neg,
    map_units_smul_ext (tmul (idealAction ℳ hI hJ) (idealAction ℳ hJ hI) ⟨a, haI⟩), h2] at h1
  rw [hxa, hba, map_neg, LinearMap.neg_apply,
    map_units_smul_ext (tmul (idealAction ℳ hI hJ) (idealAction ℳ hJ hI)),
    units_smul_linearMap_apply_ext, map_neg, LinearMap.neg_apply,
    map_units_smul_ext (tmul (idealAction ℳ hI hJ) (idealAction ℳ hJ hI)),
    units_smul_linearMap_apply_ext] at h1
  obtain ⟨hs1, hs2, hs3⟩ :
      (Superalgebra.koszulSign k j * Superalgebra.koszulSign k (i + j) *
        Superalgebra.koszulSign k i = 1) ∧
      (Superalgebra.koszulSign k j * Superalgebra.koszulSign i j *
        Superalgebra.koszulSign j i = Superalgebra.koszulSign k j) ∧
      (Superalgebra.koszulSign k j * Superalgebra.koszulSign i k =
        Superalgebra.koszulSign (i + j) k) := by
    rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
      rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl <;>
      rcases Superalgebra.eq_zero_or_eq_one k with rfl | rfl <;> decide
  simp only [smul_sub, smul_neg, neg_sub, smul_smul, ← mul_assoc] at h1
  rw [hs1, one_smul, hs2, sub_neg_eq_add, add_comm] at h1
  have hmul := congrArg (Superalgebra.koszulSign k j • ·) (add_eq_zero_of_eq_add_neg_sub_ext h1)
  rwa [smul_add, smul_zero, smul_smul, smul_smul, Superalgebra.koszulSign_mul_self, one_smul,
    hs3] at hmul

/-- For two graded ideals `I, J`, `[I, J]` viewed inside `I ⊓ J` is a graded submodule. -/
theorem isGradedSubmodule_comap_bracketSubmodule {I J : Submodule R M}
    (hI : IsGradedIdeal ℳ I) (hJ : IsGradedIdeal ℳ J) :
    let _ := Superalgebra.decompositionSubGrading ℳ (hI.inf ℳ hJ).1
    Superalgebra.IsGradedSubmodule (Superalgebra.subGrading ℳ (I ⊓ J))
      ((bracketSubmodule ℳ I J).comap (I ⊓ J).subtype) := by
  let _ := Superalgebra.decompositionSubGrading ℳ (hI.inf ℳ hJ).1
  change Superalgebra.IsGradedSubmodule (Superalgebra.subGrading ℳ (I ⊓ J))
    ((bracketSubmodule ℳ I J).comap (I ⊓ J).subtype)
  intro k x hx
  change (Superalgebra.proj (Superalgebra.subGrading ℳ (I ⊓ J)) k x : M) ∈ bracketSubmodule ℳ I J
  rw [Superalgebra.coe_proj_subGrading]
  exact isGradedSubmodule_bracketSubmodule ℳ hI.1 hJ.1 k x.1 hx

private lemma ideal_tmul_bracketSubmodule_add_swap_eq_zero {I J : Submodule R M}
    (hI : IsGradedIdeal ℳ I) (hJ : IsGradedIdeal ℳ J) {i j : ZMod 2} {w x : ↥(I ⊓ J)}
    (hwB : w ∈ (bracketSubmodule ℳ I J).comap (I ⊓ J).subtype)
    (hwi : w ∈ Superalgebra.subGrading ℳ (I ⊓ J) i)
    (hxj : x ∈ Superalgebra.subGrading ℳ (I ⊓ J) j) :
    let _ := idealDecomposition ℳ hI; let _ := idealDecomposition ℳ hJ
    let _ := idealLieSuperalgebra ℳ hI; let _ := idealLieSuperalgebra ℳ hJ
    tmul (idealAction ℳ hI hJ) (idealAction ℳ hJ hI)
        ⟨w.1, (Submodule.mem_inf.mp w.2).1⟩ ⟨x.1, (Submodule.mem_inf.mp x.2).2⟩ +
      Superalgebra.koszulSign i j • tmul (idealAction ℳ hI hJ) (idealAction ℳ hJ hI)
        ⟨x.1, (Submodule.mem_inf.mp x.2).1⟩ ⟨w.1, (Submodule.mem_inf.mp w.2).2⟩ = 0 := by
  let _ := idealDecomposition ℳ hI; let _ := idealDecomposition ℳ hJ
  let _ := idealLieSuperalgebra ℳ hI; let _ := idealLieSuperalgebra ℳ hJ
  let _ := Superalgebra.decompositionSubGrading ℳ (hI.inf ℳ hJ).1
  let inclI : ↥(I ⊓ J) →ₗ[R] ↥I :=
    ⟨⟨fun u ↦ ⟨u.1, (Submodule.mem_inf.mp u.2).1⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let inclJ : ↥(I ⊓ J) →ₗ[R] ↥J :=
    ⟨⟨fun u ↦ ⟨u.1, (Submodule.mem_inf.mp u.2).2⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let t := LinearMap.compl₂ ((tmul (idealAction ℳ hI hJ) (idealAction ℳ hJ hI)).comp inclI) inclJ
  let φ := t.flip x ∘ₗ Superalgebra.proj (Superalgebra.subGrading ℳ (I ⊓ J)) i +
      Superalgebra.koszulSign i j •
        (t x ∘ₗ Superalgebra.proj (Superalgebra.subGrading ℳ (I ⊓ J)) i)
  let S : Submodule R M := (LinearMap.ker φ).map (I ⊓ J).subtype
  have hhom : ∀ {p q : ZMod 2} {u v : M}, u ∈ I → v ∈ J → u ∈ ℳ p → v ∈ ℳ q →
      LieSuperalgebra.bracket ℳ u v ∈ S := fun {p q u v} huI hvJ hup hvq ↦ by
    refine ⟨⟨LieSuperalgebra.bracket ℳ u v,
      Submodule.mem_inf.mpr ⟨hI.2 u huI v, hJ.bracket_mem_right ℳ u hvJ⟩⟩, ?_, rfl⟩
    change φ _ = 0
    dsimp only [φ, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.flip_apply,
      LinearMap.smul_apply]
    have hmem : (⟨LieSuperalgebra.bracket ℳ u v,
        Submodule.mem_inf.mpr ⟨hI.2 u huI v, hJ.bracket_mem_right ℳ u hvJ⟩⟩ : ↥(I ⊓ J)) ∈
        Superalgebra.subGrading ℳ (I ⊓ J) (p + q) :=
      Superalgebra.mem_subGrading_iff.mpr (LieSuperalgebra.bracket_mem_grading hup hvq)
    by_cases hpq : p + q = i
    · subst hpq; rw [Superalgebra.proj_of_mem_same _ hmem]
      exact ideal_tmul_bracket_add_swap_eq_zero ℳ hI hJ huI hvJ
        (Submodule.mem_inf.mp x.2).1 (Submodule.mem_inf.mp x.2).2 hup hvq
        (Superalgebra.mem_subGrading_iff.mp hxj)
    · rw [Superalgebra.proj_of_mem_ne _ hmem hpq]; simp
  have hle : bracketSubmodule ℳ I J ≤ S := by
    rw [bracketSubmodule_le_iff]; intro a haI b hbJ
    rw [← Superalgebra.proj_zero_add_proj_one ℳ a, ← Superalgebra.proj_zero_add_proj_one ℳ b]
    simp only [map_add, LinearMap.add_apply]
    exact add_mem
      (add_mem (hhom (hI.1 0 a haI) (hJ.1 0 b hbJ)
          (Superalgebra.proj_mem ℳ 0 a) (Superalgebra.proj_mem ℳ 0 b))
        (hhom (hI.1 1 a haI) (hJ.1 0 b hbJ)
          (Superalgebra.proj_mem ℳ 1 a) (Superalgebra.proj_mem ℳ 0 b)))
      (add_mem (hhom (hI.1 0 a haI) (hJ.1 1 b hbJ)
          (Superalgebra.proj_mem ℳ 0 a) (Superalgebra.proj_mem ℳ 1 b))
        (hhom (hI.1 1 a haI) (hJ.1 1 b hbJ)
          (Superalgebra.proj_mem ℳ 1 a) (Superalgebra.proj_mem ℳ 1 b)))
  obtain ⟨w', hw'ker, hw'eq⟩ := hle hwB
  have h0 : φ w = 0 := Subtype.ext hw'eq ▸ hw'ker
  dsimp only [φ, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.flip_apply,
    LinearMap.smul_apply] at h0
  rwa [Superalgebra.proj_of_mem_same _ hwi] at h0

private lemma tmul_derived_add_swap_eq_zero_ext {i j : ZMod 2} {w x : M}
    (hwD : w ∈ LieSuperalgebra.derivedSubmodule ℳ) (hwi : w ∈ ℳ i) (hxj : x ∈ ℳ j) :
    tmul (adjointAction ℳ) (adjointAction ℳ) w x +
      Superalgebra.koszulSign i j • tmul (adjointAction ℳ) (adjointAction ℳ) x w = 0 := by
  let htop := isGradedIdeal_top ℳ
  let _ : DirectSum.Decomposition (Superalgebra.subGrading ℳ ⊤) := idealDecomposition ℳ htop
  let _ : LieSuperalgebra R (Superalgebra.subGrading ℳ ⊤) := idealLieSuperalgebra ℳ htop
  let topHom : Hom (Superalgebra.subGrading ℳ ⊤) ℳ :=
    ⟨(⊤ : Submodule R M).subtype, TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
      rw [add_zero]; exact Superalgebra.mem_subGrading_iff.mp hx,
      fun x y ↦ coe_idealLieSuperalgebra_bracket ℳ htop x y⟩
  let f := nonabelianTensorMap
    (actMN := idealAction ℳ htop htop) (actNM := idealAction ℳ htop htop)
    (actMN' := adjointAction ℳ) (actNM' := adjointAction ℳ) topHom topHom
    (fun a b ↦ (coe_idealAction_apply ℳ htop htop a b).trans
      (adjointAction_apply ℳ a.1 b.1).symm)
    (fun a b ↦ (coe_idealAction_apply ℳ htop htop a b).trans
      (adjointAction_apply ℳ a.1 b.1).symm)
  have hwB : (⟨w, ⟨trivial, trivial⟩⟩ : ↥((⊤ : Submodule R M) ⊓ ⊤)) ∈
      (bracketSubmodule ℳ ⊤ ⊤).comap ((⊤ : Submodule R M) ⊓ ⊤).subtype := by
    change w ∈ bracketSubmodule ℳ ⊤ ⊤; rwa [bracketSubmodule_top_top_eq_derivedSubmodule]
  have hid := congrArg f (ideal_tmul_bracketSubmodule_add_swap_eq_zero ℳ htop htop hwB
    (show (⟨w, ⟨trivial, trivial⟩⟩ : ↥((⊤ : Submodule R M) ⊓ ⊤)) ∈
        Superalgebra.subGrading ℳ (⊤ ⊓ ⊤) i from Superalgebra.mem_subGrading_iff.mpr hwi)
    (show (⟨x, ⟨trivial, trivial⟩⟩ : ↥((⊤ : Submodule R M) ⊓ ⊤)) ∈
        Superalgebra.subGrading ℳ (⊤ ⊓ ⊤) j from Superalgebra.mem_subGrading_iff.mpr hxj))
  have hft : ∀ (a b : ↥(⊤ : Submodule R M)),
      f (tmul (idealAction ℳ htop htop) (idealAction ℳ htop htop) a b) =
        tmul (adjointAction ℳ) (adjointAction ℳ) a.1 b.1 :=
    fun a b ↦ nonabelianTensorMap_tmul _ _ _ _ a b
  rw [map_add, map_units_smul_ext f, map_zero, hft, hft] at hid
  exact hid

/-- Canonical homogeneous parity-`0` `R`-linear map `ψ : Γ(M^{ab}) → M ⊗ M` sending
`γ₀(m̄₀) ↦ m₀ ⊗ m₀` and `b_γ(m̄, m̄') ↦ m ⊗ m' + (-1)^{|m||m'|} m' ⊗ m` when `2` is invertible. -/
noncomputable def psi [Invertible (2 : R)] :
    Gamma (abelianizationGrading ℳ) →ₗ[R]
      NonabelianTensor (adjointAction ℳ) (adjointAction ℳ) :=
  gammaLift (isSuperQuadraticPair_quot_eq
    (𝒰 := ℳ) (𝒫' := nonabelianTensorGrading (adjointAction ℳ) (adjointAction ℳ)) rfl
    (LieSuperalgebra.isGradedSubmodule_derivedSubmodule ℳ)
    (fun {_ _ _ _} hm hn ↦ tmul_mem_grading (adjointAction ℳ) (adjointAction ℳ) hm hn)
    (fun {_ _ _ _} hwD hwi hxj ↦ tmul_derived_add_swap_eq_zero_ext ℳ hwD hwi hxj))
/-- Evaluation of `psi ℳ` on `gammaZero` of an even abelianization class. -/
theorem psi_gammaZero_mkAbelianization [Invertible (2 : R)] {m₀ : M} (hm₀ : m₀ ∈ ℳ 0) :
    psi ℳ (gammaZero (abelianizationGrading ℳ)
        ⟨mkAbelianization ℳ m₀, mkQ_mem_quotGrading _ hm₀⟩) =
      tmul (adjointAction ℳ) (adjointAction ℳ) m₀ m₀ := by
  have h1 : psi ℳ (gammaZero (abelianizationGrading ℳ)
      ⟨mkAbelianization ℳ m₀, mkQ_mem_quotGrading _ hm₀⟩) =
    quotDiagZero ℳ (LieSuperalgebra.isGradedSubmodule_derivedSubmodule ℳ)
      (fun {_ _ _ _} hwD hwi hxj ↦ tmul_derived_add_swap_eq_zero_ext ℳ hwD hwi hxj)
      ⟨mkAbelianization ℳ m₀, mkQ_mem_quotGrading _ hm₀⟩ :=
    gammaLift_gammaZero _ _
  exact h1.trans (quotDiagZero_mkQ ℳ (LieSuperalgebra.isGradedSubmodule_derivedSubmodule ℳ) _ hm₀)
/-- Evaluation of `psi ℳ` on `bGamma` of homogeneous abelianization classes. -/
theorem psi_bGamma_mkAbelianization_of_mem [Invertible (2 : R)]
    {i j : ZMod 2} {m m' : M} (hm : m ∈ ℳ i) (hm' : m' ∈ ℳ j) :
    psi ℳ (bGamma (abelianizationGrading ℳ) (mkAbelianization ℳ m) (mkAbelianization ℳ m')) =
      tmul (adjointAction ℳ) (adjointAction ℳ) m m' +
        Superalgebra.koszulSign i j • tmul (adjointAction ℳ) (adjointAction ℳ) m' m := by
  have h1 : psi ℳ (bGamma (abelianizationGrading ℳ)
      (mkAbelianization ℳ m) (mkAbelianization ℳ m')) =
    quotSymBilin ℳ (LieSuperalgebra.isGradedSubmodule_derivedSubmodule ℳ)
      (fun {_ _ _ _} hwD hwi hxj ↦ tmul_derived_add_swap_eq_zero_ext ℳ hwD hwi hxj)
      (mkAbelianization ℳ m) (mkAbelianization ℳ m') :=
    gammaLift_bGamma _ _ _
  exact (h1.trans (quotSymBilin_mkQ _ _ _ _ _)).trans
    (quotSymRaw_of_mem ℳ (tmul (adjointAction ℳ) (adjointAction ℳ)) hm hm')
/-- `psi ℳ` is homogeneous of even parity `0`. -/
theorem isHomogeneous_psi [Invertible (2 : R)] :
    TauCeti.LinearMap.IsHomogeneous (psi ℳ)
      (gammaGrading (abelianizationGrading ℳ))
      (nonabelianTensorGrading (adjointAction ℳ) (adjointAction ℳ)) 0 := isHomogeneous_gammaLift _

/-- The image of `psi ℳ : Γ(M^{ab}) → M ⊗ M` equals `squareSubmodule ℳ`. -/
@[simp, grind =] theorem range_psi [Invertible (2 : R)] :
    LinearMap.range (psi ℳ) = squareSubmodule ℳ := by
  refine le_antisymm ?_ ?_
  · refine gamma_range_le_ext (abelianizationGrading ℳ) (psi ℳ) (squareSubmodule ℳ)
      (fun q₀ ↦ ?_) (fun i j q hq q' hq' ↦ ?_)
    · obtain ⟨m₀, hm₀, hq₀⟩ := q₀.2
      rw [show q₀ = ⟨mkAbelianization ℳ m₀, mkQ_mem_quotGrading _ hm₀⟩ from Subtype.ext hq₀.symm,
        psi_gammaZero_mkAbelianization ℳ hm₀]
      exact tmul_self_mem_squareSubmodule ℳ hm₀
    · obtain ⟨m, hm, rfl⟩ := hq; obtain ⟨m', hm', rfl⟩ := hq'
      change psi ℳ (bGamma (abelianizationGrading ℳ)
        (mkAbelianization ℳ m) (mkAbelianization ℳ m')) ∈ squareSubmodule ℳ
      rw [psi_bGamma_mkAbelianization_of_mem ℳ hm hm']
      exact tmul_add_swap_mem_squareSubmodule ℳ hm hm'
  · rw [squareSubmodule_le_iff]
    exact ⟨fun _ _ m m' hm hm' ↦ ⟨bGamma (abelianizationGrading ℳ)
        (mkAbelianization ℳ m) (mkAbelianization ℳ m'),
      psi_bGamma_mkAbelianization_of_mem ℳ hm hm'⟩,
      fun m₀ hm₀ ↦ ⟨gammaZero (abelianizationGrading ℳ)
          ⟨mkAbelianization ℳ m₀, mkQ_mem_quotGrading _ hm₀⟩,
        psi_gammaZero_mkAbelianization ℳ hm₀⟩⟩
/-- Right-exactness of `Γ(M^{ab}) →[ψ] M ⊗ M →[π] M ∧ M → 0` when `2` is invertible. -/
theorem exact_gamma_exteriorSquare [Invertible (2 : R)] :
    Function.Surjective (mkExteriorHom ℳ) ∧
      LinearMap.range (psi ℳ) = LinearMap.ker (mkExteriorHom ℳ).toLinearMap :=
  ⟨mkExteriorHom_surjective ℳ, (range_psi ℳ).trans (ker_mkExteriorHom ℳ).symm⟩

/-- Canonical `R`-linear map `ψ_{I,J} : Γ((I ⊓ J) / [I, J]) → I ⊗ J` for two graded ideals `I, J`
when `2` is invertible. -/
noncomputable def psiIdeal [Invertible (2 : R)] {I J : Submodule R M}
    (hI : IsGradedIdeal ℳ I) (hJ : IsGradedIdeal ℳ J) :
    let _ := idealDecomposition ℳ hI; let _ := idealDecomposition ℳ hJ
    let _ := idealLieSuperalgebra ℳ hI; let _ := idealLieSuperalgebra ℳ hJ
    let _ := Superalgebra.decompositionSubGrading ℳ (hI.inf ℳ hJ).1
    let _ := decompositionQuotGrading (Superalgebra.subGrading ℳ (I ⊓ J))
      (isGradedSubmodule_comap_bracketSubmodule ℳ hI hJ)
    Gamma (quotGrading (Superalgebra.subGrading ℳ (I ⊓ J))
        ((bracketSubmodule ℳ I J).comap (I ⊓ J).subtype)) →ₗ[R]
      NonabelianTensor (idealAction ℳ hI hJ) (idealAction ℳ hJ hI) :=
  let _ := idealDecomposition ℳ hI; let _ := idealDecomposition ℳ hJ
  let _ := idealLieSuperalgebra ℳ hI; let _ := idealLieSuperalgebra ℳ hJ
  let _ := Superalgebra.decompositionSubGrading ℳ (hI.inf ℳ hJ).1
  quotPsiLift (Superalgebra.subGrading ℳ (I ⊓ J))
    (nonabelianTensorGrading (idealAction ℳ hI hJ) (idealAction ℳ hJ hI))
    (isGradedSubmodule_comap_bracketSubmodule ℳ hI hJ)
    (t := LinearMap.compl₂
      ((tmul (idealAction ℳ hI hJ) (idealAction ℳ hJ hI)).comp (Submodule.inclusion inf_le_left))
      (Submodule.inclusion inf_le_right))
    (fun {_ _ _ _} hx hy ↦ tmul_mem_grading (idealAction ℳ hI hJ) (idealAction ℳ hJ hI)
      (Superalgebra.mem_subGrading_iff.mpr (Superalgebra.mem_subGrading_iff.mp hx))
      (Superalgebra.mem_subGrading_iff.mpr (Superalgebra.mem_subGrading_iff.mp hy)))
    (fun {_ _ _ _} hwB hwi hxj ↦ ideal_tmul_bracketSubmodule_add_swap_eq_zero ℳ hI hJ hwB hwi hxj)

/-- The image of `psiIdeal ℳ hI hJ` equals `idealSquareSubmodule ℳ hI hJ`. -/
theorem range_psiIdeal [Invertible (2 : R)] {I J : Submodule R M}
    (hI : IsGradedIdeal ℳ I) (hJ : IsGradedIdeal ℳ J) :
    let _ := idealDecomposition ℳ hI; let _ := idealDecomposition ℳ hJ
    let _ := idealLieSuperalgebra ℳ hI; let _ := idealLieSuperalgebra ℳ hJ
    let _ := Superalgebra.decompositionSubGrading ℳ (hI.inf ℳ hJ).1
    let _ := decompositionQuotGrading (Superalgebra.subGrading ℳ (I ⊓ J))
      (isGradedSubmodule_comap_bracketSubmodule ℳ hI hJ)
    LinearMap.range (psiIdeal ℳ hI hJ) = idealSquareSubmodule ℳ hI hJ := by
  let _ := idealDecomposition ℳ hI; let _ := idealDecomposition ℳ hJ
  let _ := idealLieSuperalgebra ℳ hI; let _ := idealLieSuperalgebra ℳ hJ
  let _ := Superalgebra.decompositionSubGrading ℳ (hI.inf ℳ hJ).1
  let hK := isGradedSubmodule_comap_bracketSubmodule ℳ hI hJ
  let _ := decompositionQuotGrading (Superalgebra.subGrading ℳ (I ⊓ J)) hK
  let K := (bracketSubmodule ℳ I J).comap (I ⊓ J).subtype
  let QG := quotGrading (Superalgebra.subGrading ℳ (I ⊓ J)) K
  let t : ↥(I ⊓ J) →ₗ[R] ↥(I ⊓ J) →ₗ[R]
      NonabelianTensor (idealAction ℳ hI hJ) (idealAction ℳ hJ hI) :=
    LinearMap.compl₂
      ((tmul (idealAction ℳ hI hJ) (idealAction ℳ hJ hI)).comp (Submodule.inclusion inf_le_left))
      (Submodule.inclusion inf_le_right)
  have hZero : ∀ q₀, psiIdeal ℳ hI hJ (gammaZero QG q₀) =
      quotDiagZero (Superalgebra.subGrading ℳ (I ⊓ J)) hK (t := t)
        (fun {_ _ _ _} hwB hwi hxj ↦
          ideal_tmul_bracketSubmodule_add_swap_eq_zero ℳ hI hJ hwB hwi hxj) q₀ :=
    fun q₀ ↦ quotPsiLift_gammaZero (Superalgebra.subGrading ℳ (I ⊓ J))
      (nonabelianTensorGrading (idealAction ℳ hI hJ) (idealAction ℳ hJ hI)) hK _ _ q₀
  have hBGamma : ∀ q q', psiIdeal ℳ hI hJ (bGamma QG q q') =
      quotSymBilin (Superalgebra.subGrading ℳ (I ⊓ J)) hK (t := t)
        (fun {_ _ _ _} hwB hwi hxj ↦
          ideal_tmul_bracketSubmodule_add_swap_eq_zero ℳ hI hJ hwB hwi hxj) q q' :=
    fun q q' ↦ quotPsiLift_bGamma (Superalgebra.subGrading ℳ (I ⊓ J))
      (nonabelianTensorGrading (idealAction ℳ hI hJ) (idealAction ℳ hJ hI)) hK _ _ q q'
  refine le_antisymm ?_ ?_
  · refine gamma_range_le_ext QG (psiIdeal ℳ hI hJ) (idealSquareSubmodule ℳ hI hJ)
      (fun q₀ ↦ ?_) (fun i j q hq q' hq' ↦ ?_)
    · obtain ⟨u₀, hu₀, hq₀⟩ := q₀.2
      have hev : psiIdeal ℳ hI hJ (gammaZero QG q₀) =
          tmul (idealAction ℳ hI hJ) (idealAction ℳ hJ hI)
            ⟨u₀.1, (Submodule.mem_inf.mp u₀.2).1⟩ ⟨u₀.1, (Submodule.mem_inf.mp u₀.2).2⟩ := by
        rw [show q₀ = ⟨K.mkQ u₀, mkQ_mem_quotGrading K hu₀⟩ from Subtype.ext hq₀.symm, hZero]
        exact quotDiagZero_mkQ (Superalgebra.subGrading ℳ (I ⊓ J)) hK _ hu₀
      rw [hev]
      exact tmul_self_mem_idealSquareSubmodule ℳ hI hJ u₀.2 (Superalgebra.mem_subGrading_iff.mp hu₀)
    · obtain ⟨u, hu, rfl⟩ := hq; obtain ⟨v, hv, rfl⟩ := hq'
      have hev : psiIdeal ℳ hI hJ (bGamma QG (K.mkQ u) (K.mkQ v)) =
          tmul (idealAction ℳ hI hJ) (idealAction ℳ hJ hI)
            ⟨u.1, (Submodule.mem_inf.mp u.2).1⟩ ⟨v.1, (Submodule.mem_inf.mp v.2).2⟩ +
          Superalgebra.koszulSign i j • tmul (idealAction ℳ hI hJ) (idealAction ℳ hJ hI)
            ⟨v.1, (Submodule.mem_inf.mp v.2).1⟩ ⟨u.1, (Submodule.mem_inf.mp u.2).2⟩ := by
        exact (hBGamma _ _).trans
          ((quotSymBilin_mkQ (Superalgebra.subGrading ℳ (I ⊓ J)) hK _ u v).trans
            (quotSymRaw_of_mem (Superalgebra.subGrading ℳ (I ⊓ J)) t hu hv))
      rw [hev]
      exact tmul_add_swap_mem_idealSquareSubmodule ℳ hI hJ u.2 v.2
        (Superalgebra.mem_subGrading_iff.mp hu) (Superalgebra.mem_subGrading_iff.mp hv)
  · rw [idealSquareSubmodule_le_iff]
    refine ⟨fun i j x y hx hy hxi hyj ↦ ?_, fun x₀ hx₀ hx₀0 ↦ ?_⟩
    · refine ⟨bGamma QG (K.mkQ ⟨x, hx⟩) (K.mkQ ⟨y, hy⟩), ?_⟩
      exact (hBGamma _ _).trans
        ((quotSymBilin_mkQ (Superalgebra.subGrading ℳ (I ⊓ J)) hK _ ⟨x, hx⟩ ⟨y, hy⟩).trans
          (quotSymRaw_of_mem (Superalgebra.subGrading ℳ (I ⊓ J)) t
            (show (⟨x, hx⟩ : ↥(I ⊓ J)) ∈ Superalgebra.subGrading ℳ (I ⊓ J) i from
              Superalgebra.mem_subGrading_iff.mpr hxi)
            (show (⟨y, hy⟩ : ↥(I ⊓ J)) ∈ Superalgebra.subGrading ℳ (I ⊓ J) j from
              Superalgebra.mem_subGrading_iff.mpr hyj)))
    · have hx₀_sub : (⟨x₀, hx₀⟩ : ↥(I ⊓ J)) ∈ Superalgebra.subGrading ℳ (I ⊓ J) 0 :=
        Superalgebra.mem_subGrading_iff.mpr hx₀0
      refine ⟨gammaZero QG ⟨K.mkQ ⟨x₀, hx₀⟩, mkQ_mem_quotGrading K hx₀_sub⟩, ?_⟩
      rw [hZero]
      exact quotDiagZero_mkQ (Superalgebra.subGrading ℳ (I ⊓ J)) hK _ hx₀_sub

/-- Right-exactness of `Γ((I ⊓ J) / [I, J]) →[ψ_{I,J}] I ⊗ J → I ∧ J → 0` when `2` is invertible. -/
theorem exact_gamma_idealExterior [Invertible (2 : R)] {I J : Submodule R M}
    (hI : IsGradedIdeal ℳ I) (hJ : IsGradedIdeal ℳ J) :
    let _ := idealDecomposition ℳ hI; let _ := idealDecomposition ℳ hJ
    let _ := idealLieSuperalgebra ℳ hI; let _ := idealLieSuperalgebra ℳ hJ
    let _ := decompositionIdealExteriorGrading ℳ hI hJ
    let _ := lieSuperalgebraIdealExterior ℳ hI hJ
    let _ := Superalgebra.decompositionSubGrading ℳ (hI.inf ℳ hJ).1
    let _ := decompositionQuotGrading (Superalgebra.subGrading ℳ (I ⊓ J))
      (isGradedSubmodule_comap_bracketSubmodule ℳ hI hJ)
    Function.Surjective (mkIdealExteriorHom ℳ hI hJ) ∧
      LinearMap.range (psiIdeal ℳ hI hJ) = LinearMap.ker (mkIdealExteriorHom ℳ hI hJ).toLinearMap :=
  ⟨mkIdealExteriorHom_surjective ℳ hI hJ,
    (range_psiIdeal ℳ hI hJ).trans (ker_mkIdealExteriorHom ℳ hI hJ).symm⟩

end PsiAndIdealPsi

section InjectivePsi
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

@[instance_reducible] private noncomputable def zeroLieTensorSuperGrading
    (ℳ : ZMod 2 → Submodule R M) (𝒩 : ZMod 2 → Submodule R N)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩] :
    LieSuperalgebra R (tensorSuperGrading ℳ 𝒩) :=
  { bracket := 0, bracket_mem_grading := fun {_ _ _ _} _ _ ↦ zero_mem _,
    bracket_skew := fun _ _ ↦ by simp, bracket_jacobi := fun _ _ _ ↦ by simp }

private lemma isLieSuperpairing_mk_of_abelian
    (ℳ : ZMod 2 → Submodule R M) (𝒩 : ZMod 2 → Submodule R N)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩] [LieSuperalgebra R ℳ]
    [LieSuperalgebra R 𝒩] (hM : IsAbelian ℳ) (hN : IsAbelian 𝒩) {actMN : Action ℳ 𝒩}
    {actNM : Action 𝒩 ℳ} (hMN : ∀ (m : M) (n : N), actMN m n = 0)
    (hNM : ∀ (n : N) (m : M), actNM n m = 0) :
    let _ := zeroLieTensorSuperGrading ℳ 𝒩
    IsLieSuperpairing actMN actNM (tensorSuperGrading ℳ 𝒩) (TensorProduct.mk R M N) := by
  let _ := zeroLieTensorSuperGrading ℳ 𝒩
  exact ⟨fun {_ _ _ _} hm hn ↦ tmul_mem_tensorSuperGrading ℳ 𝒩 hm hn,
    fun {_ _ m m'} _ _ _ ↦ by simp [hM m m', hMN],
    fun {_ _ _} {_ n n'} _ _ _ ↦ by simp [hN n n', hNM],
    fun {_ _ m n} m' n' _ _ ↦ by
      change (actNM n m) ⊗ₜ[R] (actMN m' n') =
        -(Superalgebra.koszulSign _ _ • (0 : TensorProduct R M N))
      simp [hNM, hMN]⟩

private noncomputable def abelianZeroTensorEquiv
    (ℳ : ZMod 2 → Submodule R M) (𝒩 : ZMod 2 → Submodule R N)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩] [LieSuperalgebra R ℳ]
    [LieSuperalgebra R 𝒩] (hM : IsAbelian ℳ) (hN : IsAbelian 𝒩) {actMN : Action ℳ 𝒩}
    {actNM : Action 𝒩 ℳ} (hMN : ∀ (m : M) (n : N), actMN m n = 0)
    (hNM : ∀ (n : N) (m : M), actNM n m = 0) :
    NonabelianTensor actMN actNM ≃ₗ[R] TensorProduct R M N := by
  let _ := zeroLieTensorSuperGrading ℳ 𝒩
  have hPair := isLieSuperpairing_mk_of_abelian ℳ 𝒩 hM hN hMN hNM
  let fwd := (nonabelianTensorLift hPair).toLinearMap
  let bwd := TensorProduct.lift (tmul actMN actNM)
  exact LinearEquiv.ofLinearMap fwd bwd
    (TensorProduct.ext' fun m n ↦ by
      change fwd (bwd (m ⊗ₜ[R] n)) = m ⊗ₜ[R] n
      simp only [bwd, TensorProduct.lift.tmul]; exact nonabelianTensorLift_tmul hPair m n)
    (nonabelianTensor_linearMap_ext fun m n ↦ by
      change bwd (fwd (tmul actMN actNM m n)) = tmul actMN actNM m n
      rw [show fwd (tmul actMN actNM m n) = m ⊗ₜ[R] n from nonabelianTensorLift_tmul hPair m n]
      exact TensorProduct.lift.tmul m n)

private lemma abelianZeroTensorEquiv_tmul
    (ℳ : ZMod 2 → Submodule R M) (𝒩 : ZMod 2 → Submodule R N)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩] [LieSuperalgebra R ℳ]
    [LieSuperalgebra R 𝒩] (hM : IsAbelian ℳ) (hN : IsAbelian 𝒩) {actMN : Action ℳ 𝒩}
    {actNM : Action 𝒩 ℳ} (hMN : ∀ (m : M) (n : N), actMN m n = 0)
    (hNM : ∀ (n : N) (m : M), actNM n m = 0) (m : M) (n : N) :
    abelianZeroTensorEquiv ℳ 𝒩 hM hN hMN hNM (tmul actMN actNM m n) = m ⊗ₜ[R] n := by
  let _ := zeroLieTensorSuperGrading ℳ 𝒩
  exact nonabelianTensorLift_tmul (isLieSuperpairing_mk_of_abelian ℳ 𝒩 hM hN hMN hNM) m n

private lemma mem_tensorSuperGrading_abelianZeroTensorEquiv_iff
    (ℳ : ZMod 2 → Submodule R M) (𝒩 : ZMod 2 → Submodule R N)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩] [LieSuperalgebra R ℳ]
    [LieSuperalgebra R 𝒩] (hM : IsAbelian ℳ) (hN : IsAbelian 𝒩) {actMN : Action ℳ 𝒩}
    {actNM : Action 𝒩 ℳ} (hMN : ∀ (m : M) (n : N), actMN m n = 0)
    (hNM : ∀ (n : N) (m : M), actNM n m = 0) (k : ZMod 2) (z : NonabelianTensor actMN actNM) :
    abelianZeroTensorEquiv ℳ 𝒩 hM hN hMN hNM z ∈ tensorSuperGrading ℳ 𝒩 k ↔
      z ∈ nonabelianTensorGrading actMN actNM k := by
  let _ := zeroLieTensorSuperGrading ℳ 𝒩
  let e := abelianZeroTensorEquiv ℳ 𝒩 hM hN hMN hNM
  have hfwd : ∀ (d : ZMod 2), ∀ u ∈ nonabelianTensorGrading actMN actNM d,
      e u ∈ tensorSuperGrading ℳ 𝒩 d := fun d u hu ↦
    (nonabelianTensorLift (isLieSuperpairing_mk_of_abelian ℳ 𝒩 hM hN hMN hNM)).map_mem hu
  refine ⟨fun hk ↦ ?_, hfwd k z⟩
  let z₀ := Superalgebra.proj (nonabelianTensorGrading actMN actNM) 0 z
  let z₁ := Superalgebra.proj (nonabelianTensorGrading actMN actNM) 1 z
  have hz : z = z₀ + z₁ := (Superalgebra.proj_zero_add_proj_one _ z).symm
  have hsum : e z₀ + e z₁ = e z := by rw [← map_add, ← hz]
  have h0 := hfwd 0 z₀ (Superalgebra.proj_mem _ 0 z)
  have h1 := hfwd 1 z₁ (Superalgebra.proj_mem _ 1 z)
  rcases Superalgebra.eq_zero_or_eq_one k with rfl | rfl
  · have hp1 : Superalgebra.proj (tensorSuperGrading ℳ 𝒩) 1 (e z) = 0 :=
      Superalgebra.proj_of_mem_ne _ hk (by decide)
    rw [← hsum, map_add, Superalgebra.proj_of_mem_ne _ h0 (by decide),
      Superalgebra.proj_of_mem_same _ h1, zero_add] at hp1
    rw [hz, e.map_eq_zero_iff.mp hp1, add_zero]; exact Superalgebra.proj_mem _ 0 z
  · have hp0 : Superalgebra.proj (tensorSuperGrading ℳ 𝒩) 0 (e z) = 0 :=
      Superalgebra.proj_of_mem_ne _ hk (by decide)
    rw [← hsum, map_add, Superalgebra.proj_of_mem_same _ h0,
      Superalgebra.proj_of_mem_ne _ h1 (by decide), add_zero] at hp0
    rw [hz, e.map_eq_zero_iff.mp hp0, zero_add]; exact Superalgebra.proj_mem _ 1 z

/-- When `2` is invertible in `R` and the even and odd pieces of `M^{ab}` are free `R`-modules,
`psi ℳ : Γ(M^{ab}) → M ⊗ M` is injective. -/
theorem injective_psi_of_free (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ]
    [LieSuperalgebra R ℳ] [Invertible (2 : R)]
    [Module.Free R ↥(abelianizationGrading ℳ 0)] [Module.Free R ↥(abelianizationGrading ℳ 1)] :
    Function.Injective (psi ℳ) := by
  have hInt : ∀ m n : M, mkAbelianization ℳ (adjointAction ℳ m n) =
      adjointAction (abelianizationGrading ℳ) (mkAbelianization ℳ m) (mkAbelianization ℳ n) :=
    fun m n ↦ (mkAbelianization ℳ).map_bracket m n
  let qMap := nonabelianTensorMap (mkAbelianization ℳ) (mkAbelianization ℳ) hInt hInt
  have hZeroAct : ∀ x y : Group.Abelianization ℳ,
      adjointAction (abelianizationGrading ℳ) x y = 0 := fun x y ↦ isAbelian_abelianization ℳ x y
  let abEquiv := abelianZeroTensorEquiv (abelianizationGrading ℳ) (abelianizationGrading ℳ)
    (isAbelian_abelianization ℳ) (isAbelian_abelianization ℳ) hZeroAct hZeroAct
  have hcomp : abEquiv.toLinearMap.comp (qMap.toLinearMap.comp (psi ℳ)) =
      gammaToSymTensor (abelianizationGrading ℳ) := by
    refine gamma_hom_ext_of_mem (abelianizationGrading ℳ) (fun q₀ ↦ ?_) (fun i j q hq q' hq' ↦ ?_)
    · obtain ⟨m₀, hm₀, hq₀⟩ := q₀.2
      rw [show q₀ = ⟨mkAbelianization ℳ m₀, mkQ_mem_quotGrading _ hm₀⟩ from Subtype.ext hq₀.symm]
      change abEquiv (qMap (psi ℳ (gammaZero (abelianizationGrading ℳ)
        ⟨mkAbelianization ℳ m₀, mkQ_mem_quotGrading _ hm₀⟩))) = _
      rw [psi_gammaZero_mkAbelianization ℳ hm₀, nonabelianTensorMap_tmul,
        abelianZeroTensorEquiv_tmul, gammaToSymTensor_gammaZero]
    · obtain ⟨m, hm, rfl⟩ := hq; obtain ⟨m', hm', rfl⟩ := hq'
      change abEquiv (qMap (psi ℳ (bGamma (abelianizationGrading ℳ)
        (mkAbelianization ℳ m) (mkAbelianization ℳ m')))) = _
      rw [psi_bGamma_mkAbelianization_of_mem ℳ hm hm', map_add,
        map_units_smul_ext qMap, nonabelianTensorMap_tmul, nonabelianTensorMap_tmul,
        map_add, map_units_smul_ext abEquiv, abelianZeroTensorEquiv_tmul,
        abelianZeroTensorEquiv_tmul,
        gammaToSymTensor_bGamma_of_mem (abelianizationGrading ℳ)
          (mkQ_mem_quotGrading _ hm) (mkQ_mem_quotGrading _ hm')]; rfl
  have hinj : Function.Injective (abEquiv.toLinearMap.comp (qMap.toLinearMap.comp (psi ℳ))) := by
    rw [hcomp]; exact gammaToSymTensor_injective (abelianizationGrading ℳ)
  exact Function.Injective.of_comp (f := abEquiv.toLinearMap.comp qMap.toLinearMap) hinj

/-- Short exact sequence `0 → Γ(M^{ab}) →[ψ] M ⊗ M →[π] M ∧ M → 0` when `2` is invertible and the
even and odd pieces of `M^{ab}` are free `R`-modules. -/
theorem shortExact_gamma_exteriorSquare_of_free (ℳ : ZMod 2 → Submodule R M)
    [DirectSum.Decomposition ℳ] [LieSuperalgebra R ℳ] [Invertible (2 : R)]
    [Module.Free R ↥(abelianizationGrading ℳ 0)] [Module.Free R ↥(abelianizationGrading ℳ 1)] :
    Function.Injective (psi ℳ) ∧
      LinearMap.range (psi ℳ) = LinearMap.ker (mkExteriorHom ℳ).toLinearMap ∧
      Function.Surjective (mkExteriorHom ℳ) :=
  ⟨injective_psi_of_free ℳ, (exact_gamma_exteriorSquare ℳ).2, (exact_gamma_exteriorSquare ℳ).1⟩

end InjectivePsi

end ExactSequencePsi

/-! ### 2. Structure Isomorphisms for `M □ M` and `(M ⊕ N) □ (M ⊕ N)` -/

section SquareSubmoduleIsomorphisms
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

section FreeAbelianization
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] [LieSuperalgebra R ℳ]
  [Invertible (2 : R)]
  [Module.Free R ↥(abelianizationGrading ℳ 0)] [Module.Free R ↥(abelianizationGrading ℳ 1)]

/-- Parity-preserving `R`-linear equivalence `M □ M ≃ₗ[R] Γ(M^{ab})` induced by `psi ℳ` when `2` is
invertible and `(M^{ab})_0`, `(M^{ab})_1` are free `R`-modules. -/
noncomputable def squareSubmoduleEquivGamma :
    ↥(squareSubmodule ℳ) ≃ₗ[R] Gamma (abelianizationGrading ℳ) :=
  ((LinearEquiv.ofInjective (psi ℳ) (injective_psi_of_free ℳ)).trans
    (LinearEquiv.ofEq _ _ (range_psi ℳ))).symm
@[simp, grind =] theorem squareSubmoduleEquivGamma_symm_apply
    (z : Gamma (abelianizationGrading ℳ)) :
    ((squareSubmoduleEquivGamma ℳ).symm z :
      NonabelianTensor (adjointAction ℳ) (adjointAction ℳ)) = psi ℳ z := by rfl
@[simp, grind =] theorem psi_squareSubmoduleEquivGamma (x : ↥(squareSubmodule ℳ)) :
    psi ℳ (squareSubmoduleEquivGamma ℳ x) = x.1 := by
  change ((squareSubmoduleEquivGamma ℳ).symm (squareSubmoduleEquivGamma ℳ x) :
    NonabelianTensor (adjointAction ℳ) (adjointAction ℳ)) = x.1
  rw [LinearEquiv.symm_apply_apply]

/-- `squareSubmoduleEquivGamma ℳ` is homogeneous of parity `0`. -/
theorem isHomogeneous_squareSubmoduleEquivGamma :
    TauCeti.LinearMap.IsHomogeneous (squareSubmoduleEquivGamma ℳ).toLinearMap
      (Superalgebra.subGrading
        (nonabelianTensorGrading (adjointAction ℳ) (adjointAction ℳ)) (squareSubmodule ℳ))
      (gammaGrading (abelianizationGrading ℳ)) 0 := by
  rw [TauCeti.LinearMap.isHomogeneous_def]; intro k x hx; rw [add_zero]
  have hxk := Superalgebra.mem_subGrading_iff.mp hx
  let z := squareSubmoduleEquivGamma ℳ x
  let z₀ := Superalgebra.proj (gammaGrading (abelianizationGrading ℳ)) 0 z
  let z₁ := Superalgebra.proj (gammaGrading (abelianizationGrading ℳ)) 1 z
  have hz : z = z₀ + z₁ := (Superalgebra.proj_zero_add_proj_one _ z).symm
  have hpz : psi ℳ z₀ + psi ℳ z₁ = x.1 := by rw [← map_add, ← hz, psi_squareSubmoduleEquivGamma]
  have h0 : psi ℳ z₀ ∈ nonabelianTensorGrading (adjointAction ℳ) (adjointAction ℳ) 0 := by
    simpa using (isHomogeneous_psi ℳ).map_mem (Superalgebra.proj_mem _ 0 z)
  have h1 : psi ℳ z₁ ∈ nonabelianTensorGrading (adjointAction ℳ) (adjointAction ℳ) 1 := by
    simpa using (isHomogeneous_psi ℳ).map_mem (Superalgebra.proj_mem _ 1 z)
  change z ∈ gammaGrading (abelianizationGrading ℳ) k
  rcases Superalgebra.eq_zero_or_eq_one k with rfl | rfl
  · have hp1 : Superalgebra.proj _ 1 x.1 = 0 := Superalgebra.proj_of_mem_ne _ hxk (by decide)
    rw [← hpz, map_add, Superalgebra.proj_of_mem_ne _ h0 (by decide),
      Superalgebra.proj_of_mem_same _ h1, zero_add] at hp1
    rw [hz, show z₁ = 0 from injective_psi_of_free ℳ (by rw [hp1, map_zero]), add_zero]
    exact Superalgebra.proj_mem _ 0 z
  · have hp0 : Superalgebra.proj _ 0 x.1 = 0 := Superalgebra.proj_of_mem_ne _ hxk (by decide)
    rw [← hpz, map_add, Superalgebra.proj_of_mem_same _ h0,
      Superalgebra.proj_of_mem_ne _ h1 (by decide), add_zero] at hp0
    rw [hz, show z₀ = 0 from injective_psi_of_free ℳ (by rw [hp0, map_zero]), zero_add]
    exact Superalgebra.proj_mem _ 1 z

/-- Degree-`i` `R`-linear equivalence `(M □ M)_i ≃ₗ[R] Γ(M^{ab})_i` for each `i : ZMod 2`. -/
noncomputable def squareSubmodulePieceEquivGamma (i : ZMod 2) :
    ↥(Superalgebra.subGrading
        (nonabelianTensorGrading (adjointAction ℳ) (adjointAction ℳ)) (squareSubmodule ℳ) i) ≃ₗ[R]
      ↥(gammaGrading (abelianizationGrading ℳ) i) :=
  { toFun := fun x ↦ ⟨squareSubmoduleEquivGamma ℳ x.1, by
      have h := (isHomogeneous_squareSubmoduleEquivGamma ℳ).map_mem x.2; rwa [add_zero] at h⟩
    map_add' := fun x y ↦ Subtype.ext (map_add (squareSubmoduleEquivGamma ℳ) x.1 y.1)
    map_smul' := fun r x ↦ Subtype.ext (map_smul (squareSubmoduleEquivGamma ℳ) r x.1)
    invFun := fun z ↦ ⟨(squareSubmoduleEquivGamma ℳ).symm z.1, by
      rw [Superalgebra.mem_subGrading_iff, squareSubmoduleEquivGamma_symm_apply]
      have h := (isHomogeneous_psi ℳ).map_mem z.2; rwa [add_zero] at h⟩
    left_inv := fun x ↦ Subtype.ext ((squareSubmoduleEquivGamma ℳ).symm_apply_apply x.1)
    right_inv := fun z ↦ Subtype.ext ((squareSubmoduleEquivGamma ℳ).apply_symm_apply z.1) }

end FreeAbelianization

/-- Superdimension formula for `M □ M` over a field `F` of characteristic `≠ 2` when `M^{ab}` has
superdimension `(p | q)`. -/
theorem hasSuperdim_squareSubmodule {F L : Type*} [Field F] [AddCommGroup L] [Module F L]
    [FiniteDimensional F L] (ℒ : ZMod 2 → Submodule F L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra F ℒ] (h2 : (2 : F) ≠ 0) {p q : ℕ}
    (hab : HasSuperdim F (abelianizationGrading ℒ) p q) :
    HasSuperdim F
      (Superalgebra.subGrading
        (nonabelianTensorGrading (adjointAction ℒ) (adjointAction ℒ)) (squareSubmodule ℒ))
      (p + p * (p - 1) / 2 + q * (q - 1) / 2) (p * q) := by
  let _ := invertibleOfNonzero h2
  have _ : FiniteDimensional F (Group.Abelianization ℒ) := Module.Finite.quotient F _
  exact ⟨(squareSubmodulePieceEquivGamma ℒ 0).finrank_eq.trans
      (finrank_gammaGrading_zero (abelianizationGrading ℒ) hab.1 hab.2),
    (squareSubmodulePieceEquivGamma ℒ 1).finrank_eq.trans
      (finrank_gammaGrading_one (abelianizationGrading ℒ) hab.1 hab.2)⟩

private noncomputable def gammaEquivSquareSubmoduleOfIsAbelian
    (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] [LieSuperalgebra R ℳ]
    [Invertible (2 : R)] [Module.Free R ↥(ℳ 0)] [Module.Free R ↥(ℳ 1)] (hM : IsAbelian ℳ) :
    Gamma ℳ ≃ₗ[R] ↥(squareSubmodule ℳ) := by
  let e := abelianizationEquivOfIsAbelian ℳ hM
  have _ : Module.Free R ↥(abelianizationGrading ℳ 0) :=
    Module.Free.of_equiv (e.pieceLinearEquiv 0).symm
  have _ : Module.Free R ↥(abelianizationGrading ℳ 1) :=
    Module.Free.of_equiv (e.pieceLinearEquiv 1).symm
  exact (gammaMapEquiv e.symm.toLinearEquiv e.symm.isHomogeneous_zero).trans
    (squareSubmoduleEquivGamma ℳ).symm

private lemma mem_subGrading_gammaEquivSquareSubmoduleOfIsAbelian_iff
    (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] [LieSuperalgebra R ℳ]
    [Invertible (2 : R)] [Module.Free R ↥(ℳ 0)] [Module.Free R ↥(ℳ 1)] (hM : IsAbelian ℳ)
    (k : ZMod 2) (z : Gamma ℳ) :
    gammaEquivSquareSubmoduleOfIsAbelian ℳ hM z ∈
        Superalgebra.subGrading
          (nonabelianTensorGrading (adjointAction ℳ) (adjointAction ℳ)) (squareSubmodule ℳ) k ↔
      z ∈ gammaGrading ℳ k := by
  let e := abelianizationEquivOfIsAbelian ℳ hM
  have _ : Module.Free R ↥(abelianizationGrading ℳ 0) :=
    Module.Free.of_equiv (e.pieceLinearEquiv 0).symm
  have _ : Module.Free R ↥(abelianizationGrading ℳ 1) :=
    Module.Free.of_equiv (e.pieceLinearEquiv 1).symm
  let w := gammaMapEquiv e.symm.toLinearEquiv e.symm.isHomogeneous_zero z
  have hw := mem_gammaGrading_gammaMapEquiv_iff e.symm.toLinearEquiv e.symm.isHomogeneous_zero k z
  refine ⟨fun hk ↦ hw.mp ?_, fun hk ↦ ?_⟩
  · have h := (isHomogeneous_squareSubmoduleEquivGamma ℳ).map_mem hk; rw [add_zero] at h
    change squareSubmoduleEquivGamma ℳ ((squareSubmoduleEquivGamma ℳ).symm w) ∈ _ at h
    rwa [LinearEquiv.apply_symm_apply] at h
  · rw [Superalgebra.mem_subGrading_iff]
    change psi ℳ w ∈ nonabelianTensorGrading (adjointAction ℳ) (adjointAction ℳ) k
    have h := (isHomogeneous_psi ℳ).map_mem (hw.mpr hk); rwa [add_zero] at h

section AbelianizationSquare
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] [LieSuperalgebra R ℳ]
  [Invertible (2 : R)]
  [Module.Free R ↥(abelianizationGrading ℳ 0)] [Module.Free R ↥(abelianizationGrading ℳ 1)]

/-- Parity-preserving `R`-linear isomorphism `Γ(M^{ab}) ≃ₗ[R] M^{ab} □ M^{ab}` when `2` is
invertible and `(M^{ab})_0`, `(M^{ab})_1` are free `R`-modules. -/
noncomputable def gammaAbelianizationEquivSquareSubmodule :
    Gamma (abelianizationGrading ℳ) ≃ₗ[R] ↥(squareSubmodule (abelianizationGrading ℳ)) :=
  gammaEquivSquareSubmoduleOfIsAbelian (abelianizationGrading ℳ) (isAbelian_abelianization ℳ)
/-- `gammaAbelianizationEquivSquareSubmodule ℳ` is homogeneous of parity `0`. -/
theorem isHomogeneous_gammaAbelianizationEquivSquareSubmodule :
    TauCeti.LinearMap.IsHomogeneous (gammaAbelianizationEquivSquareSubmodule ℳ).toLinearMap
      (gammaGrading (abelianizationGrading ℳ))
      (Superalgebra.subGrading
        (nonabelianTensorGrading (adjointAction (abelianizationGrading ℳ))
          (adjointAction (abelianizationGrading ℳ)))
        (squareSubmodule (abelianizationGrading ℳ))) 0 := by
  rw [TauCeti.LinearMap.isHomogeneous_def]; intro k z hz; rw [add_zero]
  exact (mem_subGrading_gammaEquivSquareSubmoduleOfIsAbelian_iff
    (abelianizationGrading ℳ) (isAbelian_abelianization ℳ) k z).mpr hz

/-- Parity-preserving `R`-linear isomorphism `M □ M ≃ₗ[R] M^{ab} □ M^{ab}` when `2` is invertible
and `(M^{ab})_0`, `(M^{ab})_1` are free `R`-modules. -/
noncomputable def squareSubmoduleEquivAbelianizationSquare :
    ↥(squareSubmodule ℳ) ≃ₗ[R] ↥(squareSubmodule (abelianizationGrading ℳ)) :=
  (squareSubmoduleEquivGamma ℳ).trans (gammaAbelianizationEquivSquareSubmodule ℳ)
/-- `squareSubmoduleEquivAbelianizationSquare ℳ` is homogeneous of parity `0`. -/
theorem isHomogeneous_squareSubmoduleEquivAbelianizationSquare :
    TauCeti.LinearMap.IsHomogeneous (squareSubmoduleEquivAbelianizationSquare ℳ).toLinearMap
      (Superalgebra.subGrading
        (nonabelianTensorGrading (adjointAction ℳ) (adjointAction ℳ)) (squareSubmodule ℳ))
      (Superalgebra.subGrading
        (nonabelianTensorGrading (adjointAction (abelianizationGrading ℳ))
          (adjointAction (abelianizationGrading ℳ)))
        (squareSubmodule (abelianizationGrading ℳ))) 0 := by
  rw [TauCeti.LinearMap.isHomogeneous_def]; intro k x hx; rw [add_zero]
  have h1 := (isHomogeneous_squareSubmoduleEquivGamma ℳ).map_mem hx; rw [add_zero] at h1
  have h2 := (isHomogeneous_gammaAbelianizationEquivSquareSubmodule ℳ).map_mem h1
  rwa [add_zero] at h2

end AbelianizationSquare

section ProdAbelian
variable (ℳ : ZMod 2 → Submodule R M) (𝒩 : ZMod 2 → Submodule R N)
  [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]
  [LieSuperalgebra R ℳ] [LieSuperalgebra R 𝒩] [Invertible (2 : R)]
  [Module.Free R ↥(ℳ 0)] [Module.Free R ↥(ℳ 1)] [Module.Free R ↥(𝒩 0)] [Module.Free R ↥(𝒩 1)]

/-- Direct-sum square decomposition `(M ⊕ N) □ (M ⊕ N) ≃ₗ[R] (M □ M) × (N □ N) × (M ⊗ N)` for two
abelian Lie superalgebras `(M, ℳ)` and `(N, 𝒩)` whose homogeneous pieces are free `R`-modules when
`2` is invertible. -/
noncomputable def squareSubmoduleProdAbelianEquiv (hM : IsAbelian ℳ) (hN : IsAbelian 𝒩) :
    ↥(squareSubmodule (prodSuperGrading ℳ 𝒩)) ≃ₗ[R]
      ↥(squareSubmodule ℳ) × ↥(squareSubmodule 𝒩) ×
        NonabelianTensor (trivialAction ℳ 𝒩) (trivialAction 𝒩 ℳ) := by
  have hMN : IsAbelian (prodSuperGrading ℳ 𝒩) := (isAbelian_prod_iff ℳ 𝒩).mpr ⟨hM, hN⟩
  have _ : Module.Free R ↥(prodSuperGrading ℳ 𝒩 0) :=
    Module.Free.of_equiv (prodSuperGradingPieceEquiv ℳ 𝒩 0).symm
  have _ : Module.Free R ↥(prodSuperGrading ℳ 𝒩 1) :=
    Module.Free.of_equiv (prodSuperGradingPieceEquiv ℳ 𝒩 1).symm
  exact ((gammaEquivSquareSubmoduleOfIsAbelian (prodSuperGrading ℳ 𝒩) hMN).symm.trans
    (gammaProdEquiv ℳ 𝒩)).trans
      (LinearEquiv.prodCongr (gammaEquivSquareSubmoduleOfIsAbelian ℳ hM)
        (LinearEquiv.prodCongr (gammaEquivSquareSubmoduleOfIsAbelian 𝒩 hN)
          (abelianZeroTensorEquiv ℳ 𝒩 hM hN (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).symm))

/-- Parity preservation of `squareSubmoduleProdAbelianEquiv`: an element of `(M ⊕ N) □ (M ⊕ N)` has
parity `k` if and only if its components lie in `(M □ M)_k × (N □ N)_k × (M ⊗ N)_k`. -/
theorem mem_prod_squareSubmoduleProdAbelianEquiv_iff
    (hM : IsAbelian ℳ) (hN : IsAbelian 𝒩) (k : ZMod 2)
    (x : ↥(squareSubmodule (prodSuperGrading ℳ 𝒩))) :
    x ∈ Superalgebra.subGrading
          (nonabelianTensorGrading (adjointAction (prodSuperGrading ℳ 𝒩))
            (adjointAction (prodSuperGrading ℳ 𝒩)))
          (squareSubmodule (prodSuperGrading ℳ 𝒩)) k ↔
      squareSubmoduleProdAbelianEquiv ℳ 𝒩 hM hN x ∈
        (Superalgebra.subGrading
          (nonabelianTensorGrading (adjointAction ℳ) (adjointAction ℳ))
          (squareSubmodule ℳ) k).prod
          ((Superalgebra.subGrading
            (nonabelianTensorGrading (adjointAction 𝒩) (adjointAction 𝒩))
            (squareSubmodule 𝒩) k).prod
            (nonabelianTensorGrading (trivialAction ℳ 𝒩) (trivialAction 𝒩 ℳ) k)) := by
  have hMN : IsAbelian (prodSuperGrading ℳ 𝒩) := (isAbelian_prod_iff ℳ 𝒩).mpr ⟨hM, hN⟩
  have _ : Module.Free R ↥(prodSuperGrading ℳ 𝒩 0) :=
    Module.Free.of_equiv (prodSuperGradingPieceEquiv ℳ 𝒩 0).symm
  have _ : Module.Free R ↥(prodSuperGrading ℳ 𝒩 1) :=
    Module.Free.of_equiv (prodSuperGradingPieceEquiv ℳ 𝒩 1).symm
  let eP := gammaEquivSquareSubmoduleOfIsAbelian (prodSuperGrading ℳ 𝒩) hMN
  let eT := abelianZeroTensorEquiv ℳ 𝒩 hM hN
    (actMN := trivialAction ℳ 𝒩) (actNM := trivialAction 𝒩 ℳ)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hT : ∀ t : TensorProduct R M N,
      eT.symm t ∈ nonabelianTensorGrading (trivialAction ℳ 𝒩) (trivialAction 𝒩 ℳ) k ↔
        t ∈ tensorSuperGrading ℳ 𝒩 k := fun t ↦ by
    rw [← mem_tensorSuperGrading_abelianZeroTensorEquiv_iff ℳ 𝒩 hM hN
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) k (eT.symm t)]
    change eT (eT.symm t) ∈ _ ↔ _; rw [eT.apply_symm_apply]
  let z := eP.symm x
  rw [show x = eP z from (eP.apply_symm_apply x).symm,
    mem_subGrading_gammaEquivSquareSubmoduleOfIsAbelian_iff (prodSuperGrading ℳ 𝒩) hMN k z,
    mem_gammaGrading_prod_iff ℳ 𝒩 k z]
  dsimp only [squareSubmoduleProdAbelianEquiv, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply]
  rw [show (gammaEquivSquareSubmoduleOfIsAbelian (prodSuperGrading ℳ 𝒩) hMN).symm (eP z) = z from
    eP.symm_apply_apply z]
  simp only [Submodule.mem_prod,
    mem_subGrading_gammaEquivSquareSubmoduleOfIsAbelian_iff ℳ hM k,
    mem_subGrading_gammaEquivSquareSubmoduleOfIsAbelian_iff 𝒩 hN k]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, (hT _).mpr h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, (hT _).mp h3⟩⟩

end ProdAbelian

end SquareSubmoduleIsomorphisms

end Papers.arxiv_2209_09514
