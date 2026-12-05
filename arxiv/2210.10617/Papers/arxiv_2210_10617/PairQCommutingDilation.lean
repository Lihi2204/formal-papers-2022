module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sibaprasad Barik, Bappa Bisai, "A
   generalization of Ando's dilation, and isometric dilations for a class of tuples of
   $q$-commuting contractions", arXiv:2210.10617, https://arxiv.org/abs/2210.10617. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_10617.PairIsometricDilation
public import Papers.arxiv_2210_10617.PairUnitaryDilation

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Scalar $q$-Commuting Isometric Dilation and $Q$-Commuting Unitary Dilation

This module formalizes Corollary 2.2, Remark 2.3 (Ando's commuting isometric
dilation), and Theorem 2.5 of `arXiv:2210.10617v1` under standard Lean
axioms, together with a concrete non-isometric contractive witness on `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

- `Papers.arxiv_2210_10617.exists_qCommuting_pair_isometric_dilation`: Corollary 2.2, scalar
  $q$-commuting isometric co-extension dilation for contractions satisfying $T_1 T_2 = q T_2 T_1$
  with $|q| = 1$.
- `Papers.arxiv_2210_10617.ando_commuting_pair_isometric_dilation`: Remark 2.3, recovering Ando's
  commuting isometric co-extension dilation at $q = 1$.
- `Papers.arxiv_2210_10617.exists_opQCommuting_unitary_dilation`: Theorem 2.5, simultaneous
  $\widetilde{Q}$-commuting unitary dilation of a pair of $Q$-commuting contractions.
- `Papers.arxiv_2210_10617.exists_opQCommuting_dilation_witness`: concrete non-isometric
  contractive pair with non-scalar unitary $Q$ witnessing Theorems 2.1 and 2.5.

## Source correspondence

- `main.tex` (`arXiv:2210.10617v1`):
  - Corollary 2.2 (`\label{qcommdil}`, lines 440–448): `exists_qCommuting_pair_isometric_dilation`.
  - Remark 2.3 (lines 450–452): `ando_commuting_pair_isometric_dilation`.
  - Theorem 2.5 (`\label{Qcommunidil}`, lines 519–523): `exists_opQCommuting_unitary_dilation`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_10617

open ContinuousLinearMap
open scoped InnerProductSpace InnerProduct

universe u

section ScalarAndUnitaryDilation

private lemma smul_one_mem_unitary {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {q : ℂ} (hq : ‖q‖ = 1) :
    q • (1 : H →L[ℂ] H) ∈ unitary (H →L[ℂ] H) := by
  have hmul_conj : q * starRingEnd ℂ q = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hq, one_pow, Complex.ofReal_one]
  have hconj_mul : starRingEnd ℂ q * q = 1 := by
    rw [mul_comm, hmul_conj]
  rw [Unitary.mem_iff, star_smul, star_one, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.mul_def]
  constructor <;> ext x <;>
    simp [smul_smul, show star q = starRingEnd ℂ q from rfl, hconj_mul, hmul_conj]

private lemma clm_pow_comp_embed_of_comm {H K : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (ι : H →ₗᵢ[ℂ] K) (U : K →L[ℂ] K) (V : H →L[ℂ] H)
    (hUV : U ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L V) (k : ℕ) :
    (U ^ k) ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L (V ^ k) := by
  induction k with
  | zero => ext x; rfl
  | succ m ih =>
    rw [pow_succ, ContinuousLinearMap.mul_def, comp_assoc, hUV, ← comp_assoc, ih,
      comp_assoc, ← ContinuousLinearMap.mul_def, ← pow_succ]

/-- **Corollary 2.2 of Barik–Bisai (`arXiv:2210.10617v1`).** Every pair $(T_1, T_2)$ of
contractions satisfying $T_1 T_2 = q T_2 T_1$ for a unimodular scalar $q \in \mathbb{T}$ admits
a simultaneous $q$-commuting isometric co-extension dilation $(V_1, V_2)$. -/
theorem exists_qCommuting_pair_isometric_dilation {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T₁ T₂ : H →L[ℂ] H) (q : ℂ)
    (hT₁ : ‖T₁‖ ≤ 1) (hT₂ : ‖T₂‖ ≤ 1) (hq : ‖q‖ = 1)
    (hcomm : T₁ ∘L T₂ = q • (T₂ ∘L T₁)) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (ι : H →ₗᵢ[ℂ] K) (V₁ V₂ : K →L[ℂ] K),
      Isometry V₁ ∧ Isometry V₂ ∧
      V₁ ∘L V₂ = q • (V₂ ∘L V₁) ∧
      (∀ k₁ k₂ : ℕ, ι.toContinuousLinearMap† ∘L ((V₁ ^ k₁) ∘L (V₂ ^ k₂)) ∘L
        ι.toContinuousLinearMap = (T₁ ^ k₁) ∘L (T₂ ^ k₂)) ∧
      ((V₁†) ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L (T₁†) ∧
       (V₂†) ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L (T₂†)) := by
  have hQ : q • (1 : H →L[ℂ] H) ∈ unitary (H →L[ℂ] H) := smul_one_mem_unitary hq
  have hcommQ : T₁ ∘L T₂ = (q • (1 : H →L[ℂ] H)) ∘L T₂ ∘L T₁ := by
    rw [hcomm]
    ext x
    simp
  obtain ⟨K, i₁, i₂, i₃, ι, V₁, V₂, Qtilde, hV₁, hV₂, _, hV_comm, hdil, hcoext, _, _, hQ_smul⟩ :=
    exists_opQCommuting_isometric_dilation_left T₁ T₂ (q • 1) hT₁ hT₂ hQ hcommQ
  have hQt : Qtilde = q • (1 : K →L[ℂ] K) := hQ_smul q rfl
  refine ⟨K, i₁, i₂, i₃, ι, V₁, V₂, hV₁, hV₂, ?_, hdil, hcoext⟩
  rw [hV_comm, hQt]
  ext x
  simp

/-- **Remark 2.3 of Barik–Bisai (`arXiv:2210.10617v1`).** Specializing Corollary 2.2 to $q = 1$
recovers Ando's commuting isometric co-extension dilation for any pair of commuting contractions. -/
theorem ando_commuting_pair_isometric_dilation {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T₁ T₂ : H →L[ℂ] H)
    (hT₁ : ‖T₁‖ ≤ 1) (hT₂ : ‖T₂‖ ≤ 1) (hcomm : T₁ ∘L T₂ = T₂ ∘L T₁) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (ι : H →ₗᵢ[ℂ] K) (V₁ V₂ : K →L[ℂ] K),
      Isometry V₁ ∧ Isometry V₂ ∧
      V₁ ∘L V₂ = V₂ ∘L V₁ ∧
      (∀ k₁ k₂ : ℕ, ι.toContinuousLinearMap† ∘L ((V₁ ^ k₁) ∘L (V₂ ^ k₂)) ∘L
        ι.toContinuousLinearMap = (T₁ ^ k₁) ∘L (T₂ ^ k₂)) ∧
      ((V₁†) ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L (T₁†) ∧
       (V₂†) ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L (T₂†)) := by
  obtain ⟨K, i₁, i₂, i₃, ι, V₁, V₂, hV₁, hV₂, hVc, hdil, hcoext⟩ :=
    exists_qCommuting_pair_isometric_dilation T₁ T₂ 1 hT₁ hT₂ norm_one (by simpa using hcomm)
  exact ⟨K, i₁, i₂, i₃, ι, V₁, V₂, hV₁, hV₂, by simpa using hVc, hdil, hcoext⟩

/-- **Theorem 2.5 of Barik–Bisai (`arXiv:2210.10617v1`).** Every pair $(T_1, T_2)$ of
$Q$-commuting contractions on a complex Hilbert space $H$ (where $Q$ is unitary) dilates
simultaneously to a pair of $\widetilde{Q}$-commuting unitaries $(U_1, U_2)$ on a larger Hilbert
space $K \supseteq H$, with $H$ reducing for the unitary $\widetilde{Q}$ and $\widetilde{Q}|_H
= Q$. -/
theorem exists_opQCommuting_unitary_dilation {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T₁ T₂ Q : H →L[ℂ] H)
    (hT₁ : ‖T₁‖ ≤ 1) (hT₂ : ‖T₂‖ ≤ 1) (hQ : Q ∈ unitary (H →L[ℂ] H))
    (hcomm : IsOpQCommuting Q T₁ T₂) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (ι : H →ₗᵢ[ℂ] K) (U₁ U₂ Qtilde : K →L[ℂ] K),
      U₁ ∈ unitary (K →L[ℂ] K) ∧ U₂ ∈ unitary (K →L[ℂ] K) ∧ Qtilde ∈ unitary (K →L[ℂ] K) ∧
      IsOpQCommuting Qtilde U₁ U₂ ∧
      (∀ k₁ k₂ : ℕ, ι.toContinuousLinearMap† ∘L ((U₁ ^ k₁) ∘L (U₂ ^ k₂)) ∘L
        ι.toContinuousLinearMap = (T₁ ^ k₁) ∘L (T₂ ^ k₂)) ∧
      (LinearMap.range ι.toLinearMap).IsReducing (Qtilde : Module.End ℂ K) ∧
      Qtilde ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L Q := by
  obtain ⟨K₁, _, _, _, ι₁, V₁, V₂, Q₁, hV₁, hV₂, hQ₁, hV_comm, hdil₁, _, _, hQ₁_emb⟩ :=
    exists_opQCommuting_isometric_dilation T₁ T₂ Q hT₁ hT₂ hQ hcomm
  obtain ⟨K₂, i₁, i₂, i₃, ι₂, U₁, U₂, Q₂, hU₁, hU₂, hQ₂, hU_comm, hU₁_ext, hU₂_ext,
      _, hQ₂_emb, _⟩ :=
    exists_opQCommuting_unitary_extension V₁ V₂ Q₁ hV₁ hV₂ hQ₁ hV_comm
  let ι : H →ₗᵢ[ℂ] K₂ := ι₂.comp ι₁
  have hι_clm : ι.toContinuousLinearMap = ι₂.toContinuousLinearMap ∘L ι₁.toContinuousLinearMap :=
    rfl
  have hQ₂_emb' : Q₂ ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L Q := by
    rw [hι_clm, ← comp_assoc, hQ₂_emb, comp_assoc, hQ₁_emb, ← comp_assoc]
  have hι₂_self : ι₂.toContinuousLinearMap† ∘L ι₂.toContinuousLinearMap = 1 := by
    ext x
    refine ext_inner_right ℂ fun y ↦ ?_
    rw [comp_apply, adjoint_inner_left, LinearIsometry.coe_toContinuousLinearMap,
      ι₂.inner_map_map]
    rfl
  have hdil : ∀ k₁ k₂ : ℕ, ι.toContinuousLinearMap† ∘L ((U₁ ^ k₁) ∘L (U₂ ^ k₂)) ∘L
      ι.toContinuousLinearMap = (T₁ ^ k₁) ∘L (T₂ ^ k₂) := fun k₁ k₂ ↦ by
    calc ι.toContinuousLinearMap† ∘L ((U₁ ^ k₁) ∘L (U₂ ^ k₂)) ∘L ι.toContinuousLinearMap
        = ι₁.toContinuousLinearMap† ∘L ι₂.toContinuousLinearMap† ∘L
            ((U₁ ^ k₁) ∘L ((U₂ ^ k₂) ∘L ι₂.toContinuousLinearMap)) ∘L
            ι₁.toContinuousLinearMap := by
          rw [hι_clm, adjoint_comp]
          simp only [comp_assoc]
      _ = ι₁.toContinuousLinearMap† ∘L ι₂.toContinuousLinearMap† ∘L
            (ι₂.toContinuousLinearMap ∘L ((V₁ ^ k₁) ∘L (V₂ ^ k₂))) ∘L
            ι₁.toContinuousLinearMap := by
          rw [clm_pow_comp_embed_of_comm ι₂ U₂ V₂ hU₂_ext k₂, ← comp_assoc (U₁ ^ k₁),
            clm_pow_comp_embed_of_comm ι₂ U₁ V₁ hU₁_ext k₁]
          simp only [comp_assoc]
      _ = ι₁.toContinuousLinearMap† ∘L ((ι₂.toContinuousLinearMap† ∘L ι₂.toContinuousLinearMap) ∘L
            ((V₁ ^ k₁) ∘L (V₂ ^ k₂))) ∘L ι₁.toContinuousLinearMap := by
          simp only [comp_assoc]
      _ = ι₁.toContinuousLinearMap† ∘L ((V₁ ^ k₁) ∘L (V₂ ^ k₂)) ∘L ι₁.toContinuousLinearMap := by
          rw [hι₂_self, show (1 : K₁ →L[ℂ] K₁) ∘L ((V₁ ^ k₁) ∘L (V₂ ^ k₂)) =
            (V₁ ^ k₁) ∘L (V₂ ^ k₂) by ext x; rfl]
      _ = (T₁ ^ k₁) ∘L (T₂ ^ k₂) := hdil₁ k₁ k₂
  have hQ₂_red : (LinearMap.range ι.toLinearMap).IsReducing (Q₂ : Module.End ℂ K₂) := by
    rw [Submodule.isReducing_iff, Module.End.mem_invtSubmodule, Module.End.mem_invtSubmodule]
    constructor
    · rintro _ ⟨h, rfl⟩
      exact ⟨Q h, (DFunLike.congr_fun hQ₂_emb' h).symm⟩
    · intro z hz
      change Q₂ z ∈ (LinearMap.range ι.toLinearMap)ᗮ
      rw [Submodule.mem_orthogonal]
      rintro _ ⟨h, rfl⟩
      have hQQ : Q ∘L Q† = 1 := by
        rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.mul_def] at hQ
        exact hQ.2
      have hQ₂_1 : Q₂† ∘L Q₂ = 1 := by
        rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.mul_def] at hQ₂
        exact hQ₂.1
      have hι_eq : ι.toLinearMap h = Q₂ (ι ((Q†) h)) := by
        change ι h = (Q₂ ∘L ι.toContinuousLinearMap) ((Q†) h)
        rw [hQ₂_emb', comp_apply]
        change ι h = ι (Q ((Q†) h))
        rw [show Q ((Q†) h) = h from DFunLike.congr_fun hQQ h]
      rw [hι_eq, ← adjoint_inner_left,
        show (Q₂†) (Q₂ (ι ((Q†) h))) = ι ((Q†) h) from DFunLike.congr_fun hQ₂_1 (ι ((Q†) h))]
      exact (Submodule.mem_orthogonal _ _).mp hz _ ⟨(Q†) h, rfl⟩
  exact ⟨K₂, i₁, i₂, i₃, ι, U₁, U₂, Q₂, hU₁, hU₂, hQ₂, hU_comm, hdil, hQ₂_red, hQ₂_emb'⟩

end ScalarAndUnitaryDilation

section NonVacuityWitness

private lemma mem_unitary_of_iso_surj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {U : H →L[ℂ] H} (hI : Isometry U)
    (hS : Function.Surjective U) : U ∈ unitary (H →L[ℂ] H) := by
  let f : H →ₗᵢ[ℂ] H := ⟨U.toLinearMap, hI.norm_map_of_map_zero (map_zero U)⟩
  let e : H ≃ₗᵢ[ℂ] H := LinearIsometryEquiv.ofSurjective f hS
  have he : (e : H →L[ℂ] H) = U := by
    ext x
    exact congr_fun (LinearIsometryEquiv.coe_ofSurjective f hS) x
  rw [← he, Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]
  have hadj : (e : H →L[ℂ] H)† = (e.symm : H →L[ℂ] H) := by
    symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    change ⟪e.symm x, y⟫_ℂ = ⟪x, e y⟫_ℂ
    rw [← e.inner_map_map (e.symm x) y, e.apply_symm_apply]
  rw [hadj]
  constructor
  · ext x; exact e.symm_apply_apply x
  · ext x; exact e.apply_symm_apply x

/-- Concrete non-isometric contractive witness on `EuclideanSpace ℂ (Fin 2)` for Theorems 2.1 and
2.5: $T_1(a, b) = \tfrac{1}{2}(b, a)$, $T_2(a, b) = \tfrac{1}{2}(a, i b)$, and non-scalar unitary
$Q(a, b) = (i a, -i b)$ satisfy $T_1 T_2 = T_2 Q T_1$ and $T_1 T_2 \neq T_2 T_1$. -/
theorem exists_opQCommuting_dilation_witness :
    ∃ (T₁ T₂ Q : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      ‖T₁‖ ≤ 1 ∧ ‖T₂‖ ≤ 1 ∧ ¬ Isometry T₁ ∧ ¬ Isometry T₂ ∧
      Q ∈ unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∧
      (∀ c : ℂ, Q ≠ c • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) ∧
      T₁ ∘L T₂ = T₂ ∘L Q ∘L T₁ ∧ T₁ ∘L T₂ ≠ T₂ ∘L T₁ ∧
      (∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (ι : EuclideanSpace ℂ (Fin 2) →ₗᵢ[ℂ] K) (V₁ V₂ Qtilde : K →L[ℂ] K),
        Isometry V₁ ∧ Isometry V₂ ∧ Qtilde ∈ unitary (K →L[ℂ] K) ∧
        IsOpQCommuting Qtilde V₁ V₂ ∧
        (∀ k₁ k₂ : ℕ, ι.toContinuousLinearMap† ∘L ((V₁ ^ k₁) ∘L (V₂ ^ k₂)) ∘L
          ι.toContinuousLinearMap = (T₁ ^ k₁) ∘L (T₂ ^ k₂)) ∧
        ((V₁†) ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L (T₁†) ∧
         (V₂†) ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L (T₂†)) ∧
        (LinearMap.range ι.toLinearMap).IsReducing (Qtilde : Module.End ℂ K) ∧
        Qtilde ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L Q) ∧
      (∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (ι : EuclideanSpace ℂ (Fin 2) →ₗᵢ[ℂ] K) (U₁ U₂ Qtilde : K →L[ℂ] K),
        U₁ ∈ unitary (K →L[ℂ] K) ∧ U₂ ∈ unitary (K →L[ℂ] K) ∧ Qtilde ∈ unitary (K →L[ℂ] K) ∧
        IsOpQCommuting Qtilde U₁ U₂ ∧
        (∀ k₁ k₂ : ℕ, ι.toContinuousLinearMap† ∘L ((U₁ ^ k₁) ∘L (U₂ ^ k₂)) ∘L
          ι.toContinuousLinearMap = (T₁ ^ k₁) ∘L (T₂ ^ k₂)) ∧
        (LinearMap.range ι.toLinearMap).IsReducing (Qtilde : Module.End ℂ K) ∧
        Qtilde ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L Q) := by
  let H := EuclideanSpace ℂ (Fin 2)
  let e := EuclideanSpace.equiv (Fin 2) ℂ
  let mkOp (f : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) : H →L[ℂ] H :=
    e.symm.toContinuousLinearMap ∘L f.toContinuousLinearMap ∘L e.toContinuousLinearMap
  let V₁ : H →L[ℂ] H := mkOp
    { toFun := fun v ↦ ![v 1, v 0]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }
  let V₂ : H →L[ℂ] H := mkOp
    { toFun := fun v ↦ ![v 0, Complex.I * v 1]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }
  let Q : H →L[ℂ] H := mkOp
    { toFun := fun v ↦ ![Complex.I * v 0, -Complex.I * v 1]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> (simp; ring) }
  let T₁ : H →L[ℂ] H := (1 / 2 : ℂ) • V₁
  let T₂ : H →L[ℂ] H := (1 / 2 : ℂ) • V₂
  have hmk : ∀ (f : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) (x : H) (i : Fin 2),
      (mkOp f x) i = f (fun j ↦ x j) i := fun _ _ _ ↦ rfl
  have hnorm_sq : ∀ x : H, ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := fun x ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hV₁ : Isometry V₁ := AddMonoidHomClass.isometry_of_norm V₁ fun x ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [hnorm_sq, hnorm_sq]; simp [V₁, hmk]; ring
  have hV₂ : Isometry V₂ := AddMonoidHomClass.isometry_of_norm V₂ fun x ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [hnorm_sq, hnorm_sq]; simp [V₂, hmk]
  have hT₁_norm : ‖T₁‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun x ↦ by
    have hV : ‖V₁ x‖ = ‖x‖ := hV₁.norm_map_of_map_zero (map_zero V₁) x
    change ‖(1 / 2 : ℂ) • V₁ x‖ ≤ 1 * ‖x‖
    rw [norm_smul, hV]
    norm_num
    linarith [norm_nonneg x]
  have hT₂_norm : ‖T₂‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun x ↦ by
    have hV : ‖V₂ x‖ = ‖x‖ := hV₂.norm_map_of_map_zero (map_zero V₂) x
    change ‖(1 / 2 : ℂ) • V₂ x‖ ≤ 1 * ‖x‖
    rw [norm_smul, hV]
    norm_num
    linarith [norm_nonneg x]
  have hx₀ : ‖(e.symm ![1, 0] : H)‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
      have hes : ∀ (v : Fin 2 → ℂ) (j : Fin 2), (e.symm v) j = v j := fun _ _ ↦ rfl
      rw [hnorm_sq]; simp [hes]
  have hT₁_not_iso : ¬ Isometry T₁ := fun hI ↦ by
    have h1 := hI.norm_map_of_map_zero (map_zero T₁) (e.symm ![1, 0])
    have hV : ‖V₁ (e.symm ![1, 0])‖ = ‖(e.symm ![1, 0] : H)‖ :=
      hV₁.norm_map_of_map_zero (map_zero V₁) _
    change ‖(1 / 2 : ℂ) • V₁ (e.symm ![1, 0])‖ = ‖(e.symm ![1, 0] : H)‖ at h1
    rw [norm_smul, hV, hx₀] at h1
    norm_num at h1
  have hT₂_not_iso : ¬ Isometry T₂ := fun hI ↦ by
    have h1 := hI.norm_map_of_map_zero (map_zero T₂) (e.symm ![1, 0])
    have hV : ‖V₂ (e.symm ![1, 0])‖ = ‖(e.symm ![1, 0] : H)‖ :=
      hV₂.norm_map_of_map_zero (map_zero V₂) _
    change ‖(1 / 2 : ℂ) • V₂ (e.symm ![1, 0])‖ = ‖(e.symm ![1, 0] : H)‖ at h1
    rw [norm_smul, hV, hx₀] at h1
    norm_num at h1
  have hQ_iso : Isometry Q := AddMonoidHomClass.isometry_of_norm Q fun x ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [hnorm_sq, hnorm_sq]; simp [Q, hmk]
  have hQ_surj : Function.Surjective Q := fun y ↦
    ⟨e.symm ![-Complex.I * y 0, Complex.I * y 1], by
      ext i
      have hes : ∀ (v : Fin 2 → ℂ) (j : Fin 2), (e.symm v) j = v j := fun _ _ ↦ rfl
      fin_cases i <;> simp [Q, hmk, hes, ← mul_assoc]⟩
  have hQ : Q ∈ unitary (H →L[ℂ] H) := mem_unitary_of_iso_surj hQ_iso hQ_surj
  have hQ_nonscalar : ∀ c : ℂ, Q ≠ c • (1 : H →L[ℂ] H) := by
    intro c hc
    have hes : ∀ (v : Fin 2 → ℂ) (j : Fin 2), (e.symm v) j = v j := fun _ _ ↦ rfl
    have hsmul : ∀ (d : ℂ) (v : H) (j : Fin 2), (d • v).ofLp j = d * v.ofLp j :=
      fun d v j ↦ congr_fun (map_smul e d v) j
    have h0 : Complex.I = c := by
      have hc0 := congr_arg (fun T : H →L[ℂ] H ↦ (T (e.symm ![1, 0])) 0) hc
      simpa [Q, hmk, hes, hsmul] using hc0
    have h1 : -Complex.I = c := by
      have hc1 := congr_arg (fun T : H →L[ℂ] H ↦ (T (e.symm ![0, 1])) 1) hc
      simpa [Q, hmk, hes, hsmul] using hc1
    have hI : Complex.I = -Complex.I := h0.trans h1.symm
    have h2I : (2 : ℂ) * Complex.I = 0 := by linear_combination hI
    exact mul_ne_zero two_ne_zero Complex.I_ne_zero h2I
  have hV_comm : V₁ ∘L V₂ = V₂ ∘L Q ∘L V₁ := by
    ext x i
    fin_cases i <;> simp [V₁, V₂, Q, hmk, ← mul_assoc]
  have hcomm : T₁ ∘L T₂ = T₂ ∘L Q ∘L T₁ := by
    ext1 x
    change ((1 / 2 : ℂ) • V₁) (((1 / 2 : ℂ) • V₂) x) =
      ((1 / 2 : ℂ) • V₂) (Q (((1 / 2 : ℂ) • V₁) x))
    simp only [smul_apply, map_smul, smul_smul]
    rw [show V₁ (V₂ x) = V₂ (Q (V₁ x)) from DFunLike.congr_fun hV_comm x]
  have hnoncomm : T₁ ∘L T₂ ≠ T₂ ∘L T₁ := by
    intro heq
    have hes : ∀ (v : Fin 2 → ℂ) (j : Fin 2), (e.symm v) j = v j := fun _ _ ↦ rfl
    have hsmul : ∀ (d : ℂ) (v : H) (j : Fin 2), (d • v).ofLp j = d * v.ofLp j :=
      fun d v j ↦ congr_fun (map_smul e d v) j
    have h0 : (1 / 2 : ℂ) * ((1 / 2 : ℂ) * Complex.I) = (1 / 2 : ℂ) * (1 / 2 : ℂ) := by
      have heq0 := congr_arg (fun T : H →L[ℂ] H ↦ (T (e.symm ![0, 1])) 0) heq
      simpa [T₁, T₂, V₁, V₂, hmk, hes, hsmul] using heq0
    have hI : Complex.I = 1 := by
      have hhalf : ((1 / 2 : ℂ) * (1 / 2 : ℂ)) ≠ 0 := by norm_num
      exact mul_left_cancel₀ hhalf (by linear_combination h0)
    have hIm := congr_arg Complex.im hI
    simp at hIm
  exact ⟨T₁, T₂, Q, hT₁_norm, hT₂_norm, hT₁_not_iso, hT₂_not_iso, hQ, hQ_nonscalar, hcomm,
    hnoncomm,
    exists_opQCommuting_isometric_dilation T₁ T₂ Q hT₁_norm hT₂_norm hQ
      (isOpQCommuting_iff.mpr (Or.inr (Or.inl hcomm))),
    exists_opQCommuting_unitary_dilation T₁ T₂ Q hT₁_norm hT₂_norm hQ
      (isOpQCommuting_iff.mpr (Or.inr (Or.inl hcomm)))⟩

end NonVacuityWitness

end Papers.arxiv_2210_10617
