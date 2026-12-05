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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2210_10617.Defs
public import TauCeti.Analysis.InnerProductSpace.InvariantSubspace

import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Data.Finsupp.BigOperators

/-!
# Simultaneous $\widetilde{Q}$-Commuting Unitary Extension of $Q$-Commuting Isometries

This module formalizes Proposition 2.4 of `arXiv:2210.10617v1` under standard Lean axioms: every
pair $(V_1, V_2)$ of $Q$-commuting isometries on a complex Hilbert space $H$ (for any unitary
$Q \in \mathcal{B}(H)$) admits a simultaneous $\widetilde{Q}$-commuting unitary extension
$(U_1, U_2)$ on a larger Hilbert space $K \supseteq H$ with $\widetilde{Q} = Q \oplus I_{K \ominus
H}$.

## Main declarations

- `Papers.arxiv_2210_10617.exists_opQCommuting_unitary_extension_mid`: simultaneous
  $\widetilde{Q}$-commuting unitary extension for $V_1 V_2 = V_2 Q V_1$ via a two-step minimal
  unitary extension construction.
- `Papers.arxiv_2210_10617.exists_opQCommuting_unitary_extension_left`: simultaneous
  $\widetilde{Q}$-commuting unitary extension for $V_1 V_2 = Q V_2 V_1$.
- `Papers.arxiv_2210_10617.exists_opQCommuting_unitary_extension_right`: simultaneous
  $\widetilde{Q}$-commuting unitary extension for $V_1 V_2 = V_2 V_1 Q$.
- `Papers.arxiv_2210_10617.exists_opQCommuting_unitary_extension`: unified statement for
  `IsOpQCommuting Q V₁ V₂`.
- `Papers.arxiv_2210_10617.exists_opQCommuting_unitary_extension_witness`: concrete non-scalar
  unitary witness on `EuclideanSpace ℂ (Fin 2)`.

## Source correspondence

- `main.tex` (`arXiv:2210.10617v1`):
  - Proposition 2.4 (lines 457–516): `exists_opQCommuting_unitary_extension_mid`,
    `exists_opQCommuting_unitary_extension_left`, `exists_opQCommuting_unitary_extension_right`,
    `exists_opQCommuting_unitary_extension`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_10617

open ContinuousLinearMap Filter Topology
open scoped InnerProductSpace InnerProduct

universe u

section UnitaryAlgebra

private lemma one_comp' {E F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (A : E →L[ℂ] F) :
    (1 : F →L[ℂ] F) ∘L A = A := by
  ext x; rfl

private lemma comp_one' {E F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (A : E →L[ℂ] F) :
    A ∘L (1 : E →L[ℂ] E) = A := by
  ext x; rfl

private lemma mem_unitary_clm_iff {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {U : E →L[ℂ] E} :
    U ∈ unitary (E →L[ℂ] E) ↔ U† ∘L U = 1 ∧ U ∘L U† = 1 := by
  rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.mul_def]

private lemma adjoint_mem_unitary {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {U : E →L[ℂ] E} (hU : U ∈ unitary (E →L[ℂ] E)) :
    U† ∈ unitary (E →L[ℂ] E) := by
  rw [mem_unitary_clm_iff] at hU ⊢
  rw [adjoint_adjoint]
  exact ⟨hU.2, hU.1⟩

private lemma comp_mem_unitary {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {U V : E →L[ℂ] E} (hU : U ∈ unitary (E →L[ℂ] E))
    (hV : V ∈ unitary (E →L[ℂ] E)) :
    U ∘L V ∈ unitary (E →L[ℂ] E) := by
  rw [mem_unitary_clm_iff] at hU hV ⊢
  rw [adjoint_comp]
  constructor
  · rw [comp_assoc, ← comp_assoc (U†) U V, hU.1, one_comp', hV.1]
  · rw [comp_assoc, ← comp_assoc V (V†) (U†), hV.2, one_comp', hU.2]

private lemma clm_inner_map_map {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : E →L[ℂ] E} (hT : Isometry T) (x y : E) : ⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ :=
  (⟨T.toLinearMap, hT.norm_map_of_map_zero (map_zero T)⟩ : E →ₗᵢ[ℂ] E).inner_map_map x y

private lemma isometry_of_mem_unitary {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {U : E →L[ℂ] E} (hU : U ∈ unitary (E →L[ℂ] E)) : Isometry U := by
  have h1 : U† ∘L U = 1 := (mem_unitary_clm_iff.mp hU).1
  refine AddMonoidHomClass.isometry_of_norm U fun x ↦ ?_
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left, h1, one_apply_eq_self,
    ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]

private lemma isometry_pow' {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {V : E →L[ℂ] E} (hV : Isometry V) (n : ℕ) : Isometry (V ^ n) :=
  Nat.rec (by rw [pow_zero]; exact isometry_id)
    (fun _ ih ↦ by rw [pow_succ]; exact ih.comp hV) n

private lemma adjoint_pow_clm {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A : E →L[ℂ] E) (n : ℕ) : (A ^ n)† = (A†) ^ n := by
  rw [← ContinuousLinearMap.star_eq_adjoint, star_pow, ContinuousLinearMap.star_eq_adjoint]

private lemma unitary_pow_mul_adjoint_pow_of_le {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {W : E →L[ℂ] E}
    (hW : W ∈ unitary (E →L[ℂ] E)) {a b : ℕ} (hab : b ≤ a) :
    (W ^ a) ∘L ((W†) ^ b) = W ^ (a - b) := by
  have h1 : W ∘L W† = 1 := (mem_unitary_clm_iff.mp hW).2
  induction b generalizing a with
  | zero => rw [pow_zero, comp_one', Nat.sub_zero]
  | succ k ih =>
    obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
    have hkm : k ≤ m := by omega
    calc (W ^ (m + 1)) ∘L ((W†) ^ (k + 1))
        = (W ^ m) ∘L (W ∘L W†) ∘L ((W†) ^ k) := by
          rw [pow_succ, pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]
          simp only [comp_assoc]
      _ = (W ^ m) ∘L ((W†) ^ k) := by rw [h1, one_comp']
      _ = W ^ (m - k) := ih hkm
      _ = W ^ (m + 1 - (k + 1)) := by congr 1; omega

private lemma unitary_pow_mul_adjoint_pow_of_ge {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {W : E →L[ℂ] E}
    (hW : W ∈ unitary (E →L[ℂ] E)) {a b : ℕ} (hab : a ≤ b) :
    (W ^ a) ∘L ((W†) ^ b) = (W†) ^ (b - a) := by
  have h1 : W ∘L W† = 1 := (mem_unitary_clm_iff.mp hW).2
  induction a generalizing b with
  | zero => rw [pow_zero, one_comp', Nat.sub_zero]
  | succ k ih =>
    obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
    have hkm : k ≤ m := by omega
    calc (W ^ (k + 1)) ∘L ((W†) ^ (m + 1))
        = (W ^ k) ∘L (W ∘L W†) ∘L ((W†) ^ m) := by
          rw [pow_succ, pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]
          simp only [comp_assoc]
      _ = (W ^ k) ∘L ((W†) ^ m) := by rw [h1, one_comp']
      _ = (W†) ^ (m - k) := ih hkm
      _ = (W†) ^ (m + 1 - (k + 1)) := by congr 1; omega

private lemma adjoint_linearIsometryEquiv {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (U : E ≃ₗᵢ[ℂ] E) :
    (U : E →L[ℂ] E)† = (U.symm : E →L[ℂ] E) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  change ⟪U.symm x, y⟫_ℂ = ⟪x, U y⟫_ℂ
  rw [← U.inner_map_map (U.symm x) y, U.apply_symm_apply]

private lemma linearIsometryEquiv_mem_unitary {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (U : E ≃ₗᵢ[ℂ] E) :
    (U : E →L[ℂ] E) ∈ unitary (E →L[ℂ] E) := by
  rw [mem_unitary_clm_iff, adjoint_linearIsometryEquiv]
  constructor
  · ext x; exact U.symm_apply_apply x
  · ext x; exact U.apply_symm_apply x

private lemma mem_unitary_of_isometry_surjective {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {U : E →L[ℂ] E} (hI : Isometry U)
    (hS : Function.Surjective U) :
    U ∈ unitary (E →L[ℂ] E) := by
  let f : E →ₗᵢ[ℂ] E := ⟨U.toLinearMap, hI.norm_map_of_map_zero (map_zero U)⟩
  let e : E ≃ₗᵢ[ℂ] E := LinearIsometryEquiv.ofSurjective f hS
  have he : (e : E →L[ℂ] E) = U := by
    ext x
    exact congr_fun (LinearIsometryEquiv.coe_ofSurjective f hS) x
  rw [← he]
  exact linearIsometryEquiv_mem_unitary e

private lemma linearIsometry_adjoint_comp_self {H K : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (ι : H →ₗᵢ[ℂ] K) :
    ι.toContinuousLinearMap† ∘L ι.toContinuousLinearMap = 1 := by
  ext x
  refine ext_inner_right ℂ fun y ↦ ?_
  rw [comp_apply, adjoint_inner_left, LinearIsometry.coe_toContinuousLinearMap, ι.inner_map_map]
  rfl

private lemma linearIsometry_adjoint_eq_zero_of_mem_orth {H K : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (ι : H →ₗᵢ[ℂ] K) {z : K}
    (hz : z ∈ (LinearMap.range ι.toLinearMap)ᗮ) :
    (ι.toContinuousLinearMap†) z = 0 := by
  refine ext_inner_right ℂ fun y ↦ ?_
  rw [adjoint_inner_left, inner_zero_left]
  exact (Submodule.mem_orthogonal' _ _).mp hz (ι y) ⟨y, rfl⟩

/-- Direct-sum extension $Q \oplus I_{K \ominus \iota(H)}$ of an operator $Q$ on $H$ along an
isometric embedding $\iota : H \toₗᵢ K$, defined by $\iota Q \iota^* + (I - \iota \iota^*)$. -/
private noncomputable def unitaryExtId {H K : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (ι : H →ₗᵢ[ℂ] K) (Q : H →L[ℂ] H) : K →L[ℂ] K :=
  ι.toContinuousLinearMap ∘L Q ∘L ι.toContinuousLinearMap† +
    ((1 : K →L[ℂ] K) - ι.toContinuousLinearMap ∘L ι.toContinuousLinearMap†)

private lemma unitaryExtId_comp_embed {H K : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (ι : H →ₗᵢ[ℂ] K) (Q : H →L[ℂ] H) :
    unitaryExtId ι Q ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L Q := by
  have h1 := linearIsometry_adjoint_comp_self ι
  simp only [unitaryExtId, add_comp, sub_comp, one_comp', comp_assoc, h1, comp_one']
  ext x
  simp

private lemma unitaryExtId_apply_mem_orth {H K : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (ι : H →ₗᵢ[ℂ] K) (Q : H →L[ℂ] H) {z : K}
    (hz : z ∈ (LinearMap.range ι.toLinearMap)ᗮ) :
    unitaryExtId ι Q z = z := by
  have h0 := linearIsometry_adjoint_eq_zero_of_mem_orth ι hz
  simp [unitaryExtId, h0]

private lemma unitaryExtId_apply_add {H K : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (ι : H →ₗᵢ[ℂ] K) (Q : H →L[ℂ] H) (z : K) :
    unitaryExtId ι Q z = z + ι ((Q - 1) ((ι.toContinuousLinearMap†) z)) := by
  simp only [unitaryExtId, add_apply, sub_apply, comp_apply, one_apply_eq_self,
    LinearIsometry.coe_toContinuousLinearMap, map_sub]
  abel

private lemma unitaryExtId_one {H K : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (ι : H →ₗᵢ[ℂ] K) :
    unitaryExtId ι 1 = 1 := by
  ext x
  simp [unitaryExtId]

private lemma unitaryExtId_adjoint {H K : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (ι : H →ₗᵢ[ℂ] K) (Q : H →L[ℂ] H) :
    (unitaryExtId ι Q)† = unitaryExtId ι (Q†) := by
  simp only [unitaryExtId, map_add, map_sub, adjoint_one, adjoint_comp, adjoint_adjoint, comp_assoc]

private lemma unitaryExtId_comp {H K : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (ι : H →ₗᵢ[ℂ] K) (A B : H →L[ℂ] H) :
    unitaryExtId ι A ∘L unitaryExtId ι B = unitaryExtId ι (A ∘L B) := by
  have h1 := linearIsometry_adjoint_comp_self ι
  ext x
  have h1' : ∀ y : H, (ι.toContinuousLinearMap†) (ι y) = y := fun y ↦ by
    have hy := DFunLike.congr_fun h1 y
    rwa [comp_apply, LinearIsometry.coe_toContinuousLinearMap, one_apply_eq_self] at hy
  simp only [unitaryExtId, comp_apply, add_apply, sub_apply, one_apply_eq_self,
    LinearIsometry.coe_toContinuousLinearMap, map_add, map_sub, h1']
  abel

private lemma unitaryExtId_mem_unitary {H K : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (ι : H →ₗᵢ[ℂ] K) {Q : H →L[ℂ] H}
    (hQ : Q ∈ unitary (H →L[ℂ] H)) :
    unitaryExtId ι Q ∈ unitary (K →L[ℂ] K) := by
  rw [mem_unitary_clm_iff] at hQ ⊢
  rw [unitaryExtId_adjoint, unitaryExtId_comp, unitaryExtId_comp, hQ.1, hQ.2, unitaryExtId_one]
  exact ⟨rfl, rfl⟩

private lemma unitaryExtId_isReducing {H K : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (ι : H →ₗᵢ[ℂ] K) (Q : H →L[ℂ] H) :
    (LinearMap.range ι.toLinearMap).IsReducing (unitaryExtId ι Q : Module.End ℂ K) := by
  rw [Submodule.isReducing_iff, Module.End.mem_invtSubmodule, Module.End.mem_invtSubmodule]
  constructor
  · rintro _ ⟨h, rfl⟩
    exact ⟨Q h, (DFunLike.congr_fun (unitaryExtId_comp_embed ι Q) h).symm⟩
  · intro z hz
    change unitaryExtId ι Q z ∈ (LinearMap.range ι.toLinearMap)ᗮ
    rw [unitaryExtId_apply_mem_orth ι Q hz]
    exact hz

private lemma unitaryExtId_comp_embed_eq {H H₁ K : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (ι₁ : H →ₗᵢ[ℂ] H₁) (ι₂ : H₁ →ₗᵢ[ℂ] K) (Q : H →L[ℂ] H) :
    unitaryExtId ι₂ (unitaryExtId ι₁ Q) = unitaryExtId (ι₂.comp ι₁) Q := by
  have hcomp : (ι₂.comp ι₁).toContinuousLinearMap =
      ι₂.toContinuousLinearMap ∘L ι₁.toContinuousLinearMap := rfl
  ext x
  simp only [unitaryExtId, hcomp, adjoint_comp, comp_apply, add_apply, sub_apply,
    one_apply_eq_self, map_add, map_sub]
  abel

end UnitaryAlgebra

section MinimalUnitaryExtension

private lemma isometry_pow_inner_shift {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {V : E →L[ℂ] E} (hV : Isometry V) {n m N : ℕ}
    (hn : n ≤ N) (hm : m ≤ N) (x y : E) :
    ⟪(V ^ (N - n)) x, (V ^ (N - m)) y⟫_ℂ = ⟪(V ^ (max n m - n)) x, (V ^ (max n m - m)) y⟫_ℂ := by
  rw [show N - n = (N - max n m) + (max n m - n) by omega,
    show N - m = (N - max n m) + (max n m - m) by omega,
    pow_add, pow_add, mul_apply_eq_comp, mul_apply_eq_comp]
  exact clm_inner_map_map (isometry_pow' hV (N - max n m)) _ _

private noncomputable def shiftInner {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (V : E →L[ℂ] E) (f g : ℕ →₀ E) : ℂ :=
  ∑ n ∈ f.support, ∑ m ∈ g.support,
    ⟪(V ^ (max n m - n)) (f n), (V ^ (max n m - m)) (g m)⟫_ℂ

private lemma shiftInner_eq_sum {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (V : E →L[ℂ] E) (f g : ℕ →₀ E) (s t : Finset ℕ) (hs : f.support ⊆ s) (ht : g.support ⊆ t) :
    shiftInner V f g =
      ∑ n ∈ s, ∑ m ∈ t, ⟪(V ^ (max n m - n)) (f n), (V ^ (max n m - m)) (g m)⟫_ℂ := by
  dsimp only [shiftInner]
  rw [Finset.sum_subset hs fun n _ hn ↦ Finset.sum_eq_zero fun m _ ↦ by
    simp [Finsupp.notMem_support_iff.mp hn]]
  exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_subset ht fun m _ hm ↦ by
    simp [Finsupp.notMem_support_iff.mp hm]

private structure ShiftPre {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (V : E →L[ℂ] E) (hV : Isometry V) : Type u where
  ofFinsupp ::
  toFinsupp : ℕ →₀ E

private noncomputable def shiftPreEquiv {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (V : E →L[ℂ] E) (hV : Isometry V) : ShiftPre V hV ≃ (ℕ →₀ E) where
  toFun := ShiftPre.toFinsupp
  invFun := ShiftPre.ofFinsupp
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable instance instAddCommGroupShiftPre {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (V : E →L[ℂ] E) (hV : Isometry V) : AddCommGroup (ShiftPre V hV) :=
  (shiftPreEquiv V hV).addCommGroup

private noncomputable instance instModuleShiftPre {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (V : E →L[ℂ] E) (hV : Isometry V) : Module ℂ (ShiftPre V hV) where
  smul c f := ⟨c • f.toFinsupp⟩
  one_smul f := congr_arg ShiftPre.ofFinsupp (one_smul ℂ f.toFinsupp)
  mul_smul c₁ c₂ f := congr_arg ShiftPre.ofFinsupp (mul_smul c₁ c₂ f.toFinsupp)
  smul_zero c := congr_arg ShiftPre.ofFinsupp (smul_zero c)
  smul_add c f g := congr_arg ShiftPre.ofFinsupp (smul_add c f.toFinsupp g.toFinsupp)
  add_smul c₁ c₂ f := congr_arg ShiftPre.ofFinsupp (add_smul c₁ c₂ f.toFinsupp)
  zero_smul f := congr_arg ShiftPre.ofFinsupp (zero_smul ℂ f.toFinsupp)

@[instance_reducible]
private noncomputable def shiftCore {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (V : E →L[ℂ] E) (hV : Isometry V) : PreInnerProductSpace.Core ℂ (ShiftPre V hV) where
  inner f g := shiftInner V f.toFinsupp g.toFinsupp
  conj_inner_symm f g := by
    dsimp only [shiftInner]; rw [map_sum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ (map_sum _ _ _).trans
      (Finset.sum_congr rfl fun n _ ↦ by rw [inner_conj_symm, max_comm])
  re_inner_nonneg f := by
    let N : ℕ := f.toFinsupp.support.sup id
    have hip_eq : shiftInner V f.toFinsupp f.toFinsupp =
        ⟪∑ n ∈ f.toFinsupp.support, (V ^ (N - n)) (f.toFinsupp n),
         ∑ m ∈ f.toFinsupp.support, (V ^ (N - m)) (f.toFinsupp m)⟫_ℂ := by
      dsimp only [shiftInner]; rw [sum_inner]
      refine Finset.sum_congr rfl fun n hn ↦ ?_; rw [inner_sum]
      exact Finset.sum_congr rfl fun m hm ↦ (isometry_pow_inner_shift hV
        (Finset.le_sup (f := id) hn) (Finset.le_sup (f := id) hm) _ _).symm
    rw [hip_eq, ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]; exact sq_nonneg _
  add_left f₁ f₂ g := by
    classical
    change shiftInner V (f₁.toFinsupp + f₂.toFinsupp) g.toFinsupp =
      shiftInner V f₁.toFinsupp g.toFinsupp + shiftInner V f₂.toFinsupp g.toFinsupp
    rw [shiftInner_eq_sum V _ _ (f₁.toFinsupp.support ∪ f₂.toFinsupp.support) g.toFinsupp.support
        Finsupp.support_add Finset.Subset.rfl,
      shiftInner_eq_sum V f₁.toFinsupp _ _ _ Finset.subset_union_left Finset.Subset.rfl,
      shiftInner_eq_sum V f₂.toFinsupp _ _ _ Finset.subset_union_right Finset.Subset.rfl,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ (Finset.sum_add_distrib.symm.trans
      (Finset.sum_congr rfl fun m _ ↦ by rw [Finsupp.add_apply, map_add, inner_add_left])).symm
  smul_left f g c := by
    change shiftInner V (c • f.toFinsupp) g.toFinsupp =
      starRingEnd ℂ c * shiftInner V f.toFinsupp g.toFinsupp
    rw [shiftInner_eq_sum V (c • f.toFinsupp) g.toFinsupp f.toFinsupp.support g.toFinsupp.support
      Finsupp.support_smul Finset.Subset.rfl]
    dsimp only [shiftInner]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [Finsupp.smul_apply, map_smul, inner_smul_left]

private noncomputable instance instSeminormedAddCommGroupShiftPre {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (V : E →L[ℂ] E) (hV : Isometry V) :
    SeminormedAddCommGroup (ShiftPre V hV) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := shiftCore V hV)

private noncomputable instance instInnerProductSpaceShiftPre {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (V : E →L[ℂ] E) (hV : Isometry V) :
    InnerProductSpace ℂ (ShiftPre V hV) :=
  InnerProductSpace.ofCore (shiftCore V hV)

private abbrev ShiftSpace {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (V : E →L[ℂ] E) (hV : Isometry V) : Type u :=
  UniformSpace.Completion (ShiftPre V hV)

private lemma shiftPre_inner_single {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (V : E →L[ℂ] E) (hV : Isometry V) (n m : ℕ) (x y : E) :
    ⟪ShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single n x),
     ShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single m y)⟫_ℂ =
      ⟪(V ^ (max n m - n)) x, (V ^ (max n m - m)) y⟫_ℂ := by
  change shiftInner V (Finsupp.single n x) (Finsupp.single m y) = _
  rw [shiftInner_eq_sum V _ _ {n} {m} Finsupp.support_single_subset Finsupp.support_single_subset,
    Finset.sum_singleton, Finset.sum_singleton, Finsupp.single_eq_same, Finsupp.single_eq_same]

private noncomputable def shiftSingleLinear {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (V : E →L[ℂ] E) (hV : Isometry V) : E →ₗ[ℂ] ShiftPre V hV where
  toFun x := ShiftPre.ofFinsupp (Finsupp.single 0 x)
  map_add' x y := congr_arg ShiftPre.ofFinsupp (Finsupp.single_add 0 x y)
  map_smul' c x := congr_arg ShiftPre.ofFinsupp (Finsupp.smul_single c 0 x).symm

private noncomputable def shiftEmbed {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (V : E →L[ℂ] E) (hV : Isometry V) : E →ₗᵢ[ℂ] ShiftSpace V hV where
  toLinearMap := (UniformSpace.Completion.toComplL (S := ℂ) (α := ShiftPre V hV)).toLinearMap.comp
    (shiftSingleLinear V hV)
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    change ‖((ShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single 0 x)) : ShiftSpace V hV)‖ ^ 2 =
      ‖x‖ ^ 2
    rw [UniformSpace.Completion.norm_coe, @InnerProductSpace.norm_sq_eq_re_inner ℂ (ShiftPre V hV),
      @InnerProductSpace.norm_sq_eq_re_inner ℂ E, shiftPre_inner_single]
    simp

private lemma shiftSingle_shift {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (V : E →L[ℂ] E) (hV : Isometry V) (n : ℕ) (x : E) :
    ((ShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single n x)) : ShiftSpace V hV) =
      ((ShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single (n + 1) (V x))) :
        ShiftSpace V hV) := by
  rw [← sub_eq_zero, ← norm_eq_zero, ← UniformSpace.Completion.coe_sub,
    UniformSpace.Completion.norm_coe, ← sq_eq_zero_iff (a := ‖_‖),
    @InnerProductSpace.norm_sq_eq_re_inner ℂ (ShiftPre V hV)]
  have hzero : ⟪ShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single n x) -
      ShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single (n + 1) (V x)),
      ShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single n x) -
      ShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single (n + 1) (V x))⟫_ℂ = 0 := by
    simp only [inner_sub_left, inner_sub_right, shiftPre_inner_single,
      show max n n - n = 0 by omega, show max (n + 1) (n + 1) - (n + 1) = 0 by omega,
      show max n (n + 1) - n = 1 by omega, show max n (n + 1) - (n + 1) = 0 by omega,
      show max (n + 1) n - (n + 1) = 0 by omega, show max (n + 1) n - n = 1 by omega,
      pow_zero, pow_one, one_apply_eq_self, clm_inner_map_map hV]
    ring
  rw [hzero, map_zero]

private noncomputable def shiftMapVPre {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (V : E →L[ℂ] E) (hV : Isometry V) : ShiftPre V hV →ₗ[ℂ] ShiftPre V hV where
  toFun f := ShiftPre.ofFinsupp (Finsupp.mapRange V (map_zero V) f.toFinsupp)
  map_add' f₁ f₂ := congr_arg ShiftPre.ofFinsupp
    (Finsupp.mapRange_add (f := V) (hf := map_zero V) (map_add V) f₁.toFinsupp f₂.toFinsupp)
  map_smul' c f := by
    have h : Finsupp.mapRange V (map_zero V) (c • f.toFinsupp) =
        c • Finsupp.mapRange V (map_zero V) f.toFinsupp := by
      ext n
      rw [Finsupp.mapRange_apply, Finsupp.smul_apply, Finsupp.smul_apply,
        Finsupp.mapRange_apply, map_smul]
    exact congr_arg ShiftPre.ofFinsupp h

private noncomputable def shiftMapV {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (V : E →L[ℂ] E) (hV : Isometry V) : ShiftPre V hV →ₗᵢ[ℂ] ShiftSpace V hV where
  toLinearMap :=
    (UniformSpace.Completion.toComplL (S := ℂ) (α := ShiftPre V hV)).toLinearMap.comp
      (shiftMapVPre V hV)
  norm_map' f := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    change ‖((ShiftPre.ofFinsupp (V := V) (hV := hV)
      (Finsupp.mapRange V (map_zero V) f.toFinsupp)) : ShiftSpace V hV)‖ ^ 2 = ‖f‖ ^ 2
    rw [UniformSpace.Completion.norm_coe, @InnerProductSpace.norm_sq_eq_re_inner ℂ (ShiftPre V hV),
      @InnerProductSpace.norm_sq_eq_re_inner ℂ (ShiftPre V hV)]
    congr 1
    change shiftInner V (Finsupp.mapRange V (map_zero V) f.toFinsupp)
      (Finsupp.mapRange V (map_zero V) f.toFinsupp) = shiftInner V f.toFinsupp f.toFinsupp
    rw [shiftInner_eq_sum V _ _ f.toFinsupp.support f.toFinsupp.support
      Finsupp.support_mapRange Finsupp.support_mapRange]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    have hVpow : ∀ k (y : E), (V ^ k) (V y) = V ((V ^ k) y) := fun k y ↦ by
      rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp]
    rw [Finsupp.mapRange_apply, Finsupp.mapRange_apply, hVpow, hVpow, clm_inner_map_map hV]

private lemma shiftMapV_apply {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (V : E →L[ℂ] E) (hV : Isometry V) (f : ShiftPre V hV) :
    shiftMapV V hV f =
      ((ShiftPre.ofFinsupp (V := V) (hV := hV)
        (Finsupp.mapRange V (map_zero V) f.toFinsupp)) : ShiftSpace V hV) :=
  rfl

private lemma shiftMapV_fromCompletion_surjective {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (V : E →L[ℂ] E) (hV : Isometry V) :
    Function.Surjective (shiftMapV V hV).fromCompletion := by
  have hsub : Set.range (UniformSpace.Completion.coe' (α := ShiftPre V hV)) ⊆
      Set.range (shiftMapV V hV).fromCompletion := by
    rintro _ ⟨⟨f⟩, rfl⟩
    induction f using Finsupp.induction_linear with
    | zero => exact ⟨0, by rw [map_zero]; exact UniformSpace.Completion.coe_zero.symm⟩
    | add f₁ f₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨x₁, hx₁⟩; rcases ih₂ with ⟨x₂, hx₂⟩
      exact ⟨x₁ + x₂, by
        rw [map_add, hx₁, hx₂]
        exact (UniformSpace.Completion.coe_add
          (ShiftPre.ofFinsupp (V := V) (hV := hV) f₁)
          (ShiftPre.ofFinsupp (V := V) (hV := hV) f₂)).symm⟩
    | single n x =>
      refine ⟨((ShiftPre.ofFinsupp (V := V) (hV := hV)
        (Finsupp.single (n + 1) x)) : ShiftSpace V hV), ?_⟩
      rw [LinearIsometry.fromCompletion_apply_coe, shiftMapV_apply, Finsupp.mapRange_single]
      exact (shiftSingle_shift V hV n x).symm
  intro y
  change y ∈ Set.range (shiftMapV V hV).fromCompletion
  rw [← (shiftMapV V hV).fromCompletion.isometry.isClosedEmbedding.isClosed_range.closure_eq]
  exact (UniformSpace.Completion.denseRange_coe.mono hsub) y

private noncomputable def shiftUnitaryEquiv {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (V : E →L[ℂ] E) (hV : Isometry V) :
    ShiftSpace V hV ≃ₗᵢ[ℂ] ShiftSpace V hV :=
  LinearIsometryEquiv.ofSurjective (shiftMapV V hV).fromCompletion
    (shiftMapV_fromCompletion_surjective V hV)

private noncomputable def shiftUnitary {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (V : E →L[ℂ] E) (hV : Isometry V) :
    ShiftSpace V hV →L[ℂ] ShiftSpace V hV :=
  (shiftUnitaryEquiv V hV : ShiftSpace V hV →L[ℂ] ShiftSpace V hV)

private lemma shiftUnitary_mem_unitary {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (V : E →L[ℂ] E) (hV : Isometry V) :
    shiftUnitary V hV ∈ unitary (ShiftSpace V hV →L[ℂ] ShiftSpace V hV) :=
  linearIsometryEquiv_mem_unitary (shiftUnitaryEquiv V hV)

private lemma shiftUnitary_apply_single {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (V : E →L[ℂ] E) (hV : Isometry V) (n : ℕ) (x : E) :
    shiftUnitary V hV ((ShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single n x)) :
      ShiftSpace V hV) =
      ((ShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single n (V x))) : ShiftSpace V hV) := by
  change shiftUnitaryEquiv V hV _ = _
  rw [shiftUnitaryEquiv, congr_fun (LinearIsometryEquiv.coe_ofSurjective _ _) _,
    LinearIsometry.fromCompletion_apply_coe, shiftMapV_apply, Finsupp.mapRange_single]

private lemma shiftUnitary_apply_single_succ {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (V : E →L[ℂ] E) (hV : Isometry V) (n : ℕ) (x : E) :
    shiftUnitary V hV ((ShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single (n + 1) x)) :
      ShiftSpace V hV) =
      ((ShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single n x)) : ShiftSpace V hV) := by
  rw [shiftUnitary_apply_single, ← shiftSingle_shift V hV n x]

private lemma shiftUnitary_comp_embed {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (V : E →L[ℂ] E) (hV : Isometry V) :
    shiftUnitary V hV ∘L (shiftEmbed V hV).toContinuousLinearMap =
      (shiftEmbed V hV).toContinuousLinearMap ∘L V := by
  ext x
  exact shiftUnitary_apply_single V hV 0 x

private lemma shiftUnitary_adjoint_apply_single {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (V : E →L[ℂ] E) (hV : Isometry V) (n : ℕ) (x : E) :
    ((shiftUnitary V hV)†) ((ShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single n x)) :
      ShiftSpace V hV) =
      ((ShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single (n + 1) x)) :
        ShiftSpace V hV) := by
  have h1 : (shiftUnitary V hV)† ∘L shiftUnitary V hV = 1 :=
    (mem_unitary_clm_iff.mp (shiftUnitary_mem_unitary V hV)).1
  have h2 := shiftUnitary_apply_single_succ V hV n x
  rw [← h2]
  simpa [comp_apply] using congr($h1 ((ShiftPre.ofFinsupp (V := V) (hV := hV)
    (Finsupp.single (n + 1) x)) : ShiftSpace V hV))

private lemma shiftUnitary_adjoint_pow_embed {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (V : E →L[ℂ] E) (hV : Isometry V) (n : ℕ) (x : E) :
    (((shiftUnitary V hV)†) ^ n) (shiftEmbed V hV x) =
      ((ShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single n x)) : ShiftSpace V hV) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, shiftUnitary_adjoint_apply_single]

/-- General isometric extension from `ShiftSpace V hV` to a complete Hilbert space `F`, defined on
generators by $\delta_n(x) \mapsto g(n)(x)$ whenever the inner products match `shiftInner V`. -/
private noncomputable def shiftExtendLinear {E F : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (V : E →L[ℂ] E) (hV : Isometry V) (g : ℕ → E →L[ℂ] F) :
    ShiftPre V hV →ₗ[ℂ] F where
  toFun f := f.toFinsupp.sum fun n x ↦ g n x
  map_add' f₁ f₂ := by
    change (f₁.toFinsupp + f₂.toFinsupp).sum (fun n x ↦ g n x) = _
    exact Finsupp.sum_add_index' (fun n ↦ map_zero (g n)) (fun n x y ↦ map_add (g n) x y)
  map_smul' c f := by
    change (c • f.toFinsupp).sum (fun n x ↦ g n x) = c • f.toFinsupp.sum (fun n x ↦ g n x)
    rw [Finsupp.sum_smul_index' (fun n ↦ map_zero (g n)), Finsupp.sum, Finsupp.sum,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ map_smul (g n) c (f.toFinsupp n)

private noncomputable def shiftExtendIsometry {E F : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (V : E →L[ℂ] E) (hV : Isometry V) (g : ℕ → E →L[ℂ] F)
    (hip : ∀ n m (x y : E), ⟪g n x, g m y⟫_ℂ = ⟪(V ^ (max n m - n)) x, (V ^ (max n m - m)) y⟫_ℂ) :
    ShiftSpace V hV →ₗᵢ[ℂ] F :=
  (⟨shiftExtendLinear V hV g, fun f ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ F,
      @InnerProductSpace.norm_sq_eq_re_inner ℂ (ShiftPre V hV)]
    congr 1
    change ⟪∑ n ∈ f.toFinsupp.support, g n (f.toFinsupp n),
      ∑ m ∈ f.toFinsupp.support, g m (f.toFinsupp m)⟫_ℂ =
      shiftInner V f.toFinsupp f.toFinsupp
    rw [sum_inner]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [inner_sum]
    exact Finset.sum_congr rfl fun m _ ↦ hip n m (f.toFinsupp n) (f.toFinsupp m)⟩ :
      ShiftPre V hV →ₗᵢ[ℂ] F).fromCompletion

private lemma shiftExtendIsometry_apply_single {E F : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (V : E →L[ℂ] E) (hV : Isometry V) (g : ℕ → E →L[ℂ] F)
    (hip : ∀ n m (x y : E), ⟪g n x, g m y⟫_ℂ = ⟪(V ^ (max n m - n)) x, (V ^ (max n m - m)) y⟫_ℂ)
    (n : ℕ) (x : E) :
    shiftExtendIsometry V hV g hip
      ((ShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single n x)) : ShiftSpace V hV) =
      g n x := by
  rw [shiftExtendIsometry, LinearIsometry.fromCompletion_apply_coe]
  change (Finsupp.single n x).sum (fun k y ↦ g k y) = g n x
  exact Finsupp.sum_single_index (map_zero (g n))

private lemma shiftSpace_clm_ext {E F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] {V : E →L[ℂ] E} {hV : Isometry V}
    {A B : ShiftSpace V hV →L[ℂ] F}
    (h : ∀ n (x : E),
      A ((ShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single n x)) : ShiftSpace V hV) =
      B ((ShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single n x)) : ShiftSpace V hV)) :
    A = B := by
  refine ContinuousLinearMap.ext fun z ↦ UniformSpace.Completion.induction_on z
    (isClosed_eq A.continuous B.continuous) fun ⟨f⟩ ↦ ?_
  induction f using Finsupp.induction_linear with
  | zero =>
    change A ((0 : ShiftPre V hV) : ShiftSpace V hV) = B ((0 : ShiftPre V hV) : ShiftSpace V hV)
    rw [UniformSpace.Completion.coe_zero, map_zero, map_zero]
  | add f₁ f₂ ih₁ ih₂ =>
    change A (((ShiftPre.ofFinsupp (V := V) (hV := hV) f₁ +
        ShiftPre.ofFinsupp (V := V) (hV := hV) f₂) : ShiftPre V hV) : ShiftSpace V hV) =
      B (((ShiftPre.ofFinsupp (V := V) (hV := hV) f₁ +
        ShiftPre.ofFinsupp (V := V) (hV := hV) f₂) : ShiftPre V hV) : ShiftSpace V hV)
    rw [UniformSpace.Completion.coe_add, map_add, map_add, ih₁, ih₂]
  | single n x => exact h n x

end MinimalUnitaryExtension

section Proposition24

private lemma pow_intertwine_left {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A B C : E →L[ℂ] E} (h : A ∘L C = C ∘L B) (k : ℕ) : (A ^ k) ∘L C = C ∘L (B ^ k) :=
  Nat.rec (by rw [pow_zero, pow_zero, one_comp', comp_one']) (fun _ ih ↦ by
    rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      comp_assoc, ih, ← comp_assoc, h, comp_assoc]) k

private lemma pow_intertwine_embed {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (ι : H →ₗᵢ[ℂ] K)
    {A : K →L[ℂ] K} {B : H →L[ℂ] H}
    (h : A ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L B) (k : ℕ) :
    (A ^ k) ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L (B ^ k) :=
  Nat.rec (by rw [pow_zero, pow_zero, one_comp', comp_one']) (fun _ ih ↦ by
    rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      comp_assoc, ih, ← comp_assoc, h, comp_assoc]) k

/-- Step 1 of Proposition 2.4(ii): given isometries $V_1, V_2$ and unitary $Q$ with
$V_1 V_2 = V_2 Q V_1$, extend $V_2$ to its minimal unitary extension $\widetilde{V_2}$ on
$\widetilde{H}$, set $\widehat{Q} = Q \oplus I_{\widetilde{H} \ominus H}$, and extend $V_1$ to an
isometry $\widetilde{V_1}$ on $\widetilde{H}$ satisfying
$\widetilde{V_1} \widetilde{V_2} = \widetilde{V_2} \widehat{Q} \widetilde{V_1}$. -/
private lemma step1_isometry_extension {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (V₁ V₂ Q : H →L[ℂ] H)
    (hV₁ : Isometry V₁) (hV₂ : Isometry V₂) (hQ : Q ∈ unitary (H →L[ℂ] H))
    (hcomm : V₁ ∘L V₂ = V₂ ∘L Q ∘L V₁) :
    ∃ (V₁_tilde : ShiftSpace V₂ hV₂ →L[ℂ] ShiftSpace V₂ hV₂),
      Isometry V₁_tilde ∧
      V₁_tilde ∘L (shiftEmbed V₂ hV₂).toContinuousLinearMap =
        (shiftEmbed V₂ hV₂).toContinuousLinearMap ∘L V₁ ∧
      V₁_tilde ∘L shiftUnitary V₂ hV₂ =
        shiftUnitary V₂ hV₂ ∘L unitaryExtId (shiftEmbed V₂ hV₂) Q ∘L V₁_tilde := by
  let ι₁ : H →ₗᵢ[ℂ] ShiftSpace V₂ hV₂ := shiftEmbed V₂ hV₂
  let V₂_tilde : ShiftSpace V₂ hV₂ →L[ℂ] ShiftSpace V₂ hV₂ := shiftUnitary V₂ hV₂
  have hV₂_u : V₂_tilde ∈ unitary (ShiftSpace V₂ hV₂ →L[ℂ] ShiftSpace V₂ hV₂) :=
    shiftUnitary_mem_unitary V₂ hV₂
  let Qhat : ShiftSpace V₂ hV₂ →L[ℂ] ShiftSpace V₂ hV₂ := unitaryExtId ι₁ Q
  have hQhat_u : Qhat ∈ unitary (ShiftSpace V₂ hV₂ →L[ℂ] ShiftSpace V₂ hV₂) :=
    unitaryExtId_mem_unitary ι₁ hQ
  let W : ShiftSpace V₂ hV₂ →L[ℂ] ShiftSpace V₂ hV₂ := V₂_tilde ∘L Qhat
  have hW_u : W ∈ unitary (ShiftSpace V₂ hV₂ →L[ℂ] ShiftSpace V₂ hV₂) :=
    comp_mem_unitary hV₂_u hQhat_u
  have hW_emb : W ∘L ι₁.toContinuousLinearMap = ι₁.toContinuousLinearMap ∘L (V₂ ∘L Q) := by
    calc W ∘L ι₁.toContinuousLinearMap
        = V₂_tilde ∘L (Qhat ∘L ι₁.toContinuousLinearMap) := comp_assoc _ _ _
      _ = V₂_tilde ∘L (ι₁.toContinuousLinearMap ∘L Q) := by rw [unitaryExtId_comp_embed]
      _ = (V₂_tilde ∘L ι₁.toContinuousLinearMap) ∘L Q := (comp_assoc _ _ _).symm
      _ = (ι₁.toContinuousLinearMap ∘L V₂) ∘L Q := by rw [shiftUnitary_comp_embed]
      _ = ι₁.toContinuousLinearMap ∘L (V₂ ∘L Q) := comp_assoc _ _ _
  have hW_pow : ∀ k, (W ^ k) ∘L ι₁.toContinuousLinearMap =
      ι₁.toContinuousLinearMap ∘L ((V₂ ∘L Q) ^ k) :=
    pow_intertwine_embed ι₁ hW_emb
  have hV₂Q_pow : ∀ k, ((V₂ ∘L Q) ^ k) ∘L V₁ = V₁ ∘L (V₂ ^ k) :=
    pow_intertwine_left (by simpa [comp_assoc] using hcomm.symm)
  let g : ℕ → H →L[ℂ] ShiftSpace V₂ hV₂ := fun n ↦
    ((W†) ^ n) ∘L ι₁.toContinuousLinearMap ∘L V₁
  have hg_ip : ∀ n m (x y : H),
      ⟪g n x, g m y⟫_ℂ = ⟪(V₂ ^ (max n m - n)) x, (V₂ ^ (max n m - m)) y⟫_ℂ := fun n m x y ↦ by
    let N := max n m
    have hn : n ≤ N := le_max_left n m
    have hm : m ≤ N := le_max_right n m
    have hWN_iso : Isometry (W ^ N) := isometry_pow' (isometry_of_mem_unitary hW_u) N
    rw [← clm_inner_map_map hWN_iso (g n x) (g m y)]
    have hstep : ∀ k (hk : k ≤ N) (z : H),
        (W ^ N) (g k z) = ι₁ (V₁ ((V₂ ^ (N - k)) z)) := fun k hk z ↦ by
      calc (W ^ N) (g k z)
          = ((W ^ N) ∘L ((W†) ^ k)) (ι₁ (V₁ z)) := rfl
        _ = (W ^ (N - k)) (ι₁ (V₁ z)) := by rw [unitary_pow_mul_adjoint_pow_of_le hW_u hk]
        _ = ι₁ ((((V₂ ∘L Q) ^ (N - k)) ∘L V₁) z) := by
            simpa [comp_apply, LinearIsometry.coe_toContinuousLinearMap] using
              congr($(hW_pow (N - k)) (V₁ z))
        _ = ι₁ (V₁ ((V₂ ^ (N - k)) z)) := by
            rw [hV₂Q_pow (N - k)]; rfl
    rw [hstep n hn x, hstep m hm y, ι₁.inner_map_map, clm_inner_map_map hV₁]
  let V₁_iso : ShiftSpace V₂ hV₂ →ₗᵢ[ℂ] ShiftSpace V₂ hV₂ := shiftExtendIsometry V₂ hV₂ g hg_ip
  refine ⟨V₁_iso.toContinuousLinearMap, V₁_iso.isometry, ?_, ?_⟩
  · ext x
    change V₁_iso ((ShiftPre.ofFinsupp (V := V₂) (hV := hV₂) (Finsupp.single 0 x)) :
      ShiftSpace V₂ hV₂) = ι₁ (V₁ x)
    rw [shiftExtendIsometry_apply_single]
    simp [g]
  · refine shiftSpace_clm_ext fun n x ↦ ?_
    cases n with
    | zero =>
      change V₁_iso (V₂_tilde ((ShiftPre.ofFinsupp (V := V₂) (hV := hV₂) (Finsupp.single 0 x)) :
        ShiftSpace V₂ hV₂)) = W (V₁_iso ((ShiftPre.ofFinsupp (V := V₂) (hV := hV₂)
          (Finsupp.single 0 x)) : ShiftSpace V₂ hV₂))
      rw [shiftUnitary_apply_single, shiftExtendIsometry_apply_single,
        shiftExtendIsometry_apply_single]
      simp only [g, pow_zero, one_comp', comp_apply, LinearIsometry.coe_toContinuousLinearMap]
      have h1 : V₁ (V₂ x) = (V₂ ∘L Q) (V₁ x) := by
        simpa [comp_apply, comp_assoc] using congr($hcomm x)
      rw [h1]
      exact (congr($hW_emb (V₁ x))).symm
    | succ k =>
      change V₁_iso (V₂_tilde ((ShiftPre.ofFinsupp (V := V₂) (hV := hV₂)
        (Finsupp.single (k + 1) x)) : ShiftSpace V₂ hV₂)) =
        W (V₁_iso ((ShiftPre.ofFinsupp (V := V₂) (hV := hV₂) (Finsupp.single (k + 1) x)) :
          ShiftSpace V₂ hV₂))
      rw [shiftUnitary_apply_single_succ, shiftExtendIsometry_apply_single,
        shiftExtendIsometry_apply_single]
      have hWW : W ∘L W† = 1 := (mem_unitary_clm_iff.mp hW_u).2
      change ((W†) ^ k) (ι₁ (V₁ x)) = W (((W†) ^ (k + 1)) (ι₁ (V₁ x)))
      rw [pow_succ', mul_apply_eq_comp]
      have hcancel : (W ∘L W†) (((W†) ^ k) (ι₁ (V₁ x))) = ((W†) ^ k) (ι₁ (V₁ x)) := by
        rw [hWW]; rfl
      exact hcancel.symm

/-- Step 2 of Proposition 2.4(ii): given an isometry $\widetilde{V_1}$, a unitary $\widetilde{V_2}$,
and a unitary $\widehat{Q}$ on $\widetilde{H}$ satisfying
$\widetilde{V_1} \widetilde{V_2} = \widetilde{V_2} \widehat{Q} \widetilde{V_1}$, extend
$\widetilde{V_1}$ to its minimal unitary extension $U_1$ on $K$, set
$\widetilde{Q} = \widehat{Q} \oplus I_{K \ominus \widetilde{H}}$, and construct a unitary $U_2$ on
$K$ extending $\widetilde{V_2}$ with $U_1 U_2 = U_2 \widetilde{Q} U_1$. -/
private lemma step2_unitary_extension {H₁ : Type u} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] (V₁ V₂ Q : H₁ →L[ℂ] H₁)
    (hV₁ : Isometry V₁) (hV₂ : V₂ ∈ unitary (H₁ →L[ℂ] H₁)) (hQ : Q ∈ unitary (H₁ →L[ℂ] H₁))
    (hcomm : V₁ ∘L V₂ = V₂ ∘L Q ∘L V₁) :
    ∃ (U₂ : ShiftSpace V₁ hV₁ →L[ℂ] ShiftSpace V₁ hV₁),
      U₂ ∈ unitary (ShiftSpace V₁ hV₁ →L[ℂ] ShiftSpace V₁ hV₁) ∧
      shiftUnitary V₁ hV₁ ∘L U₂ = U₂ ∘L unitaryExtId (shiftEmbed V₁ hV₁) Q ∘L shiftUnitary V₁ hV₁ ∧
      U₂ ∘L (shiftEmbed V₁ hV₁).toContinuousLinearMap =
        (shiftEmbed V₁ hV₁).toContinuousLinearMap ∘L V₂ := by
  let K := ShiftSpace V₁ hV₁
  let ι₂ : H₁ →ₗᵢ[ℂ] K := shiftEmbed V₁ hV₁
  let U₁ : K →L[ℂ] K := shiftUnitary V₁ hV₁
  have hU₁_u : U₁ ∈ unitary (K →L[ℂ] K) := shiftUnitary_mem_unitary V₁ hV₁
  let Qtilde : K →L[ℂ] K := unitaryExtId ι₂ Q
  have hQtilde_u : Qtilde ∈ unitary (K →L[ℂ] K) := unitaryExtId_mem_unitary ι₂ hQ
  let R : K →L[ℂ] K := Qtilde ∘L U₁
  have hR_u : R ∈ unitary (K →L[ℂ] K) := comp_mem_unitary hQtilde_u hU₁_u
  have hR_emb : R ∘L ι₂.toContinuousLinearMap = ι₂.toContinuousLinearMap ∘L (Q ∘L V₁) := by
    calc R ∘L ι₂.toContinuousLinearMap
        = Qtilde ∘L (U₁ ∘L ι₂.toContinuousLinearMap) := comp_assoc _ _ _
      _ = Qtilde ∘L (ι₂.toContinuousLinearMap ∘L V₁) := by rw [shiftUnitary_comp_embed]
      _ = (Qtilde ∘L ι₂.toContinuousLinearMap) ∘L V₁ := (comp_assoc _ _ _).symm
      _ = (ι₂.toContinuousLinearMap ∘L Q) ∘L V₁ := by rw [unitaryExtId_comp_embed]
      _ = ι₂.toContinuousLinearMap ∘L (Q ∘L V₁) := comp_assoc _ _ _
  have hR_pow : ∀ l, (R ^ l) ∘L ι₂.toContinuousLinearMap =
      ι₂.toContinuousLinearMap ∘L ((Q ∘L V₁) ^ l) :=
    pow_intertwine_embed ι₂ hR_emb
  have hadj_comm : (Q ∘L V₁)† ∘L V₂† = V₂† ∘L V₁† := by
    have h := congrArg ContinuousLinearMap.adjoint hcomm
    simpa only [adjoint_comp, comp_assoc] using h.symm
  have hadj_pow : ∀ l, (((Q ∘L V₁)†) ^ l) ∘L V₂† = V₂† ∘L ((V₁†) ^ l) :=
    pow_intertwine_left hadj_comm
  let g : ℕ → H₁ →L[ℂ] K := fun n ↦ ((R†) ^ n) ∘L ι₂.toContinuousLinearMap ∘L V₂†
  have hV₂adj_iso : Isometry (V₂†) := isometry_of_mem_unitary (adjoint_mem_unitary hV₂)
  have hg_ip_ge : ∀ {n m : ℕ}, m ≤ n → ∀ x y : H₁,
      ⟪g n x, g m y⟫_ℂ = ⟪(V₁ ^ (max n m - n)) x, (V₁ ^ (max n m - m)) y⟫_ℂ := by
    intro n m hmn x y
    have hRm_iso : Isometry (R ^ m) := isometry_pow' (isometry_of_mem_unitary hR_u) m
    rw [← clm_inner_map_map hRm_iso (g n x) (g m y)]
    have hL : (R ^ m) (g n x) = ((R†) ^ (n - m)) (ι₂ ((V₂†) x)) := by
      change ((R ^ m) ∘L ((R†) ^ n)) (ι₂ ((V₂†) x)) = _
      rw [unitary_pow_mul_adjoint_pow_of_ge hR_u hmn]
    have hR0 : (R ^ m) (g m y) = ι₂ ((V₂†) y) := by
      change ((R ^ m) ∘L ((R†) ^ m)) (ι₂ ((V₂†) y)) = _
      rw [unitary_pow_mul_adjoint_pow_of_ge hR_u le_rfl, Nat.sub_self, pow_zero]; rfl
    rw [hL, hR0, ← adjoint_pow_clm R (n - m), adjoint_inner_left]
    have hRpow_y : (R ^ (n - m)) (ι₂ ((V₂†) y)) = ι₂ (((Q ∘L V₁) ^ (n - m)) ((V₂†) y)) := by
      simpa [comp_apply, LinearIsometry.coe_toContinuousLinearMap] using
        congr($(hR_pow (n - m)) ((V₂†) y))
    rw [hRpow_y, ι₂.inner_map_map, ← adjoint_inner_left, adjoint_pow_clm]
    have hswap : (((Q ∘L V₁)†) ^ (n - m)) ((V₂†) x) = (V₂†) (((V₁†) ^ (n - m)) x) := by
      simpa [comp_apply] using congr($(hadj_pow (n - m)) x)
    rw [hswap, clm_inner_map_map hV₂adj_iso, ← adjoint_pow_clm V₁ (n - m), adjoint_inner_left,
      show max n m - n = 0 by omega, show max n m - m = n - m by omega, pow_zero,
      one_apply_eq_self]
  have hg_ip : ∀ n m (x y : H₁),
      ⟪g n x, g m y⟫_ℂ = ⟪(V₁ ^ (max n m - n)) x, (V₁ ^ (max n m - m)) y⟫_ℂ := fun n m x y ↦ by
    rcases le_total m n with hmn | hnm
    · exact hg_ip_ge hmn x y
    · rw [← inner_conj_symm, hg_ip_ge hnm y x, inner_conj_symm, max_comm]
  let S_iso : K →ₗᵢ[ℂ] K := shiftExtendIsometry V₁ hV₁ g hg_ip
  let S : K →L[ℂ] K := S_iso.toContinuousLinearMap
  have hS_single : ∀ n (k : H₁),
      S ((ShiftPre.ofFinsupp (V := V₁) (hV := hV₁) (Finsupp.single n k)) : K) =
        ((R†) ^ n) (ι₂ ((V₂†) k)) :=
    fun n k ↦ shiftExtendIsometry_apply_single V₁ hV₁ g hg_ip n k
  have hS_emb : S ∘L ι₂.toContinuousLinearMap = ι₂.toContinuousLinearMap ∘L V₂† := by
    ext k
    have h0 := hS_single 0 k
    rw [pow_zero, one_apply_eq_self] at h0
    change S ((ShiftPre.ofFinsupp (V := V₁) (hV := hV₁) (Finsupp.single 0 k)) : K) = ι₂ ((V₂†) k)
    exact h0
  have hS_comm : S ∘L U₁† = R† ∘L S := by
    refine shiftSpace_clm_ext fun n k ↦ ?_
    change S ((U₁†) ((ShiftPre.ofFinsupp (V := V₁) (hV := hV₁) (Finsupp.single n k)) : K)) =
      (R†) (S ((ShiftPre.ofFinsupp (V := V₁) (hV := hV₁) (Finsupp.single n k)) : K))
    rw [shiftUnitary_adjoint_apply_single, hS_single, hS_single, pow_succ', mul_apply_eq_comp]
  -- Prove surjectivity of S by induction on E_n = span { U₁^{*j} (ι₂ k) | j ≤ n }
  let E : ℕ → Submodule ℂ K := fun n ↦
    Submodule.span ℂ {z : K | ∃ j ≤ n, ∃ k : H₁, z = ((U₁†) ^ j) (ι₂ k)}
  have hE_mono : ∀ n, E n ≤ E (n + 1) := fun n ↦
    Submodule.span_mono fun z ⟨j, hj, k, hz⟩ ↦ ⟨j, Nat.le_succ_of_le hj, k, hz⟩
  have hE_range : ∀ n, LinearMap.range ι₂.toLinearMap ≤ E n := fun n ↦ by
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨0, Nat.zero_le n, k, by simp⟩
  have hE_Qtilde : ∀ n {x : K}, x ∈ E n → Qtilde x ∈ E n := fun n x hx ↦ by
    rw [unitaryExtId_apply_add]
    exact (E n).add_mem hx (hE_range n ⟨(Q - 1) ((ι₂.toContinuousLinearMap†) x), rfl⟩)
  have hE_U₁adj : ∀ n {x : K}, x ∈ E n → (U₁†) x ∈ E (n + 1) := fun n x hx ↦ by
    have hmap : Submodule.map (U₁†).toLinearMap (E n) ≤ E (n + 1) := by
      rw [Submodule.map_span_le]
      rintro _ ⟨j, hj, k, rfl⟩
      exact Submodule.subset_span ⟨j + 1, Nat.succ_le_succ hj, k, by
        rw [pow_succ', mul_apply_eq_comp]; rfl⟩
    exact hmap ⟨x, hx, rfl⟩
  have hE_surj : ∀ n, E n ≤ Submodule.map S.toLinearMap (E n) := by
    intro n
    induction n with
    | zero =>
      rw [Submodule.span_le]
      rintro _ ⟨j, hj, k, rfl⟩
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst hj0
      refine ⟨ι₂ (V₂ k), hE_range 0 ⟨V₂ k, rfl⟩, ?_⟩
      have hV₂_1 : V₂† ∘L V₂ = 1 := (mem_unitary_clm_iff.mp hV₂).1
      change S (ι₂ (V₂ k)) = ((U₁†) ^ 0) (ι₂ k)
      have hSk : S (ι₂ (V₂ k)) = ι₂ ((V₂† ∘L V₂) k) := by
        simpa [comp_apply, LinearIsometry.coe_toContinuousLinearMap] using congr($hS_emb (V₂ k))
      rw [hSk, hV₂_1, pow_zero]; rfl
    | succ m ih =>
      rw [Submodule.span_le]
      rintro _ ⟨j, hj, k, rfl⟩
      rcases Nat.le_succ_iff.mp hj with hjm | rfl
      · exact Submodule.map_mono (hE_mono m) (ih (Submodule.subset_span ⟨j, hjm, k, rfl⟩))
      · have hw_mem : ((U₁†) ^ m) (ι₂ k) ∈ E m :=
          Submodule.subset_span ⟨m, le_rfl, k, rfl⟩
        have hQw_mem : Qtilde (((U₁†) ^ m) (ι₂ k)) ∈ E m := hE_Qtilde m hw_mem
        rcases ih hQw_mem with ⟨z, hz_mem, hz_eq⟩
        refine ⟨(U₁†) z, hE_U₁adj m hz_mem, ?_⟩
        have hQ_1 : Qtilde† ∘L Qtilde = 1 := (mem_unitary_clm_iff.mp hQtilde_u).1
        have hS_U₁ : S ((U₁†) z) = (U₁†) ((Qtilde†) (S z)) := by
          have h := congr($hS_comm z)
          simpa [R, adjoint_comp, comp_apply] using h
        change S ((U₁†) z) = ((U₁†) ^ (m + 1)) (ι₂ k)
        rw [hS_U₁]
        have hSz : S z = Qtilde (((U₁†) ^ m) (ι₂ k)) := hz_eq
        rw [hSz, show (Qtilde†) (Qtilde (((U₁†) ^ m) (ι₂ k))) = ((U₁†) ^ m) (ι₂ k) from by
          simpa [comp_apply] using congr($hQ_1 (((U₁†) ^ m) (ι₂ k))), pow_succ', mul_apply_eq_comp]
  have hS_surj : Function.Surjective S := by
    have hsub : Set.range (UniformSpace.Completion.coe' (α := ShiftPre V₁ hV₁)) ⊆ Set.range S := by
      rintro _ ⟨⟨f⟩, rfl⟩
      induction f using Finsupp.induction_linear with
      | zero => exact ⟨0, by rw [map_zero]; exact UniformSpace.Completion.coe_zero.symm⟩
      | add f₁ f₂ ih₁ ih₂ =>
        rcases ih₁ with ⟨x₁, hx₁⟩; rcases ih₂ with ⟨x₂, hx₂⟩
        exact ⟨x₁ + x₂, by
          rw [map_add, hx₁, hx₂]
          exact (UniformSpace.Completion.coe_add
            (ShiftPre.ofFinsupp (V := V₁) (hV := hV₁) f₁)
            (ShiftPre.ofFinsupp (V := V₁) (hV := hV₁) f₂)).symm⟩
      | single n k =>
        rw [← shiftUnitary_adjoint_pow_embed V₁ hV₁ n k]
        rcases hE_surj n (Submodule.subset_span ⟨n, le_rfl, k, rfl⟩) with ⟨z, _, hz⟩
        exact ⟨z, hz⟩
    intro y
    change y ∈ Set.range S_iso
    rw [← S_iso.isometry.isClosedEmbedding.isClosed_range.closure_eq]
    exact (UniformSpace.Completion.denseRange_coe.mono hsub) y
  have hS_u : S ∈ unitary (K →L[ℂ] K) := mem_unitary_of_isometry_surjective S_iso.isometry hS_surj
  let U₂ : K →L[ℂ] K := S†
  have hU₂_u : U₂ ∈ unitary (K →L[ℂ] K) := adjoint_mem_unitary hS_u
  refine ⟨U₂, hU₂_u, ?_, ?_⟩
  · have h := congrArg ContinuousLinearMap.adjoint hS_comm
    simpa only [U₂, R, adjoint_comp, adjoint_adjoint, comp_assoc] using h
  · have hV₂_1 : V₂† ∘L V₂ = 1 := (mem_unitary_clm_iff.mp hV₂).1
    have hS_1 : S† ∘L S = 1 := (mem_unitary_clm_iff.mp hS_u).1
    calc U₂ ∘L ι₂.toContinuousLinearMap
        = U₂ ∘L ι₂.toContinuousLinearMap ∘L (V₂† ∘L V₂) := by rw [hV₂_1, comp_one']
      _ = U₂ ∘L (ι₂.toContinuousLinearMap ∘L V₂†) ∘L V₂ := by simp only [comp_assoc]
      _ = U₂ ∘L (S ∘L ι₂.toContinuousLinearMap) ∘L V₂ := by rw [hS_emb]
      _ = (S† ∘L S) ∘L ι₂.toContinuousLinearMap ∘L V₂ := by simp only [U₂, comp_assoc]
      _ = ι₂.toContinuousLinearMap ∘L V₂ := by rw [hS_1, one_comp']

/-- Simultaneous $\widetilde{Q}$-commuting unitary extension of isometries $(V_1, V_2)$ satisfying
$V_1 V_2 = V_2 Q V_1$, with $\widetilde{Q} = Q \oplus I_{K \ominus \iota(H)}$. -/
theorem exists_opQCommuting_unitary_extension_mid {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (V₁ V₂ Q : H →L[ℂ] H)
    (hV₁ : Isometry V₁) (hV₂ : Isometry V₂) (hQ : Q ∈ unitary (H →L[ℂ] H))
    (hcomm : V₁ ∘L V₂ = V₂ ∘L Q ∘L V₁) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (ι : H →ₗᵢ[ℂ] K) (U₁ U₂ Qtilde : K →L[ℂ] K),
      U₁ ∈ unitary (K →L[ℂ] K) ∧ U₂ ∈ unitary (K →L[ℂ] K) ∧
      Qtilde ∈ unitary (K →L[ℂ] K) ∧
      U₁ ∘L U₂ = U₂ ∘L Qtilde ∘L U₁ ∧
      U₁ ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L V₁ ∧
      U₂ ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L V₂ ∧
      (LinearMap.range ι.toLinearMap).IsReducing (Qtilde : Module.End ℂ K) ∧
      Qtilde ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L Q ∧
      (∀ z ∈ (LinearMap.range ι.toLinearMap)ᗮ, Qtilde z = z) := by
  let H₁ := ShiftSpace V₂ hV₂
  let ι₁ : H →ₗᵢ[ℂ] H₁ := shiftEmbed V₂ hV₂
  let V₂_tilde : H₁ →L[ℂ] H₁ := shiftUnitary V₂ hV₂
  let Qhat : H₁ →L[ℂ] H₁ := unitaryExtId ι₁ Q
  obtain ⟨V₁_tilde, hV₁_iso, hV₁_ext, hcomm₁⟩ :=
    step1_isometry_extension V₁ V₂ Q hV₁ hV₂ hQ hcomm
  let K := ShiftSpace V₁_tilde hV₁_iso
  let ι₂ : H₁ →ₗᵢ[ℂ] K := shiftEmbed V₁_tilde hV₁_iso
  let U₁ : K →L[ℂ] K := shiftUnitary V₁_tilde hV₁_iso
  obtain ⟨U₂, hU₂_u, hcomm₂, hU₂_ext⟩ :=
    step2_unitary_extension V₁_tilde V₂_tilde Qhat hV₁_iso (shiftUnitary_mem_unitary V₂ hV₂)
      (unitaryExtId_mem_unitary ι₁ hQ) hcomm₁
  let ι : H →ₗᵢ[ℂ] K := ι₂.comp ι₁
  let Qtilde : K →L[ℂ] K := unitaryExtId ι Q
  have hQeq : unitaryExtId ι₂ Qhat = Qtilde := unitaryExtId_comp_embed_eq ι₁ ι₂ Q
  have hι_clm : ι.toContinuousLinearMap = ι₂.toContinuousLinearMap ∘L ι₁.toContinuousLinearMap :=
    rfl
  refine ⟨K, inferInstance, inferInstance, inferInstance, ι, U₁, U₂, Qtilde,
    shiftUnitary_mem_unitary V₁_tilde hV₁_iso, hU₂_u, unitaryExtId_mem_unitary ι hQ,
    hQeq ▸ hcomm₂, ?_, ?_, unitaryExtId_isReducing ι Q, unitaryExtId_comp_embed ι Q,
    fun z hz ↦ unitaryExtId_apply_mem_orth ι Q hz⟩
  · rw [hι_clm, ← comp_assoc, shiftUnitary_comp_embed, comp_assoc, hV₁_ext, ← comp_assoc]
  · rw [hι_clm, ← comp_assoc, hU₂_ext, comp_assoc, shiftUnitary_comp_embed, ← comp_assoc]

/-- Simultaneous $\widetilde{Q}$-commuting unitary extension of isometries $(V_1, V_2)$ satisfying
$V_1 V_2 = Q V_2 V_1$, with $\widetilde{Q} = Q \oplus I_{K \ominus \iota(H)}$. -/
theorem exists_opQCommuting_unitary_extension_left {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (V₁ V₂ Q : H →L[ℂ] H)
    (hV₁ : Isometry V₁) (hV₂ : Isometry V₂) (hQ : Q ∈ unitary (H →L[ℂ] H))
    (hcomm : V₁ ∘L V₂ = Q ∘L V₂ ∘L V₁) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (ι : H →ₗᵢ[ℂ] K) (U₁ U₂ Qtilde : K →L[ℂ] K),
      U₁ ∈ unitary (K →L[ℂ] K) ∧ U₂ ∈ unitary (K →L[ℂ] K) ∧
      Qtilde ∈ unitary (K →L[ℂ] K) ∧
      U₁ ∘L U₂ = Qtilde ∘L U₂ ∘L U₁ ∧
      U₁ ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L V₁ ∧
      U₂ ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L V₂ ∧
      (LinearMap.range ι.toLinearMap).IsReducing (Qtilde : Module.End ℂ K) ∧
      Qtilde ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L Q ∧
      (∀ z ∈ (LinearMap.range ι.toLinearMap)ᗮ, Qtilde z = z) := by
  have hQ1 : Q† ∘L Q = 1 := (mem_unitary_clm_iff.mp hQ).1
  have hQ2 : Q ∘L Q† = 1 := (mem_unitary_clm_iff.mp hQ).2
  let A : H →L[ℂ] H := Q† ∘L V₁
  have hA : Isometry A := (isometry_of_mem_unitary (adjoint_mem_unitary hQ)).comp hV₁
  have hA_comm : A ∘L V₂ = V₂ ∘L Q ∘L A := by
    calc A ∘L V₂ = Q† ∘L (V₁ ∘L V₂) := comp_assoc _ _ _
      _ = Q† ∘L (Q ∘L V₂ ∘L V₁) := by rw [hcomm]
      _ = (Q† ∘L Q) ∘L V₂ ∘L V₁ := by simp only [comp_assoc]
      _ = V₂ ∘L V₁ := by rw [hQ1, one_comp']
      _ = V₂ ∘L (Q ∘L Q†) ∘L V₁ := by rw [hQ2, one_comp']
      _ = V₂ ∘L Q ∘L A := by simp only [A, comp_assoc]
  obtain ⟨K, i₁, i₂, i₃, ι, U_A, U_B, Qtilde, hUA_u, hUB_u, hQt_u, hU_comm, hUA_ext, hUB_ext,
    hQt_red, hQt_ext, hQt_orth⟩ :=
    exists_opQCommuting_unitary_extension_mid A V₂ Q hA hV₂ hQ hA_comm
  refine ⟨K, i₁, i₂, i₃, ι, Qtilde ∘L U_A, U_B, Qtilde,
    comp_mem_unitary hQt_u hUA_u, hUB_u, hQt_u, ?_, ?_, hUB_ext, hQt_red, hQt_ext, hQt_orth⟩
  · calc (Qtilde ∘L U_A) ∘L U_B = Qtilde ∘L (U_A ∘L U_B) := comp_assoc _ _ _
      _ = Qtilde ∘L U_B ∘L (Qtilde ∘L U_A) := by rw [hU_comm]
  · calc (Qtilde ∘L U_A) ∘L ι.toContinuousLinearMap
        = Qtilde ∘L (U_A ∘L ι.toContinuousLinearMap) := comp_assoc _ _ _
      _ = Qtilde ∘L (ι.toContinuousLinearMap ∘L (Q† ∘L V₁)) := by rw [hUA_ext]
      _ = (Qtilde ∘L ι.toContinuousLinearMap) ∘L (Q† ∘L V₁) := (comp_assoc _ _ _).symm
      _ = (ι.toContinuousLinearMap ∘L Q) ∘L (Q† ∘L V₁) := by rw [hQt_ext]
      _ = ι.toContinuousLinearMap ∘L ((Q ∘L Q†) ∘L V₁) := by simp only [comp_assoc]
      _ = ι.toContinuousLinearMap ∘L V₁ := by rw [hQ2, one_comp']

/-- Simultaneous $\widetilde{Q}$-commuting unitary extension of isometries $(V_1, V_2)$ satisfying
$V_1 V_2 = V_2 V_1 Q$, with $\widetilde{Q} = Q \oplus I_{K \ominus \iota(H)}$. -/
theorem exists_opQCommuting_unitary_extension_right {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (V₁ V₂ Q : H →L[ℂ] H)
    (hV₁ : Isometry V₁) (hV₂ : Isometry V₂) (hQ : Q ∈ unitary (H →L[ℂ] H))
    (hcomm : V₁ ∘L V₂ = V₂ ∘L V₁ ∘L Q) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (ι : H →ₗᵢ[ℂ] K) (U₁ U₂ Qtilde : K →L[ℂ] K),
      U₁ ∈ unitary (K →L[ℂ] K) ∧ U₂ ∈ unitary (K →L[ℂ] K) ∧
      Qtilde ∈ unitary (K →L[ℂ] K) ∧
      U₁ ∘L U₂ = U₂ ∘L U₁ ∘L Qtilde ∧
      U₁ ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L V₁ ∧
      U₂ ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L V₂ ∧
      (LinearMap.range ι.toLinearMap).IsReducing (Qtilde : Module.End ℂ K) ∧
      Qtilde ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L Q ∧
      (∀ z ∈ (LinearMap.range ι.toLinearMap)ᗮ, Qtilde z = z) := by
  have hQ1 : Q† ∘L Q = 1 := (mem_unitary_clm_iff.mp hQ).1
  have hQ2 : Q ∘L Q† = 1 := (mem_unitary_clm_iff.mp hQ).2
  let B : H →L[ℂ] H := V₁ ∘L Q
  have hB : Isometry B := hV₁.comp (isometry_of_mem_unitary hQ)
  have hQadj_u : Q† ∈ unitary (H →L[ℂ] H) := adjoint_mem_unitary hQ
  have hAB_comm : V₂ ∘L B = B ∘L Q† ∘L V₂ := by
    calc V₂ ∘L B = V₂ ∘L V₁ ∘L Q := rfl
      _ = V₁ ∘L V₂ := hcomm.symm
      _ = V₁ ∘L (Q ∘L Q†) ∘L V₂ := by rw [hQ2, one_comp']
      _ = B ∘L Q† ∘L V₂ := by simp only [B, comp_assoc]
  obtain ⟨K, i₁, i₂, i₃, ι, U_A, U_B, Rtilde, hUA_u, hUB_u, hRt_u, hU_comm, hUA_ext, hUB_ext,
    _, hRt_ext, hRt_orth⟩ :=
    exists_opQCommuting_unitary_extension_mid V₂ B (Q†) hV₂ hB hQadj_u hAB_comm
  have hRt1 : Rtilde† ∘L Rtilde = 1 := (mem_unitary_clm_iff.mp hRt_u).1
  have hRt2 : Rtilde ∘L Rtilde† = 1 := (mem_unitary_clm_iff.mp hRt_u).2
  let Qtilde : K →L[ℂ] K := Rtilde†
  have hQt_ext : Qtilde ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L Q := by
    calc Qtilde ∘L ι.toContinuousLinearMap
        = Rtilde† ∘L ι.toContinuousLinearMap ∘L (Q† ∘L Q) := by rw [hQ1, comp_one']
      _ = Rtilde† ∘L (ι.toContinuousLinearMap ∘L Q†) ∘L Q := by simp only [comp_assoc]
      _ = Rtilde† ∘L (Rtilde ∘L ι.toContinuousLinearMap) ∘L Q := by rw [hRt_ext]
      _ = (Rtilde† ∘L Rtilde) ∘L ι.toContinuousLinearMap ∘L Q := by simp only [comp_assoc]
      _ = ι.toContinuousLinearMap ∘L Q := by rw [hRt1, one_comp']
  have hQt_orth : ∀ z ∈ (LinearMap.range ι.toLinearMap)ᗮ, Qtilde z = z := fun z hz ↦ by
    have hRz : Rtilde z = z := hRt_orth z hz
    change (Rtilde†) z = z
    nth_rw 1 [← hRz]
    simpa [comp_apply, one_apply_eq_self] using DFunLike.congr_fun hRt1 z
  have hQt_red : (LinearMap.range ι.toLinearMap).IsReducing (Qtilde : Module.End ℂ K) := by
    rw [Submodule.isReducing_iff, Module.End.mem_invtSubmodule, Module.End.mem_invtSubmodule]
    constructor
    · rintro _ ⟨h, rfl⟩
      exact ⟨Q h, (DFunLike.congr_fun hQt_ext h).symm⟩
    · intro z hz
      change Qtilde z ∈ (LinearMap.range ι.toLinearMap)ᗮ
      rw [hQt_orth z hz]
      exact hz
  refine ⟨K, i₁, i₂, i₃, ι, U_B ∘L Rtilde, U_A, Qtilde,
    comp_mem_unitary hUB_u hRt_u, hUA_u, adjoint_mem_unitary hRt_u, ?_, ?_, hUA_ext,
    hQt_red, hQt_ext, hQt_orth⟩
  · calc (U_B ∘L Rtilde) ∘L U_A = U_B ∘L Rtilde ∘L U_A := comp_assoc _ _ _
      _ = U_A ∘L U_B := hU_comm.symm
      _ = U_A ∘L U_B ∘L (Rtilde ∘L Rtilde†) := by rw [hRt2, comp_one']
      _ = U_A ∘L (U_B ∘L Rtilde) ∘L Qtilde := by simp only [Qtilde, comp_assoc]
  · calc (U_B ∘L Rtilde) ∘L ι.toContinuousLinearMap
        = U_B ∘L (Rtilde ∘L ι.toContinuousLinearMap) := comp_assoc _ _ _
      _ = U_B ∘L (ι.toContinuousLinearMap ∘L Q†) := by rw [hRt_ext]
      _ = (U_B ∘L ι.toContinuousLinearMap) ∘L Q† := (comp_assoc _ _ _).symm
      _ = (ι.toContinuousLinearMap ∘L (V₁ ∘L Q)) ∘L Q† := by rw [hUB_ext]
      _ = ι.toContinuousLinearMap ∘L (V₁ ∘L (Q ∘L Q†)) := by simp only [comp_assoc]
      _ = ι.toContinuousLinearMap ∘L V₁ := by rw [hQ2, comp_one']

/-- Unified simultaneous $\widetilde{Q}$-commuting unitary extension for any pair of $Q$-commuting
isometries $(V_1, V_2)$, with $\widetilde{Q} = Q \oplus I_{K \ominus \iota(H)}$. -/
theorem exists_opQCommuting_unitary_extension {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (V₁ V₂ Q : H →L[ℂ] H)
    (hV₁ : Isometry V₁) (hV₂ : Isometry V₂) (hQ : Q ∈ unitary (H →L[ℂ] H))
    (hcomm : IsOpQCommuting Q V₁ V₂) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (ι : H →ₗᵢ[ℂ] K) (U₁ U₂ Qtilde : K →L[ℂ] K),
      U₁ ∈ unitary (K →L[ℂ] K) ∧ U₂ ∈ unitary (K →L[ℂ] K) ∧
      Qtilde ∈ unitary (K →L[ℂ] K) ∧
      IsOpQCommuting Qtilde U₁ U₂ ∧
      U₁ ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L V₁ ∧
      U₂ ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L V₂ ∧
      (LinearMap.range ι.toLinearMap).IsReducing (Qtilde : Module.End ℂ K) ∧
      Qtilde ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L Q ∧
      (∀ z ∈ (LinearMap.range ι.toLinearMap)ᗮ, Qtilde z = z) := by
  rcases isOpQCommuting_iff.mp hcomm with hL | hM | hR
  · obtain ⟨K, i₁, i₂, i₃, ι, U₁, U₂, Qt, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      exists_opQCommuting_unitary_extension_left V₁ V₂ Q hV₁ hV₂ hQ hL
    exact ⟨K, i₁, i₂, i₃, ι, U₁, U₂, Qt, h1, h2, h3, isOpQCommuting_iff.mpr (Or.inl h4),
      h5, h6, h7, h8, h9⟩
  · obtain ⟨K, i₁, i₂, i₃, ι, U₁, U₂, Qt, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      exists_opQCommuting_unitary_extension_mid V₁ V₂ Q hV₁ hV₂ hQ hM
    exact ⟨K, i₁, i₂, i₃, ι, U₁, U₂, Qt, h1, h2, h3, isOpQCommuting_iff.mpr (Or.inr (Or.inl h4)),
      h5, h6, h7, h8, h9⟩
  · obtain ⟨K, i₁, i₂, i₃, ι, U₁, U₂, Qt, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      exists_opQCommuting_unitary_extension_right V₁ V₂ Q hV₁ hV₂ hQ hR
    exact ⟨K, i₁, i₂, i₃, ι, U₁, U₂, Qt, h1, h2, h3, isOpQCommuting_iff.mpr (Or.inr (Or.inr h4)),
      h5, h6, h7, h8, h9⟩

end Proposition24

section NonVacuityWitness

/-- Concrete non-scalar unitary witness on `EuclideanSpace ℂ (Fin 2)` for simultaneous
$\widetilde{Q}$-commuting unitary extension: $V_1(a, b) = (b, a)$, $V_2(a, b) = (a, i b)$, and
non-scalar unitary $Q(a, b) = (i a, -i b)$ satisfy $V_1 V_2 = V_2 Q V_1$ and $V_1 V_2 \neq V_2 V_1$.
-/
theorem exists_opQCommuting_unitary_extension_witness :
    ∃ (V₁ V₂ Q : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      (∀ c : ℂ, Q ≠ c • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) ∧
      V₁ ∘L V₂ ≠ V₂ ∘L V₁ ∧
      ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
        (_ : CompleteSpace K) (ι : EuclideanSpace ℂ (Fin 2) →ₗᵢ[ℂ] K)
        (U₁ U₂ Qtilde : K →L[ℂ] K),
        U₁ ∈ unitary (K →L[ℂ] K) ∧ U₂ ∈ unitary (K →L[ℂ] K) ∧
        Qtilde ∈ unitary (K →L[ℂ] K) ∧
        U₁ ∘L U₂ = U₂ ∘L Qtilde ∘L U₁ ∧
        U₁ ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L V₁ ∧
        U₂ ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L V₂ ∧
        (LinearMap.range ι.toLinearMap).IsReducing (Qtilde : Module.End ℂ K) ∧
        Qtilde ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L Q ∧
        (∀ z ∈ (LinearMap.range ι.toLinearMap)ᗮ, Qtilde z = z) := by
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
  have hQ_iso : Isometry Q := AddMonoidHomClass.isometry_of_norm Q fun x ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [hnorm_sq, hnorm_sq]; simp [Q, hmk]
  have hQ_surj : Function.Surjective Q := fun y ↦
    ⟨e.symm ![-Complex.I * y 0, Complex.I * y 1], by
      ext i
      have hes : ∀ (v : Fin 2 → ℂ) (j : Fin 2), (e.symm v) j = v j := fun _ _ ↦ rfl
      fin_cases i <;> simp [Q, hmk, hes, ← mul_assoc]⟩
  have hQ : Q ∈ unitary (H →L[ℂ] H) :=
    mem_unitary_of_isometry_surjective hQ_iso hQ_surj
  have hcomm : V₁ ∘L V₂ = V₂ ∘L Q ∘L V₁ := by
    ext x i
    fin_cases i <;> simp [V₁, V₂, Q, hmk, ← mul_assoc]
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
  have hnoncomm : V₁ ∘L V₂ ≠ V₂ ∘L V₁ := by
    intro heq
    have hes : ∀ (v : Fin 2 → ℂ) (j : Fin 2), (e.symm v) j = v j := fun _ _ ↦ rfl
    have h0 : Complex.I = 1 := by
      have heq0 := congr_arg (fun T : H →L[ℂ] H ↦ (T (e.symm ![0, 1])) 0) heq
      simpa [V₁, V₂, hmk, hes] using heq0
    have hI := congr_arg Complex.im h0
    simp at hI
  exact ⟨V₁, V₂, Q, hQ_nonscalar, hnoncomm,
    exists_opQCommuting_unitary_extension_mid V₁ V₂ Q hV₁ hV₂ hQ hcomm⟩

end NonVacuityWitness

end Papers.arxiv_2210_10617
